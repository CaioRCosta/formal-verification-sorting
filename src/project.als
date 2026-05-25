module sorting_project

open util/ordering[State]
open util/integer 

// CAIO RODRIGUES COSTA

// 1. ESTRUTURA DE DADOS

abstract sig Operation {}
one sig Init extends Operation {}      
one sig Stutter extends Operation {}   

sig BubbleSwap extends Operation { idx: Int }
sig SelectionSwap extends Operation { pivot: Int, min: Int }
sig InsertionMove extends Operation { fromIdx: Int, toIdx: Int }
sig MergeStep extends Operation { start: Int, mid: Int, end: Int }
sig QuickPartitionStep extends Operation { pivotIdx: Int, rangeStart: Int, rangeEnd: Int }
sig HeapStep extends Operation { type: Int, limit: Int }

sig State {
    list: seq Int,
    op: Operation
}

pred ValidSteps {
    all h: HeapStep | h.type in 0 + 1 and h.limit >= 0
    all q: QuickPartitionStep | q.rangeStart <= q.rangeEnd    
}

pred hasDuplicates[s: seq Int] { some disj i, j: s.inds | s[i] = s[j] }

pred isPermutation[s1, s2: State] {
    all x: Int | #{k: s1.list.inds | s1.list[k] = x} = #{k: s2.list.inds | s2.list[k] = x}
}

pred isSorted[s: State] {
    all i: s.list.inds | let j = plus[i, 1] | (j in s.list.inds) implies s.list[i] <= s.list[j]
}

fun stepsToSolve: Int {
    #{s: State | s.op != Init and s.op != Stutter}
}

fun inversions[s: State]: Int {
    #{disj i, j: s.list.inds | i < j and s.list[i] > s.list[j]}
}

// Estado Inicial (Tamanho 4)
fact InitialState {
    let s0 = first | {
        s0.op = Init
        #s0.list = 4 
        not hasDuplicates[s0.list]
        not isSorted[s0] 
    }
}

// 2. BUBBLE SORT
pred doBubbleSwap[s, sNext: State, i: Int] {
    let j = plus[i, 1] | { 
        j in s.list.inds 
        let v1 = s.list[i] | let v2 = s.list[j] | {
            gt[v1, v2] 
            sNext.list = s.list ++ (i -> v2) ++ (j -> v1) 
            one oper: BubbleSwap | { oper.idx = i; sNext.op = oper }
        }
    } 
}
pred RunBubbleTrace {
    ValidSteps
    all s: State - last | let sNext = s.next |
        (some i: s.list.inds | doBubbleSwap[s, sNext, i]) or doStutter[s, sNext]
}

// 3. SELECTION SORT
fun minIndex[s: State, startIdx: Int]: Int {
    {k: s.list.inds | k >= startIdx and (all x: s.list.inds | x >= startIdx implies s.list[k] <= s.list[x])}
}
pred doSelectionStep[s, sNext: State, i: Int] {
    let m = minIndex[s, i] {
        s.list[i] != s.list[m] 
        inversions[sNext] < inversions[s]
        let vPivot = s.list[i] | let vMin = s.list[m] | {
            sNext.list = s.list ++ (i -> vMin) ++ (m -> vPivot)
            one oper: SelectionSwap | { oper.pivot = i; oper.min = m; sNext.op = oper }
        }
    }
}
pred RunSelectionTrace {
    ValidSteps
    all s: State - last | let sNext = s.next |
        (some i: s.list.inds | i < s.list.lastIdx and doSelectionStep[s, sNext, i]) or doStutter[s, sNext]
}

// 4. INSERTION SORT
pred doInsertionStep[s, sNext: State, i: Int] {
    let v = s.list[i] |
    let j = {k: s.list.inds | k < i and s.list[k] > v}.min {
        some j 
        all k: s.list.inds | {
            (k < j or k > i) implies sNext.list[k] = s.list[k] else 
            (k = j)          implies sNext.list[k] = v         else 
            sNext.list[k] = s.list[minus[k, 1]]                     
        }
        one oper: InsertionMove | { oper.fromIdx = i; oper.toIdx = j; sNext.op = oper }
    }
}
pred RunInsertionTrace {
    ValidSteps
    all s: State - last | let sNext = s.next |
        (some i: s.list.inds | doInsertionStep[s, sNext, i]) or doStutter[s, sNext]
}

// 5. MERGE SORT
pred isSortedRange[s: State, from, to: Int] {
    all i: s.list.inds | (i >= from and i < to) implies s.list[i] <= s.list[plus[i,1]]
}
fun countInRange[s: State, v: Int, from, to: Int]: Int {
    #{k: s.list.inds | k >= from and k <= to and s.list[k] = v}
}
pred doMergeStep[s, sNext: State, pStart, pMid, pEnd: Int] {
    pStart < pMid; pMid < pEnd; pEnd in s.list.inds
    isSortedRange[s, pStart, pMid]
    isSortedRange[s, plus[pMid, 1], pEnd]
    not isSortedRange[s, pStart, pEnd]
    isSortedRange[sNext, pStart, pEnd]
    all v: s.list.elems | countInRange[s, v, pStart, pEnd] = countInRange[sNext, v, pStart, pEnd]
    all k: s.list.inds | (k < pStart or k > pEnd) implies sNext.list[k] = s.list[k]
    one oper: MergeStep | { oper.start = pStart; oper.mid = pMid; oper.end = pEnd; sNext.op = oper }
}
pred RunMergeTrace {
    ValidSteps
    all s: State - last | let sNext = s.next |
        (some pStart, pMid, pEnd: s.list.inds | doMergeStep[s, sNext, pStart, pMid, pEnd]) or doStutter[s, sNext]
}

// 6. QUICK SORT
pred doQuickPartitionStep[s, sNext: State, pPivot, pStart, pEnd: Int] {
    not isSorted[s]
    sNext.list != s.list
    inversions[sNext] < inversions[s]

    pStart < pEnd; pPivot >= pStart; pPivot <= pEnd; pEnd in s.list.inds

    let pivotVal = sNext.list[pPivot] | {
        all k: sNext.list.inds | (k >= pStart and k < pPivot) implies sNext.list[k] <= pivotVal
        all k: sNext.list.inds | (k > pPivot and k <= pEnd) implies sNext.list[k] >= pivotVal
    }
    all v: s.list.elems | countInRange[s, v, pStart, pEnd] = countInRange[sNext, v, pStart, pEnd]
    all k: s.list.inds | (k < pStart or k > pEnd) implies sNext.list[k] = s.list[k]

    one oper: QuickPartitionStep | { oper.pivotIdx = pPivot; oper.rangeStart = pStart; oper.rangeEnd = pEnd; sNext.op = oper }
}
pred RunQuickTrace {
    ValidSteps
    all s: State - last | let sNext = s.next |
        (some pPivot, pStart, pEnd: s.list.inds | doQuickPartitionStep[s, sNext, pPivot, pStart, pEnd]) or doStutter[s, sNext]
}

// 7. HEAP SORT
pred isValidNode[i, limit: Int] { i >= 0 and i < limit }
fun leftChild[i: Int]: Int { plus[mul[2, i], 1] }  
fun rightChild[i: Int]: Int { plus[mul[2, i], 2] } 

pred isMaxHeap[s: State, limit: Int] {
    all i: s.list.inds | isValidNode[i, limit] implies {
        let l = leftChild[i] | let r = rightChild[i] |
        (isValidNode[l, limit] implies s.list[i] >= s.list[l]) and
        (isValidNode[r, limit] implies s.list[i] >= s.list[r])
    }
}

pred doHeapSortStep[s, sNext: State, opType, pLimit: Int] {
    not isSorted[s]
    sNext.list != s.list
    inversions[sNext] < inversions[s]
    
    pLimit > 0
    pLimit <= #s.list
    (opType = 0 or opType = 1)

    opType = 0 implies {
        not isMaxHeap[s, pLimit]
        isMaxHeap[sNext, pLimit]
        all v: s.list.elems | 
            countInRange[s, v, 0, minus[pLimit, 1]] = countInRange[sNext, v, 0, minus[pLimit, 1]]
        all k: s.list.inds | k >= pLimit implies sNext.list[k] = s.list[k]
    }
    
    opType = 1 implies {
        isMaxHeap[s, pLimit]
        let root = s.list[0] |
        sNext.list[minus[pLimit, 1]] = root
        
        isMaxHeap[sNext, minus[pLimit, 1]] 
        isPermutation[s, sNext]
        all k: s.list.inds | k >= pLimit implies sNext.list[k] = s.list[k]
    }
    
    one oper: HeapStep | { 
        oper.type = opType
        oper.limit = pLimit
        sNext.op = oper 
    }
}

pred RunHeapTrace {
    ValidSteps
    all s: State - last | let sNext = s.next |
        (some opType, pLimit: Int | doHeapSortStep[s, sNext, opType, pLimit]) 
        or doStutter[s, sNext]
}

// 8. ASSERTS
pred doStutter[s, sNext: State] {
    sNext.list = s.list; sNext.op = Stutter; isSorted[s] 
}

assert BubbleCorrectness { RunBubbleTrace implies (isSorted[last] and isPermutation[first, last]) }
assert SelectionCorrectness { RunSelectionTrace implies (isSorted[last] and isPermutation[first, last]) }
assert InsertionCorrectness { RunInsertionTrace implies (isSorted[last] and isPermutation[first, last]) }
assert MergeCorrectness { RunMergeTrace implies (isSorted[last] and isPermutation[first, last]) }
assert QuickCorrectness { RunQuickTrace implies (isSorted[last] and isPermutation[first, last]) }
assert HeapCorrectness { RunHeapTrace implies (isSorted[last] and isPermutation[first, last]) }

// 9. COMANDOS

// Visualização (RUN)
run RunBubbleTrace    for 4 Int, 10 State, 15 Operation
run RunSelectionTrace for 4 Int, 8 State,  15 Operation
run RunInsertionTrace for 4 Int, 10 State, 15 Operation
run RunMergeTrace     for 4 Int, 10 State, 15 Operation
run RunQuickTrace     for 4 Int, 12 State, 15 Operation
run RunHeapTrace      for 4 Int, 20 State, 15 Operation

// Prova (CHECK)
// AVISO: Estes checks podem demorar de 1 a 5 minutos dependendo do seu PC.
check BubbleCorrectness    for 4 Int, 10 State, 15 Operation
check SelectionCorrectness for 4 Int, 8 State,  15 Operation
check InsertionCorrectness for 4 Int, 10 State, 15 Operation
check MergeCorrectness     for 4 Int, 10 State, 15 Operation
check QuickCorrectness     for 4 Int, 12 State, 15 Operation
check HeapCorrectness      for 4 Int, 20 State, 15 Operation
