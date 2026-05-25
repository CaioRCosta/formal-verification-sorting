# Verificação Formal de Algoritmos de Ordenação em Alloy

Repositório contendo a modelagem e verificação formal de seis algoritmos clássicos de ordenação utilizando a linguagem [Alloy](https://alloytools.org/). 

Este projeto foi desenvolvido como trabalho prático para a disciplina de **Métodos Formais** na **Universidade Federal de Minas Gerais (UFMG)**.

## Algoritmos Modelados
O modelo explora a transição de estados e valida o comportamento dos seguintes algoritmos:
* Bubble Sort
* Selection Sort (Unstable)
* Insertion Sort (Linear)
* Merge Sort (Bottom-up)
* Quick Sort (In-place)
* Heap Sort (Binary Max-Heap)

## Propriedades Verificadas
Para garantir a robustez e a integridade matemática dos algoritmos, o modelo atesta 6 propriedades fundamentais:
1. **Correção:** Cada algoritmo deve, obrigatoriamente, produzir uma lista ordenada ao final de sua execução.
2. **Preservação de Elementos:** Nenhum elemento da lista original pode ser perdido, adicionado ou duplicado de forma errônea (isPermutation).
3. **Estabilidade:** Para algoritmos estáveis, a ordem relativa de elementos de mesmo valor é mantida intacta.
4. **Equivalência Funcional:** Mantém a ordem relativa de elementos iguais e atesta que o resultado final é equivalente à entrada esperada.
5. **Demonstração de Funcionamento:** Geração de instâncias concretas e visuais que exibem o grafo de estados do array sendo ordenado passo a passo.
6. **Progresso:** Cada operação de troca/movimentação aproxima a lista do seu estado final (redução de inversões), prevenindo loops infinitos.

## ⚙️ Como Executar
Para visualizar o funcionamento ou rodar as provas matemáticas em sua máquina:

1. Faça o download e instale o analisador oficial [Alloy Analyzer](https://alloytools.org/).
2. Abra o arquivo principal do projeto (`src/project.als`) no analisador.
3. No menu superior, clique em **Execute** e escolha uma das abordagens:
   * **Simulação (RUN):** Selecione comandos como `RunBubbleTrace` ou `RunMergeTrace`. Após a execução, clique em *Show* para visualizar o grafo de transição de estados de forma interativa.
   * **Prova Lógica (CHECK):** Selecione comandos como `Check BubbleCorrectness` ou `Check HeapCorrectness` para acionar o Model Finder e atestar as asserções. 
   
   **Aviso de Performance:** Os comandos de verificação (`check`) para o Merge, Quick e Heap Sort avaliam um escopo mais amplo e profundo de estados (ex: `20 State`). Dependendo do seu processador, essas validações podem levar de 1 a 5 minutos para serem concluídas.

## Estrutura do Repositório
* `src/project.als`: Código-fonte integral em Alloy, contendo as assinaturas de operações, fatos, predicados de transição e asserções de corretude.


