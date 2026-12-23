import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Canon.CategoryTheory.Monoidal.Fusion.ModularData
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.LinearAlgebra.Matrix.Notation

universe w v u

namespace CategoryTheory

namespace MonoidalCategory

variable (k : Type w) [Field k]

/-- The fusion rules of `C` are given by the table `N`: after some labelling `e : Π_C ≃ Fin r` of
the simple classes, the fusion matrix `(N_i)_{l,j} = N^l_{i,j}` of every simple `V_i` is the
matrix `N (e i)`, i.e. `N^l_{i,j} = (N (e i)) (e l) (e j)`.
See more: Bruillard–Ng–Rowell–Wang, Classification by rank, §2.1.1, unnumbered, p. 3.
See more: Bruillard–Ng–Rowell–Wang, Classification by rank, §2.1.1, unnumbered, p. 3.
See more: Bruillard–Ng–Rowell–Wang, Classification by rank, Remark 4.2, p. 18.
Catalogue: qt-def-fusion-table-of-a-fusion-category. -/
def HasFusionTable (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] {r : ℕ} (N : Fin r → Matrix (Fin r) (Fin r) ℕ) : Prop :=
  ∃ e : SimpleClass C ≃ Fin r, ∀ i, fusionMatrix k i = (N (e i)).submatrix e e

end MonoidalCategory

end CategoryTheory

namespace FusionTable

/-- The truncated Clebsch–Gordan rule of `SU(2)_k`: `N^l_{i,j} = 1` if `|i - j| ≤ l ≤ i + j`,
`i + j + l ≤ 2k` and `i + j + l` is even, and `0` otherwise (written without subtraction).
See more: Hong–Rowell, Non-self-dual modular categories, §3, unnumbered, p. 6.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Example 4.10.6, p. 96.
See more: Bruillard–Ng–Rowell–Wang, Classification by rank, §4, unnumbered, p. 18.
Catalogue: qt-def-fusion-tables-of-rank-five-modular-categories. -/
def su2 (k i j l : ℕ) : ℕ :=
  if i ≤ j + l ∧ j ≤ i + l ∧ l ≤ i + j ∧ i + j + l ≤ 2 * k ∧ Even (i + j + l) then 1 else 0

/-- The fusion table of `SU(2)₄`, labels `0, …, 4`: `(N_i)_{l,j} = su2 4 i j l`.
See more: Hong–Rowell, Non-self-dual modular categories, §3, unnumbered, p. 6.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Example 4.10.6, p. 96.
See more: Bruillard–Ng–Rowell–Wang, Classification by rank, §4, unnumbered, p. 18.
Catalogue: qt-def-fusion-tables-of-rank-five-modular-categories. -/
def su2Four : Fin 5 → Matrix (Fin 5) (Fin 5) ℕ :=
  fun i => Matrix.of fun l j => su2 4 (i : ℕ) (j : ℕ) (l : ℕ)

/-- The fusion table of `SU(2)₉/ℤ₂`, the even labels `0, 2, 4, 6, 8` of `SU(2)₉` renamed
`0, …, 4`: `(N_i)_{l,j} = su2 9 (2i) (2j) (2l)`, doubling in `ℕ`.
See more: Hong–Rowell, Non-self-dual modular categories, §3, unnumbered, p. 6.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Example 4.10.6, p. 96.
See more: Bruillard–Ng–Rowell–Wang, Classification by rank, §4, unnumbered, p. 18.
Catalogue: qt-def-fusion-tables-of-rank-five-modular-categories. -/
def su2NineEven : Fin 5 → Matrix (Fin 5) (Fin 5) ℕ :=
  fun i => Matrix.of fun l j => su2 9 (2 * (i : ℕ)) (2 * (j : ℕ)) (2 * (l : ℕ))

/-- The fusion table of `SU(5)₁`, the group law of `ℤ/5`: `(N_i)_{l,j} = 1` if `l = i + j` in
`Fin 5` (mod `5`), and `0` otherwise.
See more: Hong–Rowell, Non-self-dual modular categories, §3, unnumbered, p. 6.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Example 4.10.6, p. 96.
See more: Bruillard–Ng–Rowell–Wang, Classification by rank, §4, unnumbered, p. 18.
Catalogue: qt-def-fusion-tables-of-rank-five-modular-categories. -/
def cyclicFive : Fin 5 → Matrix (Fin 5) (Fin 5) ℕ :=
  fun i => Matrix.of fun l j => if l = i + j then 1 else 0

/-- The fusion table of `SU(3)₄/ℤ₃` as printed by Hong–Rowell: `N₀ = 1`, the matrices `N₁, N₂,
N₃` row by row, and `N₄ = N₃ᵀ` (the labels `3, 4` are dual to each other).
See more: Hong–Rowell, Non-self-dual modular categories, §3, unnumbered, p. 6.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Example 4.10.6, p. 96.
See more: Bruillard–Ng–Rowell–Wang, Classification by rank, §4, unnumbered, p. 18.
Catalogue: qt-def-fusion-tables-of-rank-five-modular-categories. -/
def su3FourAdjoint : Fin 5 → Matrix (Fin 5) (Fin 5) ℕ :=
  ![1,
    !![0, 1, 0, 0, 0;
       1, 2, 1, 1, 1;
       0, 1, 1, 1, 1;
       0, 1, 1, 1, 0;
       0, 1, 1, 0, 1],
    !![0, 0, 1, 0, 0;
       0, 1, 1, 1, 1;
       1, 1, 1, 0, 0;
       0, 1, 0, 0, 1;
       0, 1, 0, 1, 0],
    !![0, 0, 0, 0, 1;
       0, 1, 1, 0, 1;
       0, 1, 0, 1, 0;
       1, 1, 0, 0, 0;
       0, 0, 1, 1, 0],
    Matrix.transpose
      !![0, 0, 0, 0, 1;
         0, 1, 1, 0, 1;
         0, 1, 0, 1, 0;
         1, 1, 0, 0, 0;
         0, 0, 1, 1, 0]]

end FusionTable
