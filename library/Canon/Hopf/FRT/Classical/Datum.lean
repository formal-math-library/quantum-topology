/-
The classical series of quantum groups and their vector representations: numerical data.
-/
import Canon.QuantumGroup.CartanDatum
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# The classical series

The four classical series, with the dimension of the vector representation, the rank, the Cartan
datum and the pairing of a simple root with a weight of the vector representation.
-/

open Matrix QuantumGroup

/-- The classical series `A`, `B`, `C` and `D`, with `B` and `D` the two parities of the orthogonal
one. Together with `n` the series stands for `sl_n`, `so_{2n+1}`, `sp_{2n}` or `so_{2n}`.

See more: standard notion (Isaev, Lectures on quantum groups and Yang-Baxter equations, arXiv:2206.08902,
§3.10.1 (B, C, D); §3.4 (A) (after Faddeev–Reshetikhin–Takhtajan, 1990))
Convention: type A is indexed by the dimension n of the vector representation, the others by the rank. -/
inductive ClassicalSeries
  /-- type `A`: `sl_n` -/
  | A
  /-- the orthogonal series: type `B`, `so_{2n+1}`, when `odd`, and type `D`, `so_{2n}`, else -/
  | orthogonal (odd : Bool)
  /-- type `C`: `sp_{2n}` -/
  | C
  deriving DecidableEq

namespace ClassicalSeries

/-- Type `B`: `so_{2n+1}`. -/
@[match_pattern] abbrev B : ClassicalSeries := orthogonal true

/-- Type `D`: `so_{2n}`. -/
@[match_pattern] abbrev D : ClassicalSeries := orthogonal false

/-- The dimension `N` of the vector representation: `n`, `2 n + 1`, `2 n`, `2 n` in the four
types.

See more: standard notion (Isaev, Lectures on quantum groups and Yang-Baxter equations, arXiv:2206.08902,
§3.10.1 (B, C, D); §3.4 (A) (after Faddeev–Reshetikhin–Takhtajan, 1990)) -/
def dim : ClassicalSeries → ℕ → ℕ
  | A, n => n
  | B, n => 2 * n + 1
  | C, n => 2 * n
  | _, n => 2 * n

/-- The rank: `n - 1` in type `A` and `n` in the others.

Original citation: Bourbaki, Groupes et algèbres de Lie.
See more: standard notion (Wikipedia, Root system) -/
def rank : ClassicalSeries → ℕ → ℕ
  | A, n => n - 1
  | _, n => n

/-- The least `n` of the series: `2`, `1`, `1`, `2`.

See more: standard notion (Isaev, Lectures on quantum groups and Yang-Baxter equations, arXiv:2206.08902,
§3.10.1 (after Faddeev, Reshetikhin, Takhtajan, 1990))
Convention: B 1 is so_3, C 1 is sp_2 and D 2 is so_4, as in the sources of the R-matrices. -/
def minParam : ClassicalSeries → ℕ
  | A => 2
  | B => 1
  | C => 1
  | _ => 2

/-- The factor by which the dot product is scaled so that a shortest root has square length two
or more: `2` for `B`, `1` for the other series. With it the parameter `t` of the quantum group
satisfies `q = t ^ scale`.

See more: standard notion (Isaev, Lectures on quantum groups and Yang-Baxter equations, arXiv:2206.08902,
§3.10.1 (after Faddeev, Reshetikhin, Takhtajan, 1990))
Convention: type B is written in the short-root parameter t, a square root of q. -/
def scale : ClassicalSeries → ℕ
  | B => 2
  | _ => 1

/-- The symmetrizers: half the square lengths of the simple roots in the scaled form. -/
def symmetrizer : (S : ClassicalSeries) → (n : ℕ) → Fin (S.rank n) → ℕ
  | A, _, _ => 1
  | B, n, i => if (i : ℕ) + 1 = n then 1 else 2
  | C, n, i => if (i : ℕ) + 1 = n then 2 else 1
  | _, _, _ => 1

/-- The Cartan matrix `2 (α i, α j) / (α i, α i)`: the transpose of the matrix of Mathlib. -/
def cartanMatrix (S : ClassicalSeries) (n : ℕ) :
    Matrix (Fin (S.rank n)) (Fin (S.rank n)) ℤ :=
  match S with
  | A => CartanMatrix.A _
  | B => (CartanMatrix.B _)ᵀ
  | C => (CartanMatrix.C _)ᵀ
  | _ => CartanMatrix.D _

private theorem symm_B (n : ℕ) (i j : Fin n) :
    ((if (i : ℕ) + 1 = n then 1 else 2 : ℕ) : ℤ) * CartanMatrix.B n j i =
      ((if (j : ℕ) + 1 = n then 1 else 2 : ℕ) : ℤ) * CartanMatrix.B n i j := by
  have := i.isLt
  have := j.isLt
  simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> push_cast <;> omega

private theorem symm_C (n : ℕ) (i j : Fin n) :
    ((if (i : ℕ) + 1 = n then 2 else 1 : ℕ) : ℤ) * CartanMatrix.C n j i =
      ((if (j : ℕ) + 1 = n then 2 else 1 : ℕ) : ℤ) * CartanMatrix.C n i j := by
  have := i.isLt
  have := j.isLt
  simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> push_cast <;> omega

private theorem cartanMatrix_diag : ∀ (S : ClassicalSeries) (n : ℕ) (i : Fin (S.rank n)),
    S.cartanMatrix n i i = 2
  | A, _, i => congrFun (CartanMatrix.A_diag _) i
  | B, n, i => CartanMatrix.B_diag n i
  | C, n, i => CartanMatrix.C_diag n i
  | D, _, i => CartanMatrix.D_diag _ i

private theorem cartanMatrix_nonpos : ∀ (S : ClassicalSeries) (n : ℕ) (i j : Fin (S.rank n)),
    i ≠ j → S.cartanMatrix n i j ≤ 0
  | A, _, i, j, h => CartanMatrix.A_apply_le_zero_of_ne _ i j h
  | B, _, i, j, h => CartanMatrix.B_off_diag_nonpos _ j i (Ne.symm h)
  | C, _, i, j, h => CartanMatrix.C_off_diag_nonpos _ j i (Ne.symm h)
  | D, _, i, j, h => CartanMatrix.D_off_diag_nonpos _ i j h

private theorem symmetrizer_pos : ∀ (S : ClassicalSeries) (n : ℕ) (i : Fin (S.rank n)),
    0 < S.symmetrizer n i
  | A, _, _ => Nat.one_pos
  | B, _, _ => by simp only [symmetrizer]; split_ifs <;> norm_num
  | C, _, _ => by simp only [symmetrizer]; split_ifs <;> norm_num
  | D, _, _ => Nat.one_pos

private theorem symmetrizer_mul_cartanMatrix :
    ∀ (S : ClassicalSeries) (n : ℕ) (i j : Fin (S.rank n)),
      (S.symmetrizer n i : ℤ) * S.cartanMatrix n i j =
        (S.symmetrizer n j : ℤ) * S.cartanMatrix n j i
  | A, n, i, j => congrArg ((1 : ℤ) * ·) ((CartanMatrix.A_isSymm (n - 1)).apply i j).symm
  | B, n, i, j => symm_B n i j
  | C, n, i, j => symm_C n i j
  | D, n, i, j => congrArg ((1 : ℤ) * ·) ((CartanMatrix.D_isSymm n).apply i j).symm

/-- The Cartan datum of the classical Lie algebra of the series, the nodes numbered along the
chain with the exceptional node last and the form scaled by `scale`.

Original citation: Bourbaki, Groupes et algèbres de Lie.
See more: standard notion (Wikipedia, Root system)
Convention: d i is half the square length of the i-th simple root (1 at short roots, 2 at long roots of B and C); a i j = 2 (α i, α j) / (α i, α i); below n = minParam the values are defaults, the empty datum in rank 0 and A₁ at D 1. -/
def cartanDatum (S : ClassicalSeries) (n : ℕ) : CartanDatum (Fin (S.rank n)) where
  cartan := S.cartanMatrix n
  d := S.symmetrizer n
  cartan_diag := cartanMatrix_diag S n
  cartan_nonpos := cartanMatrix_nonpos S n
  d_pos := symmetrizer_pos S n
  symm := symmetrizer_mul_cartanMatrix S n

/-- The coordinate in the standard basis `ε l` of the `i`-th simple root: `ε i - ε (i + 1)` along
the chain, and last `ε (n - 1)` in type `B`, `2 ε (n - 1)` in type `C` and
`ε (n - 2) + ε (n - 1)` in type `D`, counting from zero. -/
def simpleRoot (S : ClassicalSeries) (n : ℕ) (i : Fin (S.rank n)) (l : Fin n) : ℤ :=
  if (i : ℕ) + 1 < n then
    (if (l : ℕ) = i then 1 else 0) - (if (l : ℕ) = i + 1 then 1 else 0)
  else match S with
    | A => 0
    | B => if (l : ℕ) + 1 = n then 1 else 0
    | C => if (l : ℕ) + 1 = n then 2 else 0
    | _ => if n ≤ (l : ℕ) + 2 then 1 else 0

/-- The weight of the `a`-th basis vector of the vector representation in the basis `ε l`. The
last vector has the highest weight `ε 0`; in the series with a form the vector `a` has the
negative of the weight of `N - 1 - a`. -/
def vectorWeight (S : ClassicalSeries) (n : ℕ) (a : Fin (S.dim n)) (l : Fin n) : ℤ :=
  (if (l : ℕ) = a.rev then 1 else 0) - (if S ≠ A ∧ (l : ℕ) = a then 1 else 0)

/-- The scaled form of a simple root and a weight of the vector representation: `K i` acts on
the `a`-th basis vector by `t` to this power. -/
def rootWeightPairing (S : ClassicalSeries) (n : ℕ) (i : Fin (S.rank n)) (a : Fin (S.dim n)) :
    ℤ :=
  (S.scale : ℤ) * (S.simpleRoot n i ⬝ᵥ S.vectorWeight n a)

end ClassicalSeries
