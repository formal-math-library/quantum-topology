/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/GroupTheory/Coxeter/Matrix.lean
  Copyright (c) 2024 Newell Jensen. Authors: Newell Jensen, Mitchell Lee
-/
import Mathlib.GroupTheory.Coxeter.Basic

/-- The Cartan–Killing types of the finite irreducible Coxeter groups, as labels: `A n` is `A_n`,
`B n` is `B_n`, `C n` is `C_n`, `D n` is `D_n`, `E₆`, `E₇`, `E₈`, `F₄`, `G₂`, `H₃`, `H₄`, and
`I m` is the dihedral type `I₂(m)`. Which parameters are allowed is
`CartanKillingType.IsAdmissible`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.20, unnumbered, p. 19.
Catalogue: rt-def-cartan-killing-types-finite-coxeter-groups. -/
inductive CartanKillingType : Type
  | A (n : ℕ)
  | B (n : ℕ)
  | C (n : ℕ)
  | D (n : ℕ)
  | E₆
  | E₇
  | E₈
  | F₄
  | G₂
  | H₃
  | H₄
  | I (m : ℕ)
  deriving DecidableEq

namespace CartanKillingType

/-- The rank of a Cartan–Killing type: the number of simple reflections, i.e. the number of nodes
of its Coxeter graph (`n` for `A_n, B_n, C_n, D_n`, the subscript for the exceptional types, `2`
for `I₂(m)`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.20, unnumbered, p. 19.
Catalogue: rt-def-cartan-killing-types-finite-coxeter-groups. -/
def rank : CartanKillingType → ℕ
  | A n => n
  | B n => n
  | C n => n
  | D n => n
  | E₆ => 6
  | E₇ => 7
  | E₈ => 8
  | F₄ => 4
  | G₂ => 2
  | H₃ => 3
  | H₄ => 4
  | I _ => 2

/-- The parameter ranges in which a label names a Cartan–Killing type: `A_n` for `n ≥ 1`, `B_n`
for `n ≥ 3`, `C_n` for `n ≥ 2`, `D_n` for `n ≥ 4`, `I₂(m)` for `m ≥ 3`; the exceptional labels
always. Outside these ranges the label names no type (the type of the trivial group, `B₂`, `D₃`,
`I₂(2)` are not types in the source's list).
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.20, unnumbered, p. 19.
Catalogue: rt-def-cartan-killing-types-finite-coxeter-groups. -/
def IsAdmissible : CartanKillingType → Prop
  | A n => 1 ≤ n
  | B n => 3 ≤ n
  | C n => 2 ≤ n
  | D n => 4 ≤ n
  | I m => 3 ≤ m
  | _ => True

/-- The Coxeter matrix of type `D_n`, indexed by `Fin n`: the chain `0 — 1 — ⋯ — (n - 2)` with
the node `n - 1` joined to `n - 3` only (entries `3` on these edges, `2` off them). It is the
`D_n` matrix for `n ≥ 4`; Mathlib's `CoxeterMatrix.D n` also joins `n - 1` to `n - 2`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.20, unnumbered, p. 19.
Catalogue: rt-def-cartan-killing-types-finite-coxeter-groups. -/
def matrixD (n : ℕ) : CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j : Fin n ↦
    if i = j then 1
    else if (i : ℕ) = n - 1 ∧ (j : ℕ) = n - 3 ∨ (j : ℕ) = n - 1 ∧ (i : ℕ) = n - 3 then 3
    else if (i : ℕ) = n - 1 ∨ (j : ℕ) = n - 1 then 2
    else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2
  isSymm := by unfold Matrix.IsSymm; aesop
  diagonal := by simp only [Matrix.of_apply, ↓reduceIte, implies_true]
  off_diagonal := by aesop

/-- The Coxeter matrix of a Cartan–Killing type, indexed by `Fin T.rank`: Mathlib's matrices for
`A_n`, `B_n` (also used for `C_n`), the exceptional types and `I₂(m) = CoxeterMatrix.I (m - 2)`;
for `D_n` the matrix `matrixD n` (Mathlib's `CoxeterMatrix.D` is not the `D_n` matrix, see the
module docstring). The Coxeter group of type `T` is
`T.coxeterMatrix.Group`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.20, unnumbered, p. 19.
Catalogue: rt-def-cartan-killing-types-finite-coxeter-groups. -/
def coxeterMatrix : (T : CartanKillingType) → CoxeterMatrix (Fin T.rank)
  | A n => CoxeterMatrix.A n
  | B n => CoxeterMatrix.B n
  | C n => CoxeterMatrix.B n
  | D n => matrixD n
  | E₆ => CoxeterMatrix.E₆
  | E₇ => CoxeterMatrix.E₇
  | E₈ => CoxeterMatrix.E₈
  | F₄ => CoxeterMatrix.F₄
  | G₂ => CoxeterMatrix.G₂
  | H₃ => CoxeterMatrix.H₃
  | H₄ => CoxeterMatrix.H₄
  | I m => CoxeterMatrix.I (m - 2)

end CartanKillingType

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- A Coxeter system `(W, S)` is of Cartan–Killing type `T` if `T` is an admissible label and
`(W, S)` is isomorphic, as a Coxeter system, to the Coxeter system of type `T`: there is a
bijection `e : B ≃ Fin T.rank` of the simple reflections carrying the Coxeter matrix `M` to
`T.coxeterMatrix`. This depends on the Coxeter system, not only on the group `W`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.20, unnumbered, p. 19.
Catalogue: rt-def-cartan-killing-types-finite-coxeter-groups. -/
def IsOfType (_cs : CoxeterSystem M W) (T : CartanKillingType) : Prop :=
  T.IsAdmissible ∧ ∃ e : B ≃ Fin T.rank, M.reindex e = T.coxeterMatrix

end CoxeterSystem
