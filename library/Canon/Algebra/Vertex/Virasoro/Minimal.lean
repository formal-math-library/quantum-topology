import Canon.Algebra.Vertex.WZW.Basic

open VertexOperator

noncomputable section

universe u v w₁ w₂

namespace VirasoroAlgebra

variable {H : Type*} [AddCommGroup H] [Module ℂ H]
  [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) H]
  [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H]

/-- A chiral (holomorphic) field `W(z)` of weight `h` on a `Vir × Vir`-module: a primary field
`φ(z, z̄) = ∑ φ_{a,b} z^a z̄^b` of weights `(h, 0)` that is holomorphic, `∂_z̄ φ = 0` (4.13), i.e.
`φ_{a,b} = 0` for `b ≠ 0`. The source derives holomorphy from `h̄ = 0` through the norm of
`L̄_{-1}|h, 0⟩` in a unitary theory; the module carries no inner product, so (4.13) is imposed.
The weight `h` equals the spin, so `h ∈ ½ℤ`.
See more: Dijkgraaf thesis, §4.2, p. 41-42, prose and eq. (4.13).
Catalogue: qt-def-chiral-field. -/
def IsChiralField (φ : ℝ → ℝ → Module.End ℂ H) (h : ℝ) : Prop :=
  IsPrimaryField φ h 0 ∧ ∀ a b : ℝ, b ≠ 0 → φ a b = 0

/-- The central charge `c_m = 1 - 6/(m(m+1))` of the `m`-th member of the unitary discrete series
of Friedan–Qiu–Shenker, a rational number (`c_3 = 1/2` is the Ising model). Meaningful for
`m ≥ 3` (`unitaryDiscreteSeries`); `m = 2` gives `c = 0`, and `m = 0` the junk value `1`.
See more: Dijkgraaf thesis, §4, eq. (4.1), p. 38.
Catalogue: qt-def-unitary-discrete-series-friedan-qiu-shenker. -/
def unitaryCentralCharge (m : ℕ) : ℚ :=
  1 - 6 / ((m : ℚ) * (m + 1))

/-- The unitary discrete series: the central charges `c = 1 - 6/(m(m+1))`, `m = 3, 4, 5, …`, to
which unitarity restricts the `c < 1` minimal models. The source starts at `m = 3`, so the trivial
value `c = 0` (`m = 2`) is not a member.
See more: Dijkgraaf thesis, §4, eq. (4.1), p. 38.
Catalogue: qt-def-unitary-discrete-series-friedan-qiu-shenker. -/
def unitaryDiscreteSeries : Set ℚ :=
  {c | ∃ m : ℕ, 3 ≤ m ∧ c = unitaryCentralCharge m}

/-- The Kac weight `h_{r,s} = ([r(m+1) - sm]² - 1) / (4m(m+1))` at central charge `c_m`, for any
integers `r, s` (junk `0` at `m = 0`). Invariant under `(r, s) ↦ (m - r, m + 1 - s)`.
See more: Dijkgraaf thesis, §4, eq. (4.2), p. 38.
Catalogue: qt-def-kac-table-of-minimal-model-conformal-weights. -/
def kacWeight (m : ℕ) (r s : ℤ) : ℚ :=
  (((r : ℚ) * (m + 1) - s * m) ^ 2 - 1) / (4 * m * (m + 1))

/-- The Kac table of the unitary minimal model at `c_m`: the weights `h_{r,s}` for
`1 ≤ s ≤ r ≤ m - 1`, one label for each primary field. The source prints `0 < s < r`, which at
`m = 3` gives only `1/2` while the source lists the Ising weights `0, 1/16, 1/2`; the range used
here is that of Friedan–Qiu–Shenker, which gives them. For `m = 2` the table is `{0}`, for
`m ≤ 1` it is empty.
See more: Dijkgraaf thesis, §4, eq. (4.2), p. 38.
Catalogue: qt-def-kac-table-of-minimal-model-conformal-weights. -/
def kacTable (m : ℕ) : Set ℚ :=
  {h | ∃ r s : ℤ, 0 < s ∧ s ≤ r ∧ r < m ∧ h = kacWeight m r s}

end VirasoroAlgebra

namespace ComplementaryLemmas

open scoped TensorProduct DirectSum

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (A : ChiralAlgebra V)

/-- `YM` is an irreducible highest-weight representation of the chiral algebra `A` of weight `h`,
with finite-dimensional eigenspaces of `L₀`. -/
structure IsHighestWeightSector {M : Type*} [AddCommGroup M] [Module ℂ M]
    (YM : V →ₗ[ℂ] VertexOperator ℂ M) (h : ℂ) : Prop where
  isRepresentation : A.IsRepresentation YM
  isIrreducible : ChiralAlgebra.IsIrreducible YM
  exists_isHighestWeightVector : ∃ x : M, A.IsHighestWeightVector YM x h
  finiteDimensional_eigenspace : ∀ μ : ℂ,
    FiniteDimensional ℂ (Module.End.eigenspace (ncoeff (YM A.conformalVector) 1) μ)

set_option linter.checkUnivs false in
/-- A decomposition `H = ⨁_φ [φ] ⊗ [φ̄]` of the state space of a conformal field theory, over its
primary fields `φ`. The left movers of `φ` are an irreducible highest-weight representation of the
chiral algebra `A`, of weight `h`, its right movers one of the copy `Ā`, of weight `h̄`, and the
spin `h - h̄` is an integer. One representation may occur with several partners, and the same pair
of representations for several fields: the 3-state Potts model has both. -/
structure PrimaryDecomposition {H : Type*} [AddCommGroup H] [Module ℂ H]
    (Y Ybar : V →ₗ[ℂ] VertexOperator ℂ H) where
  /-- The primary fields. -/
  Label : Type u
  [decEq : DecidableEq Label]
  /-- The left movers `[φ]` of a primary field. -/
  Left : Label → Type v
  /-- The right movers `[φ̄]` of a primary field. -/
  Right : Label → Type v
  [addCommGroupLeft : ∀ φ, AddCommGroup (Left φ)]
  [moduleLeft : ∀ φ, Module ℂ (Left φ)]
  [addCommGroupRight : ∀ φ, AddCommGroup (Right φ)]
  [moduleRight : ∀ φ, Module ℂ (Right φ)]
  /-- The action of `A` on the left movers. -/
  actionLeft : ∀ φ, V →ₗ[ℂ] VertexOperator ℂ (Left φ)
  /-- The action of `Ā` on the right movers. -/
  actionRight : ∀ φ, V →ₗ[ℂ] VertexOperator ℂ (Right φ)
  /-- The weight `h`. -/
  weight : Label → ℂ
  /-- The weight `h̄`. -/
  weightBar : Label → ℂ
  isHighestWeightSector_left : ∀ φ, IsHighestWeightSector A (actionLeft φ) (weight φ)
  isHighestWeightSector_right : ∀ φ, IsHighestWeightSector A (actionRight φ) (weightBar φ)
  exists_weight_sub_weightBar : ∀ φ, ∃ s : ℤ, weight φ - weightBar φ = s
  /-- The states `H` as the sum of the sectors. -/
  equiv : (⨁ φ, Left φ ⊗[ℂ] Right φ) ≃ₗ[ℂ] H
  ncoeff_left : ∀ (a : V) (n : ℤ) (φ : Label) (x : Left φ) (y : Right φ),
    ncoeff (Y a) n (equiv (DirectSum.lof ℂ Label _ φ (x ⊗ₜ y))) =
      equiv (DirectSum.lof ℂ Label _ φ (ncoeff (actionLeft φ a) n x ⊗ₜ y))
  ncoeff_right : ∀ (a : V) (n : ℤ) (φ : Label) (x : Left φ) (y : Right φ),
    ncoeff (Ybar a) n (equiv (DirectSum.lof ℂ Label _ φ (x ⊗ₜ y))) =
      equiv (DirectSum.lof ℂ Label _ φ (x ⊗ₜ ncoeff (actionRight φ a) n y))

section Instances

variable {A} {H : Type*} [AddCommGroup H] [Module ℂ H] {Y Ybar : V →ₗ[ℂ] VertexOperator ℂ H}
  (D : PrimaryDecomposition A Y Ybar)

instance : DecidableEq D.Label := D.decEq

instance (φ : D.Label) : AddCommGroup (D.Left φ) := D.addCommGroupLeft φ

instance (φ : D.Label) : Module ℂ (D.Left φ) := D.moduleLeft φ

instance (φ : D.Label) : AddCommGroup (D.Right φ) := D.addCommGroupRight φ

instance (φ : D.Label) : Module ℂ (D.Right φ) := D.moduleRight φ

end Instances

end ComplementaryLemmas

namespace VirasoroAlgebra

set_option linter.checkUnivs false in
/-- A (Virasoro) minimal model of Belavin–Polyakov–Zamolodchikov: a conformal field theory whose
chiral algebra `A` is the simple Virasoro vertex algebra `L(c, 0)` of a real central charge `c < 1`
(generated from `|0⟩` by the modes `L_n` of `T(z)`, and simple) with only finitely many irreducible
representations: the set of weights `h` of the irreducible highest-weight `A`-modules (with
finite-dimensional `L_0`-eigenspaces, in the universe of `V`) is finite. For `c < 1` this holds
exactly at `c = c_{p,q}` (Wang), which excludes the vacuum-only theory `L(c, 0) ⊗ L(c, 0)` at
generic `c`. The state space `H` has finitely many primary fields `φ`, each with the sector
`[φ] ⊗ [φ̄]` of irreducible highest-weight representations of the two copies of `Vir`; a
representation may occur in several sectors. The vacuum `|0⟩` is unique, and the operator algebra is
closed: there is an `A × Ā`-invariant three-point vertex `T(x, y, w) = ⟨x|φ_y(1)|w⟩` on `H` whose
two-point function `⟨x|w⟩ = T(x, |0⟩, w)` is non-degenerate, and the field of a state creates it
from the vacuum.
Convention: recorded are the state space and the three-point vertex, in genus zero; duality (associativity of the operator products) and modular invariance are not demanded, so the sector of the identity alone is a model.
See more: Dijkgraaf thesis, §4, p. 38, prose.
Catalogue: qt-def-virasoro-minimal-models. -/
structure MinimalModel (V : Type w₁) [AddCommGroup V] [Module ℂ V] (H : Type w₂)
    [AddCommGroup H] [Module ℂ H] where
  /-- The chiral algebra `A`, the Virasoro vertex algebra. -/
  chiralAlgebra : ChiralAlgebra V
  centralCharge_im : chiralAlgebra.centralCharge.im = 0
  centralCharge_re_lt_one : chiralAlgebra.centralCharge.re < 1
  /-- `A` is generated from `|0⟩` by the modes of `T(z) = Y(ω, z)`. -/
  eq_top_of_vacuum_mem : ∀ N : Submodule ℂ V, chiralAlgebra.vacuum ∈ N →
    (∀ n : ℤ, ∀ x ∈ N, ncoeff (chiralAlgebra.field chiralAlgebra.conformalVector) n x ∈ N) →
      N = ⊤
  /-- `A` is simple: `L(c, 0)`, not a reducible quotient of the Verma module `M(c, 0)`. -/
  isIrreducible_field : ChiralAlgebra.IsIrreducible chiralAlgebra.field
  /-- `A` has only finitely many irreducible highest-weight representations `L(c, h)`: the set of
  their weights `h` is finite. -/
  finite_highestWeights : {h : ℂ | ∃ (N : Type w₁) (_ : AddCommGroup N) (_ : Module ℂ N)
    (YN : V →ₗ[ℂ] VertexOperator ℂ N),
      ComplementaryLemmas.IsHighestWeightSector chiralAlgebra YN h}.Finite
  /-- The left action of `A` on the state space. -/
  Y : V →ₗ[ℂ] VertexOperator ℂ H
  /-- The right action of `Ā` on the state space. -/
  Ybar : V →ₗ[ℂ] VertexOperator ℂ H
  /-- The decomposition `H = ⨁_φ [φ] ⊗ [φ̄]` over the primary fields. -/
  decomposition : ComplementaryLemmas.PrimaryDecomposition.{u, v} chiralAlgebra Y Ybar
  finite_label : Finite decomposition.Label
  /-- The vacuum state `|0⟩`. -/
  vacuum : H
  /-- The states killed by all modes of non-negative index are the multiples of the vacuum. -/
  mem_span_vacuum_iff : ∀ x : H, x ∈ Submodule.span ℂ {vacuum} ↔
    ∀ (a : V) (n : ℤ), 0 ≤ n → ncoeff (Y a) n x = 0 ∧ ncoeff (Ybar a) n x = 0
  /-- The three-point vertex `T(x, y, w) = ⟨x|φ_y(1)|w⟩`, the operator algebra. -/
  vertex : H →ₗ⋆[ℂ] H →ₗ[ℂ] H →ₗ[ℂ] ℂ
  isInvariantVertex : chiralAlgebra.IsInvariantVertex Y Ybar vertex
  vertex_ne_zero : vertex ≠ 0
  eq_zero_of_vertex_vacuum_left : ∀ x, (∀ w, vertex x vacuum w = 0) → x = 0
  eq_zero_of_vertex_vacuum_right : ∀ w, (∀ x, vertex x vacuum w = 0) → w = 0
  /-- The field of a state creates it from the vacuum: `φ_y(1)|0⟩` is `|y⟩` up to descendants, which
  are orthogonal to the quasi-primary states `x`, those with `L₁ x = L̄₁ x = 0`. -/
  vertex_vacuum_right : ∀ x y, ncoeff (Y chiralAlgebra.conformalVector) 2 x = 0 →
    ncoeff (Ybar chiralAlgebra.conformalVector) 2 x = 0 → vertex x y vacuum = vertex x vacuum y

end VirasoroAlgebra
