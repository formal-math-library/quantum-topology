/-
Lorentzian real forms of a homomorphism to the orthogonal group: complexification, Wick rotation.
-/
import Canon.Gauge.Connection
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Lorentzian real forms

Let `ρ : H → O(n)` be a homomorphism from a compact Lie group, the symmetry group of a Wick-rotated
quantum field theory.  The theory comes from a theory on Minkowski spacetime when `ρ` has a
Lorentzian real form: a complex Lie group containing `H` as a real form, a holomorphic extension
of `ρ` to it with values in the complex orthogonal group, and a second real form which this
extension maps into the Wick-rotated Lorentz group, onto at least its identity component, with the
kernel of `ρ` as kernel.

Lie groups are groups of matrices here.  The Lie algebra of a group of complex matrices is the set
`Gauge.lieAlgebra` of the matrices `X` with `exp (t X)` in the group for all real `t`.

## Main definitions

* `SymmetryType.wickRotate n Λ`: the complex matrix `W Λ W⁻¹`, for `W = diag(i, 1, …, 1)`.
* `SymmetryType.orthochronousLorentz n`: the real matrices that preserve the form
  `diag(1, -1, …, -1)` and the direction of time.
* `SymmetryType.complexOrthogonalGroup n`: the complex matrices `g` with `g gᵀ = 1`.
* `SymmetryType.IsRealForm S`: the subgroup `S` of a group of complex matrices is a real form.
* `SymmetryType.IsHolomorphic G f`: the map `f` on the group `G` of complex matrices is
  holomorphic.
* `SymmetryType.IsConjugation σ`: the endomorphism `σ` of a group of complex matrices is a complex
  conjugation.
* `SymmetryType.LorentzianRealForm ρ`: the Lorentzian real forms of a homomorphism `ρ` into
  `O(n)`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace SymmetryType

/-- The diagonal matrix `W = diag(i, 1, …, 1)` of size `n`, with `i` in the row of index `0`. -/
def wickRotation (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i => if (i : ℕ) = 0 then Complex.I else 1

/-- The matrix `diag(1, -1, …, -1)` of the Lorentz form on `ℝⁿ`, the coordinate of index `0`
being time. -/
def lorentzForm (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun i => if (i : ℕ) = 0 then 1 else -1

/-- The orthochronous Lorentz matrices of size `n`: the real matrices `Λ` with
`Λᵀ η Λ = η` for `η = diag(1, -1, …, -1)` whose entry in row and column `0` is positive.  They are
the linear isometries of the Lorentz form that map the cone of future timelike vectors to
itself. -/
def orthochronousLorentz (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Λ | Λᵀ * lorentzForm n * Λ = lorentzForm n ∧ ∀ i : Fin n, (i : ℕ) = 0 → 0 < Λ i i}

/-- The Wick rotation `W Λ W⁻¹` of a real matrix `Λ`, a complex matrix, for
`W = diag(i, 1, …, 1)`.  It carries the isometries of the Lorentz form to complex orthogonal
matrices. -/
def wickRotate (n : ℕ) (Λ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  wickRotation n * Λ.map (algebraMap ℝ ℂ) * (wickRotation n)⁻¹

/-- The complex orthogonal group `O(n, ℂ)`: the invertible complex matrices `g` of size `n` with
`g gᵀ = 1`, the linear isometries of the form `x₁² + ⋯ + xₙ²` on `ℂⁿ`. -/
def complexOrthogonalGroup (n : ℕ) : Subgroup (GL (Fin n) ℂ) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) ℂ) * (g : Matrix (Fin n) (Fin n) ℂ)ᵀ = 1}
  mul_mem' {a b} ha hb := by
    have hb' : (b : Matrix (Fin n) (Fin n) ℂ) * (b : Matrix (Fin n) (Fin n) ℂ)ᵀ = 1 := hb
    have ha' : (a : Matrix (Fin n) (Fin n) ℂ) * (a : Matrix (Fin n) (Fin n) ℂ)ᵀ = 1 := ha
    change ((a * b : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      ((a * b : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ = 1
    rw [Units.val_mul, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ᵀ _ᵀ, hb',
      Matrix.one_mul, ha']
  one_mem' := by
    change ((1 : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      ((1 : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ = 1
    rw [Units.val_one, transpose_one, Matrix.one_mul]
  inv_mem' {a} ha := by
    have ha' : (a : Matrix (Fin n) (Fin n) ℂ) * (a : Matrix (Fin n) (Fin n) ℂ)ᵀ = 1 := ha
    have h : ((a⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
        (a : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
      calc ((a⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
          = ((a⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
              ((a : Matrix (Fin n) (Fin n) ℂ) * (a : Matrix (Fin n) (Fin n) ℂ)ᵀ) := by
            rw [ha', Matrix.mul_one]
        _ = (a : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
            rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
              Matrix.one_mul]
    change ((a⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      ((a⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ = 1
    rw [h, transpose_transpose]
    exact mul_eq_one_comm.mp ha'

/-- The Lie algebra of a group `S` of invertible complex matrices, as a set of matrices: the
matrices `X` such that `exp (t X)` is a matrix of `S` for every real number `t`. -/
def matrixLieAlgebra {N : ℕ} (S : Subgroup (GL (Fin N) ℂ)) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  Gauge.lieAlgebra (S.toSubmonoid.map (Units.coeHom (Matrix (Fin N) (Fin N) ℂ)))

/-- The subgroup `S` of the group `G` of invertible complex matrices is a real form of `G`: it is
closed in `G`, and the Lie algebra of `G` is the direct sum of the Lie algebra `𝔰` of `S` and of
`i 𝔰`.  The last condition is stated as: no matrix `X ≠ 0` has both `X` and `i X` in `𝔰`, and
the matrices of the Lie algebra of `G` are the matrices `X₁ + i X₂` with `X₁` and `X₂` in `𝔰`. -/
def IsRealForm {N : ℕ} {G : Subgroup (GL (Fin N) ℂ)} (S : Subgroup G) : Prop :=
  IsClosed (S : Set G) ∧
    (∀ X ∈ matrixLieAlgebra (S.map G.subtype),
      Complex.I • X ∈ matrixLieAlgebra (S.map G.subtype) → X = 0) ∧
    ∀ X, X ∈ matrixLieAlgebra G ↔ ∃ X₁ ∈ matrixLieAlgebra (S.map G.subtype),
      ∃ X₂ ∈ matrixLieAlgebra (S.map G.subtype), X = X₁ + Complex.I • X₂

/-- The map `f` from the group `G` of invertible complex matrices to a space of complex matrices
is holomorphic: it is the restriction to `G` of a map that is complex differentiable on an open
set of matrices containing `G`. -/
def IsHolomorphic {N n : ℕ} (G : Subgroup (GL (Fin N) ℂ)) (f : ↥G → Matrix (Fin n) (Fin n) ℂ) :
    Prop :=
  ∃ (U : Set (Matrix (Fin N) (Fin N) ℂ))
    (F : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin n) (Fin n) ℂ),
    IsOpen U ∧ DifferentiableOn ℂ F U ∧
      ∀ g : G, ((g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) ∈ U ∧
        F ((g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = f g

/-- The endomorphism `σ` of a group `G` of invertible complex matrices is a complex conjugation of
`G`: it is an antiholomorphic involution.  Antiholomorphic means that the matrix with the complex
conjugates of the entries of `σ g` depends holomorphically on `g`. -/
def IsConjugation {N : ℕ} {G : Subgroup (GL (Fin N) ℂ)} (σ : G →* G) : Prop :=
  (∀ g, σ (σ g) = g) ∧
    IsHolomorphic G fun g =>
      ((σ g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).map (starRingEnd ℂ)

/-- A **Lorentzian real form** of a homomorphism `ρ : H → O(n)`. Having one is a condition for
`n = 2` only: for `n ≠ 2` every continuous homomorphism from a compact Lie group to `O(n)` whose
image contains `SO(n)` has one (`SymmetryType.nonempty_lorentzianRealForm_of_ne_two`), and a
covering of `SO(2)` with three or more sheets has none
(`SymmetryType.isEmpty_lorentzianRealForm_circleCover`). The semidirect product of `SO(2)` and
`O(2)`, which Remark 2.13 of the source names as a pair without one, has one
(`SymmetryType.exists_symmetryType_semidirectProduct`).

Convention: the Lorentz group is moreover fixed by an antiholomorphic involution, as real forms are in the usual sense: without this the threefold covering of SO(2) would have a Lorentzian real form, and the source says that some pairs have none. Lie groups are groups of matrices, a complex Lie group being a closed subgroup of some GL(N, ℂ) with complex Lie algebra; the Lorentz form is diag(1, -1, …, -1) and W = diag(i, 1, …, 1); holomorphic means complex differentiable on an open set of matrices; a real form is a closed subgroup with Lie algebra 𝔰 such that the Lie algebra of the group is 𝔰 ⊕ i 𝔰.

It consists of

* a complex Lie group `H(ℂ)`,
* an embedding of `H` in `H(ℂ)` whose image is a real form,
* a holomorphic homomorphism `ρ(ℂ)` from `H(ℂ)` to the complex orthogonal group `O(n, ℂ)` whose
  restriction to `H` is `ρ`,
* a second real form of `H(ℂ)`, the Lorentz group, which consists of real points: a complex
  conjugation of `H(ℂ)` fixes its elements,

such that `ρ(ℂ)` maps every element of the Lorentz group to the Wick rotation `W Λ W⁻¹` of an
orthochronous Lorentz matrix `Λ`, every `Λ` in the connected component of the identity of the
orthochronous Lorentz matrices arises in this way, and the kernel of the restriction of `ρ(ℂ)` to
the Lorentz group is compact and equal to the kernel of `ρ`. For `n ≥ 3` every continuous
homomorphism from a compact Lie group to `O(n)` whose image contains `SO(n)` has one:
`SymmetryType.nonempty_lorentzianRealForm_of_three_le`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.10
See more: standard textbooks -/
structure LorentzianRealForm {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    (ρ : H →* orthogonalGroup (Fin n) ℝ) where
  /-- The size of the matrices of the complex group. -/
  N : ℕ
  /-- The complex group `H(ℂ)`, a closed group of invertible complex matrices. -/
  complexGroup : ClosedSubgroup (GL (Fin N) ℂ)
  /-- The Lie algebra of the complex group is stable under multiplication by `i`. -/
  smul_I_mem_matrixLieAlgebra : ∀ X ∈ matrixLieAlgebra complexGroup.toSubgroup,
    Complex.I • X ∈ matrixLieAlgebra complexGroup.toSubgroup
  /-- The inclusion of `H` in the complex group. -/
  incl : MonoidHom H complexGroup.toSubgroup
  /-- The inclusion of `H` is a topological embedding. -/
  isEmbedding_incl : Topology.IsEmbedding incl
  /-- The image of `H` is a real form of the complex group. -/
  isRealForm_range_incl : IsRealForm incl.range
  /-- The homomorphism `ρ(ℂ)` from the complex group to the complex orthogonal group. -/
  ρC : MonoidHom complexGroup.toSubgroup (complexOrthogonalGroup n)
  /-- The homomorphism `ρ(ℂ)` is holomorphic. -/
  isHolomorphic_ρC : IsHolomorphic complexGroup.toSubgroup
    fun g => ((ρC g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  /-- The homomorphism `ρ(ℂ)` restricts to `ρ` on `H`. -/
  ρC_incl : ∀ h : H, ((ρC (incl h) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
    (ρ h : Matrix (Fin n) (Fin n) ℝ).map (algebraMap ℝ ℂ)
  /-- The Lorentz group of the real form, a subgroup of the complex group. -/
  lorentzGroup : Subgroup complexGroup.toSubgroup
  /-- The Lorentz group is a real form of the complex group. -/
  isRealForm_lorentzGroup : IsRealForm lorentzGroup
  /-- The Lorentz group consists of real points of the complex group, for one of its complex
  conjugations. -/
  exists_isConjugation : ∃ σ : MonoidHom complexGroup.toSubgroup complexGroup.toSubgroup,
    IsConjugation σ ∧ ∀ g ∈ lorentzGroup, σ g = g
  /-- The homomorphism `ρ(ℂ)` maps the Lorentz group to Wick rotations of orthochronous Lorentz
  matrices. -/
  exists_ρC_eq_wickRotate : ∀ g ∈ lorentzGroup, ∃ Λ ∈ orthochronousLorentz n,
    ((ρC g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = wickRotate n Λ
  /-- The image of the Lorentz group contains the Wick rotation of the identity component of the
  orthochronous Lorentz matrices. -/
  exists_mem_lorentzGroup : ∀ Λ ∈ connectedComponentIn (orthochronousLorentz n) 1,
    ∃ g ∈ lorentzGroup, ((ρC g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = wickRotate n Λ
  /-- The kernel of `ρ(ℂ)` on the Lorentz group is the image of the kernel of `ρ`. -/
  ρC_eq_one_iff : ∀ g, g ∈ lorentzGroup ∧ ρC g = 1 ↔ ∃ k : H, ρ k = 1 ∧ incl k = g
  /-- The kernel of `ρ(ℂ)` on the Lorentz group is compact. -/
  isCompact_ker : IsCompact {g | g ∈ lorentzGroup ∧ ρC g = 1}

end SymmetryType
