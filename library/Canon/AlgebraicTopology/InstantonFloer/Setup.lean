import Canon.AlgebraicTopology.InstantonFloer.Singular.Bundle
import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Ray
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.VectorBundle.Basic
/-!
# Data for the instanton homology of knots

The instanton homology of a knot `K` in a three-manifold `Y` is made with connections on `Y ∖ K`
whose holonomies around small meridians of `K` are close to the conjugacy class of one element of
`SU(2)`. This file contains that element, the quotient of the space of connections by a group of
cohomology classes, the trajectories between the critical points of this quotient, and the sets of
orientations of a line bundle.

## Main definitions

* `InstantonFloer.PhiNonIntegral`: the condition under which the quotient may be used.
* `InstantonFloer.quotientModuli`: the trajectories in the quotient.
* `InstantonFloer.orientationSet`: the orientations of a real line bundle.
-/

open AlgebraicTopology Bundle CategoryTheory Filter Topology
open scoped Manifold ContDiff

namespace InstantonFloer

/-- The standard holonomy element `i = diag(i, -i) ∈ SU(2)`. `B(Y, K)` consists of the `SU(2)`
connections on `Y ∖ K` whose holonomy around small meridians of `K` is asymptotic to the conjugacy
class of `i`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, equation (24).
Catalogue: qt-not-standard-holonomy-element-i-diag-i-i-su-2. -/
def holonomyI : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨diagI, Matrix.mem_specialUnitaryGroup_iff.2
    ⟨Matrix.mem_unitaryGroup_iff.2 (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [diagI, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply,
          Matrix.star_apply, RCLike.star_def, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Complex.conj_I, mul_neg, neg_mul, Complex.I_mul_I, neg_neg,
          neg_zero, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, map_zero, map_neg,
          mul_zero, zero_mul, add_zero, zero_add, Matrix.one_apply_eq, Matrix.one_apply_ne]),
      by simp only [diagI, Matrix.det_diagonal, Fin.prod_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg,
        Complex.I_mul_I, neg_neg]⟩⟩

/-- The `φ`-non-integral condition on singular bundle data `P` over `(Y, K)`, for
`φ ≤ H¹(Y; ℤ/2) = Hom(H₁(Y), ℤ/2)`: some non-integral surface `Σ` for `P` (Definition 3.1,
`IsNonIntegralSurface P`) has `φ|Σ = 0`, i.e. every `f ∈ φ` vanishes on the image of
`H₁(Σ) → H₁(Y)`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Definition 5.1.
Catalogue: qt-def-phi-non-integral-condition. -/
def PhiNonIntegral {Y : Type} [TopologicalSpace Y] {K : Set Y} (P : SingularBundleData Y K)
    (φ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of Y) →+ ZMod 2)) : Prop :=
  ∃ S, IsNonIntegralSurface P S ∧ ∀ f ∈ φ,
    f.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of S ⟶ TopCat.of Y)).hom.toAddMonoidHom = 0

variable {G 𝒞 T : Type} [AddGroup G] [AddAction G 𝒞] [AddAction G T]

variable (𝒞) in
/-- The quotient configuration space `B̄ = B(Y, K, P)/φ` for a subgroup `φ` of the group `G`
(standing for `H¹(Y; ℤ/2)`) acting on `B(Y, K, P)`. Its critical points `ᾱ` are the images of
critical points of `B(Y, K, P)`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.1, unnumbered.
Catalogue: qt-con-quotient-configuration-space-and-moduli-spaces-of-trajectori. -/
abbrev QuotientConfigurationSpace (φ : AddSubgroup G) : Type := AddAction.orbitRel.Quotient φ 𝒞

/-- The moduli space `M(ᾱ, β̄)` of trajectories in `B̄` from `ᾱ` to `β̄`. These are the classes
mod `φ` of trajectories `τ` in `B(Y, K, P)` (with `ends τ = (τ(-∞), τ(+∞))`) whose ends lie over
`ᾱ` and `β̄`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.1, unnumbered.
Catalogue: qt-con-quotient-configuration-space-and-moduli-spaces-of-trajectori. -/
def quotientModuli (φ : AddSubgroup G) (ends : T → 𝒞 × 𝒞) (α β : QuotientConfigurationSpace 𝒞 φ) :
    Set (AddAction.orbitRel.Quotient φ T) :=
  {t | ∃ τ, Quotient.mk _ τ = t ∧ Quotient.mk _ (ends τ).1 = α ∧ Quotient.mk _ (ends τ).2 = β}

/-- The orientations of a real line bundle `L → B`: the choices of a ray in each fibre given by a
continuous nowhere-vanishing section. `Λ(β₁, β₀)` is this set for `L = det(D_A)` over
`B = B_{k,z}(β₁, β₀)`. For non-critical `β₁`, `β₀`, `D_A` is taken on the weighted spaces
`e^{-εt} Ľ²_{k,A₀}`.  The topology of the total space is that of the line bundle, given by its
local trivialisations.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.6, unnumbered (prose).
Catalogue: qt-def-orientation-local-system-for-instanton-floer-homology. -/
def orientationSet {B : Type} [TopologicalSpace B] (L : B → Type) [∀ b, AddCommGroup (L b)]
    [∀ b, Module ℝ (L b)] [∀ b, TopologicalSpace (L b)] [TopologicalSpace (TotalSpace ℝ L)]
    [FiberBundle ℝ L] [VectorBundle ℝ ℝ L] : Set (∀ b, Module.Ray ℝ (L b)) :=
  {o | ∃ σ : ∀ b, L b, Continuous (fun b => TotalSpace.mk' ℝ b (σ b)) ∧
    ∀ b, ∃ h : σ b ≠ 0, o b = rayOfNeZero ℝ (σ b) h}

/-- The orientation set `Λ(β) := Λ(θ, β)` of a critical point `β` relative to a basepoint `θ`. It
depends on `θ`; when `Δ` is non-trivial there is no reducible `θ` to prefer.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Equation (12), §3.6.
Catalogue: qt-def-orientation-set-relative-to-a-basepoint. -/
def basedOrientationSet {C : Type} (Λ : C → C → Type) (θ β : C) : Type := Λ θ β

variable {E H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace Y] [ChartedSpace H Y]

/-- `v` is a continuous vector field on `Y` without zeros that is tangent to `K` along `K`:
each point of `K` is `γ(0)` for a curve `γ` in `K` with velocity `v`. Up to homotopy, such a field
is the `S¹`-invariant orbifold almost-complex structure on `S¹ × Y̌` that orients the operators
`D_A` and defines `Λ̄(ᾱ, β̄)` and `Λ̄(β̄)` as `orientationSet`s.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.1, unnumbered.
Catalogue: qt-con-orientation-local-system-via-an-almost-complex-structure. -/
def IsAdaptedVectorField [IsManifold I 1 Y] (K : Set Y) (v : ∀ x : Y, TangentSpace I x) : Prop :=
  Continuous (fun x => (⟨x, v x⟩ : TangentBundle I Y)) ∧ ∀ x, v x ≠ 0 ∧
    (x ∈ K → ∃ γ : ℝ → Y, γ 0 = x ∧ Set.range γ ⊆ K ∧
      HasMFDerivAt 𝓘(ℝ) I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (v x)))

end InstantonFloer
