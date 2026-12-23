import Canon.Geometry.Manifold.Bordism.Reflection
import Canon.CategoryTheory.Monoidal.Functor.Strong
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Analysis.Complex.Order

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Set Function Topology MulOpposite
open scoped ContDiff ComplexOrder TensorProduct HnManifold

noncomputable section
universe u
namespace ModuleCat

/-- The complex conjugation functor `τ` on complex vector spaces: `V` goes to the conjugate
space `V̄`, with the same vectors and `z` acting as `z̄` acts on `V`, and a linear map to itself.

See more: standard textbooks -/
def complexConjugation : ModuleCat.{0} ℂ ⥤ ModuleCat.{0} ℂ := restrictScalars (starRingEnd ℂ)

/-- The identification `V ≅ τ (τ V)` of a complex vector space with its double conjugate, the
identity on vectors; with it `τ` is an involution.

See more: standard textbooks -/
def complexConjugationUnit : 𝟭 (ModuleCat.{0} ℂ) ≅ complexConjugation ⋙ complexConjugation :=
  (restrictScalarsId' ((starRingEnd ℂ).comp (starRingEnd ℂ)) (RingHom.ext fun z => by
    simp only [RingHom.comp_apply, Complex.conj_conj, RingHom.id_apply])).symm ≪≫
    restrictScalarsComp' (starRingEnd ℂ) (starRingEnd ℂ) _ rfl

instance : complexConjugation.LaxMonoidal :=
  inferInstanceAs (restrictScalars (starRingEnd ℂ)).LaxMonoidal

instance (V W : ModuleCat.{0} ℂ) : IsIso (μ complexConjugation V W) := by
  have hμ : ∀ (v : V) (w : W), (μ complexConjugation V W).hom
      (@id (complexConjugation.obj V) v ⊗ₜ[ℂ] @id (complexConjugation.obj W) w) =
        @id (complexConjugation.obj (V ⊗ W)) (v ⊗ₜ[ℂ] w) :=
    restrictScalars_μ_tmul (starRingEnd ℂ) V W
  let conjTmul : V →ₗ[ℂ] W →ₗ[ℂ]
      complexConjugation.obj (complexConjugation.obj V ⊗ complexConjugation.obj W) :=
    LinearMap.mk₂ ℂ (fun v w => @id (complexConjugation.obj V ⊗ complexConjugation.obj W :
        ModuleCat.{0} ℂ) (@id (complexConjugation.obj V) v ⊗ₜ[ℂ] @id (complexConjugation.obj W) w))
      (fun _ _ _ => TensorProduct.add_tmul _ _ _)
      (fun c v w => ((congrArg (fun x : complexConjugation.obj V =>
          x ⊗ₜ[ℂ] @id (complexConjugation.obj W) w) (show starRingEnd ℂ c •
            @id (complexConjugation.obj V) v = @id V (c • v) from
              congrArg (· • v) (Complex.conj_conj c))).symm.trans
          (TensorProduct.smul_tmul' _ _ _).symm))
      (fun _ _ _ => TensorProduct.tmul_add _ _ _)
      (fun c v w => ((congrArg (fun x : complexConjugation.obj W =>
          @id (complexConjugation.obj V) v ⊗ₜ[ℂ] x) (show starRingEnd ℂ c •
            @id (complexConjugation.obj W) w = @id W (c • w) from
              congrArg (· • w) (Complex.conj_conj c))).symm.trans
          (TensorProduct.tmul_smul _ _ _)))
  refine ⟨(complexConjugation.map (@ofHom ℂ _ (TensorProduct ℂ V W) (complexConjugation.obj
    (complexConjugation.obj V ⊗ complexConjugation.obj W)) _ _ _
      (complexConjugation.obj _).isModule (TensorProduct.lift conjTmul)) :
        complexConjugation.obj (V ⊗ W) ⟶ complexConjugation.obj (complexConjugation.obj
          (complexConjugation.obj V ⊗ complexConjugation.obj W))) ≫
    complexConjugationUnit.inv.app _, ?_, ?_⟩
  · ext : 1
    refine TensorProduct.ext' fun v w => ?_
    simp only [hom_comp, LinearMap.comp_apply]
    erw [hμ v w]
    rfl
  · ext x
    induction x using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul v w => exact hμ v w
    | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)

instance : IsIso (ε complexConjugation) := by
  have h : ∀ z : ℂ, (ε complexConjugation).hom z = starRingEnd ℂ z :=
    restrictScalars_η (starRingEnd ℂ)
  refine ⟨complexConjugation.map (ε complexConjugation) ≫ complexConjugationUnit.inv.app _,
    ?_, ?_⟩
  · ext : 1
    exact LinearMap.ext fun z => (h _).trans ((congrArg (starRingEnd ℂ) (h (@id ℂ z))).trans
      (Complex.conj_conj _))
  · ext : 1
    exact LinearMap.ext fun z => (h _).trans ((congrArg (starRingEnd ℂ) (h (@id ℂ z))).trans
      (Complex.conj_conj _))

instance : complexConjugation.Monoidal := Functor.Monoidal.ofLaxMonoidal _

def IsPositiveDefiniteForm {V : ModuleCat.{0} ℂ}
    (h : complexConjugation.obj V ⊗ V ⟶ 𝟙_ (ModuleCat.{0} ℂ)) : Prop :=
  ∀ v : V, v ≠ 0 → (0 : ℂ) < h ((v : complexConjugation.obj V) ⊗ₜ[ℂ] v)

end ModuleCat
namespace Bordism
variable {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ} [NeZero n]

variable {B : BarData ρ}

open Manifold Bundle in
/-- The object `Y` is a sphere `Sⁿ⁻¹` around a point of an `n`-manifold, the boundary of a small
ball about the point, with an `Hₙ`-structure.

The map `e`, a local diffeomorphism along the unit sphere of `ℝⁿ`, takes the sphere bijectively to
`Y`, and the arrow of time points out of the ball.  The frames which belong to the structure extend
over the ball: at a point `x` of the sphere the standard frame of `ℝⁿ`, carried to `Y` by `e` and
orthonormalised, is the frame of a point of the principal bundle up to the matrix `κ x`, and `κ` is
continuous on the whole ball.  When the image of `ρ` is `SO(n)` this says that `Y` has the
orientation of the boundary of an oriented ball, and when it is `O(n)` it says nothing.

The principal bundle itself need not extend over the ball.  The source attaches a space of point
operators to every principal `K`-bundle on the sphere when `Hₙ` is `SO(n) × K` or `O(n) × K`, and
to both spin structures of the circle; the operators for a structure that does not extend are its
twist operators. -/
def HnObject.IsLinkSphere (Y : HnObject.{u} ρ) : Prop :=
  ∃ (e : EuclideanSpace ℝ (Fin n) → Y.germ.carrier)
    (κ : EuclideanSpace ℝ (Fin n) → Matrix.orthogonalGroup (Fin n) ℝ)
    (he : BijOn e (Metric.sphere 0 1) (Y.time ⁻¹' {0})),
    ContinuousOn κ (Metric.closedBall 0 1) ∧
    ∀ (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.sphere 0 1),
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ e x ∧
      Y.PointsForward ⟨e x, he.mapsTo hx⟩ (mfderiv (𝓡 n) (𝓡 n) e x x) ∧
      ∃ (b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) (e x)))
        (p : Y.germ.hnStructure.bundle.E),
        (b.toBasis.toMatrix fun j =>
          mfderiv (𝓡 n) (𝓡 n) e x (EuclideanSpace.single j (1 : ℝ))).PosDef ∧
        Y.germ.hnStructure.θ ⟨e x, b⟩ = PrincipalBundle.extendGroup.mk ρ (p, κ x)

open Manifold Bundle in
/-- The orthonormal frame of the point `q` of the bundle of `Y` begins with a normal vector of `Y`,
which points along the arrow of time exactly if `s` holds. -/
def HnObject.HasNormalFrame (Y : HnObject.{u} ρ) (q : Y.germ.hnStructure.bundle.E) (s : Prop) :
    Prop :=
  ∃ (y : Y.time ⁻¹' {0}) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) y.1)),
    Y.germ.hnStructure.θ ⟨y, e⟩ = PrincipalBundle.extendGroup.mk ρ (q, 1) ∧
    (∀ w, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) Y.time y.1 w = 0 → inner ℝ (e 0) w = 0) ∧
    (Y.PointsForward y (e 0) ↔ s)

end Bordism
