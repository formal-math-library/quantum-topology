/-
Maps between manifolds with structures given by matrices of frames.
-/
import Canon.Geometry.Manifold.Bordism.Reflection
import Canon.Lemmas.Bordism.FlatDevelopment
import Mathlib.Algebra.Order.Star.Real

/-!
# Maps that multiply frames by a scalar

On a manifold whose frames are the pairs of a point and an orthogonal matrix, a group over `O(n)`
has the structure with the product bundle.  A local diffeomorphism that carries each frame to a
positive multiple of the frame with the same matrix respects these structures, with the identity of
the group as lift.

This file contains lemmas and auxiliary definitions only.
-/

open Bundle MulOpposite Manifold Set
open scoped ContDiff HnManifold

noncomputable section

universe u

variable {n : ℕ} {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}

/-- Positive multiples of the vectors of an orthonormal basis have a positive definite matrix. -/
theorem OrthonormalBasis.posDef_toMatrix_of_smul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (e : OrthonormalBasis (Fin n) ℝ V) {v : Fin n → V} {c : ℝ} (hc : 0 < c)
    (hv : ∀ j, v j = c • e j) : (e.toBasis.toMatrix v).PosDef := by
  have h : e.toBasis.toMatrix v = c • 1 := by
    ext i j
    simp [Module.Basis.toMatrix_apply, Matrix.one_apply, hv]
  rw [h]
  exact Matrix.PosDef.one.smul hc

namespace HnManifold

variable {X : Type u} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]
  {Θ : OrthonormalFrameBundle I X ≃ₜ X × Matrix.orthogonalGroup (Fin n) ℝ}
  {h₁ : ∀ b, (Θ b).1 = b.proj} {h₂ : ∀ b A, (Θ (b.smul A)).2 = (Θ b).2 * A}
  {X' : Type u} [TopologicalSpace X']
  [ChartedSpace H' X'] [IsManifold I' ∞ X'] [RiemannianBundle (fun x : X' ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' ∞ (EuclideanSpace ℝ (Fin n)) (fun x : X' ↦ TangentSpace I' x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X' ↦ TangentSpace I' x)]
  {Θ' : OrthonormalFrameBundle I' X' ≃ₜ X' × Matrix.orthogonalGroup (Fin n) ℝ}
  {h₁' : ∀ b, (Θ' b).1 = b.proj} {h₂' : ∀ b A, (Θ' (b.smul A)).2 = (Θ' b).2 * A}
  {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ}

/-- The points of the bundle to which a frame belongs. -/
theorem ofFrames_θ_eq_iff {x : X} {e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x)} {y : X}
    {g : G} {k : Matrix.orthogonalGroup (Fin n) ℝ} :
    (ofFrames Θ h₁ h₂ ρ).hnStructure.θ ⟨x, e⟩ = PrincipalBundle.extendGroup.mk
      (P := PrincipalBundle.trivial X G) ρ ((y, g), k) ↔ x = y ∧ (Θ ⟨x, e⟩).2 = ρ g * k :=
  (PrincipalBundle.trivialExtendGroupHomeomorph ρ).toEquiv.symm_apply_eq.trans
    (Prod.ext_iff.trans (and_congr_left' (Eq.congr_left (h₁ ⟨x, e⟩))))

end HnManifold
