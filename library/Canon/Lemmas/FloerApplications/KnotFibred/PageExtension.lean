/-
A surface with a page function is a fibre surface.
-/
import Canon.Lemmas.FloerApplications.KnotFibred.ComplexPage
import Canon.Lemmas.FloerApplications.KnotFibred.PageFunction
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.Glue

/-!
# Page functions and fibre surfaces

A smooth complex function on the 3-sphere with simple zeros and regular argument off them extends
to space with the same properties and a differential that kills the radii.  So a surface with one
boundary circle that has a page function is a fibre surface.

## Main results

* `FarFloer.FibredDetection.exists_regularExtension`
* `FarFloer.FibredDetection.IsPageFunction.isFibreSurface`
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Set Knot

noncomputable section

namespace FarFloer.FibredDetection

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- A smooth complex function on the sphere with simple zeros and regular argument extends to space,
with the same properties along the sphere and a differential that kills the radii. -/
theorem exists_regularExtension {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f)
    (hsub : ∀ x, f x = 0 → Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x))
    (hreg : ∀ x, f x ≠ 0 → ∃ v : TangentSpace (𝓡 3) x,
      (conj (f x) * mvfderiv (𝓡 3) f x v).im ≠ 0) :
    ∃ Φ : EuclideanSpace ℝ (Fin 4) → ℂ, ContDiff ℝ ∞ Φ ∧
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x = f x) ∧
      (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, fderiv ℝ Φ x x = 0) ∧
      (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x = 0 →
        Function.Surjective (fderiv ℝ Φ x)) ∧
      ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x ≠ 0 →
        ∃ v, (conj (Φ x) * fderiv ℝ Φ x v).im ≠ 0 := by
  obtain ⟨Φ, hΦ, hΦf, hrad⟩ := exists_radialExtension hf
  have hd : ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (v : TangentSpace (𝓡 3) x),
      ∃ a, fderiv ℝ Φ (x : EuclideanSpace ℝ (Fin 4)) a = mvfderiv (𝓡 3) f x v := fun x v => by
    have h := mfderiv_comp x (hΦ.differentiable (by simp) _).mdifferentiableAt
      ((contMDiff_coe_sphere (m := ∞) (n := 3) x).mdifferentiableAt (by simp))
    rw [show Φ ∘ Subtype.val = f from funext hΦf, mfderiv_eq_fderiv] at h
    exact ⟨_, (congrArg (fun A : TangentSpace (𝓡 3) x →L[ℝ] ℂ => A v) h).symm⟩
  refine ⟨Φ, hΦ, hΦf, hrad, fun x hx h (c : ℂ) => ?_, fun x hx h => ?_⟩
  · obtain ⟨v, hv⟩ := hsub ⟨x, hx⟩ (by rw [← hΦf]; exact h) c
    obtain ⟨a, ha⟩ := hd ⟨x, hx⟩ v
    exact ⟨a, ha.trans hv⟩
  · rw [show Φ x = f ⟨x, hx⟩ from hΦf ⟨x, hx⟩] at h ⊢
    obtain ⟨v, hv⟩ := hreg ⟨x, hx⟩ h
    obtain ⟨a, ha⟩ := hd ⟨x, hx⟩ v
    exact ⟨a, by rwa [ha]⟩

/-- **A surface with a page function is a fibre surface** if it has one boundary circle. -/
theorem IsPageFunction.isFibreSurface
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ} (hf : IsPageFunction K F f) {g : ℕ}
    (htype : Surface.IsOfType F g 1 0) : IsFibreSurface K F := by
  obtain ⟨Φ, hΦ, hΦf, hrad, hsub, hreg⟩ := exists_regularExtension hf.contMDiff
    (fun x hx => hf.surjective x ((hf.eq_zero_iff x).1 hx))
    fun x hx => hf.regular x fun h => hx ((hf.eq_zero_iff x).2 h)
  have hpage : F = anglePage Φ 1 := by
    ext x
    rw [mem_anglePage_iff, hf.mem_iff]
    simp [hΦf]
  subst hpage
  exact isFibreSurface_anglePage hΦ hrad (fun x => by rw [hΦf, hf.eq_zero_iff]) hsub hreg 1 htype

end FarFloer.FibredDetection
