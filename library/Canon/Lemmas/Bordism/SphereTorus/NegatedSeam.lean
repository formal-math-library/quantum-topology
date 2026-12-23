/-
The seam of the torus with every direction replaced by the opposite one.
-/
import Canon.Lemmas.Bordism.SphereTorus.MarkedSphere

/-!
# The seam with opposite directions

The map which sends the ray `u` at the north pole to the point of the seam of the opposite ray
`-u` has the same image as the seam, and it is again read off coordinates at the two poles in
which the map at the poles is the reflection: the stereographic coordinates turned by a half
turn.  It is not the seam which the collapse determines.  This is the wrong labelling of the
seam against which the tests of the glueing of marked surfaces are set.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace BordismB.SphereTorus

open MarkedSurface

/-- The seam with opposite directions: the ray `u` goes to the point of the seam of `-u`. -/
def negSeam (u : Module.RaySpace (EuclideanSpace ℝ (Fin 2))) : FlatTorus 2 :=
  seam (-u)

/-- The seam with opposite directions is injective. -/
theorem injective_negSeam : Function.Injective negSeam := fun _ _ h =>
  neg_injective (injective_seam h)

/-- The seam with opposite directions has the same image as the seam. -/
theorem range_negSeam : Set.range negSeam = Set.range seam := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨-u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨-u, by rw [negSeam, neg_neg]⟩

/-- The seam with opposite directions differs from the seam at every ray. -/
theorem negSeam_ne_seam (u : Module.RaySpace (EuclideanSpace ℝ (Fin 2))) :
    negSeam u ≠ seam u := fun h =>
  Module.Ray.ne_neg_self u (injective_seam h).symm

/-- The opposite of the ray of direction `θ` is the ray of direction `θ + π`. -/
theorem neg_planeRay (θ : ℝ) : -planeRay θ = planeRay (θ + Real.pi) := by
  have h : -polar 1 θ = polar 1 (θ + Real.pi) := by
    ext i
    fin_cases i <;> simp [polar, Real.cos_add_pi, Real.sin_add_pi]
  simp only [planeRay, neg_rayOfNeZero, h]

/-- The differential at the origin of a map of the plane composed with the half turn. -/
theorem mfderiv_comp_neg {F : EuclideanSpace ℝ (Fin 2) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hF : ContMDiff (𝓡 2) (𝓡 2) ∞ F)
    (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) (𝓡 2) (fun w => F (-w)) 0 v = mfderiv (𝓡 2) (𝓡 2) F 0 (-v) := by
  have hneg : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun w : EuclideanSpace ℝ (Fin 2) => -w) :=
    contDiff_neg.contMDiff
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) (fun w : EuclideanSpace ℝ (Fin 2) => -w) 0 :=
    (hneg 0).mdifferentiableAt (by simp)
  have h4 : mfderiv (𝓡 2) (𝓡 2) (fun w : EuclideanSpace ℝ (Fin 2) => -w) 0 v = -v := by
    rw [mfderiv_eq_fderiv, fderiv_fun_neg, fderiv_fun_id]
    rfl
  have key : ∀ y : EuclideanSpace ℝ (Fin 2), -(0 : EuclideanSpace ℝ (Fin 2)) = y →
      mfderiv (𝓡 2) (𝓡 2) (fun w => F (-w)) 0 v = mfderiv (𝓡 2) (𝓡 2) F y (-v) := by
    intro y hy
    subst hy
    have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) F (-(0 : EuclideanSpace ℝ (Fin 2))) :=
      (hF _).mdifferentiableAt (by simp)
    exact (mfderiv_comp_apply (0 : EuclideanSpace ℝ (Fin 2)) h1 h2 v).trans (congrArg _ h4)
  exact key 0 neg_zero

/-- The ray map of a linear isomorphism after the half turn. -/
theorem rayMap_neg_trans (C : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (θ : ℝ) :
    Module.Ray.map ((LinearEquiv.neg ℝ).trans C) (planeRay θ) =
      Module.Ray.map C (planeRay (θ + Real.pi)) := by
  rw [← neg_planeRay]
  simp only [planeRay, Module.Ray.map_apply, LinearEquiv.trans_apply, LinearEquiv.neg_apply,
    neg_rayOfNeZero]

/-- The stereographic coordinates at the two poles turned by a half turn: coordinates at the
poles in which the map at the poles is again the reflection, and for which the coordinates
`(r, θ)` of the torus send the axis `r = 0` to the seam with opposite directions. -/
theorem exists_polar_negSeam :
    ∃ (P Q : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (A B : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (Ψ : ℝ × ℝ → FlatTorus 2),
    ContMDiff (𝓡 2) (𝓡 2) ∞ P ∧ P 0 = north ∧ (∀ v, A v = mfderiv (𝓡 2) (𝓡 2) P 0 v) ∧
    ContMDiff (𝓡 2) (𝓡 2) ∞ Q ∧ Q 0 = south ∧ (∀ v, B v = mfderiv (𝓡 2) (𝓡 2) Q 0 v) ∧
    (∀ θ, poleGlueingMap (Module.Ray.map A (planeRay θ)) = Module.Ray.map B (planeRay (-θ))) ∧
    (∀ θ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ (0, θ)) ∧
    ∀ θ, Ψ (0, θ) = negSeam (Module.Ray.map A (planeRay θ)) := by
  have hneg : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun w : EuclideanSpace ℝ (Fin 2) => -w) :=
    contDiff_neg.contMDiff
  refine ⟨fun w => northChart (-w), fun w => southChart (-w),
    (LinearEquiv.neg ℝ).trans northFrame, (LinearEquiv.neg ℝ).trans southFrame, polarTorus,
    contMDiff_northChart.comp hneg, ?_, fun v => ?_,
    contMDiff_southChart.comp hneg, ?_, fun v => ?_, fun θ => ?_,
    fun θ => isLocalDiffeomorphAt_polarTorus (0, θ), fun θ => ?_⟩
  · change northChart (-0) = north
    rw [neg_zero, northChart_zero]
  · rw [mfderiv_comp_neg contMDiff_northChart, ← northFrame_apply]
    rfl
  · change southChart (-0) = south
    rw [neg_zero, southChart_zero]
  · rw [mfderiv_comp_neg contMDiff_southChart, ← southFrame_apply]
    rfl
  · rw [rayMap_neg_trans, rayMap_neg_trans, poleGlueingMap_planeRay]
    exact congrArg _ ((planeRay_eq_iff _ _).2 ⟨1, by ring⟩)
  · rw [negSeam, rayMap_neg_trans, ← neg_planeRay, ← Module.Ray.map_neg, neg_neg,
      seam_rayMap_planeRay]

end BordismB.SphereTorus
