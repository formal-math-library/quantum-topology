/-
Smooth maps of the plane or of the closed half plane near the identity.
-/
import Canon.Lemmas.Analysis.InverseWithin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Maps of the half plane near the identity

## Main result

* `BareCurves.exists_inverse_of_near_id`: a smooth map of the plane or of the closed half plane
  whose derivative is near the identity is a diffeomorphism.
-/

open Complex Function Set
open scoped ContDiff

namespace BareCurves

/-- A smooth map of the plane or of the closed half plane to itself whose derivative is near the
identity has **a smooth inverse**. -/
theorem exists_inverse_of_near_id {H : Set ℂ} (hH : H = univ ∨ H = {z | 0 ≤ z.im}) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f H)
    (hd : ∀ z ∈ H, ‖fderivWithin ℝ f H z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2)
    (hb : MapsTo f (frontier H) (frontier H)) :
    ∃ g : ℂ → ℂ, ContDiffOn ℝ ∞ g H ∧ BijOn f H H ∧ InvOn g f H H := by
  have hfr : frontier {z : ℂ | 0 ≤ z.im} = {z | z.im = 0} := frontier_setOfPred_le_im 0
  have hc : Convex ℝ H := by
    rcases hH with rfl | rfl
    · exact convex_univ
    · exact convex_halfSpace_im_ge 0
  have hu : UniqueDiffOn ℝ H := by
    rcases hH with rfl | rfl
    · exact uniqueDiffOn_univ
    · refine uniqueDiffOn_convex hc ?_
      rw [interior_setOfPred_le_im]
      exact ⟨I, by simp⟩
  -- the difference to the identity is a contraction
  have hr : ∀ z ∈ H, ∀ w ∈ H, ‖(f z - z) - (f w - w)‖ ≤ 1 / 2 * ‖z - w‖ := fun z hz w hw =>
    hc.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun z => f z - z) (fun z hz =>
      (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt.sub (hasFDerivWithinAt_id z H))
        hd hw hz
  have hm : MapsTo f H H := by
    rcases hH with rfl | rfl
    · exact mapsTo_univ _ _
    · intro z hz
      rw [hfr] at hb
      have h1 : f z.re ∈ {z : ℂ | z.im = 0} := hb (ofReal_im _)
      have h2 := (abs_im_le_norm _).trans (hr z hz z.re (ofReal_im _).ge)
      have h3 : z - z.re = z.im * I := sub_eq_iff_eq_add'.2 (re_add_im z).symm
      rw [h3, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hz] at h2
      have h4 := (abs_le.1 h2).1
      simp only [sub_im, ofReal_im, h1.out] at h4
      have h5 : 0 ≤ z.im := hz
      exact (by linarith : 0 ≤ (f z).im)
  obtain ⟨P, hP, hP1, hP2, hP3⟩ : ∃ P : ℂ → ℂ, (∀ z, P z ∈ H) ∧ (∀ z w, ‖P z - P w‖ ≤ ‖z - w‖) ∧
      (∀ z ∈ H, P z = z) ∧ ∀ z, z + (f (P z) - P z) ∈ H → z ∈ H := by
    rcases hH with rfl | rfl
    · exact ⟨id, fun _ => trivial, fun _ _ => le_rfl, fun _ _ => rfl, fun _ _ => trivial⟩
    · rw [hfr] at hb
      refine ⟨fun z => ⟨z.re, max z.im 0⟩, fun z => le_max_right z.im 0, fun z w => ?_,
        fun z hz => Complex.ext rfl (max_eq_left hz), fun z hz =>
          show 0 ≤ z.im from not_lt.1 fun hz' => ?_⟩
      · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
          normSq_apply, normSq_apply]
        exact add_le_add_right (abs_le_iff_mul_self_le.1 (abs_max_sub_max_le_abs z.im w.im 0)) _
      · have h1 : (⟨z.re, max z.im 0⟩ : ℂ) ∈ {z : ℂ | z.im = 0} := max_eq_right hz'.le
        have h2 : (f ⟨z.re, max z.im 0⟩).im = 0 := hb h1
        have h3 : 0 ≤ z.im + ((f ⟨z.re, max z.im 0⟩).im - max z.im 0) := hz
        rw [h2, max_eq_right hz'.le] at h3
        linarith
  have hs : SurjOn f H H := by
    intro w hw
    have h1 : ContractingWith (1 / 2) fun z => w - (f (P z) - P z) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
      refine (hr _ (hP z) _ (hP z')).trans ?_
      simpa using hP1 z z'
    have h2 := h1.fixedPoint_isFixedPt
    set z := h1.fixedPoint
    have h3 : z + (f (P z) - P z) = w := (eq_sub_iff_add_eq.1 h2.eq.symm)
    have h4 : z ∈ H := hP3 z (h3 ▸ hw)
    refine ⟨z, h4, ?_⟩
    rwa [hP2 z h4, add_sub_cancel] at h3
  have hi : ∀ z ∈ H, ∀ w ∈ H, ‖z - w‖ ≤ 2 * ‖f z - f w‖ := by
    intro z hz w hw
    have h1 := hr z hz w hw
    have h2 := norm_sub_norm_le (z - w) (f z - f w)
    have h3 : z - w - (f z - f w) = -(f z - z - (f w - w)) := by ring
    rw [h3, norm_neg] at h2
    linarith
  have hbij : BijOn f H H := ⟨hm, fun z hz w hw h => by
    have := hi z hz w hw
    rw [h, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this), hs⟩
  have hg := hbij.invOn_invFunOn
  have hg' : MapsTo (invFunOn f H) H H := hbij.surjOn.mapsTo_invFunOn
  refine ⟨invFunOn f H, hf.of_leftInverse hu (fun z hz => ?_) ?_ hg' hg.2, hbij, hg⟩
  · obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one
      (x := ContinuousLinearMap.id ℝ ℂ - fderivWithin ℝ f H z)
      (by rw [norm_sub_rev]; exact (hd z hz).trans_lt (by norm_num))
    refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ ℂ u, ?_⟩
    have h2 : (ContinuousLinearEquiv.unitsEquiv ℝ ℂ u : ℂ →L[ℝ] ℂ) = fderivWithin ℝ f H z :=
      hu.trans (sub_sub_cancel _ _)
    exact h2 ▸ (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt
  · refine (LipschitzOnWith.of_dist_le_mul (K := 2) fun z hz w hw => ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm]
    simpa only [hg.2 hz, hg.2 hw, NNReal.coe_ofNat] using hi _ (hg' hz) _ (hg' hw)

end BareCurves
