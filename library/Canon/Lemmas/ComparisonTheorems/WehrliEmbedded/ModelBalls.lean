/-
Balls in the solid cylinder about closed surfaces of revolution.
-/
import Canon.BarNatan.EmbeddedCob3
import Canon.Lemmas.BarNatan.LevelSurface
import Canon.Lemmas.FurtherNotions.AnnularCobordism.CircleRemoval

/-!
# Balls about closed surfaces of revolution

The zero set `‖z‖ ^ 2 = f t` of a smooth function `f` that is positive between two levels of the
solid cylinder, negative outside them, and has no critical point at them, is a sphere.  It bounds a
ball: it is the unit sphere of a window in the inside of the cylinder.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_isWindow_revolution`.
* `ComparisonTheorems.WehrliEmbedded.exists_isWindow_sphere`,
  `ComparisonTheorems.WehrliEmbedded.exists_isWindow_cup_cap`: the round sphere, and the cap over a circle
  on top of the cup under it, are such spheres.
-/

open Set Metric BarNatan FurtherNotions.AnnularCobordism
open scoped ContDiff

namespace ComparisonTheorems.WehrliEmbedded

/-- A closed surface of revolution whose squared radius is positive exactly between two levels is
the unit sphere of a window in the inside of the solid cylinder. -/
theorem exists_isWindow_revolution {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b R : ℝ} (hab : a < b)
    (ha : 2 * (b - a) ≤ a + b) (hb : a + b + 2 * (b - a) ≤ 2) (hR : 1 / 2 ≤ R) (hR1 : R < 1)
    (hfR : ∀ t, f t ≤ R ^ 2) (hpos : ∀ t, a < t → t < b → 0 < f t)
    (hneg : ∀ t, t < a ∨ b < t → f t < 0) (hfa : f a = 0) (hfb : f b = 0) (hda : 0 < deriv f a)
    (hdb : deriv f b < 0) :
    ∃ e, IsWindow (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) e ∧ e '' sphere = {q | ‖q.1‖ ^ 2 = f q.2} := by
  set h : ℝ := (b - a) / 2 with hh
  set m : ℝ := (a + b) / 2 with hm
  have hpos' : 0 < h := by rw [hh]; linarith
  -- the model: an ellipsoid
  let g : ℝ → ℝ := fun t => (1 - ((t - m) / h) ^ 2) / 4
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.sub (((contDiff_id.sub contDiff_const).div_const _).pow 2)).div_const _
  have hgd : ∀ t, HasDerivAt g (-(2 * ((t - m) / h) * (1 / h)) / 4) t := fun t => by
    refine (((((hasDerivAt_id t).sub_const m).div_const h).pow 2).const_sub 1).div_const 4
      |>.congr_deriv ?_
    simp
  obtain ⟨e, he, hes⟩ := exists_ballWindow
  have he' : IsWindow (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) (squeeze h m ∘ place 0 (1 / 2) ∘ e) := by
    refine (he.comp (contDiff_place 0 (1 / 2)) (injective_place 0 (by norm_num))
      (bijective_fderiv_place 0 (by norm_num)) (O' := ball (0 : ℂ) 1 ×ˢ Ioo (-2 : ℝ) 2)
      fun q hq => ⟨?_, hq.2⟩).comp (contDiff_squeeze _ _) (injective_squeeze hpos'.ne' _)
      (bijective_fderiv_squeeze hpos'.ne' _) fun q hq => ⟨hq.1, ?_⟩
    · have := mem_ball_zero_iff.1 hq.1
      rw [place, zero_add, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    · have h1 := hq.2.1
      have h2 := hq.2.2
      constructor <;> simp only [squeeze] <;> nlinarith
  have hes' : (squeeze h m ∘ place 0 (1 / 2) ∘ e) '' sphere = {q | ‖q.1‖ ^ 2 = g q.2} := by
    rw [image_comp, image_comp, hes]
    ext q
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hp : ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 := hp
      show ‖0 + (1 / 2 : ℝ) • p.1‖ ^ 2 = (1 - ((h * p.2 + m - m) / h) ^ 2) / 4
      rw [zero_add, norm_smul, Real.norm_of_nonneg (by norm_num), add_sub_cancel_right,
        mul_div_cancel_left₀ _ hpos'.ne']
      linarith
    · intro hq
      have hq : ‖q.1‖ ^ 2 = (1 - ((q.2 - m) / h) ^ 2) / 4 := hq
      refine ⟨(q.1, (q.2 - m) / h), ⟨((2 : ℝ) • q.1, (q.2 - m) / h), ?_, ?_⟩, ?_⟩
      · show ‖(2 : ℝ) • q.1‖ ^ 2 + _ = 1
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
        linarith
      · refine Prod.ext ?_ rfl
        show 0 + (1 / 2 : ℝ) • (2 : ℝ) • q.1 = q.1
        rw [zero_add, smul_smul]
        norm_num
      · refine Prod.ext rfl ?_
        show h * ((q.2 - m) / h) + m = q.2
        field_simp
        ring
  have hgt : ∀ t, g t = (t - a) * (b - t) / (4 * h ^ 2) := fun t => by
    have h1 : 1 - ((t - m) / h) ^ 2 = (t - a) * (b - t) / h ^ 2 := by
      rw [div_pow, eq_div_iff (by positivity), sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
      rw [hh, hm]
      ring
    show (1 - ((t - m) / h) ^ 2) / 4 = _
    rw [h1, div_div, mul_comm (h ^ 2)]
  have hd : 0 < 4 * h ^ 2 := by positivity
  have hga : (a - m) / h = -1 := by rw [div_eq_iff hpos'.ne', hm, hh]; ring
  have hgb : (b - m) / h = 1 := by rw [div_eq_iff hpos'.ne', hm, hh]; ring
  have hg1 : ∀ t, t < a ∨ b < t → g t < 0 := fun t ht => by
    rw [hgt, div_neg_iff]
    refine Or.inr ⟨?_, hd⟩
    rcases ht with ht | ht <;> nlinarith
  have key := exists_isSupportedFamily_revolution hf hg (a := a) (b := b) (R := R)
    (O := ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) (isOpen_ball.prod isOpen_Ioo)
    (prod_mono (closedBall_subset_ball hR1) (Icc_subset_Ioo (by linarith) (by linarith)))
    (by linarith) (fun t _ => ⟨hfR t, ?_⟩) (fun t ht => ?_) fun t => ?_
  · obtain ⟨Θ, hΘ, hΘf⟩ := key
    obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
    refine ⟨_, he'.comp (hΘ'.contDiff 1) (hΘ'.bijective 1).1 (hΘ'.bijective_fderiv 1)
      (hΘ'.mapsTo 1), ?_⟩
    rw [image_comp, hes', ← hΘf, ← image_comp,
      show Θ' 1 ∘ Θ 1 = id from funext fun q => (hinv 1 q).1, image_id]
  · have := sq_nonneg ((t - m) / h)
    show (1 - ((t - m) / h) ^ 2) / 4 ≤ _
    nlinarith
  · have ht' : t < a ∨ b < t := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      exact ht
    exact ⟨hneg t ht', hg1 t ht'⟩
  · rcases lt_trichotomy t a with h1 | rfl | h1
    · exact Or.inr (Or.inl ⟨hneg t (Or.inl h1), hg1 t (Or.inl h1)⟩)
    · refine Or.inr (Or.inr ⟨hfa, by rw [hgt, sub_self, zero_mul, zero_div], mul_pos hda ?_⟩)
      rw [(hgd t).deriv, hga]
      have : 0 < 1 / h := by positivity
      linarith
    rcases lt_trichotomy t b with h2 | rfl | h2
    · exact Or.inl ⟨hpos t h1 h2, by
        rw [hgt]
        exact div_pos (mul_pos (by linarith) (by linarith)) hd⟩
    · refine Or.inr (Or.inr ⟨hfb, by rw [hgt, sub_self, mul_zero, zero_div],
        mul_pos_of_neg_of_neg hdb ?_⟩)
      rw [(hgd t).deriv, hgb]
      have : 0 < 1 / h := by positivity
      linarith
    · exact Or.inr (Or.inl ⟨hneg t (Or.inr h2), hg1 t (Or.inr h2)⟩)

/-- The round sphere `LevelSurface.surface LevelSurface.sphereProfile` is the unit sphere of a
window in the inside of the solid cylinder. -/
theorem exists_isWindow_sphere :
    ∃ e, IsWindow (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) e ∧
      e '' sphere = LevelSurface.surface LevelSurface.sphereProfile := by
  obtain ⟨e, he, hes⟩ := exists_isWindow_revolution LevelSurface.contDiff_sphereProfile (a := 1 / 4)
    (b := 3 / 4) (R := 1 / 2) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (fun t => by rw [LevelSurface.sphereProfile]; nlinarith [sq_nonneg (t - 1 / 2)])
    (fun t h1 h2 => by rw [LevelSurface.sphereProfile]; nlinarith)
    (fun t h => by rw [LevelSurface.sphereProfile]; rcases h with h | h <;> nlinarith)
    (by norm_num [LevelSurface.sphereProfile]) (by norm_num [LevelSurface.sphereProfile])
    (by rw [LevelSurface.deriv_sphereProfile]; norm_num)
    (by rw [LevelSurface.deriv_sphereProfile]; norm_num)
  refine ⟨e, he, hes.trans ?_⟩
  ext ⟨z, t⟩
  rw [LevelSurface.mem_surface, LevelSurface.sphereProfile]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have h : ‖z‖ ^ 2 = 1 / 16 - (t - 1 / 2) ^ 2 := h
  exact ⟨by nlinarith [norm_nonneg z, sq_nonneg (t - 1 / 2)], by nlinarith [sq_nonneg ‖z‖],
    by nlinarith [sq_nonneg ‖z‖]⟩

/-- The cap over the circle of radius `1 / 2`, on top of the cup under this circle, is the unit
sphere of a window in the inside of the solid cylinder. -/
theorem exists_isWindow_cup_cap :
    ∃ e, IsWindow (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) e ∧ e '' sphere =
      EmbeddedCob3.stack (LevelSurface.surface LevelSurface.capProfile)
        (LevelSurface.surface LevelSurface.cupProfile) := by
  let c : ℝ → ℝ := LevelSurface.capProfile
  have cle : ∀ {t}, t ≤ 1 / 4 → c t = 1 / 4 := LevelSurface.capProfile_of_le
  have cge : ∀ {t}, 3 / 8 ≤ t → c t = 1 / 2 - t := LevelSurface.capProfile_of_ge
  let f : ℝ → ℝ := fun t => c (2 * t - 1) + c (1 - 2 * t) - 1 / 4
  have hlow : ∀ t, t ≤ 1 / 2 → f t = c (1 - 2 * t) := fun t ht => by
    simp only [f, cle (t := 2 * t - 1) (by linarith)]
    ring
  have hup : ∀ t, 1 / 2 ≤ t → f t = c (2 * t - 1) := fun t ht => by
    simp only [f, cle (t := 1 - 2 * t) (by linarith)]
    ring
  have hf : ContDiff ℝ ∞ f := ((LevelSurface.contDiff_capProfile.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).add
      (LevelSurface.contDiff_capProfile.comp
        (contDiff_const.sub (contDiff_const.mul contDiff_id)))).sub contDiff_const
  have hle : ∀ t, f t ≤ 1 / 4 := fun t => by
    rcases le_total t (1 / 2) with h | h
    exacts [(hlow t h).trans_le (LevelSurface.capProfile_le _),
      (hup t h).trans_le (LevelSurface.capProfile_le _)]
  have hneg : ∀ t, t < 1 / 4 ∨ 3 / 4 < t → f t < 0 := by
    rintro t (h | h)
    · rw [hlow t (by linarith), cge (by linarith)]
      linarith
    · rw [hup t (by linarith), cge (by linarith)]
      linarith
  have hda : deriv f (1 / 4) = 2 := by
    have h1 : f =ᶠ[nhds (1 / 4)] fun t => 2 * t - 1 / 2 := by
      filter_upwards [Iio_mem_nhds (show (1 / 4 : ℝ) < 5 / 16 by norm_num)] with t ht
      have ht : t < 5 / 16 := ht
      rw [hlow t (by linarith), cge (by linarith)]
      ring
    rw [h1.deriv_eq]
    simp
  have hdb : deriv f (3 / 4) = -2 := by
    have h1 : f =ᶠ[nhds (3 / 4)] fun t => 3 / 2 - 2 * t := by
      filter_upwards [Ioi_mem_nhds (show (11 / 16 : ℝ) < 3 / 4 by norm_num)] with t ht
      have ht : 11 / 16 < t := ht
      rw [hup t (by linarith), cge (by linarith)]
      ring
    rw [h1.deriv_eq]
    simp
  obtain ⟨e, he, hes⟩ := exists_isWindow_revolution hf (a := 1 / 4) (b := 3 / 4) (R := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (fun t => (hle t).trans (by norm_num)) (fun t h1 h2 => by
      rcases le_total t (1 / 2) with h | h
      · rw [hlow t h]
        exact LevelSurface.capProfile_pos (by linarith)
      · rw [hup t h]
        exact LevelSurface.capProfile_pos (by linarith)) hneg
    (by rw [hlow _ (by norm_num), cge (by norm_num)]; norm_num)
    (by rw [hup _ (by norm_num), cge (by norm_num)]; norm_num)
    (by rw [hda]; norm_num) (by rw [hdb]; norm_num)
  refine ⟨e, he, hes.trans ?_⟩
  ext ⟨z, t⟩
  have hsq := sq_nonneg ‖z‖
  have h1 : ‖z‖ ^ 2 ≤ 1 / 4 → ‖z‖ ≤ 1 := fun h => by nlinarith [norm_nonneg z]
  show ‖z‖ ^ 2 = f t ↔ (z, 2 * t) ∈ LevelSurface.surface LevelSurface.cupProfile ∨
    (z, 2 * t - 1) ∈ LevelSurface.surface c
  rw [LevelSurface.mem_surface, LevelSurface.mem_surface]
  constructor
  · intro h
    have ht : 1 / 4 ≤ t ∧ t ≤ 3 / 4 := by
      by_contra h2
      rw [not_and_or, not_le, not_le] at h2
      linarith [hneg t h2]
    rcases le_total t (1 / 2) with h2 | h2
    · exact Or.inl ⟨⟨h1 (h.trans_le (hle t)), by linarith, by linarith⟩, h.trans (hlow t h2)⟩
    · exact Or.inr ⟨⟨h1 (h.trans_le (hle t)), by linarith, by linarith⟩, h.trans (hup t h2)⟩
  · rintro (⟨⟨-, -, h2⟩, h⟩ | ⟨⟨-, h2, -⟩, h⟩)
    · exact h.trans (hlow t (by linarith)).symm
    · exact h.trans (hup t (by linarith)).symm

end ComparisonTheorems.WehrliEmbedded
