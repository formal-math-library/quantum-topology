/-
Homeomorphisms of the pair of pants with any values on the three circles.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.CircleReparam
import Canon.Surface.PlanarModel

/-!
# Changing the parameters of the circles of the pair of pants

For increasing lifts of homeomorphisms of the three circles of the standard pair of pants fixing
the lowest points, a homeomorphism of the plane acts through them on the circles, keeps the pair
of pants and fixes the standard seams pointwise.

## Main results

* `BordismPresentation.GenusZero.exists_pants_reparam`.
-/

open Set Metric Surface

noncomputable section

namespace BordismPresentation.GenusZero

/-- The point of the circle of radius `r` about `a` which is `x` turns after the lowest one. -/
def circlePoint (a : ℂ) (r x : ℝ) : ℂ :=
  a + Complex.exp ((2 * Real.pi * x - Real.pi / 2 : ℝ) * Complex.I) * (r : ℂ)

/-- The point at parameter `0` is the lowest one. -/
theorem circlePoint_zero (a : ℂ) (r : ℝ) : circlePoint a r 0 = a - r * Complex.I := by
  have : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [circlePoint, mul_zero, zero_sub, this]
  ring

/-- The points lie on the circle. -/
theorem norm_circlePoint_sub (a : ℂ) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    ‖circlePoint a r x - a‖ = r := by
  rw [circlePoint, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hr]

/-- The points of the standard seams lie below the holes and inside a sector at the lowest point
of the outer circle. -/
theorem im_le_of_mem_standardSeams {s : Set ℂ} (hs : s ∈ Planar.standardSeams) {z : ℂ}
    (hz : z ∈ s) : z.im ≤ -(1 / 2) ∧ (9 / 5 ≤ ‖z‖ → ‖z‖ ^ 2 / 2 ≤ -z.im) := by
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rcases hs with rfl | rfl | rfl <;> rw [segment_eq_image] at hz <;>
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz <;>
    simp [Planar.leftPoint, Planar.rightPoint, Planar.outerPoint] at hsq ⊢ <;>
    (refine ⟨by nlinarith, fun h => ?_⟩; rw [hsq])
  all_goals
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 5) h 2
    rw [hsq] at h2
    nlinarith

/-- A map which moves only points of a band about a circle and keeps the distance to its centre
leaves every point on the same side of a circle far from the band, and of a concentric one. -/
theorem side_eq {T : ℂ → ℂ} {c : ℂ} {r ε : ℝ} (hn : ∀ w, ‖T w - c‖ = ‖w - c‖)
    (hfix : ∀ w, ε ≤ |‖w - c‖ - r| → T w = w) {c' : ℂ} {r' : ℝ}
    (h : c' = c ∨ ‖c - c'‖ + (r + ε) < r' ∨ r' + (r + ε) < ‖c - c'‖ ∨ r' + ‖c - c'‖ < r - ε)
    (w : ℂ) : (‖T w - c'‖ < r' ↔ ‖w - c'‖ < r') ∧ (‖T w - c'‖ ≤ r' ↔ ‖w - c'‖ ≤ r') := by
  rcases h with rfl | h
  · simp [hn]
  by_cases hw : ε ≤ |‖w - c‖ - r|
  · simp [hfix w hw]
  rw [not_le, abs_lt] at hw
  have key : ∀ z : ℂ, ‖z - c‖ = ‖w - c‖ →
      ‖z - c'‖ ≤ ‖w - c‖ + ‖c - c'‖ ∧ ‖c - c'‖ - ‖w - c‖ ≤ ‖z - c'‖ ∧
        ‖w - c‖ - ‖c - c'‖ ≤ ‖z - c'‖ := fun z hz => by
    have h1 := norm_sub_le_norm_sub_add_norm_sub z c c'
    have h2 := norm_sub_le_norm_sub_add_norm_sub c z c'
    have h3 := norm_sub_le_norm_sub_add_norm_sub z c' c
    rw [norm_sub_rev c z] at h2
    rw [norm_sub_rev c' c] at h3
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨a1, a2, a3⟩ := key w rfl
  obtain ⟨b1, b2, b3⟩ := key (T w) (hn w)
  rcases h with h | h | h
  · exact ⟨iff_of_true (by linarith) (by linarith), iff_of_true (by linarith) (by linarith)⟩
  · exact ⟨iff_of_false (by linarith) (by linarith), iff_of_false (by linarith) (by linarith)⟩
  · exact ⟨iff_of_false (by linarith) (by linarith), iff_of_false (by linarith) (by linarith)⟩

/-- Reparametrising one hole of the standard pair of pants. -/
theorem exists_hole_reparam {c : ℂ} (hc : c = -1 ∨ c = 1) (G : CircleLift) :
    ∃ R : ℂ ≃ₜ ℂ, (∀ w, IsOrientationPreservingAt R w) ∧
      (∀ w, 1 / 5 ≤ |‖w - c‖ - 1 / 2| → R w = w) ∧ (∀ w, ‖R w - c‖ = ‖w - c‖) ∧
      (∀ w, w.im ≤ -(1 / 2) → R w = w) ∧
      ∀ x, R (circlePoint c (1 / 2) x) = circlePoint c (1 / 2) (G.toFun x) := by
  have hB : Continuous fun ρ : ℝ => 1 / 2 / max ρ (1 / 4) :=
    continuous_const.div (by fun_prop) fun ρ =>
      (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 4)).ne'
  obtain ⟨R, h1, h2, h3, h4, h5⟩ := exists_circle_reparam c G hB (r := 1 / 2) (ε := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨R, h1, h3, h2, fun w hw => h4 w ?_, h5⟩
  have him : (w - c).im = w.im := by rcases hc with rfl | rfl <;> simp
  rw [him]
  have hn : 1 / 2 ≤ ‖w - c‖ := by
    have := Complex.abs_im_le_norm (w - c)
    rw [him, abs_of_nonpos (by linarith)] at this
    linarith
  rw [max_eq_left (by linarith : (1 / 4 : ℝ) ≤ ‖w - c‖)]
  have hq : 1 / 2 / ‖w - c‖ ≤ 1 := (div_le_one (by linarith)).2 hn
  rw [min_eq_right hq, max_eq_right (by positivity), mul_div_cancel₀ _ (by linarith)]
  linarith

/-- **Reparametrising the three circles of the standard pair of pants**, without moving the points
below the holes which lie in a sector at the lowest point of the outer circle. -/
theorem exists_pants_reparam_of_im_le (G₀ Gl Gr : CircleLift) :
    ∃ R : ℂ ≃ₜ ℂ, (∀ w, IsOrientationPreservingAt R w) ∧
      (∀ w, R w ∈ Planar.holedDisc 2 Planar.pantsHoles ↔
        w ∈ Planar.holedDisc 2 Planar.pantsHoles) ∧
      (∀ w, R w ∈ Planar.openHoledDisc 2 Planar.pantsHoles ↔
        w ∈ Planar.openHoledDisc 2 Planar.pantsHoles) ∧
      (∀ C ∈ Planar.circles 2 Planar.pantsHoles, R '' C = C) ∧
      (∀ z : ℂ, z.im ≤ -(1 / 2) → (9 / 5 ≤ ‖z‖ → ‖z‖ ^ 2 / 2 ≤ -z.im) → R z = z) ∧
      (∀ x, R (circlePoint 0 2 x) = circlePoint 0 2 (G₀.toFun x)) ∧
      (∀ x, R (circlePoint (-1) (1 / 2) x) = circlePoint (-1) (1 / 2) (Gl.toFun x)) ∧
      ∀ x, R (circlePoint 1 (1 / 2) x) = circlePoint 1 (1 / 2) (Gr.toFun x) := by
  obtain ⟨A, hA1, hA2, hA3, hA4, hA5⟩ := exists_hole_reparam (.inl rfl) Gl
  obtain ⟨B, hB1, hB2, hB3, hB4, hB5⟩ := exists_hole_reparam (.inr rfl) Gr
  obtain ⟨O, hO1, hO2, hO3, hO4, hO5⟩ := exists_circle_reparam 0 G₀
    (B := fun ρ => ρ / 2) (by fun_prop) (r := 2) (ε := 1 / 5) (by norm_num) (by norm_num)
    (by norm_num)
  simp only [sub_zero] at hO2 hO3 hO4
  have htri : ∀ z : ℂ, 2 ≤ ‖z - -1‖ + ‖z - 1‖ ∧ ‖z‖ ≤ ‖z - -1‖ + 1 ∧ ‖z‖ ≤ ‖z - 1‖ + 1 := by
    intro z
    refine ⟨?_, ?_, ?_⟩
    · have h := norm_sub_le (z - -1) (z - 1)
      rw [show z - -1 - (z - 1) = (2 : ℂ) by ring, Complex.norm_ofNat] at h
      exact h
    · simpa [sub_eq_add_neg] using norm_add_le (z - -1) (-1)
    · simpa [sub_eq_add_neg] using norm_add_le (z - 1) 1
  have hO2' : ∀ w, ‖O w - 0‖ = ‖w - 0‖ := by simpa using hO2
  have hO3' : ∀ w, 1 / 5 ≤ |‖w - 0‖ - 2| → O w = w := by simpa using hO3
  -- each map keeps the side of each of the three circles
  have hside : ∀ c r, (c = 0 ∧ r = 2) ∨ (c = -1 ∧ r = 1 / 2) ∨ (c = 1 ∧ r = (1 / 2 : ℝ)) →
      ∀ w, (‖(A.trans B).trans O w - c‖ < r ↔ ‖w - c‖ < r) ∧
        (‖(A.trans B).trans O w - c‖ ≤ r ↔ ‖w - c‖ ≤ r) := by
    intro c r hcr w
    simp only [Homeomorph.trans_apply]
    obtain ⟨h1, h1'⟩ := side_eq hA3 hA2 (c' := c) (r' := r)
      (by rcases hcr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num) w
    obtain ⟨h2, h2'⟩ := side_eq hB3 hB2 (c' := c) (r' := r)
      (by rcases hcr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num) (A w)
    obtain ⟨h3, h3'⟩ := side_eq hO2' hO3' (c' := c) (r' := r)
      (by rcases hcr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num) (B (A w))
    exact ⟨h3.trans (h2.trans h1), h3'.trans (h2'.trans h1')⟩
  -- the other two maps fix each circle pointwise
  have hL : ∀ z, ‖z - -1‖ = 1 / 2 → O z = z ∧ B z = z := fun z hz => by
    obtain ⟨e1, e2, -⟩ := htri z
    rw [hz] at e1 e2
    exact ⟨hO3 z (by rw [abs_of_nonpos (by linarith)]; linarith),
      hB2 z (by rw [abs_of_nonneg (by linarith)]; linarith)⟩
  have hR : ∀ z, ‖z - 1‖ = 1 / 2 → O z = z ∧ A z = z := fun z hz => by
    obtain ⟨e1, -, e3⟩ := htri z
    rw [hz] at e1 e3
    exact ⟨hO3 z (by rw [abs_of_nonpos (by linarith)]; linarith),
      hA2 z (by rw [abs_of_nonneg (by linarith)]; linarith)⟩
  have hC : ∀ z, ‖z‖ = 2 → A z = z ∧ B z = z := fun z hz => by
    obtain ⟨-, e2, e3⟩ := htri z
    rw [hz] at e2 e3
    exact ⟨hA2 z (by rw [abs_of_nonneg (by linarith)]; linarith),
      hB2 z (by rw [abs_of_nonneg (by linarith)]; linarith)⟩
  refine ⟨(A.trans B).trans O, fun w => (hO1 _).comp ((hB1 _).comp (hA1 w)), fun w => ?_,
    fun w => ?_, ?_, fun z him hout => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have e0 := (hside 0 2 (.inl ⟨rfl, rfl⟩) w).2
    have el := (hside _ _ (.inr (.inl ⟨rfl, rfl⟩)) w).1
    have er := (hside _ _ (.inr (.inr ⟨rfl, rfl⟩)) w).1
    simp only [Planar.holedDisc, Planar.pantsHoles, mem_sdiff, mem_closedBall, mem_ball,
      dist_eq_norm, mem_iUnion, exists_prop, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, e0, el, er]
  · have e0 := (hside 0 2 (.inl ⟨rfl, rfl⟩) w).1
    have el := (hside _ _ (.inr (.inl ⟨rfl, rfl⟩)) w).2
    have er := (hside _ _ (.inr (.inr ⟨rfl, rfl⟩)) w).2
    simp only [Planar.openHoledDisc, Planar.pantsHoles, mem_sdiff, mem_closedBall, mem_ball,
      dist_eq_norm, mem_iUnion, exists_prop, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, e0, el, er]
  · simp only [Planar.circles, Planar.pantsHoles, Finset.coe_insert, Finset.coe_singleton,
      image_insert_eq, image_singleton, mem_insert_iff, mem_singleton_iff]
    intro C hC
    obtain ⟨c, r, hcr, rfl⟩ : ∃ c r, ((c = 0 ∧ r = 2) ∨ (c = -1 ∧ r = 1 / 2) ∨
        (c = 1 ∧ r = (1 / 2 : ℝ))) ∧ C = sphere c r := by
      rcases hC with rfl | rfl | rfl
      exacts [⟨0, 2, .inl ⟨rfl, rfl⟩, rfl⟩, ⟨_, _, .inr (.inl ⟨rfl, rfl⟩), rfl⟩,
        ⟨_, _, .inr (.inr ⟨rfl, rfl⟩), rfl⟩]
    have key : ∀ w, ‖(A.trans B).trans O w - c‖ = r ↔ ‖w - c‖ = r := fun w => by
      obtain ⟨e, e'⟩ := hside c r hcr w
      rw [eq_iff_le_not_lt, eq_iff_le_not_lt, e, e']
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_sphere, dist_eq_norm] at hw ⊢
      exact (key w).2 hw
    · intro hz
      rw [mem_sphere, dist_eq_norm] at hz
      refine ⟨((A.trans B).trans O).symm z, ?_, Homeomorph.apply_symm_apply _ z⟩
      rw [mem_sphere, dist_eq_norm]
      exact (key _).1 (by rwa [Homeomorph.apply_symm_apply])
  · simp only [Homeomorph.trans_apply, hA4 z him, hB4 z him]
    rcases lt_or_ge ‖z‖ (9 / 5) with h | h
    · exact hO3 z (by rw [abs_of_nonpos (by linarith)]; linarith)
    · refine hO4 z ?_
      have h' := hout h
      rcases le_total (‖z‖ / 2) 1 with h1 | h1
      · rw [min_eq_right h1, max_eq_right (by positivity)]
        nlinarith
      · rw [min_eq_left h1, max_eq_right zero_le_one]
        nlinarith
  · have h := norm_circlePoint_sub 0 (by norm_num : (0 : ℝ) ≤ 2) x
    rw [sub_zero] at h
    simp only [Homeomorph.trans_apply, (hC _ h).1, (hC _ h).2]
    exact hO5 x
  · have h := norm_circlePoint_sub (-1) (by norm_num : (0 : ℝ) ≤ 1 / 2) (Gl.toFun x)
    simp only [Homeomorph.trans_apply, hA5, (hL _ h).2, (hL _ h).1]
  · have h := norm_circlePoint_sub 1 (by norm_num : (0 : ℝ) ≤ 1 / 2) x
    have h' := norm_circlePoint_sub 1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (Gr.toFun x)
    simp only [Homeomorph.trans_apply, (hR _ h).2, hB5, (hR _ h').1]

/-- **Reparametrising the three circles of the standard pair of pants** keeps the standard seams. -/
theorem exists_pants_reparam (G₀ Gl Gr : CircleLift) :
    ∃ R : ℂ ≃ₜ ℂ, (∀ w, IsOrientationPreservingAt R w) ∧
      (∀ w, R w ∈ Planar.holedDisc 2 Planar.pantsHoles ↔
        w ∈ Planar.holedDisc 2 Planar.pantsHoles) ∧
      (∀ w, R w ∈ Planar.openHoledDisc 2 Planar.pantsHoles ↔
        w ∈ Planar.openHoledDisc 2 Planar.pantsHoles) ∧
      (∀ C ∈ Planar.circles 2 Planar.pantsHoles, R '' C = C) ∧
      (∀ s ∈ Planar.standardSeams, ∀ z ∈ s, R z = z) ∧
      (∀ x, R (circlePoint 0 2 x) = circlePoint 0 2 (G₀.toFun x)) ∧
      (∀ x, R (circlePoint (-1) (1 / 2) x) = circlePoint (-1) (1 / 2) (Gl.toFun x)) ∧
      ∀ x, R (circlePoint 1 (1 / 2) x) = circlePoint 1 (1 / 2) (Gr.toFun x) := by
  obtain ⟨R, h1, h2, h3, h4, h5, h6⟩ := exists_pants_reparam_of_im_le G₀ Gl Gr
  exact ⟨R, h1, h2, h3, h4, fun s hs z hz => h5 z (im_le_of_mem_standardSeams hs hz).1
    (im_le_of_mem_standardSeams hs hz).2, h6⟩

end BordismPresentation.GenusZero
