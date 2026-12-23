/-
Straightening a crossing of two strands.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Ring
import Canon.Lemmas.Jordan.StraightCorner
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Straightening a crossing

Two strands that cross each other in a chart become the diameters of a small disc in the directions
of the axes by a homeomorphism of the plane that fixes all points off a disc about the crossing.

## Main results

* `BarNatan.exists_homeomorph_cross`

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Topology Filter Complex Jordan
open scoped Real

namespace BarNatan

open ArcPicture

/-! ### Rays -/

/-- The ray from the origin in the direction with the angle `θ`. -/
private def ray (θ : ℝ) : Set ℂ :=
  {w | ∃ s : ℝ, 0 ≤ s ∧ w = s * Circle.exp θ}

private theorem mem_segment_iff_mem_ray {c z : ℂ} {r θ : ℝ} (hr : 0 < r) (hz : ‖z - c‖ ≤ r) :
    z ∈ segment ℝ c (c + r * Circle.exp θ) ↔ z - c ∈ ray θ := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t * r, mul_nonneg ht.1 hr.le, by simp [mul_assoc]⟩
  · rintro ⟨s, hs, h⟩
    rw [h, norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_of_nonneg hs] at hz
    refine ⟨s / r, ⟨div_nonneg hs hr.le, (div_le_one hr).2 hz⟩, ?_⟩
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [eq_add_of_sub_eq' h]
    simp only [add_sub_cancel_left, real_smul, ofReal_div]
    field_simp

/-- The angles of a direction differ by full turns. -/
private theorem eq_of_exp_eq {s t : ℝ} (h : Circle.exp s = Circle.exp t) (h' : |s - t| < 2 * π) :
    s = t := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
  have h2 : |(n : ℝ)| < 1 := by
    rw [hn, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at h'
    exact lt_of_mul_lt_mul_right (by simpa using h') Real.two_pi_pos.le
  obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  simpa using hn

/-- A point other than the origin is on one ray only. -/
private theorem eq_of_mem_ray {w : ℂ} {s t : ℝ} (hw : w ≠ 0) (hs : w ∈ ray s) (ht : w ∈ ray t)
    (h : |s - t| < 2 * π) : s = t := by
  obtain ⟨x, hx, rfl⟩ := hs
  obtain ⟨y, hy, h'⟩ := ht
  obtain rfl : x = y := by
    simpa [abs_of_nonneg hx, abs_of_nonneg hy] using congrArg norm h'
  exact eq_of_exp_eq (Circle.coe_injective (mul_left_cancel₀ (left_ne_zero_of_mul hw) h')) h

/-- The angles of the half axes. -/
private noncomputable def axis (p : Fin 4) : ℝ := (p : ℕ) * (π / 2)

private theorem strictMono_axis : StrictMono axis := fun p q h =>
  mul_lt_mul_of_pos_right (by exact_mod_cast h) (by positivity)

private theorem axis_lt (p q : Fin 4) : axis p < axis q + 2 * π := by
  have h1 : ((p : ℕ) : ℝ) < 4 := by exact_mod_cast p.2
  have h2 : (0 : ℝ) ≤ (q : ℕ) := by positivity
  simp only [axis]
  nlinarith [Real.pi_pos]

private theorem exp_axis (p : Fin 4) : (Circle.exp (axis p) : ℂ) = I ^ (p : ℕ) := by
  rw [Circle.coe_exp, axis, ofReal_mul, ofReal_natCast, mul_assoc, exp_nat_mul, ofReal_div,
    ofReal_ofNat, exp_pi_div_two_mul_I]

private theorem im_eq_zero_iff {w : ℂ} : w.im = 0 ↔ w ∈ ray (axis 0) ∨ w ∈ ray (axis 2) := by
  constructor
  · intro h
    rcases le_total 0 w.re with h0 | h0
    · exact Or.inl ⟨w.re, h0, by rw [exp_axis]; exact Complex.ext (by simp) (by simp [h])⟩
    · exact Or.inr ⟨-w.re, by linarith, by rw [exp_axis]; exact Complex.ext (by simp) (by simp [h])⟩
  · rintro (⟨s, -, rfl⟩ | ⟨s, -, rfl⟩) <;> rw [exp_axis] <;> simp

private theorem re_eq_zero_iff {w : ℂ} : w.re = 0 ↔ w ∈ ray (axis 1) ∨ w ∈ ray (axis 3) := by
  constructor
  · intro h
    rcases le_total 0 w.im with h0 | h0
    · exact Or.inl ⟨w.im, h0, by rw [exp_axis]; exact Complex.ext (by simp [h]) (by simp)⟩
    · refine Or.inr ⟨-w.im, by linarith, ?_⟩
      rw [exp_axis]
      exact Complex.ext (by simp [h, pow_succ]) (by simp [pow_succ])
  · rintro (⟨s, -, rfl⟩ | ⟨s, -, rfl⟩) <;> rw [exp_axis] <;> simp [pow_succ]

/-- **Turning radii.** Radii in the directions `α` become radii in the directions `β` near their
common end by a homeomorphism of the plane that fixes all points off the disc. -/
private theorem exists_homeomorph_turn_radii {n : ℕ} {α β : Fin n → ℝ} (hα : StrictMono α)
    (hα' : ∀ p q, α p < α q + 2 * π) (hβ : StrictMono β) (hβ' : ∀ p q, β p < β q + 2 * π) (c : ℂ)
    {r : ℝ} (hr : 0 < r) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z, z ∉ ball c r → H z = z) ∧ H c = c ∧ ∀ p w, ‖w‖ ≤ r / 2 →
      (H.symm (c + w) - c ∈ ray (α p) ↔ w ∈ ray (β p)) := by
  let f (p : Fin n) (s : ℝ) : ℂ := c + r * ringPoint (β p) (α p) s
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hdist {p s} (hs : 0 ≤ s) : dist (f p s) c = r * s := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_ringPoint hs, norm_real,
      Real.norm_of_nonneg hr.le]
  have hzero (p) : f p 0 = c := by simp [f, ringPoint]
  have hone (p) : f p 1 = c + r * Circle.exp (α p) := by
    simp only [f, ringPoint, ringAngle_of_ge (by norm_num : (7 / 8 : ℝ) ≤ 1), ofReal_one, one_mul]
  have hf (p) : IsArc (f p '' Icc 0 1) c (f p 1) := by
    have := IsArc.of_Icc one_pos (γ := f p)
      (by have := continuous_ringPoint (β p) (α p); fun_prop) fun s hs t ht hst => ?_
    · rwa [hzero] at this
    · refine mul_left_cancel₀ hr.ne' ?_
      rw [← hdist hs.1, hst, hdist ht.1]
  have hinj {p q s t} (hs : 0 < s) (ht : 0 ≤ t) (h : f p s = f q t) : p = q := by
    obtain rfl : s = t := mul_left_cancel₀ hr.ne' (by rw [← hdist hs.le, h, hdist ht])
    have h1 := eq_of_exp_eq (Circle.coe_injective (mul_left_cancel₀ (by exact_mod_cast hs.ne')
      (mul_left_cancel₀ hr' (add_left_cancel h)))) ?_
    · exact (strictMono_ringAngle hβ hα s).injective h1
    · rw [ringAngle, ringAngle, ← vsub_eq_sub, AffineMap.lineMap_vsub_lineMap, abs_lt]
      refine (convex_Ioo (-(2 * π)) (2 * π)).lineMap_mem ⟨?_, ?_⟩ ⟨?_, ?_⟩ (projIcc _ _ _ _).2
      all_goals rw [vsub_eq_sub]; linarith [hα' p q, hα' q p, hβ' p q, hβ' q p]
  have hball (p) : f p '' Icc 0 1 ⊆ ball c r ∪ {f p 1} := by
    rintro _ ⟨s, hs, rfl⟩
    rcases hs.2.eq_or_lt with rfl | h
    · exact Or.inr rfl
    · exact Or.inl (mem_ball.2 (by rw [hdist hs.1]; exact mul_lt_of_lt_one_right hr h))
  have hinter (p q) (hpq : p ≠ q) : f p '' Icc 0 1 ∩ f q '' Icc 0 1 = {c} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨(hf p).left_mem, (hf q).left_mem⟩)
    rintro _ ⟨⟨s, hs, rfl⟩, t, ht, h⟩
    rcases hs.1.eq_or_lt with rfl | h0
    · exact hzero p
    · exact absurd (hinj h0 ht.1 h.symm) hpq
  obtain ⟨H, hH, hHc, hHf⟩ := exists_homeomorph_radii hr (fun p q h => hinj one_pos zero_le_one h)
    (fun p => (hdist zero_le_one).trans (mul_one r)) hf hball hinter
  refine ⟨H.symm, fun z hz => H.symm_apply_eq.2 (hH z hz).symm, H.symm_apply_eq.2 hHc.symm,
    fun p w hw => ?_⟩
  have h1 : c + w ∈ ball c r := by simpa using hw.trans_lt (half_lt_self hr)
  have h2 : H (c + w) ∈ ball c r := by
    by_contra h
    exact h (by rwa [H.injective (hH _ h)])
  rw [H.symm_symm, ← mem_segment_iff_mem_ray hr (mem_ball_iff_norm.1 h2).le, ← hone, ← hHf,
    H.injective.mem_set_image]
  constructor
  · rintro ⟨s, hs, h⟩
    have h1 : r * s = ‖w‖ := by rw [← hdist hs.1, h, dist_eq_norm, add_sub_cancel_left]
    refine ⟨r * s, mul_nonneg hr.le hs.1, ?_⟩
    rw [← add_right_inj c, ← h]
    simp only [f, ringPoint]
    rw [ringAngle_of_le (by nlinarith), ofReal_mul, mul_assoc]
  · rintro ⟨s, hs, rfl⟩
    have h1 : s ≤ r / 2 := by simpa [abs_of_nonneg hs] using hw
    refine ⟨s / r, ⟨by positivity, (div_le_one hr).2 (by linarith)⟩, ?_⟩
    simp only [f, ringPoint]
    rw [ringAngle_of_le (by rw [div_le_iff₀ hr]; linarith), ofReal_div]
    field_simp

/-! ### The crossing -/

/-- The half axes of a chart are carried to rays near the origin of the chart by a homeomorphism of
the plane that fixes all points off a disc. -/
private theorem exists_homeomorph_rays {c : ℂ} {φ : OpenPartialHomeomorph ℂ ℂ} (hc : c ∈ φ.source)
    (hφ : φ c = 0) {R : ℝ} (hR : 0 < R) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z, z ∉ ball c R → H z = z) ∧ H c = c ∧ ∃ a : Fin 4 → ℝ,
      (∀ p, a p ∈ Ico (a 0) (a 0 + 2 * π)) ∧ Function.Injective a ∧
      ∀ᶠ w in 𝓝 0, H.symm (c + w) ∈ φ.source ∧
        ∀ p, φ (H.symm (c + w)) ∈ ray (axis p) ↔ w ∈ ray (a p) := by
  obtain ⟨ε, hε, hεt⟩ : ∃ ε > 0, closedBall 0 ε ⊆ φ.target :=
    nhds_basis_closedBall.mem_iff.1 (φ.open_target.mem_nhds (hφ ▸ φ.map_source hc))
  have hc0 : φ.symm 0 = c := by rw [← hφ, φ.left_inv hc]
  let u (p : Fin 4) : ℂ := 0 + ε * Circle.exp (axis p)
  have hu (p : Fin 4) : ‖u p‖ = ε := by
    simp only [u]
    rw [zero_add, norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_of_nonneg hε.le]
  have hseg (p : Fin 4) : segment ℝ 0 (u p) ⊆ closedBall 0 ε :=
    (convex_closedBall 0 ε).segment_subset (mem_closedBall_self hε.le)
      (mem_closedBall_zero_iff.2 (hu p).le)
  have hne (p : Fin 4) : 0 ≠ u p := fun h => hε.ne (by rw [← hu p, ← h, norm_zero])
  have hA (p : Fin 4) : IsArc (φ.symm '' segment ℝ 0 (u p)) c (φ.symm (u p)) := by
    have := (isArc_segment (hne p)).image (f := φ.symm)
      (φ.continuousOn_symm.mono ((hseg p).trans hεt)) (φ.symm.injOn.mono ((hseg p).trans hεt))
    rwa [hc0] at this
  have hray {w : ℂ} (hw : w ∈ closedBall 0 ε) (p : Fin 4) :
      w ∈ segment ℝ 0 (u p) ↔ w ∈ ray (axis p) := by
    rw [mem_segment_iff_mem_ray hε (by simpa using hw), sub_zero]
  have hmem {z : ℂ} (hz : z ∈ φ.source) (hzε : φ z ∈ closedBall 0 ε) (p : Fin 4) :
      z ∈ φ.symm '' segment ℝ 0 (u p) ↔ φ z ∈ ray (axis p) := by
    rw [← hray hzε]
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ (φ.right_inv (hεt (hseg p hy))).symm ▸ hy,
      fun h => ⟨φ z, h, φ.left_inv hz⟩⟩
  have hx (p : Fin 4) : 0 < dist (φ.symm (u p)) c := dist_pos.2 fun h => hne p (φ.symm.injOn
    (hεt (hseg p (left_mem_segment ℝ _ _))) (hεt (hseg p (right_mem_segment ℝ _ _)))
    (hc0.trans h.symm))
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, r < R ∧ ∀ p, r < dist (φ.symm (u p)) c := by
    filter_upwards [Ioo_mem_nhdsGT hR, eventually_all.2 fun p => Ioo_mem_nhdsGT (hx p)] with r h h'
    exact ⟨h.2, fun p => (h' p).2⟩
  obtain ⟨r, ⟨hrR, hrx⟩, hr : 0 < r⟩ := (hr.and self_mem_nhdsWithin).exists
  obtain ⟨H, hH, hHc, v, hv, hvr⟩ := exists_homeomorph_legs hr hA hrx fun i j hij z hi hj _ => by
    obtain ⟨x, hx, rfl⟩ := hi
    obtain ⟨y, hy, h⟩ := hj
    obtain rfl := φ.symm.injOn (hεt (hseg j hy)) (hεt (hseg i hx)) h
    by_contra h0
    refine hij (strictMono_axis.injective (eq_of_mem_ray (by rintro rfl; exact h0 hc0)
      ((hray (hseg i hx) i).1 hx) ((hray (hseg i hx) j).1 hy) (abs_lt.2 ⟨?_, ?_⟩)))
    all_goals linarith [axis_lt i j, axis_lt j i]
  have hva (p : Fin 4) (t : ℝ) : ∃ θ ∈ Ico t (t + 2 * π), v p = c + r * Circle.exp θ := by
    obtain ⟨θ, hθ, h⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos (arg (v p - c)) t
    refine ⟨θ, hθ, ?_⟩
    rw [← h, Circle.coe_exp, ← (hvr p).1, dist_eq_norm, norm_mul_exp_arg_mul_I, add_sub_cancel]
  obtain ⟨t, -, ht⟩ := hva 0 0
  choose a ha hav using fun p => hva p t
  obtain rfl : a 0 = t := eq_of_exp_eq (Circle.coe_injective (mul_left_cancel₀
    (by exact_mod_cast hr.ne') (add_left_cancel ((hav 0).symm.trans ht))))
    (abs_lt.2 ⟨by linarith [(ha 0).1, Real.two_pi_pos], by linarith [(ha 0).2]⟩)
  have hlim : Tendsto (fun w => H.symm (c + w)) (𝓝 0) (𝓝 c) :=
    Continuous.tendsto' (by fun_prop) 0 c (by rw [add_zero, H.symm_apply_eq.2 hHc.symm])
  refine ⟨H, fun z hz => hH z fun h => hz (ball_subset_ball hrR.le h), hHc, a, ha,
    fun p q h => hv (by rw [hav, hav, h]), ?_⟩
  have hε' : φ ⁻¹' closedBall 0 ε ∈ 𝓝 c :=
    φ.continuousAt hc (by rw [hφ]; exact closedBall_mem_nhds 0 hε)
  filter_upwards [hlim (φ.open_source.mem_nhds hc), hlim hε', closedBall_mem_nhds 0 hr,
    eventually_all.2 fun p => hlim.eventually (hvr p).2] with w h1 h2 h3 h4
  refine ⟨h1, fun p => ?_⟩
  rw [← hmem h1 h2, h4, H.apply_symm_apply, hav, mem_segment_iff_mem_ray hr (by simpa using h3),
    add_sub_cancel_left]

/-- The two strands of a crossing separate each other. -/
private theorem not_between {c : ℂ} {φ : OpenPartialHomeomorph ℂ ℂ} {H : ℂ ≃ₜ ℂ} {a : Fin 4 → ℝ}
    (ha : ∀ p, a p ∈ Ico (a 0) (a 0 + 2 * π))
    (h : ∀ᶠ w in 𝓝 0, H.symm (c + w) ∈ φ.source ∧
      ∀ p, φ (H.symm (c + w)) ∈ ray (axis p) ↔ w ∈ ray (a p)) {l u : ℝ} (hl : a 0 ≤ l)
    (hu : u ≤ a 0 + 2 * π) (h2 : a 2 ∉ Ioo l u) (h1 : a 1 ∈ Ioo l u) : a 3 ∉ Ioo l u := by
  intro h3
  obtain ⟨ρ, hρ, h⟩ := nhds_basis_closedBall.eventually_iff.1 h
  have hw (θ : ℝ) : (ρ * Circle.exp θ : ℂ) ∈ closedBall 0 ρ := by simp [abs_of_pos hρ]
  have hray (θ : ℝ) : (ρ * Circle.exp θ : ℂ) ∈ ray θ := ⟨ρ, hρ.le, rfl⟩
  have hf : Continuous fun θ : ℝ => (φ (H.symm (c + ρ * Circle.exp θ))).im :=
    continuous_im.comp (φ.continuousOn.comp_continuous (H.symm.continuous.comp (by fun_prop))
      fun θ => (h (hw θ)).1)
  have h₁ : 0 ≤ (φ (H.symm (c + ρ * Circle.exp (a 1)))).im := by
    obtain ⟨s, hs, h'⟩ := ((h (hw (a 1))).2 1).2 (hray _)
    rw [h', exp_axis]
    simpa using hs
  have h₃ : (φ (H.symm (c + ρ * Circle.exp (a 3)))).im ≤ 0 := by
    obtain ⟨s, hs, h'⟩ := ((h (hw (a 3))).2 3).2 (hray _)
    rw [h', exp_axis]
    simpa [pow_succ] using hs
  obtain ⟨θ, hθ, h0⟩ := isPreconnected_Ioo.intermediate_value h3 h1 hf.continuousOn ⟨h₃, h₁⟩
  have hθ' (p : Fin 4) (hp : (ρ * Circle.exp θ : ℂ) ∈ ray (a p)) : θ = a p :=
    eq_of_mem_ray (mul_ne_zero (by exact_mod_cast hρ.ne') (Circle.coe_ne_zero _)) (hray θ) hp
      (abs_lt.2 ⟨by linarith [hθ.1, (ha p).2], by linarith [hθ.2, (ha p).1]⟩)
  rcases im_eq_zero_iff.1 h0 with h' | h'
  · exact hl.not_gt (hθ' 0 (((h (hw θ)).2 0).1 h') ▸ hθ.1)
  · exact h2 (hθ' 2 (((h (hw θ)).2 2).1 h') ▸ hθ)

/-- **Straightening a crossing.** Let two strands be the axes in a chart. A homeomorphism of the
plane that fixes all points off a disc makes them parallel to the axes near their crossing. -/
theorem exists_homeomorph_cross {S O : Set ℂ} {c : ℂ} {φ : OpenPartialHomeomorph ℂ ℂ}
    (hc : c ∈ φ.source) (hφ : φ c = 0)
    (hSO : ∀ z ∈ φ.source, (z ∈ S ↔ (φ z).im = 0 ∨ (φ z).re = 0) ∧ (z ∈ O ↔ (φ z).im = 0))
    {R : ℝ} (hR : 0 < R) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z, z ∉ ball c R → H z = z) ∧ H c = c ∧ ∀ᶠ w in 𝓝 0,
      (H.symm (c + w) ∈ S ↔ w.im = 0 ∨ w.re = 0) ∧ (H.symm (c + w) ∈ O ↔ w.im = 0) := by
  obtain ⟨H, hH, hHc, a, ha, hinj, h⟩ := exists_homeomorph_rays hc hφ hR
  obtain ⟨b, hb, hb', hb0, hb2, h13⟩ : ∃ b : Fin 4 → ℝ, StrictMono b ∧
      (∀ p, b p ∈ Ico (a 0) (a 0 + 2 * π)) ∧ b 0 = a 0 ∧ b 2 = a 2 ∧
      (b 1 = a 1 ∧ b 3 = a 3 ∨ b 1 = a 3 ∧ b 3 = a 1) := by
    have h0 (p : Fin 4) (hp : p ≠ 0) : a 0 < a p := (ha p).1.lt_of_ne (hinj.ne hp.symm)
    rcases (hinj.ne (by decide : (1 : Fin 4) ≠ 2)).lt_or_gt with h12 | h12
    · have h3 := not_between ha h le_rfl (ha 2).2.le (fun h => h.2.false) ⟨h0 1 (by decide), h12⟩
      have h23 : a 2 < a 3 := (not_lt.1 fun h => h3 ⟨h0 3 (by decide), h⟩).lt_of_ne
        (hinj.ne (by decide))
      refine ⟨a, Fin.strictMono_iff_lt_succ.2 fun i => ?_, ha, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      fin_cases i
      exacts [h0 1 (by decide), h12, h23]
    · have h3 := not_between ha h (ha 2).1 le_rfl (fun h => h.1.false) ⟨h12, (ha 1).2⟩
      have h32 : a 3 < a 2 := (not_lt.1 fun h => h3 ⟨h, (ha 3).2⟩).lt_of_ne
        (hinj.ne (by decide))
      refine ⟨![a 0, a 3, a 2, a 1], Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun p => ?_, rfl,
        rfl, Or.inr ⟨rfl, rfl⟩⟩
      · fin_cases i
        exacts [h0 3 (by decide), h32, h12]
      · fin_cases p
        exacts [ha 0, ha 3, ha 2, ha 1]
  obtain ⟨K, hK, hKc, hKb⟩ := exists_homeomorph_turn_radii hb
    (fun p q => by linarith [(hb' p).2, (hb' q).1]) strictMono_axis axis_lt c hR
  refine ⟨H.trans K, fun z hz => ?_, ?_, ?_⟩
  · rw [Homeomorph.trans_apply, hH z hz, hK z hz]
  · rw [Homeomorph.trans_apply, hHc, hKc]
  · have hlim : Tendsto (fun w => K.symm (c + w) - c) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0
        (by rw [add_zero, K.symm_apply_eq.2 hKc.symm, sub_self])
    filter_upwards [hlim.eventually h, closedBall_mem_nhds 0 (half_pos hR)] with w h1 h2
    rw [add_sub_cancel] at h1
    have hK (p : Fin 4) := hKb p w (mem_closedBall_zero_iff.1 h2)
    rw [Homeomorph.symm_trans_apply, (hSO _ h1.1).1, (hSO _ h1.1).2, im_eq_zero_iff, re_eq_zero_iff,
      im_eq_zero_iff, re_eq_zero_iff]
    simp only [h1.2, ← hK, hb0, hb2, and_true]
    rcases h13 with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> rw [h1, h3]
    exact or_congr_right or_comm

end BarNatan
