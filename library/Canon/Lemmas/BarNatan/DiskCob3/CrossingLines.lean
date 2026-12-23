/-
Coordinates of the plane in which a smoothing of a crossing is a pair of lines.
-/
import Canon.Lemmas.BarNatan.DiskCob3.CrossingPicture
import Canon.Lemmas.Jordan.DiscMove
import Canon.Lemmas.StatementNotions.StateSurface.LineMaps

/-!
# A smoothing of a crossing as a pair of lines

## Main results

* `BarNatan.DiskCob3.exists_homeomorph_crossingFun`: the coordinates.
* `BarNatan.DiskCob3.exists_hole`: a strand and a circle beside it run through a common disc as the
  two arcs of a smoothing of a crossing.
-/

open Set Metric
open Real (smoothTransition)

namespace BarNatan.DiskCob3

/-- There are coordinates of the plane in which the smoothing `crossingFun 1 = 0` of a crossing is
the pair of the lines `re = 1` and `re = -1`. -/
theorem exists_homeomorph_crossingFun : ∃ Φ : ℂ ≃ₜ ℂ, (∀ w, Φ (-w) = -Φ w) ∧
    (∀ w, (Φ w).im = w.im) ∧ ∀ w, crossingFun 1 w = 0 ↔ |(Φ w).re| = 1 := by
  let β : ℝ → ℝ := fun s => smoothTransition (1 - 2 * s)
  have hβ : Continuous β := smoothTransition.continuous.comp (by fun_prop)
  have hβ' : ∀ {s t : ℝ}, s ≤ t → β t ≤ β s := fun h => smoothTransition.monotone (by linarith)
  let n : ℝ → ℝ := fun y => y ^ 2 + β (y ^ 2)
  have hn : ∀ y, 0 < n y := fun y => by
    rcases eq_or_ne y 0 with rfl | h
    · simp only [n, β]
      rw [smoothTransition.one_of_one_le (by norm_num)]
      norm_num
    · exact add_pos_of_pos_of_nonneg (by positivity) (smoothTransition.nonneg _)
  let q : ℝ → ℝ → ℝ := fun y x => x ^ 2 + β (y ^ 2) - β (x ^ 2 + y ^ 2)
  have hq0 : ∀ y, q y 0 = 0 := fun y => by simp [q]
  have hq : ∀ {y x x'}, 0 ≤ x → x < x' → q y x < q y x' := fun {y x x'} h h' => by
    have h1 : x ^ 2 < x' ^ 2 := pow_lt_pow_left₀ h' h two_ne_zero
    have h2 := hβ' (add_le_add_left h1.le (y ^ 2))
    simp only [q]
    linarith
  have hq' : ∀ {y x x'}, 0 ≤ x → x ≤ x' → q y x ≤ q y x' := fun h h' =>
    h'.eq_or_lt.elim (fun h' => h' ▸ le_rfl) fun h' => (hq h h').le
  let f : ℝ → ℝ → ℝ := fun y x => (q y (max x 0) - q y (max (-x) 0)) / n y
  have hf : Continuous fun p : ℝ × ℝ => f p.1 p.2 := by
    refine Continuous.div ?_ ?_ fun p => (hn p.1).ne' <;> fun_prop
  have hodd : ∀ y x, f y (-x) = -f y x := fun y x => by
    simp only [f, neg_neg]
    ring
  have hpos : ∀ {y x}, 0 ≤ x → f y x = q y x / n y := fun h => by
    simp only [f, max_eq_left h, max_eq_right (neg_nonpos.2 h), hq0, sub_zero]
  have hm : ∀ y, StrictMono (f y) := fun y x x' h => by
    refine div_lt_div_of_pos_right ?_ (hn y)
    rcases lt_or_ge 0 x' with h1 | h1
    · have h2 : q y (max x 0) < q y (max x' 0) := hq (le_max_right _ _)
        (max_lt (h.trans_le (le_max_left _ _)) (lt_max_of_lt_left h1))
      have h3 : q y (max (-x') 0) ≤ q y (max (-x) 0) := hq' (le_max_right _ _)
        (max_le_max_right _ (neg_le_neg h.le))
      linarith
    · have h2 : q y (max (-x') 0) < q y (max (-x) 0) := hq (le_max_right _ _)
        (max_lt (lt_max_of_lt_left (neg_lt_neg h)) (lt_max_of_lt_left (by linarith)))
      have h3 : q y (max x 0) ≤ q y (max x' 0) := hq' (le_max_right _ _)
        (max_le_max_right _ h.le)
      linarith
  have hs : ∀ y, Function.Surjective (f y) := fun y t => by
    set X := |t| * n y + 1
    have h0 : 0 ≤ |t| * n y := mul_nonneg (abs_nonneg t) (hn y).le
    have h1 : |t| ≤ f y X := by
      rw [hpos (by linarith), le_div_iff₀ (hn y)]
      have h2 := hβ' (le_add_of_nonneg_left (sq_nonneg X) : y ^ 2 ≤ X ^ 2 + y ^ 2)
      simp only [q]
      nlinarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -X ≤ X by linarith)
      (hf.comp (Continuous.prodMk_right y)).continuousOn (show t ∈ Icc (f y (-X)) (f y X) from
        ⟨by linarith [hodd y X, neg_abs_le t], by linarith [le_abs_self t]⟩)
    exact ⟨x, hx⟩
  obtain ⟨h, hh⟩ := StatementNotions.StateSurfaceGuts.exists_homeomorph_of_strictMono hf hm hs
  let e : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph.trans (Homeomorph.prodComm ℝ ℝ)
  have key : ∀ w, (e.trans (h.trans e.symm)) w = ⟨f w.im w.re, w.im⟩ := fun w => by
    change e.symm (h (e w)) = _
    rw [hh]
    rfl
  refine ⟨e.trans (h.trans e.symm), fun w => ?_, fun w => by rw [key], fun w => ?_⟩
  · rw [key, key]
    refine Complex.ext ?_ rfl
    have h1 : ∀ x, f (-w.im) x = f w.im x := fun x => by simp only [f, q, n, neg_sq]
    exact (h1 _).trans (hodd _ _)
  · rw [key, crossingFun_eq, one_mul]
    have h1 : ∀ y x, |f y x| = q y x / n y := fun y x => by
      rcases le_total 0 x with h | h
      · have h2 : 0 ≤ q y x := hq0 y ▸ hq' le_rfl h
        rw [hpos h, abs_of_nonneg (div_nonneg h2 (hn y).le)]
      · have h2 : 0 ≤ q y (-x) := hq0 y ▸ hq' le_rfl (neg_nonneg.2 h)
        rw [← abs_neg, ← hodd, hpos (neg_nonneg.2 h), abs_of_nonneg (div_nonneg h2 (hn y).le)]
        simp only [q, neg_sq]
    rw [h1, div_eq_one_iff_eq (hn _).ne', ← sub_eq_zero (b := n _)]
    simp only [q, n, β]
    rw [show ∀ a b c d : ℝ, a + b - c - (d + b) = a - d - c from fun a b c d => by ring]

/-- A disc `E` in the unit disc lies off the real diameter.  Then there is another disc in the unit
disc, in which the diameter and the boundary of `E` are a smoothing of a crossing. -/
theorem exists_hole {E : Set ℂ} (hE : ∃ f : ℂ ≃ₜ ℂ, f '' closedBall 0 1 = E) (hE1 : E ⊆ ball 0 1)
    (hE0 : ∀ z ∈ E, z.im ≠ 0) : ∃ k : ℂ ≃ₜ ℂ, k '' closedBall 0 1 ⊆ ball 0 1 ∧
      (∀ w, ‖w‖ ≤ 1 → (crossingFun 1 w = 0 ↔ (k w).im = 0 ∨ k w ∈ frontier E)) ∧
      ∃ w, ‖w‖ < 1 ∧ (k w).im = 0 ∧ k (-w) ∈ frontier E := by
  obtain ⟨Φ, hΦ, hΦi, hΦc⟩ := exists_homeomorph_crossingFun
  obtain ⟨f, rfl⟩ := hE
  -- the side of the diameter
  obtain ⟨σ, hσ, hσE⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ z ∈ f '' closedBall 0 1, 0 < σ * z.im := by
    have h0 : f 0 ∈ f '' closedBall 0 1 := mem_image_of_mem f (mem_closedBall_self zero_le_one)
    obtain ⟨σ, hσ, h1⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 < σ * (f 0).im := by
      rcases (hE0 _ h0).lt_or_gt with h | h
      exacts [⟨-1, by norm_num, by linarith⟩, ⟨1, by norm_num, by linarith⟩]
    refine ⟨σ, hσ, fun z hz => ?_⟩
    by_contra! h2
    obtain ⟨x, hx, hx'⟩ := ((convex_closedBall (0 : ℂ) 1).isPreconnected.image f
      f.continuous.continuousOn).intermediate_value hz h0
      (f := fun z : ℂ => σ * z.im) (by fun_prop) ⟨h2, h1.le⟩
    exact hE0 x hx ((mul_eq_zero.1 hx').resolve_left fun h => by simp [h] at hσ)
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have hσn : |σ| = 1 := by rwa [← sq_eq_sq₀ (abs_nonneg σ) zero_le_one, sq_abs, one_pow]
  let U : Set ℂ := {z | 0 < σ * z.im} ∩ ball 0 1
  have hUc : Convex ℝ U := ((convex_Ioi (0 : ℝ)).is_linear_preimage
    (f := fun z : ℂ => σ * z.im) ⟨fun z w => by simp [mul_add], fun a z => by
      simp only [Complex.smul_im, smul_eq_mul]
      ring⟩).inter (convex_ball 0 1)
  have hUo : IsOpen U := (isOpen_lt continuous_const (by fun_prop)).inter isOpen_ball
  -- the standard disc
  obtain ⟨M, hM, hMΦ⟩ : ∃ M : ℝ, 1 < M ∧ ∀ w, ‖w‖ ≤ 1 → ‖Φ w‖ < M := by
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) 1).image Φ.continuous).isBounded.exists_norm_le
    refine ⟨max M 1 + 1, by linarith [le_max_right M 1], fun w hw => ?_⟩
    linarith [le_max_left M 1, hM _ (mem_image_of_mem Φ (mem_closedBall_zero_iff.2 hw))]
  let Q : Set ℂ := Icc 1 M ×ℂ Icc (-M) M
  obtain ⟨ψ, -, hψ, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall (s := Q)
    (((convex_Icc 1 M).linear_preimage Complex.reLm).inter
      ((convex_Icc (-M) M).linear_preimage Complex.imLm))
    ⟨⟨(1 + M) / 2, 0⟩, by
      rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
      constructor <;> constructor <;> dsimp only <;> linarith⟩
    ((isBounded_Icc 1 M).reProdIm (isBounded_Icc (-M) M))
  rw [(isClosed_Icc.reProdIm isClosed_Icc).closure_eq] at hψ
  have hψQ : ψ.symm '' closedBall 0 1 = Q := by
    rw [← hψ, ← image_comp, ψ.symm_comp_self, image_id]
  -- the disc is placed beside the diameter
  have hM0 : 0 < (2 * M + 2)⁻¹ := by positivity
  let c : ℂ := ((σ * (2 * M + 2)⁻¹ : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero hσ0 hM0.ne'))
    Complex.I_ne_zero
  let A : ℂ ≃ₜ ℂ := (Homeomorph.addRight 1).trans (Homeomorph.mulLeft₀ c hc)
  have hA : ∀ z, (A z).im = σ * (2 * M + 2)⁻¹ * (z.re + 1) := fun z => by
    change (c * (z + 1)).im = _
    rw [mul_assoc, Complex.im_ofReal_mul, Complex.I_mul_im, Complex.add_re, Complex.one_re]
  have hAσ : ∀ z, σ * (A z).im = (2 * M + 2)⁻¹ * (z.re + 1) := fun z => by
    rw [hA, mul_assoc, ← mul_assoc σ σ, ← pow_two, hσ, one_mul]
  have hAn : ∀ z, ‖z‖ < 2 * M + 1 → A z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff]
    change ‖c * (z + 1)‖ < 1
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_mul, Real.norm_eq_abs,
      hσn, one_mul, Real.norm_of_nonneg hM0.le, inv_mul_lt_one₀ (by linarith)]
    have := norm_add_le z 1
    rw [norm_one] at this
    linarith
  have hAQ : A '' Q ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, hAn z ?_⟩
    · change 0 < σ * (A z).im
      rw [hAσ]
      exact mul_pos hM0 (by linarith [hz.1.1])
    · have h1 := Complex.norm_le_abs_re_add_abs_im z
      have h2 : |z.re| ≤ M := abs_le.2 ⟨by linarith [hz.1.1], hz.1.2⟩
      linarith [abs_le.2 hz.2]
  obtain ⟨k₀, hk₀, hk₀Q⟩ := Jordan.exists_homeomorph_image_disc_eq hUo hUc.isPreconnected
    (γ := A ∘ ψ.symm) (γ' := f) (A.continuous.comp ψ.symm.continuous).continuousOn
    (A.injective.comp ψ.symm.injective).injOn
    (by rwa [image_comp, hψQ])
    f.continuous.continuousOn f.injective.injOn fun z hz => ⟨hσE z hz, hE1 hz⟩
  rw [image_comp, hψQ] at hk₀Q
  have hk₀U : ∀ z ∈ U, k₀ z ∈ U := fun z hz => by
    by_contra h
    exact h ((k₀.injective (hk₀ _ h)).symm ▸ hz)
  have hΦA : ∀ w, ‖w‖ ≤ 1 → A (Φ w) ∈ ball (0 : ℂ) 1 := fun w hw => hAn _ (by linarith [hMΦ w hw])
  -- the diameter and the disc in the hole
  have h1 : ∀ w, ((Φ.trans (A.trans k₀)) w).im = 0 ↔ (Φ w).re = -1 := fun w => by
    change (k₀ (A (Φ w))).im = 0 ↔ _
    by_cases h : A (Φ w) ∈ U
    · have h2 : 0 < σ * (k₀ (A (Φ w))).im := (hk₀U _ h).1
      have h3 : 0 < σ * (A (Φ w)).im := h.1
      refine iff_of_false (fun h4 => by simp [h4] at h2) fun h4 => ?_
      rw [hAσ, h4] at h3
      norm_num at h3
    · rw [hk₀ _ h, hA, mul_eq_zero, or_iff_right (mul_ne_zero hσ0 hM0.ne'), add_eq_zero_iff_eq_neg]
  have h2 : ∀ w, ‖w‖ ≤ 1 →
      ((Φ.trans (A.trans k₀)) w ∈ frontier (f '' closedBall 0 1) ↔ (Φ w).re = 1) := fun w hw => by
    have h3 := (Complex.abs_re_le_norm (Φ w)).trans_lt (hMΦ w hw)
    have h4 := (Complex.abs_im_le_norm (Φ w)).trans_lt (hMΦ w hw)
    rw [← hk₀Q, ← k₀.image_frontier, ← A.image_frontier]
    change k₀ (A (Φ w)) ∈ _ ↔ _
    rw [k₀.injective.mem_set_image, A.injective.mem_set_image, Complex.frontier_reProdIm,
      closure_Icc, closure_Icc, frontier_Icc hM.le, frontier_Icc (by linarith)]
    rw [abs_lt] at h3 h4
    refine ⟨?_, fun h => .inr ⟨.inl h, h4.1.le, h4.2.le⟩⟩
    rintro (⟨-, h | h⟩ | ⟨h | h, -⟩)
    exacts [absurd h h4.1.ne', absurd h h4.2.ne, h, absurd h h3.2.ne]
  have hw₀ : ‖Φ.symm (-1)‖ < 1 := by
    have h3 : (Φ.symm (-1)).im = 0 := by
      rw [← hΦi, Φ.apply_symm_apply, Complex.neg_im, Complex.one_im, neg_zero]
    have h4 := (hΦc (Φ.symm (-1))).2 (by simp)
    by_contra! h5
    rw [crossingFun_of_lt (by linarith), pow_two, Complex.mul_re, h3, mul_zero, sub_zero,
      mul_self_eq_zero] at h4
    rw [Complex.ext (w := 0) h4 h3, norm_zero] at h5
    linarith
  refine ⟨Φ.trans (A.trans k₀), ?_, fun w hw => ?_, Φ.symm (-1), ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have h3 := hΦA w (mem_closedBall_zero_iff.1 hw)
    change k₀ (A (Φ w)) ∈ _
    by_cases h : A (Φ w) ∈ U
    · exact (hk₀U _ h).2
    · rwa [hk₀ _ h]
  · rw [hΦc, h1, h2 w hw, or_comm, abs_eq zero_le_one]
  · exact hw₀
  · rw [h1, Φ.apply_symm_apply, Complex.neg_re, Complex.one_re]
  · rw [h2 _ (by rw [norm_neg]; exact hw₀.le), hΦ, Φ.apply_symm_apply, neg_neg, Complex.one_re]

end BarNatan.DiskCob3
