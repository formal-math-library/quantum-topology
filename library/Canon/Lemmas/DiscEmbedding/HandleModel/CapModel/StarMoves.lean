/-
Filling a star-shaped closed curve.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.CircleTwist
import Canon.Lemmas.Manifold3.SeifertIsotopy.RadialStretch
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# Moves onto star-shaped curves

A closed curve met once by each ray from `0`, turning once, is the image of the unit circle under
a homeomorphism of the plane with compact support which is the cone over the curve inside.

## Main results

* `DiscEmbedding.CapModel.exists_homeomorph_star`: the homeomorphism.
-/

open Set Metric Filter Function Complex
open Manifold3.SeifertIsotopy (shiftProfile shiftProfile_mem shiftProfile_of_le shiftProfile_of_notMem
  shiftProfile_shiftProfile)
open scoped Topology

noncomputable section

namespace DiscEmbedding.CapModel

/-- An injective map of the plane which is the identity far out is a homeomorphism. -/
theorem exists_homeomorph_of_fixed {f : ℂ → ℂ} (hf : Continuous f) (hi : Injective f) {R : ℝ}
    (hR : ∀ x, R ≤ ‖x‖ → f x = x) : ∃ H : ℂ ≃ₜ ℂ, ∀ x, H x = f x := by
  have hs : Surjective f := fun w => by
    set r := max R (‖w‖ + 2 * ‖f 0‖ + 1)
    have hr : 0 < r := lt_max_of_lt_right (by positivity)
    have hm : ∀ z ∈ sphere (0 : ℂ) r, r - ‖f 0‖ ≤ ‖f z - f 0‖ := fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      rw [hR z (hz ▸ le_max_left _ _)]
      linarith [norm_sub_norm_le z (f 0)]
    obtain ⟨z, -, hz⟩ := ball_subset_image_closedBall_of_injOn hr hf.continuousOn hi.injOn hm
      (show w ∈ ball (f 0) (r - ‖f 0‖) by
        rw [mem_ball, dist_eq_norm]
        linarith [norm_sub_le w (f 0), le_max_right R (‖w‖ + 2 * ‖f 0‖ + 1)])
    exact ⟨z, hz⟩
  have hp : Tendsto f (cocompact ℂ) (cocompact ℂ) := by
    refine tendsto_id.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop R)] with x hx
    exact (hR x hx).symm
  exact ⟨(isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨hf, (isProperMap_iff_tendsto_cocompact.2 ⟨hf, hp⟩).isClosedMap, hi, hs⟩).homeomorph f,
    fun x => rfl⟩

/-- An injective map of the circle keeping the order of three points extends, along rays inside,
to a norm preserving move of the plane. -/
theorem exists_turnMove {g : ℂ → ℂ} (hgc : ContinuousOn g (sphere 0 1))
    (hi : InjOn g (sphere 0 1)) (hgm : MapsTo g (sphere 0 1) (sphere 0 1))
    {t₀ t₁ t₂ a₀ a₁ a₂ : ℝ} (ht : t₀ < t₁) (ht' : t₁ < t₂) (ht'' : t₂ < t₀ + 1) (ha : a₀ < a₁)
    (ha' : a₁ < a₂) (ha'' : a₂ < a₀ + 1) (h₀ : g (circlePoint t₀) = circlePoint a₀)
    (h₁ : g (circlePoint t₁) = circlePoint a₁) (h₂ : g (circlePoint t₂) = circlePoint a₂) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ x, ‖G x‖ = ‖x‖) ∧ (∀ x, 3 / 2 ≤ ‖x‖ → G x = x) ∧
      ∀ c, ‖c‖ = 1 → ∀ s ∈ Icc (0 : ℝ) 1, G (s • c) = s • g c := by
  obtain ⟨ℓ, hℓ, hlift⟩ := StageEmbedding.exists_turnLift hgc hgm
  obtain ⟨hmono, hadd⟩ :=
    StageEmbedding.strictMono_turnLift hi hℓ hlift ht ht' ht'' ha ha' ha'' h₀ h₁ h₂
  set P : ℝ → ℝ := fun t => ℓ t - t with hP
  have hper : Periodic P 1 := fun t => by simp [hP, hadd]
  set turn : ℂ → ℝ := fun x => arg x / (2 * Real.pi) with hturn
  set w : ℂ → ℝ := fun x => max 0 (min 1 (3 - 2 * ‖x‖)) with hw
  set G : ℂ → ℂ := fun x => x * circlePoint (w x * P (turn x)) with hG
  have hGn : ∀ x, ‖G x‖ = ‖x‖ := fun x => by simp [hG, norm_circlePoint]
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [ContinuousAt, show G 0 = 0 by simp [hG]]
      exact squeeze_zero_norm (fun x => (hGn x).le) (by simpa using continuous_norm.tendsto (0 : ℂ))
    · have h1 : ContinuousAt (fun x => P (turn x)) x :=
        (StageEmbedding.continuousOn_periodic_turns (hℓ.sub continuous_id) hper).continuousAt
          (isOpen_compl_singleton.mem_nhds hx)
      have h2 : ContinuousAt w x := by fun_prop
      exact continuousAt_id.mul
        (StageEmbedding.continuous_circlePoint.continuousAt.comp (h2.mul h1))
  have hpolar : ∀ x : ℂ, (‖x‖ : ℂ) * circlePoint (turn x) = x := fun x => by
    rw [circlePoint, hturn, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
    exact norm_mul_exp_arg_mul_I x
  have hGe : ∀ x : ℂ, G x = (‖x‖ : ℂ) * circlePoint ((1 - w x) * turn x + w x * ℓ (turn x)) :=
    fun x => by
      rw [show G x = x * circlePoint (w x * P (turn x)) from rfl]
      nth_rw 1 [← hpolar x]
      rw [mul_assoc, ← circlePoint_add]
      congr 2
      simp only [hP]
      ring
  have hGi : Injective G := by
    intro x y he
    have hn : ‖x‖ = ‖y‖ := by rw [← hGn x, ← hGn y, he]
    rcases eq_or_ne y 0 with rfl | hy
    · simpa using hn
    have hwe : w x = w y := by simp only [hw, hn]
    rw [hGe, hGe, hn, ← hwe] at he
    obtain ⟨m, hm⟩ := circlePoint_eq_circlePoint_iff.1
      (mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hy)) he)
    set f : ℝ → ℝ := fun t => (1 - w x) * t + w x * ℓ t with hfdef
    have hw01 : w x ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hfm : StrictMono f := fun a b hab => by
      have := hmono hab
      show (1 - w x) * a + w x * ℓ a < (1 - w x) * b + w x * ℓ b
      rcases hw01.1.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith [hw01.2]
    have hℓm : ℓ (turn x + m) = ℓ (turn x) + m := by
      have := hper.int_mul m (turn x)
      simp only [hP, mul_one] at this
      linarith
    have ht := hfm.injective (show f (turn y) = f (turn x + m) by
      simp only [hfdef, hℓm]; linarith)
    rw [← hpolar x, ← hpolar y, hn,
      circlePoint_eq_circlePoint_iff.2 ⟨m, show turn y - turn x = m by linarith⟩]
  have hfix : ∀ x, 3 / 2 ≤ ‖x‖ → G x = x := fun x hx => by
    simp [hG, hw, max_eq_left (min_le_of_right_le (show 3 - 2 * ‖x‖ ≤ 0 by linarith)), circlePoint]
  obtain ⟨H, hH⟩ := exists_homeomorph_of_fixed hGc hGi hfix
  refine ⟨H, fun x => by rw [hH, hGn], fun x hx => by rw [hH, hfix x hx], fun c hc s hs => ?_⟩
  rw [hH]
  rcases hs.1.eq_or_lt with rfl | hs0
  · simp [hG]
  have hn : ‖s • c‖ = s := by rw [norm_smul, hc, mul_one, Real.norm_of_nonneg hs0.le]
  have hw1 : w (s • c) = 1 := by
    simp only [hw, hn]
    rw [min_eq_left (by linarith [hs.2]), max_eq_right zero_le_one]
  have htu : turn (s • c) = turn c := by
    simp only [hturn, Complex.real_smul, arg_real_mul _ hs0]
  have hc' := hpolar c
  rw [hc, ofReal_one, one_mul] at hc'
  rw [hGe, hn, hw1, htu, sub_self, zero_mul, zero_add, one_mul, hlift, hc', Complex.real_smul]

/-- A radius over each direction, below `R`, is reached by a move along rays which is linear
inside the unit disc and the identity from `R` on. -/
theorem exists_radialMove {ρ : ℂ → ℝ} (hρ : ContinuousOn ρ (sphere 0 1)) {R : ℝ} (hR : 1 < R)
    (hm : ∀ u, ‖u‖ = 1 → ρ u ∈ Ioo 0 R) :
    ∃ S : ℂ ≃ₜ ℂ, (∀ x, R ≤ ‖x‖ → S x = x) ∧
      ∀ u, ‖u‖ = 1 → ∀ s ∈ Icc (0 : ℝ) 1, S (s • u) = (s * ρ u) • u := by
  have h1 : (1 : ℝ) ∈ Ioo 0 R := ⟨one_pos, hR⟩
  set d : ℂ → ℂ := fun x => ‖x‖⁻¹ • x with hd
  have hdn : ∀ x : ℂ, x ≠ 0 → ‖d x‖ = 1 := fun x hx => by
    rw [hd, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hdp : ∀ x : ℂ, ‖x‖ • d x = x := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact smul_inv_smul₀ (norm_ne_zero_iff.2 hx) x
  set S : ℂ → ℂ := fun x => shiftProfile 1 (ρ (d x)) R ‖x‖ • d x with hS
  have hr : ∀ (u : ℂ) {r : ℝ}, ‖u‖ = 1 → 0 ≤ r → 0 ≤ shiftProfile 1 (ρ u) R r := fun u r hu hr => by
    rcases le_or_gt r R with h | h
    · exact (shiftProfile_mem h1 (hm u hu) ⟨hr, h⟩).1
    · rw [shiftProfile_of_notMem h1 (Or.inr h.le)]
      exact hr
  have hSn : ∀ x : ℂ, x ≠ 0 → ‖S x‖ = shiftProfile 1 (ρ (d x)) R ‖x‖ := fun x hx => by
    rw [hS, norm_smul, hdn x hx, mul_one, Real.norm_of_nonneg (hr _ (hdn x hx) (norm_nonneg _))]
  have hsb : ∀ x : ℂ, x ≠ 0 → ‖S x‖ ≤ R * ‖x‖ := fun x hx => by
    rw [hSn x hx]
    obtain ⟨r0, r1⟩ := hm _ (hdn x hx)
    simp only [shiftProfile, div_one]
    have u0 := le_max_left 0 (min ‖x‖ ((R - ‖x‖) / (R - 1)))
    have u1 : max 0 (min ‖x‖ ((R - ‖x‖) / (R - 1))) ≤ ‖x‖ :=
      max_le (norm_nonneg _) (min_le_left _ _)
    nlinarith
  have hc : Continuous S := continuous_iff_continuousAt.2 fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [ContinuousAt, show S 0 = 0 by simp [hS, hd]]
      refine squeeze_zero_norm (a := fun y => R * ‖y‖) (fun y => ?_) ?_
      · rcases eq_or_ne y 0 with rfl | hy
        · simp [hS, hd]
        · exact hsb y hy
      · exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      have hdc : ContinuousOn d {0}ᶜ := by
        refine ContinuousOn.smul (f := fun y : ℂ => ‖y‖⁻¹) (g := fun y : ℂ => y) ?_ continuousOn_id
        exact continuous_norm.continuousOn.inv₀ fun y hy => norm_ne_zero_iff.2 hy
      have hρc : ContinuousAt (fun y => ρ (d y)) x :=
        (hρ.comp hdc fun y hy => mem_sphere_zero_iff_norm.2 (hdn y hy)).continuousAt
          (isOpen_compl_singleton.mem_nhds hx)
      refine ContinuousAt.smul (f := fun y : ℂ => shiftProfile 1 (ρ (d y)) R ‖y‖) (g := d) ?_
        (hdc.continuousAt (isOpen_compl_singleton.mem_nhds hx))
      simp only [shiftProfile, div_one]
      exact continuous_norm.continuousAt.add ((hρc.sub continuousAt_const).mul (by fun_prop))
  have hpos : ∀ x : ℂ, x ≠ 0 → 0 < shiftProfile 1 (ρ (d x)) R ‖x‖ := fun x hx => by
    refine (hr _ (hdn x hx) (norm_nonneg _)).lt_of_ne fun e => hx (norm_eq_zero.1 ?_)
    have := shiftProfile_shiftProfile h1 (hm _ (hdn x hx)) ‖x‖
    rwa [← e, shiftProfile_of_notMem (hm _ (hdn x hx)) (Or.inl le_rfl), eq_comm] at this
  have hi : Injective S := by
    intro x y he
    rcases eq_or_ne x 0 with rfl | hx
    · by_contra hy
      have := hSn y (Ne.symm hy)
      rw [← he, show S 0 = 0 by simp [hS, hd], norm_zero] at this
      exact (hpos y (Ne.symm hy)).ne this
    rcases eq_or_ne y 0 with rfl | hy
    · have := hSn x hx
      rw [he, show S 0 = 0 by simp [hS, hd], norm_zero] at this
      exact absurd this (hpos x hx).ne
    have hn : shiftProfile 1 (ρ (d x)) R ‖x‖ = shiftProfile 1 (ρ (d y)) R ‖y‖ := by
      rw [← hSn x hx, ← hSn y hy, he]
    have he' : shiftProfile 1 (ρ (d x)) R ‖x‖ • d x = shiftProfile 1 (ρ (d y)) R ‖y‖ • d y := he
    rw [← hn] at he'
    have hdd := smul_right_injective ℂ (hpos x hx).ne' he'
    rw [hdd] at hn
    have hxy : ‖x‖ = ‖y‖ := by
      rw [← shiftProfile_shiftProfile h1 (hm _ (hdn y hy)) ‖x‖, hn,
        shiftProfile_shiftProfile h1 (hm _ (hdn y hy))]
    rw [← hdp x, ← hdp y, hxy, hdd]
  have hfix : ∀ x, R ≤ ‖x‖ → S x = x := fun x hx => by
    rw [hS]
    simp only [shiftProfile_of_notMem h1 (Or.inr hx), hdp]
  obtain ⟨H, hH⟩ := exists_homeomorph_of_fixed hc hi hfix
  refine ⟨H, fun x hx => by rw [hH, hfix x hx], fun u hu s hs => ?_⟩
  rw [hH]
  rcases hs.1.eq_or_lt with rfl | hs0
  · simp [hS, hd]
  have hn : ‖s • u‖ = s := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hs0.le]
  simp only [hS, hd, hn, inv_smul_smul₀ hs0.ne', shiftProfile_of_le h1 ⟨hs0.le, hs.2⟩, div_one,
    mul_comm (ρ u)]

/-- **A star-shaped curve which turns once is the image of the circle under a move.** -/
theorem exists_homeomorph_star {γ : ℂ → ℂ} (hγ : ContinuousOn γ (sphere 0 1))
    (h0 : ∀ c, ‖c‖ = 1 → γ c ≠ 0) {R : ℝ} (hR : 3 / 2 ≤ R) (hlt : ∀ c, ‖c‖ = 1 → ‖γ c‖ < R)
    (hi : InjOn (fun c => ‖γ c‖⁻¹ • γ c) (sphere 0 1))
    {t₀ t₁ t₂ a₀ a₁ a₂ : ℝ} (ht : t₀ < t₁) (ht' : t₁ < t₂) (ht'' : t₂ < t₀ + 1) (ha : a₀ < a₁)
    (ha' : a₁ < a₂) (ha'' : a₂ < a₀ + 1)
    (h₀ : ‖γ (circlePoint t₀)‖⁻¹ • γ (circlePoint t₀) = circlePoint a₀)
    (h₁ : ‖γ (circlePoint t₁)‖⁻¹ • γ (circlePoint t₁) = circlePoint a₁)
    (h₂ : ‖γ (circlePoint t₂)‖⁻¹ • γ (circlePoint t₂) = circlePoint a₂) :
    ∃ Q : ℂ ≃ₜ ℂ, (∀ x, R ≤ ‖x‖ → Q x = x) ∧
      ∀ c, ‖c‖ = 1 → ∀ s ∈ Icc (0 : ℝ) 1, Q (s • c) = s • γ c := by
  have hs : ∀ {c : ℂ}, c ∈ sphere (0 : ℂ) 1 → ‖c‖ = 1 := fun hc => mem_sphere_zero_iff_norm.1 hc
  have hne : ∀ c ∈ sphere (0 : ℂ) 1, ‖γ c‖ ≠ 0 := fun c hc => norm_ne_zero_iff.2 (h0 c (hs hc))
  have hgm : MapsTo (fun c => ‖γ c‖⁻¹ • γ c) (sphere 0 1) (sphere 0 1) := fun c hc => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne c hc)]
  obtain ⟨G, hGn, hGf, hG⟩ := exists_turnMove (g := fun c => ‖γ c‖⁻¹ • γ c)
    ((hγ.norm.inv₀ hne).smul hγ) hi hgm ht ht' ht'' ha ha' ha'' h₀ h₁ h₂
  have hGs : MapsTo G.symm (sphere (0 : ℂ) 1) (sphere 0 1) := fun u hu => by
    rw [mem_sphere_zero_iff_norm, ← hGn, G.apply_symm_apply, hs hu]
  obtain ⟨S, hSf, hS⟩ := exists_radialMove (ρ := fun u => ‖γ (G.symm u)‖)
    (hγ.norm.comp G.symm.continuous.continuousOn hGs) (R := R) (by linarith) fun u hu =>
    ⟨(norm_nonneg _).lt_of_ne (hne _ (hGs (mem_sphere_zero_iff_norm.2 hu))).symm,
      hlt _ (hs (hGs (mem_sphere_zero_iff_norm.2 hu)))⟩
  refine ⟨G.trans S, fun x hx => ?_, fun c hc s hs' => ?_⟩
  · rw [Homeomorph.trans_apply, hGf x (hR.trans hx), hSf x hx]
  · have hg : ‖‖γ c‖⁻¹ • γ c‖ = 1 := hs (hgm (mem_sphere_zero_iff_norm.2 hc))
    have e : G.symm (‖γ c‖⁻¹ • γ c) = c := by
      rw [G.symm_apply_eq]
      simpa using (hG c hc 1 ⟨zero_le_one, le_rfl⟩).symm
    rw [Homeomorph.trans_apply, hG c hc s hs', hS _ hg s hs', e, mul_smul,
      smul_inv_smul₀ (hne c (mem_sphere_zero_iff_norm.2 hc))]

end DiscEmbedding.CapModel
