/-
Opening flat discs of the ball into the neighbourhoods that a hollow ball leaves out.
-/
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Coordinates

/-!
# Opening flat discs

For finitely many pairwise distant centres `a` of the disc, a radial shift of the second
coordinate `w` away from each `a`, supported in `‖w - a‖ < ρ`, carries the complement of the flat
discs `w = a` in the ball onto the interior of the hollow ball of radius `ε < ρ`.

## Main definitions and results

* `Kirby.Straightening.radialShift`, `Kirby.Straightening.opening`, `Kirby.Straightening.closing`
* `Kirby.Straightening.interior_hollowBall`
* `Kirby.Straightening.exists_opening`
-/

noncomputable section

open Set Metric Filter Topology

namespace Kirby.Straightening

/-- The plane map that moves `w` away from each centre `a` by `δ ‖w - a‖`. -/
def radialShift (S : Finset ℂ) (δ : ℝ → ℝ) (w : ℂ) : ℂ :=
  w + ∑ a ∈ S, (δ ‖w - a‖ * ‖w - a‖⁻¹) • (w - a)

variable {S : Finset ℂ} {δ δ' : ℝ → ℝ} {ρ : ℝ}

/-- Off the supports the shift is the identity. -/
theorem radialShift_of_le (hδ : ∀ q, ρ ≤ q → δ q = 0) {w : ℂ} (h : ∀ a ∈ S, ρ ≤ ‖w - a‖) :
    radialShift S δ w = w := by
  rw [radialShift, Finset.sum_eq_zero, add_zero]
  intro a ha
  rw [hδ _ (h a ha), zero_mul, zero_smul]

/-- In the support of one centre the shift is radial about it. -/
theorem radialShift_sub (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * ρ < ‖a - b‖)
    (hδ : ∀ q, ρ ≤ q → δ q = 0) {w a : ℂ} (ha : a ∈ S) (hw : ‖w - a‖ < ρ) (hwa : w ≠ a) :
    radialShift S δ w - a = ((‖w - a‖ + δ ‖w - a‖) * ‖w - a‖⁻¹) • (w - a) := by
  rw [radialShift, Finset.sum_eq_single_of_mem a ha, add_mul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hwa)), add_smul, one_smul]
  · abel
  · intro b hb hba
    have h : ρ ≤ ‖w - b‖ := by
      linarith [hsep a ha b hb hba.symm, norm_sub_le_norm_sub_add_norm_sub a w b, norm_sub_rev a w]
    rw [hδ _ h, zero_mul, zero_smul]

/-- The distance from the centre after the shift. -/
theorem norm_radialShift_sub (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * ρ < ‖a - b‖)
    (hδ : ∀ q, ρ ≤ q → δ q = 0) {w a : ℂ} (ha : a ∈ S) (hw : ‖w - a‖ < ρ) (hwa : w ≠ a)
    (hnn : 0 ≤ ‖w - a‖ + δ ‖w - a‖) :
    ‖radialShift S δ w - a‖ = ‖w - a‖ + δ ‖w - a‖ := by
  rw [radialShift_sub hsep hδ ha hw hwa, norm_smul, Real.norm_of_nonneg
    (mul_nonneg hnn (inv_nonneg.2 (norm_nonneg _))), mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hwa)), mul_one]

/-- A second shift undoes the first, if it does so on the distances from the centres. -/
theorem radialShift_radialShift (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * ρ < ‖a - b‖)
    (hδ : ∀ q, ρ ≤ q → δ q = 0) (hδ' : ∀ q, ρ ≤ q → δ' q = 0) {w : ℂ}
    (h : ∀ a ∈ S, ‖w - a‖ < ρ → 0 < ‖w - a‖ ∧ 0 < ‖w - a‖ + δ ‖w - a‖ ∧
      ‖w - a‖ + δ ‖w - a‖ < ρ ∧ δ ‖w - a‖ + δ' (‖w - a‖ + δ ‖w - a‖) = 0) :
    radialShift S δ' (radialShift S δ w) = w := by
  by_cases hw : ∀ a ∈ S, ρ ≤ ‖w - a‖
  · rw [radialShift_of_le hδ hw, radialShift_of_le hδ' hw]
  · push Not at hw
    obtain ⟨a, ha, hq⟩ := hw
    obtain ⟨h0, h1, h2, h3⟩ := h a ha hq
    have hwa : w ≠ a := by rintro rfl; simp at h0
    have hn := norm_radialShift_sub hsep hδ ha hq hwa h1.le
    have hne : radialShift S δ w ≠ a := by
      intro h'
      rw [h', sub_self, norm_zero] at hn
      linarith
    have hs := radialShift_sub hsep hδ' ha (hn.trans_lt h2) hne
    rw [hn, radialShift_sub hsep hδ ha hq hwa, smul_smul,
      show ‖w - a‖ + δ ‖w - a‖ + δ' (‖w - a‖ + δ ‖w - a‖) = ‖w - a‖ by linarith,
      show ‖w - a‖ * (‖w - a‖ + δ ‖w - a‖)⁻¹ * ((‖w - a‖ + δ ‖w - a‖) * ‖w - a‖⁻¹) = 1 by
        field_simp, one_smul] at hs
    exact sub_left_inj.1 hs

/-- The shift is continuous off the centres. -/
theorem continuousOn_radialShift (hδ : Continuous δ) :
    ContinuousOn (radialShift S δ) {w | ∀ a ∈ S, w ≠ a} := by
  refine continuousOn_id.add (continuousOn_finsetSum _ fun a ha => ?_)
  have hn : Continuous fun w : ℂ => ‖w - a‖ := (continuous_id.sub continuous_const).norm
  exact ((hδ.comp hn).continuousOn.mul (hn.continuousOn.inv₀ fun w (hw : ∀ a ∈ S, w ≠ a) =>
    norm_ne_zero_iff.2 (sub_ne_zero.2 (hw a ha)))).smul (continuous_id.sub continuous_const
      |>.continuousOn)

/-- The displacement that opens a point into a disc of radius `ε`, supported up to `ρ`. -/
def openShift (ε ρ q : ℝ) : ℝ := ε * max 0 (1 - q / ρ)

/-- The displacement that closes the disc of radius `ε` to a point, supported up to `ρ`. -/
def closeShift (ε ρ q : ℝ) : ℝ := -(ε * max 0 ((ρ - q) / (ρ - ε)))

variable {ε : ℝ}

/-- Opening displaces nothing beyond `ρ`. -/
theorem openShift_eq_zero (hρ : 0 < ρ) {q : ℝ} (hq : ρ ≤ q) : openShift ε ρ q = 0 := by
  rw [openShift, max_eq_left (by rw [sub_nonpos, one_le_div hρ]; exact hq), mul_zero]

/-- Closing displaces nothing beyond `ρ`. -/
theorem closeShift_eq_zero (hερ : ε < ρ) {q : ℝ} (hq : ρ ≤ q) : closeShift ε ρ q = 0 := by
  rw [closeShift, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    mul_zero, neg_zero]

/-- Opening carries `(0, ρ)` into `(ε, ρ)` and closing undoes it. -/
theorem openShift_spec (hε : 0 < ε) (hερ : ε < ρ) {q : ℝ} (hq : 0 < q) (hqρ : q < ρ) :
    ε < q + openShift ε ρ q ∧ q + openShift ε ρ q < ρ ∧
      openShift ε ρ q + closeShift ε ρ (q + openShift ε ρ q) = 0 := by
  have hρ : 0 < ρ := hε.trans hερ
  have h1 : openShift ε ρ q = ε - ε * q / ρ := by
    rw [openShift, max_eq_right (by rw [sub_nonneg, div_le_one hρ]; exact hqρ.le)]
    ring
  have h2 : ε * q / ρ < q := by rw [div_lt_iff₀ hρ]; nlinarith
  have h3 : (ρ - ε) * (1 - q / ρ) = ρ - (q + (ε - ε * q / ρ)) := by field_simp; ring
  have h4 : 0 < 1 - q / ρ := by rw [sub_pos, div_lt_one hρ]; exact hqρ
  have h5 : q + (ε - ε * q / ρ) < ρ := by nlinarith
  rw [h1]
  refine ⟨by linarith, h5, ?_⟩
  rw [closeShift, max_eq_right (div_nonneg (by linarith) (by linarith)), ← h3,
    mul_div_cancel_left₀ _ (sub_pos.2 hερ).ne']
  ring

/-- Closing carries `(ε, ρ)` into `(0, ρ)` and opening undoes it. -/
theorem closeShift_spec (hε : 0 < ε) (hερ : ε < ρ) {q : ℝ} (hq : ε < q) (hqρ : q < ρ) :
    0 < q + closeShift ε ρ q ∧ q + closeShift ε ρ q < ρ ∧
      closeShift ε ρ q + openShift ε ρ (q + closeShift ε ρ q) = 0 := by
  have hρ : 0 < ρ := hε.trans hερ
  have hd : 0 < ρ - ε := sub_pos.2 hερ
  have h1 : q + closeShift ε ρ q = ρ * ((q - ε) / (ρ - ε)) := by
    rw [closeShift, max_eq_right (div_nonneg (by linarith) hd.le)]
    field_simp
    ring
  have h2 : 0 < (q - ε) / (ρ - ε) := div_pos (by linarith) hd
  have h3 : (q - ε) / (ρ - ε) < 1 := by rw [div_lt_one hd]; linarith
  refine ⟨by rw [h1]; positivity, by rw [h1]; nlinarith, ?_⟩
  rw [openShift, h1, mul_div_cancel_left₀ _ hρ.ne', max_eq_right (by linarith), closeShift,
    max_eq_right (div_nonneg (by linarith) hd.le)]
  field_simp
  ring

/-- The map of 4-space that opens the flat discs over `S` into their `ε`-neighbourhoods. -/
def opening (S : Finset ℂ) (ε ρ : ℝ) : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
  fibreMap (radialShift S (openShift ε ρ))

/-- The map of 4-space that closes the `ε`-neighbourhoods to the flat discs over `S`. -/
def closing (S : Finset ℂ) (ε ρ : ℝ) : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
  fibreMap (radialShift S (closeShift ε ρ))

/-- The interior of a hollow ball. -/
theorem interior_hollowBall {S : Set ℂ} (hS : S.Finite) {ε : ℝ} (hε : 0 < ε) :
    interior (hollowBall S ε) =
      {p | ‖p‖ < 1 ∧ ∀ a ∈ S, ε < ‖secondCoord p - a‖} := by
  apply Subset.antisymm
  · intro p hp
    have h1 : p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      rw [← interior_closedBall _ one_ne_zero]
      exact interior_mono (fun q (hq : q ∈ hollowBall S ε) => mem_closedBall_zero_iff.2 hq.1) hp
    refine ⟨mem_ball_zero_iff.1 h1, fun a ha => ?_⟩
    rcases lt_or_eq_of_le ((interior_subset hp).2 a ha) with h | h
    · exact h
    exfalso
    set γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t =>
      join (firstCoord p) (secondCoord p + t • (a - secondCoord p)) with hγ
    have hγc : Continuous γ := continuous_join.comp (continuous_const.prodMk
      (continuous_const.add (continuous_id.smul continuous_const)))
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ hollowBall S ε :=
      hγc.continuousAt.eventually_mem (by simpa [hγ] using mem_interior_iff_mem_nhds.1 hp)
    obtain ⟨t, ht, ht0, ht1⟩ := (((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)))).exists
    have hle := ht.2 a ha
    simp only [hγ, secondCoord_join] at hle
    rw [show secondCoord p + t • (a - secondCoord p) - a = (1 - t) • (secondCoord p - a) by
      module, norm_smul, Real.norm_of_nonneg (by linarith), ← h] at hle
    nlinarith
  · refine interior_maximal (fun p hp => ⟨hp.1.le, fun a ha => (hp.2 a ha).le⟩) ?_
    rw [ofPred_and]
    refine (isOpen_lt continuous_norm continuous_const).inter ?_
    simp only [ofPred_forall]
    exact hS.isOpen_biInter fun a _ =>
      isOpen_lt continuous_const (continuous_secondCoord'.sub continuous_const).norm

/-- A bound below one for the supports of the shifts. -/
theorem exists_support_bound (hρ1 : ∀ a ∈ S, ‖a‖ + ρ < 1) :
    ∃ t < (1 : ℝ), 0 < t ∧ ∀ a ∈ S, ‖a‖ + ρ < t := by
  have h : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t ∧ ∀ a ∈ S, ‖a‖ + ρ < t := by
    refine ((eventually_gt_nhds (zero_lt_one (α := ℝ))).filter_mono nhdsWithin_le_nhds).and ?_
    rw [Finset.eventually_all]
    exact fun a ha => (eventually_gt_nhds (hρ1 a ha)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht1⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨t, ht1, ht⟩

/-- **Opening the flat discs.**  For a dot configuration and a compact set of points over which no
disc lies, a map carries the ball without the flat discs bijectively onto the interior of the
hollow ball, keeps the sphere and is the identity near the compact set and on a nonempty open
set of the ball; its inverse is continuous off the closed neighbourhoods. -/
theorem exists_opening {S : Set ℂ} {ε : ℝ} (hc : IsDotConfiguration S ε)
    {C : Set (EuclideanSpace ℝ (Fin 4))} (hC : IsCompact C)
    (hC' : ∀ x ∈ C, ∀ a ∈ S, ε < ‖secondCoord x - a‖) :
    ∃ O O' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      ContinuousOn O {p | ∀ a ∈ S, secondCoord p ≠ a} ∧
      ContinuousOn O' {p | ∀ a ∈ S, ε < ‖secondCoord p - a‖} ∧
      (∀ p, (∀ a ∈ S, secondCoord p ≠ a) → O' (O p) = p) ∧
      (∀ p, (∀ a ∈ S, ε < ‖secondCoord p - a‖) → O (O' p) = p) ∧
      (∀ p, ‖p‖ = 1 → ‖O p‖ = 1) ∧
      BijOn O (ball 0 1 \ {p | ∃ a ∈ S, secondCoord p = a}) (interior (hollowBall S ε)) ∧
      (∀ x ∈ C, ∀ᶠ p in 𝓝 x, O p = p) ∧
      ∃ U : Set (EuclideanSpace ℝ (Fin 4)), IsOpen U ∧ U.Nonempty ∧
        U ⊆ ball 0 1 \ {p | ∃ a ∈ S, secondCoord p = a} ∧ ∀ p ∈ U, O p = p := by
  obtain ⟨hfin, hε, hlt, hsep⟩ := hc
  obtain ⟨F, rfl⟩ : ∃ F : Finset ℂ, S = ↑F := ⟨hfin.toFinset, hfin.coe_toFinset.symm⟩
  simp only [Finset.mem_coe] at *
  have hev : ∀ᶠ r in 𝓝 ε, (∀ a ∈ F, ‖a‖ + r < 1) ∧
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → 2 * r < ‖a - b‖) ∧
      ∀ a ∈ F, ∀ x ∈ C, r < ‖secondCoord x - a‖ := by
    simp only [eventually_and, Finset.eventually_all]
    refine ⟨fun a ha => (continuous_const.add continuous_id).continuousAt.eventually_lt
      continuousAt_const (hlt a ha), fun a ha b hb => ?_, fun a ha => ?_⟩
    · by_cases hab : a = b
      · exact Eventually.of_forall fun r h => (h hab).elim
      · exact ((continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
          (hsep a ha b hb hab)).mono fun r h _ => h
    · rcases C.eq_empty_or_nonempty with rfl | hne
      · simp
      · obtain ⟨x₀, hx₀, hmin⟩ := hC.exists_isMinOn hne
          ((continuous_secondCoord'.sub continuous_const).norm.continuousOn (f := fun x =>
            ‖secondCoord x - a‖))
        exact (eventually_lt_nhds (hC' x₀ hx₀ a ha)).mono fun r hr x hx => hr.trans_le (hmin hx)
  obtain ⟨ρ, ⟨hρ1, hρs, hρC⟩, hερ : ε < ρ⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi ε))).exists
  have hρ : 0 < ρ := hε.trans hερ
  obtain ⟨t, ht1, ht0, ht⟩ := exists_support_bound hρ1
  set φ := radialShift F (openShift ε ρ) with hφ
  set ψ := radialShift F (closeShift ε ρ) with hψ
  have hφ0 : ∀ q, ρ ≤ q → openShift ε ρ q = 0 := fun q => openShift_eq_zero hρ
  have hψ0 : ∀ q, ρ ≤ q → closeShift ε ρ q = 0 := fun q => closeShift_eq_zero hερ
  have hfar : ∀ w : ℂ, t ≤ ‖w‖ → ∀ a ∈ F, ρ < ‖w - a‖ := fun w hw a ha => by
    linarith [ht a ha, norm_sub_norm_le w a]
  have hφid : ∀ w : ℂ, t ≤ ‖w‖ → φ w = w := fun w hw =>
    radialShift_of_le hφ0 fun a ha => (hfar w hw a ha).le
  have hψid : ∀ w : ℂ, t ≤ ‖w‖ → ψ w = w := fun w hw =>
    radialShift_of_le hψ0 fun a ha => (hfar w hw a ha).le
  -- images of the plane maps
  have hφmap : ∀ w, (∀ a ∈ F, w ≠ a) →
      (∀ a ∈ F, ε < ‖φ w - a‖) ∧ ψ (φ w) = w := by
    intro w hw
    refine ⟨fun b hb => ?_, radialShift_radialShift hρs hφ0 hψ0 fun a ha hq => ?_⟩
    · by_cases h : ∀ a ∈ F, ρ ≤ ‖w - a‖
      · rw [hφ, radialShift_of_le hφ0 h]
        exact hερ.trans_le (h b hb)
      · push Not at h
        obtain ⟨a, ha, hq⟩ := h
        have h0 := norm_pos_iff.2 (sub_ne_zero.2 (hw a ha))
        obtain ⟨s1, s2, -⟩ := openShift_spec hε hερ h0 hq
        have hn := norm_radialShift_sub hρs hφ0 ha hq (hw a ha) (hε.trans s1).le
        rcases eq_or_ne b a with rfl | hba
        · rw [hφ, hn]; exact s1
        · have := norm_sub_le_norm_sub_add_norm_sub a (φ w) b
          rw [norm_sub_rev a (φ w), hφ, hn] at this
          linarith [hρs a ha b hb hba.symm]
    · have h0 := norm_pos_iff.2 (sub_ne_zero.2 (hw a ha))
      obtain ⟨s1, s2, s3⟩ := openShift_spec hε hερ h0 hq
      exact ⟨h0, hε.trans s1, s2, s3⟩
  have hψmap : ∀ w, (∀ a ∈ F, ε < ‖w - a‖) →
      (∀ a ∈ F, ψ w ≠ a) ∧ φ (ψ w) = w := by
    intro w hw
    refine ⟨fun b hb hb' => ?_, radialShift_radialShift hρs hψ0 hφ0 fun a ha hq => ?_⟩
    · by_cases h : ∀ a ∈ F, ρ ≤ ‖w - a‖
      · rw [hψ, radialShift_of_le hψ0 h] at hb'
        subst hb'
        linarith [h w hb, show ‖w - w‖ = 0 by simp]
      · push Not at h
        obtain ⟨a, ha, hq⟩ := h
        have hwa : w ≠ a := by rintro rfl; linarith [hw w ha, show ‖w - w‖ = 0 by simp]
        obtain ⟨s1, s2, -⟩ := closeShift_spec hε hερ (hw a ha) hq
        have hn := norm_radialShift_sub hρs hψ0 ha hq hwa s1.le
        rw [← hψ, hb'] at hn
        rcases eq_or_ne b a with rfl | hba
        · rw [sub_self, norm_zero] at hn; linarith
        · linarith [hρs a ha b hb hba.symm, norm_sub_rev a b]
    · obtain ⟨s1, s2, s3⟩ := closeShift_spec hε hερ (hw a ha) hq
      exact ⟨hε.trans (hw a ha), s1, s2, s3⟩
  have hball : ∀ {δ : ℝ → ℝ}, (∀ q, ρ ≤ q → δ q = 0) → ∀ w : ℂ, ‖w‖ < 1 →
      (∀ a ∈ F, ‖w - a‖ < ρ → w ≠ a → 0 ≤ ‖w - a‖ + δ ‖w - a‖ ∧ ‖w - a‖ + δ ‖w - a‖ < ρ) →
      ‖radialShift F δ w‖ < 1 := by
    intro δ hδ w hw hd
    by_cases h : ∀ a ∈ F, ρ ≤ ‖w - a‖
    · rwa [radialShift_of_le hδ h]
    · push Not at h
      obtain ⟨a, ha, hq⟩ := h
      rcases eq_or_ne w a with rfl | hwa
      · have hz : radialShift F δ w = w := by
          rw [radialShift, Finset.sum_eq_single_of_mem w ha (fun b hb hbw => ?_), sub_self,
            smul_zero, add_zero]
          rw [hδ _ (by linarith [hρs w ha b hb hbw.symm]), zero_mul, zero_smul]
        rwa [hz]
      · obtain ⟨d1, d2⟩ := hd a ha hq hwa
        have hn := norm_radialShift_sub hρs hδ ha hq hwa d1
        linarith [norm_sub_norm_le (radialShift F δ w) a, hρ1 a ha]
  have hφball : ∀ w : ℂ, ‖w‖ < 1 → ‖φ w‖ < 1 := fun w hw => hball hφ0 w hw fun a ha hq hwa => by
    obtain ⟨s1, s2, -⟩ := openShift_spec hε hερ (norm_pos_iff.2 (sub_ne_zero.2 hwa)) hq
    exact ⟨(hε.trans s1).le, s2⟩
  have hψball : ∀ w : ℂ, (∀ a ∈ F, ε < ‖w - a‖) → ‖w‖ < 1 → ‖ψ w‖ < 1 := fun w hw' hw =>
    hball hψ0 w hw fun a ha hq _ => by
      obtain ⟨s1, s2, -⟩ := closeShift_spec hε hερ (hw' a ha) hq
      exact ⟨s1.le, s2⟩
  have hopenP : IsOpen {w : ℂ | ∀ a ∈ F, w ≠ a} := by
    simp only [ofPred_forall]
    exact F.finite_toSet.isOpen_biInter fun a _ => isOpen_ne
  have hopenA : IsOpen {w : ℂ | ∀ a ∈ F, ε < ‖w - a‖} := by
    simp only [ofPred_forall]
    exact F.finite_toSet.isOpen_biInter fun a _ =>
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hOO' : ∀ p, (∀ a ∈ F, secondCoord p ≠ a) → closing F ε ρ (opening F ε ρ p) = p :=
    fun p hp => fibreMap_fibreMap (hφmap _ hp).2 (hφball _) fun h => hφid _ (ht1.le.trans h)
  have hO'O : ∀ p, (∀ a ∈ F, ε < ‖secondCoord p - a‖) →
      opening F ε ρ (closing F ε ρ p) = p :=
    fun p hp => fibreMap_fibreMap (hψmap _ hp).2 (hψball _ hp) fun h => hψid _ (ht1.le.trans h)
  have hw1 : ∀ p : EuclideanSpace ℝ (Fin 4), ‖p‖ < 1 → ‖secondCoord p‖ < 1 := fun p hp => by
    nlinarith [norm_sq_eq p, norm_nonneg (secondCoord p), norm_nonneg p]
  refine ⟨opening F ε ρ, closing F ε ρ,
    continuousOn_fibreMap ht1 hopenP
      (continuousOn_radialShift (continuous_const.mul (continuous_const.max
        (continuous_const.sub (continuous_id.div_const _))))) fun w _ hw => hφid w hw.le,
    continuousOn_fibreMap ht1 hopenA
      ((continuousOn_radialShift (continuous_const.mul (continuous_const.max
        ((continuous_const.sub continuous_id).div_const _))).neg).mono fun w hw a ha hwa => by
          subst hwa; linarith [hw w ha, show ‖w - w‖ = 0 by simp]) fun w _ hw => hψid w hw.le,
    hOO', hO'O,
    fun p hp => norm_fibreMap_eq_one (hφball _) (fun h => hφid _ (ht1.le.trans h)) hp,
    ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun p hp => ?_⟩, fun x hx =>
      ((Finset.eventually_all F).2 fun a ha =>
        (continuous_secondCoord'.sub continuous_const).norm.continuousAt.eventually
          (eventually_gt_nhds (hρC a ha x hx))).mono fun p hp =>
        fibreMap_of_eq (radialShift_of_le hφ0 fun a ha => (hp a ha).le),
    {p | ‖p‖ < 1 ∧ t < ‖secondCoord p‖}, ?_, ?_, ?_, fun p hp =>
      fibreMap_of_eq (hφid _ hp.2.le)⟩
  · rw [interior_hollowBall F.finite_toSet hε]
    have hne : ∀ a ∈ F, secondCoord p ≠ a := fun a ha h => hp.2 ⟨a, ha, h⟩
    refine ⟨norm_fibreMap_lt_one (hφball _ (hw1 p (mem_ball_zero_iff.1 hp.1)))
      (mem_ball_zero_iff.1 hp.1), fun a ha => ?_⟩
    rw [opening, secondCoord_fibreMap]
    exact (hφmap _ hne).1 a ha
  · rw [← hOO' p fun a ha h => hp.2 ⟨a, ha, h⟩, hpq, hOO' q fun a ha h => hq.2 ⟨a, ha, h⟩]
  · rw [interior_hollowBall F.finite_toSet hε] at hp
    refine ⟨closing F ε ρ p, ⟨mem_ball_zero_iff.2 (norm_fibreMap_lt_one
      (hψball _ hp.2 (hw1 p hp.1)) hp.1), ?_⟩, hO'O p hp.2⟩
    rintro ⟨a, ha, h⟩
    rw [closing, secondCoord_fibreMap] at h
    exact (hψmap _ hp.2).1 a ha h
  · exact (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const continuous_secondCoord'.norm)
  · obtain ⟨s, hs1, hs2⟩ := exists_between ht1
    refine ⟨join 0 (s : ℂ), ?_, by simpa [abs_of_pos (ht0.trans hs1)] using hs1⟩
    have h : ‖join 0 (s : ℂ)‖ ^ 2 = s ^ 2 := by simp [norm_sq_join]
    show ‖join 0 (s : ℂ)‖ < 1
    nlinarith [norm_nonneg (join 0 (s : ℂ))]
  · rintro p ⟨hp1, hp2⟩
    refine ⟨mem_ball_zero_iff.2 hp1, ?_⟩
    rintro ⟨a, ha, h⟩
    linarith [hfar _ hp2.le a ha, show ‖secondCoord p - a‖ = 0 by simp [h]]

end Kirby.Straightening

end
