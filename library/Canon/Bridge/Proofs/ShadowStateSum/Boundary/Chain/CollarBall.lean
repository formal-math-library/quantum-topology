/-
A ball with collars on discs of its sphere.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.Pair

/-!
# A ball with collars

Collars put on discs of the sphere of a ball, whose open discs are apart, leave a ball: over each
disc the outer half of the cone is stretched over the collar, by straight lines in the meridian
half planes.  The new sphere is what is left of the old one with the sides and tops of the collars.

## Main definitions

* `Canon.ShadowRow.collarDomain`: the cylinder that parametrises a collar;
* `Canon.ShadowRow.collarStretch`: the stretching of the cylinder to double height.

## Main results

* `Canon.ShadowRow.exists_collaredBall`: the ball.
-/

open Set Metric Function Topology

noncomputable section

namespace Canon.ShadowRow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The disc times the unit interval. -/
def collarDomain : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ Icc 0 1

/-- The height of the top over a point of the disc at distance `ρ` from the centre. -/
private def topHeight (ρ : ℝ) : ℝ := min 2 (3 - 2 * ρ)

/-- The distance from the centre reached by the line from `ρ` at the parameter `u`. -/
private def lineRadius (ρ u : ℝ) : ℝ := ρ + u * (min (2 * ρ) 1 - ρ)

private theorem one_le_topHeight {ρ : ℝ} (h : ρ ≤ 1) : 1 ≤ topHeight ρ :=
  le_min (by norm_num) (by linarith)

private theorem line_inj {ρ ρ' u u' : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (hρ' : ρ' ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (hR : lineRadius ρ u = lineRadius ρ' u') (hH : u * topHeight ρ = u' * topHeight ρ') :
    ρ = ρ' ∧ u = u' := by
  obtain ⟨h0, h1⟩ := hρ
  obtain ⟨h0', h1'⟩ := hρ'
  obtain ⟨a0, a1⟩ := hu
  obtain ⟨a0', a1'⟩ := hu'
  suffices h : ρ = ρ' by
    subst h
    exact ⟨rfl, mul_right_cancel₀ (zero_lt_one.trans_le (one_le_topHeight h1)).ne' hH⟩
  rcases le_total ρ (1 / 2) with hr | hr <;> rcases le_total ρ' (1 / 2) with hr' | hr'
  · simp only [lineRadius, topHeight, min_eq_left (by linarith : 2 * ρ ≤ 1),
      min_eq_left (by linarith : 2 * ρ' ≤ 1), min_eq_left (by linarith : (2 : ℝ) ≤ 3 - 2 * ρ),
      min_eq_left (by linarith : (2 : ℝ) ≤ 3 - 2 * ρ')] at hR hH
    obtain rfl : u = u' := by linarith
    nlinarith
  · simp only [lineRadius, topHeight, min_eq_left (by linarith : 2 * ρ ≤ 1),
      min_eq_right (by linarith : 1 ≤ 2 * ρ'), min_eq_left (by linarith : (2 : ℝ) ≤ 3 - 2 * ρ),
      min_eq_right (by linarith : 3 - 2 * ρ' ≤ 2)] at hR hH
    nlinarith [mul_nonneg a0 (by linarith : (0 : ℝ) ≤ 1 / 2 - ρ),
      mul_nonneg a0' (by linarith : (0 : ℝ) ≤ ρ' - 1 / 2),
      mul_le_mul_of_nonneg_right a1' (by linarith : (0 : ℝ) ≤ ρ' - 1 / 2)]
  · simp only [lineRadius, topHeight, min_eq_right (by linarith : 1 ≤ 2 * ρ),
      min_eq_left (by linarith : 2 * ρ' ≤ 1), min_eq_right (by linarith : 3 - 2 * ρ ≤ 2),
      min_eq_left (by linarith : (2 : ℝ) ≤ 3 - 2 * ρ')] at hR hH
    nlinarith [mul_nonneg a0' (by linarith : (0 : ℝ) ≤ 1 / 2 - ρ'),
      mul_nonneg a0 (by linarith : (0 : ℝ) ≤ ρ - 1 / 2),
      mul_le_mul_of_nonneg_right a1 (by linarith : (0 : ℝ) ≤ ρ - 1 / 2)]
  · simp only [lineRadius, topHeight, min_eq_right (by linarith : 1 ≤ 2 * ρ),
      min_eq_right (by linarith : 1 ≤ 2 * ρ'), min_eq_right (by linarith : 3 - 2 * ρ ≤ 2),
      min_eq_right (by linarith : 3 - 2 * ρ' ≤ 2)] at hR hH
    have key : (ρ - ρ') * (3 - 2 * ρ' - u) = 0 := by
      linear_combination (3 - 2 * ρ') * hR - (1 - ρ') * hH
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · -- then `u = 1` and `ρ' = 1`
      have hu1 : u = 1 := by linarith
      have hp : ρ' = 1 := by linarith
      subst hu1 hp
      nlinarith

private theorem line_surj {R H : ℝ} (hR : R ∈ Icc (0 : ℝ) 1) (hH : H ∈ Icc (0 : ℝ) 2) :
    ∃ ρ ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, lineRadius ρ u = R ∧ u * topHeight ρ = H := by
  obtain ⟨a, ha0, ha1, hHa, hend⟩ : ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ H ≤ topHeight a ∧
      lineRadius a (H / topHeight a) = 1 := by
    rcases le_total H 1 with h | h
    · refine ⟨1, zero_le_one, le_rfl, h.trans (one_le_topHeight le_rfl), ?_⟩
      norm_num [lineRadius, topHeight]
    · refine ⟨(3 - H) / 2, by linarith [hH.2], by linarith, ?_, ?_⟩
      · rw [topHeight, min_eq_right (by linarith [hH.2])]
        linarith
      · rw [lineRadius, topHeight, min_eq_right (by linarith [hH.2]),
          min_eq_right (by linarith [hH.2])]
        rw [show (3 : ℝ) - 2 * ((3 - H) / 2) = H by ring, div_self (by linarith : H ≠ 0)]
        ring
  have hc : ContinuousOn (fun ρ => lineRadius ρ (H / topHeight ρ)) (Icc 0 a) := by
    unfold lineRadius topHeight
    refine continuousOn_id.add ((continuousOn_const.div (by fun_prop) fun ρ hρ => ?_).mul
      (by fun_prop))
    exact (zero_lt_one.trans_le (one_le_topHeight (hρ.2.trans ha1))).ne'
  have h0 : lineRadius 0 (H / topHeight 0) = 0 := by simp [lineRadius]
  obtain ⟨ρ, hρ, e⟩ := intermediate_value_Icc ha0 hc (show R ∈ Icc _ _ by rwa [h0, hend])
  have hm := zero_lt_one.trans_le (one_le_topHeight (hρ.2.trans ha1))
  refine ⟨ρ, ⟨hρ.1, hρ.2.trans ha1⟩, H / topHeight ρ, ⟨div_nonneg hH.1 hm.le, ?_⟩, e,
    div_mul_cancel₀ _ hm.ne'⟩
  rw [div_le_one hm]
  refine hHa.trans (min_le_min le_rfl ?_)
  linarith [hρ.2]

/-- The cylinder stretched to double height by straight lines from its bottom to the sides and
top of the doubled one, holding the bottom and the lower sides. -/
def collarStretch (p : ℂ × ℝ) : ℂ × ℝ :=
  ((1 + p.2 * ((max ‖p.1‖ (1 / 2))⁻¹ - 1)) • p.1, p.2 * min 2 (3 - 2 * ‖p.1‖))

theorem continuous_collarStretch : Continuous collarStretch := by
  unfold collarStretch
  have h : Continuous fun p : ℂ × ℝ => (max ‖p.1‖ (1 / 2))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun p =>
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)).ne'
  fun_prop

theorem collarStretch_of_norm_eq {p : ℂ × ℝ} (h : ‖p.1‖ = 1 ∨ p.2 = 0) : collarStretch p = p := by
  obtain ⟨z, u⟩ := p
  rcases h with h | h <;> simp at h <;> norm_num [collarStretch, h]

private theorem one_le_factor {p : ℂ × ℝ} (hp : p ∈ collarDomain) :
    1 ≤ 1 + p.2 * ((max ‖p.1‖ (1 / 2))⁻¹ - 1) := by
  have h : max ‖p.1‖ (1 / 2) ≤ 1 := max_le (mem_closedBall_zero_iff.1 hp.1) (by norm_num)
  have h' : (0 : ℝ) < max ‖p.1‖ (1 / 2) := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)
  nlinarith [(one_le_inv₀ h').2 h, hp.2.1]

private theorem norm_collarStretch {p : ℂ × ℝ} (hp : p ∈ collarDomain) :
    ‖(collarStretch p).1‖ = lineRadius ‖p.1‖ p.2 := by
  show ‖(_ : ℝ) • p.1‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (one_le_factor hp))]
  rcases le_total ‖p.1‖ (1 / 2) with h | h
  · rw [max_eq_right h, lineRadius, min_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, lineRadius, min_eq_right (by linarith)]
    field_simp

theorem injOn_collarStretch : InjOn collarStretch collarDomain := by
  intro p hp q hq e
  have e1 : lineRadius ‖p.1‖ p.2 = lineRadius ‖q.1‖ q.2 := by
    rw [← norm_collarStretch hp, ← norm_collarStretch hq, e]
  obtain ⟨h1, h2⟩ := line_inj ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hp.1⟩
    ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hq.1⟩ hp.2 hq.2 e1 (congrArg Prod.snd e)
  refine Prod.ext ?_ h2
  have e3 := congrArg Prod.fst e
  simp only [collarStretch] at e3
  rw [← h1, ← h2] at e3
  exact smul_right_injective ℂ (zero_lt_one.trans_le (one_le_factor hp)).ne' e3

theorem image_collarStretch : collarStretch '' collarDomain = closedBall 0 1 ×ˢ Icc 0 2 := by
  refine Subset.antisymm (image_subset_iff.2 fun p hp => ?_) fun w hw => ?_
  · have hm := one_le_topHeight (mem_closedBall_zero_iff.1 hp.1)
    refine ⟨mem_closedBall_zero_iff.2 ?_, mul_nonneg hp.2.1 (zero_le_one.trans hm), ?_⟩
    · rw [norm_collarStretch hp, lineRadius]
      nlinarith [min_le_right (2 * ‖p.1‖) 1, hp.2.1, hp.2.2, mem_closedBall_zero_iff.1 hp.1]
    · exact (mul_le_of_le_one_left (zero_le_one.trans hm) hp.2.2).trans (min_le_left _ _)
  · obtain ⟨ρ, hρ, u, hu, hR, hH⟩ :=
      line_surj ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hw.1⟩ hw.2
    set z : ℂ := (ρ / ‖w.1‖) • w.1
    have hz : ‖z‖ = ρ := by
      rcases eq_or_ne ‖w.1‖ 0 with h | h
      · have : ρ = 0 := by
          rw [h] at hR
          simp only [lineRadius] at hR
          nlinarith [le_min (by linarith [hρ.1] : ρ ≤ 2 * ρ) hρ.2, hu.1, hρ.1]
        simp [z, norm_eq_zero.1 h, this]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hρ.1 (norm_nonneg _)),
          div_mul_cancel₀ _ h]
    have hp : (z, u) ∈ collarDomain := ⟨mem_closedBall_zero_iff.2 (hz ▸ hρ.2), hu⟩
    refine ⟨(z, u), hp, Prod.ext ?_ (by simpa [collarStretch, hz, topHeight] using hH)⟩
    have h := norm_collarStretch hp
    simp only [hz, hR] at h
    simp only [collarStretch, z, smul_smul] at h ⊢
    rcases eq_or_ne ‖w.1‖ 0 with h0 | h0
    · simp [norm_eq_zero.1 h0]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (zero_le_one.trans (one_le_factor hp)) (div_nonneg hρ.1 (norm_nonneg _)))] at h
      rw [mul_eq_right₀ h0 |>.1 h, one_smul]

/-- The top of the stretched cylinder is the sides and the top of the upper half. -/
theorem collarStretch_top_iff {p : ℂ × ℝ} (hp : p ∈ collarDomain) (hh : 1 ≤ (collarStretch p).2) :
    p.2 = 1 ↔ ‖(collarStretch p).1‖ = 1 ∨ (collarStretch p).2 = 2 := by
  have h1 := mem_closedBall_zero_iff.1 hp.1
  rw [norm_collarStretch hp]
  simp only [collarStretch, lineRadius] at hh ⊢
  rcases le_total ‖p.1‖ (1 / 2) with h | h
  · rw [min_eq_left (by linarith : (2 : ℝ) ≤ 3 - 2 * ‖p.1‖), min_eq_left (by linarith)] at *
    refine ⟨fun e => .inr (by rw [e]; norm_num), fun e => ?_⟩
    rcases e with e | e <;> nlinarith [hp.2.2, hp.2.1]
  · rw [min_eq_right (by linarith : 3 - 2 * ‖p.1‖ ≤ 2), min_eq_right (by linarith)] at *
    refine ⟨fun e => .inl (by rw [e]; ring), fun e => ?_⟩
    rcases e with e | e <;> nlinarith [hp.2.2, hp.2.1]

variable {Y ι : Type*} [TopologicalSpace Y]

/-- **A ball with collars on discs of its sphere** is a ball, whose sphere is the old one less
the open discs, with the sides and tops of the collars. -/
theorem exists_collaredBall [T2Space Y] [Finite ι] {Q : Set Y} {φ : E3 → Y}
    (hφc : ContinuousOn φ (closedBall 0 1)) (hφ : BijOn φ (closedBall 0 1) Q)
    {δ : ι → ℂ → TwoSphere} (hδ : ∀ i, IsDiscMap (δ i))
    (hapart : ∀ i j, i ≠ j → ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1, δ i z ≠ δ j w)
    {c : ι → ℂ × ℝ → Y} (hc : ∀ i, ContinuousOn (c i) collarDomain)
    (hci : ∀ i, InjOn (c i) collarDomain)
    (hc0 : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, c i (z, 0) = φ (δ i z))
    (hcQ : ∀ i, ∀ p ∈ collarDomain, c i p ∈ Q → p.2 = 0)
    (hcd : ∀ i j, i ≠ j → ∀ p ∈ collarDomain, ∀ q ∈ collarDomain, c i p = c j q → p.2 = 0) :
    ∃ ψ : E3 → Y, ContinuousOn ψ (closedBall 0 1) ∧
      BijOn ψ (closedBall 0 1) (Q ∪ ⋃ i, c i '' collarDomain) ∧
      ψ '' sphere 0 1 = φ '' (Subtype.val '' (⋃ i, δ i '' ball 0 1)ᶜ) ∪
        ⋃ i, c i '' (sphere 0 1 ×ˢ Icc 0 1 ∪ closedBall 0 1 ×ˢ {1}) := by
  classical
  -- the outer half of the cone over a disc, and where it goes
  let q : ι → ℂ × ℝ → E3 := fun i p => ((1 + p.2) / 2) • (δ i p.1 : E3)
  let G : ι → ℂ × ℝ → Y := fun i w =>
    if w.2 ≤ 1 then φ (q i w) else c i (w.1, w.2 - 1)
  have hqn : ∀ i p, p.2 ∈ Icc (-1 : ℝ) 1 → ‖q i p‖ = (1 + p.2) / 2 := fun i p hp => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 (δ i p.1).2, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hp.1])]
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) le_rfl
  have hqm : ∀ i, ∀ p ∈ collarDomain, q i p ∈ closedBall (0 : E3) 1 := fun i p hp =>
    mem_closedBall_zero_iff.2 (by rw [hqn i p (hsub hp.2)]; linarith [hp.2.2])
  have hqc : ∀ i, ContinuousOn (q i) (closedBall 0 1 ×ˢ univ) := fun i =>
    ((continuous_const.add continuous_snd).div_const _).continuousOn.smul
      (continuous_subtype_val.comp_continuousOn
        ((hδ i).continuousOn.comp continuous_fst.continuousOn fun p hp => hp.1))
  have hqi : ∀ i j p r, p ∈ collarDomain → r ∈ collarDomain → q i p = q j r →
      p.2 = r.2 ∧ δ i p.1 = δ j r.1 := by
    intro i j p r hp hr e
    have h : p.2 = r.2 := by
      have := congrArg norm e
      rw [hqn i p (hsub hp.2), hqn j r (hsub hr.2)] at this
      linarith
    refine ⟨h, Subtype.ext (smul_right_injective E3
      (ne_of_gt (by linarith [hp.2.1] : 0 < (1 + p.2) / 2)) ?_)⟩
    show ((1 + p.2) / 2) • (δ i p.1 : E3) = _
    rw [show ((1 + p.2) / 2) • (δ i p.1 : E3) = q j r from e]
    simp only [q, h]
  have hlow : ∀ (_ : ι) (w : ℂ × ℝ), w ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 2 → w.2 ≤ 1 →
      w ∈ collarDomain := fun _ w hw h => ⟨hw.1, hw.2.1, h⟩
  have hupp : ∀ (w : ℂ × ℝ), w ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 2 → 1 ≤ w.2 →
      (w.1, w.2 - 1) ∈ collarDomain := fun w hw h => ⟨hw.1, by linarith, by linarith [hw.2.2]⟩
  have hGc : ∀ i, ContinuousOn (G i) (closedBall 0 1 ×ˢ Icc 0 2) := fun i => by
    refine ContinuousOn.if (fun w hw => ?_) ?_ ?_
    · obtain ⟨hwD, hwf⟩ := hw
      have h1 : w.2 = 1 := frontier_le_subset_eq continuous_snd continuous_const hwf
      rw [h1, sub_self, hc0 i _ hwD.1]
      congr 1
      simp [q, h1]
    · refine hφc.comp ((hqc i).mono fun w hw => ⟨hw.1.1, mem_univ _⟩) fun w hw => hqm i w ?_
      refine hlow i w hw.1 ?_
      exact (IsClosed.closure_subset_iff (isClosed_le continuous_snd continuous_const)).2
        Subset.rfl hw.2
    · refine (hc i).comp (Continuous.continuousOn (by fun_prop)) fun w hw => hupp w hw.1 ?_
      exact (IsClosed.closure_subset_iff (isClosed_le continuous_const continuous_snd)).2
        (fun x hx => show (1 : ℝ) ≤ x.2 from (not_le.1 (show ¬ x.2 ≤ 1 from hx)).le) hw.2
  have hGi : ∀ i, InjOn (G i) (closedBall 0 1 ×ˢ Icc 0 2) := by
    intro i v hv w hw e
    simp only [G] at e
    split_ifs at e with h h' h'
    · obtain ⟨h2, h1⟩ := hqi i i v w (hlow i v hv h) (hlow i w hw h')
        (hφ.injOn (hqm i v (hlow i v hv h)) (hqm i w (hlow i w hw h')) e)
      exact Prod.ext ((hδ i).injOn hv.1 hw.1 h1) h2
    · have := hcQ i _ (hupp w hw (not_le.1 h').le)
        (e ▸ hφ.mapsTo (hqm i v (hlow i v hv h)))
      exact absurd (by linarith : w.2 ≤ 1) h'
    · have := hcQ i _ (hupp v hv (not_le.1 h).le)
        (e.symm ▸ hφ.mapsTo (hqm i w (hlow i w hw h')))
      exact absurd (by linarith : v.2 ≤ 1) h
    · have := hci i (hupp v hv (not_le.1 h).le) (hupp w hw (not_le.1 h').le) e
      simp only [Prod.mk.injEq, sub_left_inj] at this
      exact Prod.ext this.1 this.2
  let F : ι → ℂ × ℝ → Y := fun i => G i ∘ collarStretch
  have hst : MapsTo collarStretch collarDomain (closedBall 0 1 ×ˢ Icc 0 2) := fun p hp =>
    image_collarStretch ▸ mem_image_of_mem _ hp
  have hFrim : ∀ i, ∀ p ∈ collarDomain, ‖p.1‖ = 1 ∨ p.2 = 0 → F i p = φ (q i p) := fun i p hp h => by
    simp only [F, G, comp_apply, collarStretch_of_norm_eq h, if_pos hp.2.2]
  -- two such halves meet over the rims only
  have hrim : ∀ i j, ∀ p ∈ collarDomain, ∀ r ∈ collarDomain, q i p = q j r → i ≠ j →
      ‖p.1‖ = 1 := fun i j p hp r hr e hij =>
    (mem_closedBall_zero_iff.1 hp.1).antisymm (not_lt.1 fun h =>
      hapart i j hij p.1 (mem_ball_zero_iff.2 h) r.1 hr.1 (hqi i j p r hp hr e).2)
  let T : ι → Set E3 := fun i => q i '' collarDomain
  let A₀ : Set E3 := closedBall 0 (1 / 2) ∪
    (fun s : ℝ × TwoSphere => s.1 • (s.2 : E3)) '' (Icc 0 1 ×ˢ (⋃ i, δ i '' ball 0 1)ᶜ)
  have hopen : IsOpen (⋃ i, δ i '' ball 0 1) :=
    isOpen_iUnion fun i => (hδ i).isOpen_image_ball hasPlaneCharts_sphere
  have hA₀ : IsCompact A₀ := (isCompact_closedBall _ _).union
    ((isCompact_Icc.prod hopen.isClosed_compl.isCompact).image
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))
  have hcov : closedBall (0 : E3) 1 = A₀ ∪ ⋃ i, T i := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset (union_subset
      (closedBall_subset_closedBall (by norm_num)) ?_) (iUnion_subset fun i =>
        image_subset_iff.2 fun p hp => hqm i p hp))
    · rcases le_total ‖x‖ (1 / 2) with h | h
      · exact .inl (.inl (mem_closedBall_zero_iff.2 h))
      · have hn : ‖x‖ ≠ 0 := by linarith
        let s : TwoSphere := ⟨‖x‖⁻¹ • x, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
        have hs : ‖x‖ • (s : E3) = x := smul_inv_smul₀ hn x
        by_cases hm : s ∈ ⋃ i, δ i '' ball 0 1
        · obtain ⟨i, z, hz, hzs⟩ := mem_iUnion.1 hm
          refine .inr (mem_iUnion.2 ⟨i, (z, 2 * ‖x‖ - 1), ⟨ball_subset_closedBall hz,
            by linarith, by linarith [mem_closedBall_zero_iff.1 hx]⟩, ?_⟩)
          simp only [q, hzs]
          rw [show (1 + (2 * ‖x‖ - 1)) / 2 = ‖x‖ by ring, hs]
        · exact .inl (.inr ⟨(‖x‖, s), ⟨⟨norm_nonneg _, mem_closedBall_zero_iff.1 hx⟩, hm⟩, hs⟩)
    · rintro _ ⟨⟨r, s⟩, ⟨hr, -⟩, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 s.2, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hr.1]
      exact hr.2
  -- a point of `A₀` in such a half is on its rim or bottom
  have hA₀T : ∀ i, ∀ p ∈ collarDomain, q i p ∈ A₀ → ‖p.1‖ = 1 ∨ p.2 = 0 := by
    intro i p hp h
    by_contra! hne
    obtain ⟨h1, h2⟩ := hne
    have hp1 : p.1 ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hp.1).lt_of_ne h1)
    have hp2 : 0 < p.2 := hp.2.1.lt_of_ne' h2
    rcases h with h | ⟨⟨r, s⟩, ⟨hr, hs⟩, e⟩
    · rw [mem_closedBall_zero_iff, hqn i p (hsub hp.2)] at h
      linarith
    · have hn := congrArg norm e
      simp only [norm_smul, mem_sphere_zero_iff_norm.1 s.2, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hr.1, hqn i p (hsub hp.2)] at hn
      subst hn
      have : s = δ i p.1 := Subtype.ext (smul_right_injective E3
        (by linarith : (1 + p.2) / 2 ≠ 0) e)
      exact hs (mem_iUnion.2 ⟨i, p.1, hp1, this.symm⟩)
  let ψ : E3 → Y := fun x => if h : ∃ i, ∃ p ∈ collarDomain, q i p = x then
      F h.choose h.choose_spec.choose else φ x
  have hψT : ∀ i, ∀ p ∈ collarDomain, ψ (q i p) = F i p := by
    intro i p hp
    have h : ∃ j, ∃ r ∈ collarDomain, q j r = q i p := ⟨i, p, hp, rfl⟩
    simp only [ψ, dif_pos h]
    obtain ⟨hr, e⟩ := h.choose_spec.choose_spec
    have aux : ∀ j, ∀ r ∈ collarDomain, q j r = q i p → F j r = F i p := by
      intro j r hr' e'
      by_cases hij : j = i
      · rw [hij] at e' ⊢
        obtain ⟨h2, h1⟩ := hqi i i r p hr' hp e'
        rw [show r = p from Prod.ext ((hδ i).injOn hr'.1 hp.1 h1) h2]
      · rw [hFrim j r hr' (.inl (hrim j i r hr' p hp e' hij)),
          hFrim i p hp (.inl (hrim i j p hp r hr' e'.symm (Ne.symm hij))), e']
    exact aux _ _ hr e
  have hψA : EqOn ψ φ A₀ := fun x hx => by
    by_cases h : ∃ i, ∃ p ∈ collarDomain, q i p = x
    · obtain ⟨i, p, hp, rfl⟩ := h
      rw [hψT i p hp, hFrim i p hp (hA₀T i p hp hx)]
    · simp only [ψ, dif_neg h]
  have hqT : ∀ i, InjOn (q i) collarDomain := fun i p hp r hr e =>
    Prod.ext ((hδ i).injOn hp.1 hr.1 (hqi i i p r hp hr e).2) (hqi i i p r hp hr e).1
  have hAB : A₀ ⊆ closedBall 0 1 := hcov ▸ subset_union_left
  have hFQ : ∀ i, ∀ p ∈ collarDomain, (F i p ∈ Q ↔ (collarStretch p).2 ≤ 1) := by
    intro i p hp
    simp only [F, G, comp_apply]
    split_ifs with h
    · exact iff_of_true (hφ.mapsTo (hqm i _ (hlow i _ (hst hp) h))) h
    · refine iff_of_false (fun hm => h ?_) h
      have := hcQ i _ (hupp _ (hst hp) (not_le.1 h).le) hm
      linarith
  have hFlow : ∀ i, ∀ p ∈ collarDomain, (collarStretch p).2 ≤ 1 →
      F i p = φ (q i (collarStretch p)) := fun i p hp h => by simp only [F, G, comp_apply, if_pos h]
  refine ⟨ψ, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hcov]
    refine ((hφc.mono hAB).congr hψA).union_of_isClosed ?_ hA₀.isClosed
      (isClosed_iUnion_of_finite fun i => (IsCompact.image_of_continuousOn
        ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc)
        ((hqc i).mono fun p hp => ⟨hp.1, mem_univ _⟩)).isClosed)
    refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _) (fun i => ?_) fun i => ?_
    · exact (IsCompact.image_of_continuousOn ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc)
        ((hqc i).mono fun p hp => ⟨hp.1, mem_univ _⟩)).isClosed
    · have hq : ContinuousOn (q i) collarDomain := (hqc i).mono fun p hp => ⟨hp.1, mem_univ _⟩
      refine (((hGc i).comp continuous_collarStretch.continuousOn hst).comp
        (Canon.continuousOn_invFunOn ((isCompact_closedBall _ _).prod isCompact_Icc) hq (hqT i))
        fun x hx => invFunOn_mem hx).congr fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := hx
      change ψ (q i p) = (G i ∘ collarStretch) (invFunOn (q i) collarDomain (q i p))
      rw [(hqT i).leftInvOn_invFunOn hp]
      exact hψT i p hp
  · intro x hx
    rcases hcov.subset hx with h | h
    · exact .inl (hψA h ▸ hφ.mapsTo hx)
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
      rw [hψT i p hp]
      rcases le_total (collarStretch p).2 1 with h' | h'
      · exact .inl ((hFQ i p hp).2 h')
      · rcases h'.eq_or_lt with h'' | h''
        · exact .inl ((hFQ i p hp).2 h''.ge)
        · refine .inr (mem_iUnion.2 ⟨i, _, hupp _ (hst hp) h', ?_⟩)
          simp only [F, G, comp_apply, if_neg h''.not_ge]
  · -- where a point goes determines it
    have key : ∀ i, ∀ p ∈ collarDomain, ∀ y ∈ A₀, F i p = φ y → q i p = y := by
      intro i p hp y hy e
      have hle := (hFQ i p hp).1 (e ▸ hφ.mapsTo (hAB hy))
      rw [hFlow i p hp hle] at e
      have e' := hφ.injOn (hqm i _ (hlow i _ (hst hp) hle)) (hAB hy) e
      have hb := hA₀T i _ (hlow i _ (hst hp) hle) (e' ▸ hy)
      rwa [injOn_collarStretch (hlow i _ (hst hp) hle) hp (collarStretch_of_norm_eq hb)] at e'
    intro x hx y hy e
    rcases hcov.subset hx with hx' | hx' <;> rcases hcov.subset hy with hy' | hy'
    · exact hφ.injOn hx hy (by rw [← hψA hx', ← hψA hy', e])
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy'
      rw [hψT i p hp, hψA hx'] at e
      exact (key i p hp x hx' e.symm).symm
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx'
      rw [hψT i p hp, hψA hy'] at e
      exact key i p hp y hy' e
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx'
      obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 hy'
      rw [hψT i p hp, hψT j r hr] at e
      by_cases hij : i = j
      · subst hij
        rw [injOn_collarStretch hp hr (hGi i (hst hp) (hst hr) e)]
      by_cases hle : (collarStretch p).2 ≤ 1
      · have hle' := (hFQ j r hr).1 (e ▸ (hFQ i p hp).2 hle)
        rw [hFlow i p hp hle, hFlow j r hr hle'] at e
        have hv := hlow i _ (hst hp) hle
        have hw := hlow j _ (hst hr) hle'
        have e' := hφ.injOn (hqm i _ hv) (hqm j _ hw) e
        rwa [← injOn_collarStretch hv hp (collarStretch_of_norm_eq (.inl (hrim i j _ hv _ hw e' hij))),
          ← injOn_collarStretch hw hr
            (collarStretch_of_norm_eq (.inl (hrim j i _ hw _ hv e'.symm (Ne.symm hij))))]
      · have hle' : ¬ (collarStretch r).2 ≤ 1 := fun h => hle ((hFQ i p hp).1 (e ▸ (hFQ j r hr).2 h))
        simp only [F, G, comp_apply, if_neg hle, if_neg hle'] at e
        have := hcd i j hij _ (hupp _ (hst hp) (not_le.1 hle).le) _
          (hupp _ (hst hr) (not_le.1 hle').le) e
        exact absurd (by linarith : (collarStretch p).2 ≤ 1) hle
  · rintro y (hy | hy)
    · obtain ⟨x, hx, rfl⟩ := hφ.surjOn hy
      rcases hcov.subset hx with h | h
      · exact ⟨x, hx, hψA h⟩
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
        obtain ⟨r, hr, e⟩ := image_collarStretch.superset
          (show p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 2 from ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩)
        refine ⟨q i r, hqm i r hr, ?_⟩
        rw [hψT i r hr, hFlow i r hr (e.symm ▸ hp.2.2), e]
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨r, hr, e⟩ := image_collarStretch.superset
        (show (p.1, p.2 + 1) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 2 from
          ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩)
      refine ⟨q i r, hqm i r hr, ?_⟩
      rw [hψT i r hr]
      show G i (collarStretch r) = _
      rw [e]
      rcases hp.2.1.eq_or_lt with h | h
      · simp only [G, ← h, zero_add, le_refl, if_true]
        rw [show p = (p.1, 0) from Prod.ext rfl h.symm, hc0 i _ hp.1]
        congr 1
        simp [q]
      · simp only [G, if_neg (show ¬ p.2 + 1 ≤ 1 by linarith), add_sub_cancel_right]
  · refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) (union_subset ?_ ?_)
    · have hxB : x ∈ closedBall (0 : E3) 1 := sphere_subset_closedBall hx
      by_cases hm : (⟨x, hx⟩ : TwoSphere) ∈ ⋃ i, δ i '' ball 0 1
      · obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 hm
        have hp : (z, (1 : ℝ)) ∈ collarDomain := ⟨ball_subset_closedBall hz, zero_le_one, le_rfl⟩
        have hx' : q i (z, 1) = x := by simp [q, e]
        have hu : 1 ≤ (collarStretch (z, 1)).2 := by
          simp only [collarStretch, one_mul]
          exact one_le_topHeight (mem_closedBall_zero_iff.1 hp.1)
        rw [mem_preimage]
        rw [← hx', hψT i _ hp]
        refine .inr (mem_iUnion.2 ⟨i, ((collarStretch (z, 1)).1, (collarStretch (z, 1)).2 - 1), ?_, ?_⟩)
        · rcases (collarStretch_top_iff hp hu).1 rfl with h | h
          · exact .inl ⟨mem_sphere_zero_iff_norm.2 h, (hupp _ (hst hp) hu).2⟩
          · exact .inr ⟨(hst hp).1, show (collarStretch (z, 1)).2 - 1 ∈ ({1} : Set ℝ) by
              rw [h]; norm_num⟩
        · rcases hu.eq_or_lt with h | h
          · simp only [F, G, comp_apply, ← h, le_refl, if_true, sub_self]
            rw [hc0 i _ (hst hp).1]
            simp [q, ← h]
          · simp only [F, G, comp_apply, if_neg h.not_ge]
      · refine .inl ⟨x, ⟨⟨x, hx⟩, hm, rfl⟩, (hψA (.inr ⟨(1, ⟨x, hx⟩),
          ⟨⟨zero_le_one, le_rfl⟩, hm⟩, one_smul ℝ x⟩)).symm⟩
    · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, s.2, hψA (.inr ⟨(1, s), ⟨⟨zero_le_one, le_rfl⟩, hs⟩, one_smul ℝ (s : E3)⟩)⟩
    · refine iUnion_subset fun i => image_subset_iff.2 fun p hp => ?_
      have hp' : p ∈ collarDomain := hp.elim (fun h => ⟨sphere_subset_closedBall h.1, h.2⟩)
        fun h => ⟨h.1, by rw [h.2]; exact ⟨zero_le_one, le_rfl⟩⟩
      obtain ⟨r, hr, e⟩ := image_collarStretch.superset
        (show (p.1, p.2 + 1) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 2 from
          ⟨hp'.1, by linarith [hp'.2.1], by linarith [hp'.2.2]⟩)
      have h1 : r.2 = 1 := by
        refine (collarStretch_top_iff hr (by rw [e]; linarith [hp'.2.1])).2 ?_
        rw [e]
        rcases hp with h | h
        · exact .inl (mem_sphere_zero_iff_norm.1 h.1)
        · exact .inr (by rw [show p.2 = 1 from h.2]; norm_num)
      refine ⟨q i r, mem_sphere_zero_iff_norm.2 (by rw [hqn i r (hsub hr.2), h1]; norm_num), ?_⟩
      rw [hψT i r hr]
      show G i (collarStretch r) = c i p
      rw [e]
      rcases hp'.2.1.eq_or_lt with h | h
      · simp only [G, ← h, zero_add, le_refl, if_true]
        rw [show p = (p.1, 0) from Prod.ext rfl h.symm, hc0 i _ hp'.1]
        congr 1
        simp [q]
      · simp only [G, if_neg (show ¬ p.2 + 1 ≤ 1 by linarith), add_sub_cancel_right]

end Canon.ShadowRow

end
