/-
The common values of two braids.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.DiscWinding
import Canon.Lemmas.EmbeddedContact.Adjunction.LogPoint
import Canon.Lemmas.EmbeddedContact.Ends.StrandProducts
import Canon.Lemmas.EmbeddedContact.Ends.TubeLift
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex

/-!
# The common values of two braids

Functions on a half-plane whose product has the period `i` and tends to a number other than zero at
infinity have as many zeros in one period, counted with signs, as the product turns back along the
border.  For the differences of the strands of two braids that close up at infinity, one of them
shifted a little, this is the number of their common values.

## Main definitions

* `EmbeddedContact.strandDifference g g' e q`: the difference of two strands.

## Main results

* `EmbeddedContact.exists_sum_sign_eq`: zeros of periodic products.
* `EmbeddedContact.exists_strandDifference`: common values of two braids.
-/

open BorderedFloer.Strips.Adjunction Complex Filter Set Topology

noncomputable section

namespace EmbeddedContact

/-- **The zeros of a periodic product** on a half-plane, counted with signs. -/
theorem exists_sum_sign_eq {ι : Type*} [Fintype ι] {f : ι → ℂ → ℂ} {x₀ x₁ : ℝ} {c : ℂ} {W : ℤ}
    (hx : x₀ < x₁) (hf : ∀ i b, x₀ < b.re → ContinuousAt (f i) b)
    (hd : ∀ i b, x₁ < b.re → f i b = 0 →
      DifferentiableAt ℝ (f i) b ∧ (fderiv ℝ (f i) b).det ≠ 0)
    (hp : Function.Periodic (fun b => ∏ i, f i b) I)
    (hlim : Tendsto (fun b => ∏ i, f i b) (comap re atTop) (𝓝 c)) (hc : c ≠ 0)
    (hW : Ends.HasWinding (fun τ => ∏ i, f i (x₁ + τ * I)) 1 W) :
    ∃ B : Finset (ℂ × ι), (∀ q, q ∈ B ↔
        x₁ < q.1.re ∧ q.1.im ∈ Ico (-(1 / 2) : ℝ) (1 / 2) ∧ f q.2 q.1 = 0) ∧
      ∑ q ∈ B, (SignType.sign (fderiv ℝ (f q.2) q.1).det : ℤ) = -W := by
  classical
  have hop (x : ℝ) : IsOpen {b : ℂ | x < b.re} := isOpen_lt continuous_const continuous_re
  let μ (i : ι) (b : ℂ) : ℤ := if f i b = 0 then SignType.sign (fderiv ℝ (f i) b).det else 0
  have hord (i : ι) {b : ℂ} (hb : x₁ < b.re) : HasOrder (f i) b (μ i b) := by
    have h1 : ∀ᶠ z in 𝓝 b, ContinuousAt (f i) z := by
      filter_upwards [(hop x₀).mem_nhds (hx.trans hb)] with z hz using hf i z hz
    by_cases h0 : f i b = 0
    · simp only [μ, if_pos h0]
      exact hasOrder_sign_det (hd i b hb h0).1.hasFDerivAt h0 (hd i b hb h0).2
        (nhdsWithin_le_nhds h1)
    · simp only [μ, if_neg h0]
      exact hasOrder_zero_of_ne h1 h0
  let F (b : ℂ) : ℂ := ∏ i, f i b
  have hF {b : ℂ} (hb : x₀ < b.re) : ContinuousAt F b :=
    tendsto_finsetProd _ fun i _ => hf i b hb
  obtain ⟨X, hX⟩ := eventually_atTop.1 (eventually_comap.1 (hlim.eventually_ne hc))
  -- there are finitely many zeros
  let S (i : ι) : Set ℂ := {b | x₁ < b.re ∧ b.im ∈ Ico (-(1 / 2) : ℝ) (1 / 2) ∧ f i b = 0}
  have hS (i : ι) : (S i).Finite := by
    by_contra h1
    have hK : IsCompact (Icc x₁ X ×ℂ Icc (-(1 / 2) : ℝ) (1 / 2)) :=
      isCompact_Icc.reProdIm isCompact_Icc
    obtain ⟨b, hb, h2⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h1 hK fun b hb =>
      ⟨⟨hb.1.le, not_lt.1 fun h3 => hX b.re h3.le b rfl
        (Finset.prod_eq_zero (Finset.mem_univ i) hb.2.2)⟩, Ico_subset_Icc_self hb.2.1⟩
    have h3 : ∃ᶠ y in 𝓝[≠] b, f i y = 0 :=
      (accPt_iff_frequently_nhdsNE.1 h2).mono fun y hy => hy.2.2
    have h4 : f i b = 0 := by
      by_contra h4
      exact h3 (nhdsWithin_le_nhds ((hf i b (hx.trans_le hb.1.1)).eventually_ne h4))
    have h5 : x₁ ≠ b.re := by
      rintro rfl
      refine hW.1 b.im ?_
      beta_reduce
      rw [re_add_im]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h4
    exact h3 (hord i (lt_of_le_of_ne hb.1.1 h5)).eventually_ne_zero
  have hfin : {q : ℂ × ι | x₁ < q.1.re ∧ q.1.im ∈ Ico (-(1 / 2) : ℝ) (1 / 2) ∧
      f q.2 q.1 = 0}.Finite := by
    refine (Set.finite_iUnion fun i => (hS i).image fun b => (b, i)).subset fun q hq => ?_
    exact mem_iUnion.2 ⟨q.2, q.1, hq, rfl⟩
  obtain ⟨B, hB⟩ := hfin.exists_finset
  refine ⟨B, hB, ?_⟩
  -- the coordinate in which infinity is the centre of a disc
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  let E (b : ℂ) : ℂ := exp (-(2 * Real.pi * b))
  let l (ζ : ℂ) : ℂ := -log ζ / (2 * Real.pi)
  have hl (ζ : ℂ) : (l ζ).re = -Real.log ‖ζ‖ / (2 * Real.pi) ∧
      (l ζ).im = -arg ζ / (2 * Real.pi) := by
    have h1 : l ζ = ((-(2 * Real.pi)⁻¹ : ℝ) : ℂ) * log ζ := by
      simp only [l]
      push_cast
      ring
    rw [h1, re_ofReal_mul, im_ofReal_mul, log_re, log_im]
    constructor <;> ring
  have hlim' (ζ : ℂ) : (l ζ).im ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := by
    rw [(hl ζ).2, mem_Ico, le_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
    constructor <;> linarith [arg_le_pi ζ, neg_pi_lt_arg ζ]
  have hEl {ζ : ℂ} (h0 : ζ ≠ 0) : E (l ζ) = ζ := by
    simp only [E, l]
    rw [mul_div_cancel₀ _ hπ, neg_neg, exp_log h0]
  have hlE {b : ℂ} (hb : b.im ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) : l (E b) = b := by
    have h1 : (-(2 * Real.pi * b) : ℂ).im = -(2 * Real.pi * b.im) := by simp
    have h2 : log (E b) = -(2 * Real.pi * b) := log_exp
      (by rw [h1]; nlinarith [Real.pi_pos, hb.2]) (by rw [h1]; nlinarith [Real.pi_pos, hb.1])
    simp only [l, h2, neg_neg]
    rw [mul_div_cancel_left₀ _ hπ]
  have hEp (b : ℂ) : ∃ n : ℤ, l (E b) = b + n * I := by
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero (-(2 * Real.pi * b))))
    refine ⟨-n, ?_⟩
    simp only [l, E, hn]
    field_simp
    push_cast
    ring
  have hFE {H : ℂ → ℂ} (hH : Function.Periodic H I) (b : ℂ) : H (l (E b)) = H b := by
    obtain ⟨n, hn⟩ := hEp b
    rw [hn]
    exact hH.int_mul n b
  -- a branch of the inverse near a point
  let G : ℂ → ℂ := Function.update (fun ζ => F (l ζ)) 0 c
  let β (ζ₀ ζ : ℂ) : ℂ := l ζ₀ - log (ζ / ζ₀) / (2 * Real.pi)
  have hβE {H : ℂ → ℂ} (hH : Function.Periodic H I) {ζ₀ : ℂ} (h0 : ζ₀ ≠ 0) :
      (fun ζ => H (l ζ)) =ᶠ[𝓝 ζ₀] fun ζ => H (β ζ₀ ζ) := by
    filter_upwards [isOpen_ne.mem_nhds h0] with ζ hζ
    have h1 : E (β ζ₀ ζ) = ζ := by
      have h2 : -(2 * Real.pi * β ζ₀ ζ) = -(2 * Real.pi * l ζ₀) + log (ζ / ζ₀) := by
        simp only [β]
        field_simp
        ring
      have h3 : exp (-(2 * Real.pi * l ζ₀)) = ζ₀ := hEl h0
      simp only [E]
      rw [h2, exp_add, h3, exp_log (div_ne_zero hζ h0), mul_div_cancel₀ _ h0]
    rw [← hFE hH (β ζ₀ ζ), h1]
  have hβ0 {ζ₀ : ℂ} (h0 : ζ₀ ≠ 0) : β ζ₀ ζ₀ = l ζ₀ := by simp [β, div_self h0]
  have hβd {ζ₀ : ℂ} (h0 : ζ₀ ≠ 0) : HasDerivAt (β ζ₀) (-(ζ₀⁻¹ / (2 * Real.pi))) ζ₀ := by
    have h1 := ((hasDerivAt_id ζ₀).div_const ζ₀).clog (by simp [div_self h0])
    simpa [β, div_self h0] using (h1.div_const (2 * Real.pi : ℂ)).const_sub (l ζ₀)
  have hFc {H : ℂ → ℂ} (hH : Function.Periodic H I) {ζ : ℂ} (h0 : ζ ≠ 0)
      (hl : ContinuousAt H (l ζ)) : ContinuousAt (fun ζ => H (l ζ)) ζ :=
    (hl.comp_of_eq (hβd h0).continuousAt (hβ0 h0)).congr (hβE hH h0).symm
  have hFo {ζ : ℂ} (h0 : ζ ≠ 0) (hl : x₁ < (l ζ).re) :
      HasOrder (fun ζ => F (l ζ)) ζ (∑ i, μ i (l ζ)) := by
    have h1 : HasOrder (fun z => β ζ z - l ζ) ζ 1 := by
      refine hasOrder_of_hasFDerivAt ((hβd h0).hasFDerivAt.restrictScalars ℝ |>.sub_const (l ζ))
        (by rw [hβ0 h0, sub_self]) ?_ ?_
      · change 0 < LinearMap.det (ContinuousLinearMap.toLinearMap _ |>.restrictScalars ℝ)
        rw [LinearMap.det_restrictScalars, LinearMap.det_ring, Algebra.norm_complex_apply,
          normSq_pos]
        simpa [Real.pi_ne_zero] using h0
      · have h2 : ContinuousAt (fun z => z / ζ) ζ := continuousAt_id.div_const ζ
        filter_upwards [nhdsWithin_le_nhds (h2.eventually (isOpen_slitPlane.mem_nhds (by
          simp [div_self h0])))] with z hz
        exact (continuousAt_const.sub (((continuousAt_id.div_const ζ).clog hz).div_const _)).sub
          continuousAt_const
    have h2 := hasOrder_prod Finset.univ fun i _ => (hord i hl).comp h1
      ((hβ0 h0 ▸ (hβd h0).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
    simp only [mul_one] at h2
    exact h2.congr (nhdsWithin_le_nhds (hβE hp h0))
  -- the disc
  let r : ℝ := Real.exp (-(2 * Real.pi * x₁))
  have hr : 0 < r := Real.exp_pos _
  have hlr {ζ : ℂ} (h0 : ζ ≠ 0) : x₁ < (l ζ).re ↔ ‖ζ‖ < r := by
    rw [(hl ζ).1, lt_div_iff₀ Real.two_pi_pos, lt_neg, Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0),
      mul_comm x₁]
  have hG0 : ContinuousAt G 0 := by
    refine continuousAt_update_same.2 (hlim.comp (tendsto_comap_iff.2 ?_))
    have h1 : Tendsto (fun ζ : ℂ => -Real.log ‖ζ‖ / (2 * Real.pi)) (𝓝[≠] 0) atTop :=
      (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
        tendsto_norm_nhdsNE_zero)).atTop_div_const Real.two_pi_pos
    exact h1.congr fun ζ => ((hl ζ).1).symm
  have hle {ζ : ℂ} (h0 : ζ ≠ 0) (hζ : ζ ∈ Metric.closedBall 0 r) : x₁ ≤ (l ζ).re := by
    rw [(hl ζ).1, le_div_iff₀ Real.two_pi_pos, le_neg, mul_comm x₁,
      Real.log_le_iff_le_exp (norm_pos_iff.2 h0)]
    exact mem_closedBall_zero_iff.1 hζ
  let F₁ (b : ℂ) : ℂ := F (x₁ + b.im * I)
  have hF₁ : Function.Periodic F₁ I := fun b => by
    have h1 : (x₁ + (b + I).im * I : ℂ) = x₁ + b.im * I + I := by
      simp
      ring
    simp only [F₁, h1]
    exact hp _
  have hF₁c (b : ℂ) : ContinuousAt F₁ b :=
    ContinuousAt.comp (f := fun b : ℂ => (x₁ + b.im * I : ℂ)) (hF (by simpa)) (by fun_prop)
  have hW1 (b : ℂ) : F₁ b ≠ 0 := hW.1 b.im
  have h1 : HasOrder (fun ζ => F₁ (l ζ)) 0 (-W) := by
    refine hasOrder_of_polarPoint (F := fun z => F (x₁ + z.2 * I)) (s₀ := 0) (t₀ := 0)
      (fun z _ => ⟨?_, ?_⟩) (.of_forall fun _ => hW)
    · exact ContinuousAt.comp (f := fun z : ℝ × ℝ => (x₁ + z.2 * I : ℂ)) (hF (by simpa))
        (by fun_prop)
    · have h2 : polarPoint 0 0 z = E (z.1 + z.2 * I) := by simp [polarPoint, E]
      rw [h2, hFE hF₁]
      simp [F₁]
  have h2 := hasWinding_sum_order_disc hr {0} (fun _ => -W) (G := fun ζ => F₁ (l ζ)) (a := 0)
    (by simpa) (fun z hz h0 => ⟨(hFc hF₁ (by simpa using h0) (hF₁c _)).continuousWithinAt, hW1 _⟩)
    (by simpa)
  have hG {ζ : ℂ} (h0 : ζ ≠ 0) : G =ᶠ[𝓝 ζ] fun ζ => F (l ζ) := by
    filter_upwards [isOpen_ne.mem_nhds h0] with z hz using Function.update_of_ne hz _ _
  have hBE {ζ : ℂ} (hζ : ζ ∈ (B.image Prod.fst).image E) : ζ ≠ 0 ∧ x₁ < (l ζ).re := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hζ
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨exp_ne_zero _, by rw [hlE ((hB q).1 hq).2.1]; exact ((hB q).1 hq).1⟩
  have h3 := hasWinding_sum_order_disc hr ((B.image Prod.fst).image E) (fun ζ => ∑ i, μ i (l ζ))
    (a := 0) (G := G) (fun ζ hζ => mem_ball_zero_iff.2 ((hlr (hBE hζ).1).1 (hBE hζ).2))
    (fun ζ hζ hζB => ?_) fun ζ hζ => (hFo (hBE hζ).1 (hBE hζ).2).congr
      (nhdsWithin_le_nhds (hG (hBE hζ).1))
  · have h4 := (h3.congr fun z hz => ?_).unique h2
    · have hlB {b : ℂ} (hb : b ∈ B.image Prod.fst) : l (E b) = b := by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
        exact hlE ((hB q).1 hq).2.1
      have h5 : B = ((B.image Prod.fst) ×ˢ Finset.univ).filter fun q => f q.2 q.1 = 0 := by
        ext q
        refine ⟨fun hq => ?_, fun hq => ?_⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hq,
            Finset.mem_univ _⟩, ((hB q).1 hq).2.2⟩
        · obtain ⟨h6, h7⟩ := Finset.mem_filter.1 hq
          obtain ⟨q', hq', h8⟩ := Finset.mem_image.1 (Finset.mem_product.1 h6).1
          have h9 := (hB q').1 hq'
          rw [mem_ofPred_eq, h8] at h9
          exact (hB q).2 ⟨h9.1, h9.2.1, h7⟩
      rw [Finset.sum_singleton, Finset.sum_image fun b hb b' hb' h => by
        rw [← hlB hb, ← hlB hb', h]] at h4
      rw [h5, Finset.sum_filter, Finset.sum_product, ← h4]
      exact Finset.sum_congr rfl fun b hb => by rw [hlB hb]
    · have h4 : (0 + r * z : ℂ) ≠ 0 := by
        rw [zero_add]
        exact mul_ne_zero (ofReal_ne_zero.2 hr.ne') (norm_ne_zero_iff.1 (hz.trans_ne one_ne_zero))
      have h5 : (l (0 + r * z)).re = x₁ := by
        rw [(hl _).1, zero_add, norm_mul, hz, mul_one, norm_real, Real.norm_of_nonneg hr.le,
          Real.log_exp, neg_neg, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
      rw [(hG h4).self_of_nhds]
      simp only [F₁]
      rw [← h5, re_add_im]
  · obtain rfl | h0 := eq_or_ne ζ 0
    · exact ⟨hG0.continuousWithinAt, by simpa [G]⟩
    · have h4 := hle h0 hζ
      refine ⟨((hFc hp h0 (hF (hx.trans_le h4))).congr (hG h0).symm).continuousWithinAt, ?_⟩
      rw [(hG h0).self_of_nhds]
      intro h5
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h5
      obtain h6 | h6 := h4.eq_or_lt
      · refine hW1 (l ζ) ?_
        simp only [F₁]
        rwa [h6, re_add_im]
      · exact hζB (Finset.mem_image.2 ⟨l ζ, Finset.mem_image.2 ⟨(l ζ, i), (hB _).2
          ⟨h6, hlim' ζ, hi⟩, rfl⟩, hEl h0⟩)

section Strands

variable {g g' : ℂ → ℂ} {a a' : ℕ} {x₀ x₁ : ℝ} {W : ℤ}

/-- The difference of two strands, shifted by `e`. -/
def strandDifference (g g' : ℂ → ℂ) (e : ℂ) (q : ℕ × ℕ) (b : ℂ) : ℂ :=
  g (b + q.1 * I) - (g' (b + q.2 * I) + e)

theorem periodic_prod_strandDifference (hp : Function.Periodic g (a * I))
    (hp' : Function.Periodic g' (a' * I)) (e : ℂ) :
    Function.Periodic (fun b => ∏ q : Fin a × Fin a', strandDifference g g' e (q.1, q.2) b) I := by
  intro b
  let Φ (i j : ℕ) : ℂ := strandDifference g g' e (i, j) b
  have h1 (i j : ℕ) : strandDifference g g' e (i, j) (b + I) = Φ (i + 1) (j + 1) := by
    simp only [strandDifference, Φ]
    push_cast
    ring_nf
  have h2 (i : ℕ) : ∏ j : Fin a', Φ i (j + 1) = ∏ j : Fin a', Φ i j :=
    Ends.prod_fin_add_one (by simp [Φ, strandDifference, hp' b])
  simp only [Fintype.prod_prod_type, h1, h2]
  exact Ends.prod_fin_add_one (F := fun i => ∏ j : Fin a', Φ i j)
    (by simp [Φ, strandDifference, hp b])

theorem strandDifference_eq_sub (g g' : ℂ → ℂ) (e : ℂ) (q : ℕ × ℕ) (b : ℂ) :
    strandDifference g g' e q b = strandDifference g g' 0 q b - e := by
  simp only [strandDifference]
  ring

theorem contDiffAt_strandDifference (hg : ∀ b : ℂ, x₀ < b.re → ContDiffAt ℝ 1 g b)
    (hg' : ∀ b : ℂ, x₀ < b.re → ContDiffAt ℝ 1 g' b) (e : ℂ) (q : ℕ × ℕ) {b : ℂ} (hb : x₀ < b.re) :
    ContDiffAt ℝ 1 (strandDifference g g' e q) b := by
  have h1 (k : ℕ) : x₀ < (b + k * I).re := by simpa
  exact ((hg _ (h1 q.1)).comp b (by fun_prop)).sub
    (((hg' _ (h1 q.2)).comp b (by fun_prop)).add contDiffAt_const)

/-- A small shift does not change the winding of two braids. -/
theorem eventually_hasWinding_strandDifference (hx : x₀ < x₁)
    (hg : ∀ b : ℂ, x₀ < b.re → ContDiffAt ℝ 1 g b) (hg' : ∀ b : ℂ, x₀ < b.re → ContDiffAt ℝ 1 g' b)
    (hp : Function.Periodic g (a * I)) (hp' : Function.Periodic g' (a' * I))
    (hW : Ends.HasWinding (fun τ => ∏ q : Fin a × Fin a',
      strandDifference g g' 0 (q.1, q.2) (x₁ + τ * I)) 1 W) :
    ∀ᶠ e : ℂ in 𝓝 0, Ends.HasWinding (fun τ => ∏ q : Fin a × Fin a',
      strandDifference g g' e (q.1, q.2) (x₁ + τ * I)) 1 W := by
  let Q (e : ℂ) (τ : ℝ) : ℂ :=
    ∏ q : Fin a × Fin a', strandDifference g g' e (q.1, q.2) (x₁ + τ * I)
  have hQc : Continuous fun p : ℂ × ℝ => Q p.1 p.2 := by
    refine continuous_finsetProd _ fun q _ => ?_
    have h2 : Continuous fun p : ℂ × ℝ =>
        strandDifference g g' 0 (q.1, q.2) (x₁ + p.2 * I) - p.1 := by
      refine Continuous.sub (continuous_iff_continuousAt.2 fun p => ?_) continuous_fst
      exact (contDiffAt_strandDifference hg hg' 0 _ (by simpa)).continuousAt.comp
        (f := fun p : ℂ × ℝ => (x₁ + p.2 * I : ℂ)) (by fun_prop)
    exact h2.congr fun p => (strandDifference_eq_sub ..).symm
  have hQp (e : ℂ) : Function.Periodic (Q e) 1 := fun τ => by
    have h2 : (x₁ + (τ + 1 : ℝ) * I : ℂ) = x₁ + τ * I + I := by
      push_cast
      ring
    simp only [Q, h2]
    exact periodic_prod_strandDifference hp hp' e _
  have hQ (e : ℂ) : Continuous (Q e) := hQc.comp (f := fun τ : ℝ => (e, τ)) (by fun_prop)
  have h2 : ∀ᶠ e : ℂ in 𝓝 0, ∀ τ, ‖Q e τ - Q 0 τ‖ < ‖Q 0 τ‖ := by
    refine Ends.eventually_forall_of_periodic (P := fun τ e => ‖Q e τ - Q 0 τ‖ < ‖Q 0 τ‖)
      (fun τ => ?_) fun e τ => ?_
    · have h3 : Continuous fun p : ℂ × ℝ => Q 0 p.2 := (hQ 0).comp continuous_snd
      exact (hQc.sub h3).norm.continuousAt.eventually_lt h3.norm.continuousAt (by
        simpa using hW.1 τ)
    · beta_reduce
      rw [hQp, hQp]
  filter_upwards [h2] with e he
  exact Ends.HasWinding.of_norm_sub_lt (f := Q e) (g := Q 0) hW (hQ 0) (by simpa using hQp 0 0)
    (hQ e) (by simpa using hQp e 0) (r := 1) (by simpa only [ofReal_one, one_mul] using he)

/-- **The common values of two braids**, one of them shifted a little. -/
theorem exists_strandDifference (hx : x₀ < x₁) (hg : ∀ b : ℂ, x₀ < b.re → ContDiffAt ℝ 1 g b)
    (hg' : ∀ b : ℂ, x₀ < b.re → ContDiffAt ℝ 1 g' b) (hp : Function.Periodic g (a * I))
    (hp' : Function.Periodic g' (a' * I)) (h0 : Tendsto g (comap re atTop) (𝓝 0))
    (h0' : Tendsto g' (comap re atTop) (𝓝 0))
    (hW : Ends.HasWinding (fun τ => ∏ q : Fin a × Fin a',
      strandDifference g g' 0 (q.1, q.2) (x₁ + τ * I)) 1 W) {V : Set ℂ} (hV : V ∈ 𝓝 0) :
    ∃ e ∈ V, 0 < e.re ∧ (∀ (q : ℕ × ℕ) (b : ℂ), x₁ < b.re → strandDifference g g' e q b = 0 →
        (fderiv ℝ (strandDifference g g' e q) b).det ≠ 0) ∧
      ∃ B : Finset (ℂ × Fin a × Fin a'), (∀ q, q ∈ B ↔ x₁ < q.1.re ∧
          q.1.im ∈ Ico (-(1 / 2) : ℝ) (1 / 2) ∧
            strandDifference g g' e (q.2.1, q.2.2) q.1 = 0) ∧
        ∑ q ∈ B, (SignType.sign
          (fderiv ℝ (strandDifference g g' e (q.2.1, q.2.2)) q.1).det : ℤ) = -W := by
  -- almost all numbers are regular values of all differences
  have h1 : ∀ᵐ e : ℂ, ∀ q : ℕ × ℕ, e ∉ strandDifference g g' 0 q ''
      {b | x₁ < b.re ∧ (fderiv ℝ (strandDifference g g' 0 q) b).det = 0} := by
    refine MeasureTheory.ae_all_iff.2 fun q => MeasureTheory.measure_eq_zero_iff_ae_notMem.1
      (MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
        (fun b hb => ?_) fun b hb => hb.2)
    exact ((contDiffAt_strandDifference hg hg' 0 q (hx.trans hb.1)).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have h2 := interior_mem_nhds.2 (inter_mem hV
    (eventually_hasWinding_strandDifference hx hg hg' hp hp' hW))
  have h3 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((h3.eventually (eventually_mem_set.2 h2)).and
    self_mem_nhdsWithin).exists
  obtain ⟨e, ⟨he, he0⟩, he1⟩ := (MeasureTheory.Measure.dense_of_ae h1).inter_open_nonempty _
    (isOpen_interior.inter (isOpen_lt continuous_const continuous_re)) ⟨t, ht, ht0⟩
  have he' := interior_subset he
  have h4 (q : ℕ × ℕ) (b : ℂ) (hb : x₁ < b.re) (h0 : strandDifference g g' e q b = 0) :
      (fderiv ℝ (strandDifference g g' e q) b).det ≠ 0 := by
    intro h3
    rw [funext (strandDifference_eq_sub g g' e q), fderiv_sub_const] at h3
    rw [strandDifference_eq_sub, sub_eq_zero] at h0
    exact he1 q ⟨b, ⟨hb, h3⟩, h0⟩
  refine ⟨e, he'.1, he0, h4, ?_⟩
  refine exists_sum_sign_eq
    (f := fun (q : Fin a × Fin a') b => strandDifference g g' e (q.1, q.2) b) hx
    (fun q b hb => (contDiffAt_strandDifference hg hg' e _ hb).continuousAt)
    (fun q b hb h0 => ⟨(contDiffAt_strandDifference hg hg' e _ (hx.trans hb)).differentiableAt
      one_ne_zero, h4 _ b hb h0⟩) (periodic_prod_strandDifference hp hp' e)
    (c := ∏ q : Fin a × Fin a', -e) (tendsto_finsetProd _ fun q _ => ?_)
    (Finset.prod_ne_zero_iff.2 fun _ _ => neg_ne_zero.2 fun h => by simp [h] at he0) he'.2
  have h5 (k : ℕ) : Tendsto (fun b : ℂ => b + k * I) (comap re atTop) (comap re atTop) :=
    tendsto_comap_iff.2 (tendsto_comap.congr fun b => by simp)
  have h6 := (h0.comp (h5 q.1)).sub ((h0'.comp (h5 q.2)).add_const e)
  rwa [zero_add, zero_sub] at h6

end Strands

end EmbeddedContact
