/-
Continuous families of embedded discs on a Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.HAT.CodeOrientation

/-!
# Families of embedded discs

On a connected Riemann surface two positively oriented small discs are joined by a continuous
family of embedded discs: a disc is shrunk to its derivative at the centre, a positive linear map
is moved to a positive multiple of the identity, and round discs slide within one chart.

## Main results

* `FloerAnalysis.LSP.joinedDiscs_round`: a positive disc is joined to a round one.
* `FloerAnalysis.LSP.areCoherentlyOriented_of_isPositive`: positive charts onto the unit disc are
  coherently oriented.
-/

noncomputable section

open Set Filter Metric Topology
open scoped ComplexConjugate

namespace FloerAnalysis.LSP

open Cells (IsPositive area)

variable {S : Type*} [TopologicalSpace S]

/-- The maps `f` and `g` of the open unit disc are the ends of a continuous family of injective
maps of the disc. -/
def JoinedDiscs (f g : ℂ → S) : Prop :=
  ∃ h : ℝ → ℂ → S, ContinuousOn (Function.uncurry h) (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, InjOn (h t) (ball 0 1)) ∧
    ∀ z ∈ ball (0 : ℂ) 1, h 0 z = f z ∧ h 1 z = g z

namespace JoinedDiscs

variable {f g k : ℂ → S}

/-- A family can be run backwards. -/
theorem symm (H : JoinedDiscs f g) : JoinedDiscs g f := by
  obtain ⟨h, hc, hi, he⟩ := H
  refine ⟨fun t => h (1 - t), ?_, fun t ht => hi _ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    fun z hz => ⟨by simpa using (he z hz).2, by simpa using (he z hz).1⟩⟩
  exact hc.comp (f := fun p : ℝ × ℂ => (1 - p.1, p.2)) (by fun_prop)
    fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩

/-- Families can be run one after the other. -/
theorem trans (H : JoinedDiscs f g) (H' : JoinedDiscs g k) : JoinedDiscs f k := by
  obtain ⟨h, hc, hi, he⟩ := H
  obtain ⟨h', hc', hi', he'⟩ := H'
  refine ⟨fun t => if t ≤ 1 / 2 then h (2 * t) else h' (2 * t - 1), ?_, fun t ht => ?_,
    fun z hz => ⟨by simpa using (he z hz).1, by norm_num; exact (he' z hz).2⟩⟩
  · have hA : IsClosed {p : ℝ × ℂ | p.1 ≤ 1 / 2} := isClosed_le continuous_fst continuous_const
    have heq : (Function.uncurry fun t => if t ≤ 1 / 2 then h (2 * t) else h' (2 * t - 1)) =
        fun p : ℝ × ℂ => if p.1 ≤ 1 / 2 then h (2 * p.1) p.2 else h' (2 * p.1 - 1) p.2 := by
      ext p
      simp only [Function.uncurry]
      split_ifs <;> rfl
    rw [heq]
    refine ContinuousOn.if (fun p hp => ?_) ?_ ?_
    · have hp' : p.1 = 1 / 2 := by
        have h1 := frontier_le_subset_eq continuous_fst continuous_const hp.2
        exact h1
      rw [hp', show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self]
      exact (he p.2 hp.1.2).2.trans (he' p.2 hp.1.2).1.symm
    · refine hc.comp (f := fun p : ℝ × ℂ => (2 * p.1, p.2)) (by fun_prop) fun p hp => ?_
      have h1 : p.1 ≤ 1 / 2 := hA.closure_eq.subset hp.2
      exact ⟨⟨by linarith [hp.1.1.1], by linarith⟩, hp.1.2⟩
    · refine hc'.comp (f := fun p : ℝ × ℂ => (2 * p.1 - 1, p.2)) (by fun_prop) fun p hp => ?_
      have h1 : (1 / 2 : ℝ) ≤ p.1 :=
        closure_lt_subset_le continuous_const continuous_fst (by simpa only [not_le] using hp.2)
      exact ⟨⟨by linarith, by linarith [hp.1.1.2]⟩, hp.1.2⟩
  · dsimp only
    split_ifs with h2
    · exact hi _ ⟨by linarith [ht.1], by linarith⟩
    · exact hi' _ ⟨by linarith [not_le.1 h2], by linarith [ht.2]⟩

/-- A family of charts of discs: a continuous family in the target of a chart. -/
theorem of_chart {χ : OpenPartialHomeomorph S ℂ} {G : ℝ → ℂ → ℂ}
    (hG : ContinuousOn (Function.uncurry G) (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (G t) (ball 0 1))
    (hT : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, G t z ∈ χ.target)
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, χ.symm (G 0 z) = f z)
    (h1 : ∀ z ∈ ball (0 : ℂ) 1, χ.symm (G 1 z) = g z) : JoinedDiscs f g :=
  ⟨fun t z => χ.symm (G t z), χ.continuousOn_symm.comp hG fun p hp => hT p.1 hp.1 p.2 hp.2,
    fun t ht z hz z' hz' e => hi t ht hz hz' (χ.symm.injOn (hT t ht z hz) (hT t ht z' hz') e),
    fun z hz => ⟨h0 z hz, h1 z hz⟩⟩

end JoinedDiscs

/-- The round disc of centre `a` and radius `σ` in a chart. -/
def round (χ : OpenPartialHomeomorph S ℂ) (a : ℂ) (σ : ℝ) (z : ℂ) : S := χ.symm (a + σ * z)

/-- A disc is joined to its smaller concentric parts. -/
theorem joinedDiscs_scale {d : ℂ → S} (hc : ContinuousOn d (ball 0 1))
    (hi : InjOn d (ball 0 1)) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    JoinedDiscs d fun z => d ((ρ : ℂ) * z) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1,
      ((1 - t + t * ρ : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 := fun t ht z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [ht.1, ht.2])]
    calc (1 - t + t * ρ) * ‖z‖ ≤ 1 * ‖z‖ := by
            gcongr
            nlinarith [ht.1, ht.2]
      _ < 1 := by simpa using hz
  refine ⟨fun t z => d (((1 - t + t * ρ : ℝ) : ℂ) * z), ?_, fun t ht z hz z' hz' e => ?_,
    fun z _ => ⟨by simp, by simp⟩⟩
  · exact hc.comp (f := fun p : ℝ × ℂ => ((1 - p.1 + p.1 * ρ : ℝ) : ℂ) * p.2) (by fun_prop)
      fun p hp => hmem p.1 hp.1 p.2 hp.2
  · refine mul_left_cancel₀ ?_ (hi (hmem t ht z hz) (hmem t ht z' hz') e)
    have : 0 < 1 - t + t * ρ := by nlinarith [ht.1, ht.2]
    exact_mod_cast this.ne'

/-- A real linear map of the plane is `z ↦ a z + b z̄`, with `|b| < |a|` if it has positive
area. -/
theorem exists_eq_mul_add_mul_conj {L : ℂ →L[ℝ] ℂ} (hL : 0 < area L) :
    ∃ a b : ℂ, ‖b‖ < ‖a‖ ∧ ∀ z, L z = a * z + b * conj z := by
  refine ⟨(L 1 - Complex.I * L Complex.I) / 2, (L 1 + Complex.I * L Complex.I) / 2, ?_,
    fun z => ?_⟩
  · have h2 : Complex.normSq ((L 1 - Complex.I * L Complex.I) / 2) -
        Complex.normSq ((L 1 + Complex.I * L Complex.I) / 2) = area L := by
      simp [area, Complex.normSq_apply, Complex.mul_im, Complex.mul_re]
      ring
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h2
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)
  · have h : L z = z.re • L 1 + z.im • L Complex.I := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      apply Complex.ext <;> simp
    rw [h]
    apply Complex.ext <;> simp <;> ring

/-- Maps `z ↦ a z + b z̄` with `|b| < |a|` are injective, and bounded by `|a| + |b|`. -/
theorem mul_add_mul_conj_spec {a b : ℂ} (h : ‖b‖ < ‖a‖) :
    Function.Injective (fun z : ℂ => a * z + b * conj z) ∧
      ∀ z : ℂ, ‖a * z + b * conj z‖ ≤ (‖a‖ + ‖b‖) * ‖z‖ := by
  refine ⟨fun z w e => ?_, fun z => ?_⟩
  · have h1 : a * (z - w) = -(b * conj (z - w)) := by
      simp only [map_sub] at *
      linear_combination e
    have h2 := congrArg norm h1
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_conj] at h2
    by_contra hne
    have := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith
  · refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    ring

variable [ChartedSpace ℂ S]

omit [ChartedSpace ℂ S] in
/-- A disc of a chart given by a small linear map of positive area is joined to a round disc. -/
theorem joinedDiscs_linear_round {κ : OpenPartialHomeomorph S ℂ} {c a b : ℂ} {σ : ℝ}
    (hab : ‖b‖ < ‖a‖) (hle : ‖a‖ + ‖b‖ ≤ σ) (hT : ball c σ ⊆ κ.target) :
    JoinedDiscs (fun z => κ.symm (c + (a * z + b * conj z))) (round κ c σ) := by
  have hσ : 0 < σ := lt_of_lt_of_le (by linarith [norm_nonneg b]) hle
  set A : ℝ → ℂ := fun t =>
    (((1 - t) * ‖a‖ + t * σ : ℝ) : ℂ) * Complex.exp (((1 - t) * a.arg : ℝ) * Complex.I)
  set B : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * b
  have hAB : ∀ t ∈ Icc (0 : ℝ) 1, ‖B t‖ < ‖A t‖ ∧ ‖A t‖ + ‖B t‖ ≤ σ := fun t ht => by
    have h1 : 0 ≤ 1 - t := by linarith [ht.2]
    have hsum : 0 ≤ (1 - t) * ‖a‖ + t * σ :=
      add_nonneg (mul_nonneg h1 (norm_nonneg a)) (mul_nonneg ht.1 hσ.le)
    have hA : ‖A t‖ = (1 - t) * ‖a‖ + t * σ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsum, Complex.norm_exp_ofReal_mul_I,
        mul_one]
    have hB : ‖B t‖ = (1 - t) * ‖b‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]
    rw [hA, hB]
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le ht.1 with rfl | h
      · simpa using hab
      · linarith [mul_pos h hσ, mul_le_mul_of_nonneg_left hab.le h1]
    · nlinarith [mul_le_mul_of_nonneg_left hle h1]
  refine JoinedDiscs.of_chart (χ := κ) (G := fun t z => c + (A t * z + B t * conj z))
    (by fun_prop)
    (fun t ht z _ z' _ e => (mul_add_mul_conj_spec (hAB t ht).1).1 (add_left_cancel e))
    (fun t ht z hz => hT ?_) (fun z _ => ?_) fun z _ => ?_
  · rw [mem_ball_iff_norm, add_sub_cancel_left]
    refine ((mul_add_mul_conj_spec (hAB t ht).1).2 z).trans_lt ?_
    rw [mem_ball_zero_iff] at hz
    exact (mul_le_mul_of_nonneg_right (hAB t ht).2 (norm_nonneg z)).trans_lt
      (mul_lt_of_lt_one_right hσ hz)
  · simp [A, B, Complex.norm_mul_exp_arg_mul_I]
  · simp [A, B, round]

/-- The straight family from a map of the plane to its derivative at the origin. -/
def dilation (F : ℂ → ℂ) (c : ℂ) (L : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  if t = 0 then c + L z else c + (F ((t : ℂ) * z) - c) / (t : ℂ)

/-- The straight family to the derivative is continuous. -/
theorem continuousOn_dilation {F : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} (hF : ContinuousOn F (ball 0 1))
    (hL : HasFDerivAt F L 0) :
    ContinuousOn (Function.uncurry (dilation F (F 0) L)) (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1) := by
  rintro ⟨t₀, z₀⟩ ⟨ht₀, hz₀⟩
  rcases eq_or_ne t₀ 0 with rfl | ht0
  · refine Metric.continuousWithinAt_iff'.2 fun η hη => ?_
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1 (hL.isLittleO.def (half_pos hη))
    have h1 : ∀ᶠ p : ℝ × ℂ in 𝓝[Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1] (0, z₀), |p.1| < δ :=
      nhdsWithin_le_nhds
        (continuous_fst.abs.continuousAt.eventually_lt continuousAt_const (by simpa using hδ))
    have h2 : ∀ᶠ p : ℝ × ℂ in 𝓝[Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1] (0, z₀),
        ‖L p.2 - L z₀‖ < η / 2 :=
      nhdsWithin_le_nhds (((L.continuous.comp continuous_snd).sub continuous_const).norm.continuousAt
        |>.eventually_lt continuousAt_const (by simpa using half_pos hη))
    filter_upwards [h1, h2, self_mem_nhdsWithin] with p hp1 hp2 hp
    obtain ⟨t, z⟩ := p
    simp only [Function.uncurry, dilation, dist_eq_norm, if_true] at hp1 hp2 ⊢
    split_ifs with h
    · rw [add_sub_add_left_eq_sub]
      linarith
    · have ht : 0 < t := lt_of_le_of_ne hp.1.1 (Ne.symm h)
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast h
      rw [abs_of_pos ht] at hp1
      have hz : ‖z‖ < 1 := by simpa using hp.2
      have hwn : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      have hwδ : (t : ℂ) * z ∈ ball (0 : ℂ) δ := by
        rw [mem_ball_zero_iff, hwn]
        exact (mul_le_of_le_one_right ht.le hz.le).trans_lt hp1
      have hb : ‖F ((t : ℂ) * z) - F 0 - L ((t : ℂ) * z)‖ ≤ η / 2 * ‖(t : ℂ) * z‖ := by
        simpa using hδs _ hwδ
      have hLw : L ((t : ℂ) * z) = (t : ℂ) * L z := by
        rw [← Complex.real_smul, L.map_smul, Complex.real_smul]
      have hkey : F 0 + (F ((t : ℂ) * z) - F 0) / (t : ℂ) - (F 0 + L z₀) =
          (F ((t : ℂ) * z) - F 0 - L ((t : ℂ) * z)) / (t : ℂ) + (L z - L z₀) := by
        rw [hLw]
        field_simp
        ring
      rw [hkey]
      refine (norm_add_le _ _).trans_lt ?_
      have : ‖(F ((t : ℂ) * z) - F 0 - L ((t : ℂ) * z)) / (t : ℂ)‖ ≤ η / 2 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, div_le_iff₀ ht]
        calc _ ≤ η / 2 * (t * ‖z‖) := hwn ▸ hb
          _ ≤ η / 2 * t :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht.le hz.le) (half_pos hη).le
      linarith
  · have hev : Function.uncurry (dilation F (F 0) L) =ᶠ[𝓝 (t₀, z₀)]
        fun p : ℝ × ℂ => F 0 + (F ((p.1 : ℂ) * p.2) - F 0) / (p.1 : ℂ) := by
      filter_upwards [continuousAt_fst.eventually_ne ht0] with p hp
      simp [Function.uncurry, dilation, hp]
    refine (ContinuousAt.congr ?_ hev.symm).continuousWithinAt
    have hin : (t₀ : ℂ) * z₀ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hz₀ ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht₀.2).trans_lt hz₀
    have hw : ContinuousAt (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) (t₀, z₀) := by fun_prop
    exact continuousAt_const.add ((((hF.continuousAt (isOpen_ball.mem_nhds hin)).comp
      (f := fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) hw).sub continuousAt_const).div
      (by fun_prop) (by exact_mod_cast ht0))

omit [ChartedSpace ℂ S] in
/-- A disc close to its derivative is joined to it. -/
theorem joinedDiscs_dilation {d : ℂ → S} (hc : ContinuousOn d (ball 0 1))
    (hi : InjOn d (ball 0 1)) {κ : OpenPartialHomeomorph S ℂ}
    (hsrc : MapsTo d (ball 0 1) κ.source) {L : ℂ →L[ℝ] ℂ} (hinj : Function.Injective L)
    (hL : HasFDerivAt (fun z => κ (d z)) L 0) {σ K : ℝ}
    (hbd : ∀ z ∈ ball (0 : ℂ) 1, ‖κ (d z) - κ (d 0) - L z‖ + ‖L z‖ ≤ K * ‖z‖) (hK : K ≤ σ)
    (hσ : 0 < σ) (hT : ball (κ (d 0)) σ ⊆ κ.target) :
    JoinedDiscs (fun z => κ.symm (κ (d 0) + L z)) d := by
  set F := fun z => κ (d z)
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 :=
    fun t ht z hz => by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz
  refine JoinedDiscs.of_chart (χ := κ) (G := dilation F (F 0) L)
    (continuousOn_dilation (κ.continuousOn.comp hc hsrc) hL) (fun t ht z hz z' hz' e => ?_)
    (fun t ht z hz => hT ?_) (fun z _ => by simp [dilation, F]) fun z hz => ?_
  · simp only [dilation] at e
    split_ifs at e with h
    · exact hinj (add_left_cancel e)
    · have htc : (t : ℂ) ≠ 0 := by exact_mod_cast h
      have e1 := sub_left_injective ((div_left_inj' htc).1 (add_left_cancel e))
      exact mul_left_cancel₀ htc (hi (hin t ht z hz) (hin t ht z' hz')
        (κ.injOn (hsrc (hin t ht z hz)) (hsrc (hin t ht z' hz')) e1))
  · have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    rw [mem_ball_iff_norm]
    simp only [dilation]
    split_ifs with h
    · rw [add_sub_cancel_left]
      calc ‖L z‖ ≤ K * ‖z‖ := le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hbd z hz)
        _ ≤ σ * ‖z‖ := by gcongr
        _ < σ := mul_lt_of_lt_one_right hσ hz1
    · have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h)
      rw [add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.1,
        div_lt_iff₀ ht0]
      have h2 := hbd _ (hin t ht z hz)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at h2
      have h3 := norm_add_le (F ((t : ℂ) * z) - F 0 - L ((t : ℂ) * z)) (L ((t : ℂ) * z))
      rw [sub_add_cancel] at h3
      calc _ ≤ K * (t * ‖z‖) := h3.trans h2
        _ ≤ σ * (t * ‖z‖) := mul_le_mul_of_nonneg_right hK (by positivity)
        _ < σ * t := mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right ht0 hz1) hσ
  · simp only [dilation, one_ne_zero, if_false, Complex.ofReal_one, one_mul, div_one, F,
      add_sub_cancel]
    exact κ.left_inv (hsrc hz)

omit [ChartedSpace ℂ S] in
/-- **A positive disc is joined to a round disc.**  If in the coordinates of a chart a disc has a
derivative of positive area at its centre, it is joined to every round disc there that lies in
the chart. -/
theorem joinedDiscs_round {d : ℂ → S} (hc : ContinuousOn d (ball 0 1))
    (hi : InjOn d (ball 0 1)) {κ : OpenPartialHomeomorph S ℂ} (h0 : d 0 ∈ κ.source)
    {L : ℂ →L[ℝ] ℂ} (hL : HasFDerivAt (fun z => κ (d z)) L 0) (hpos : 0 < area L)
    {σ : ℝ} (hσ : 0 < σ) (hT : ball (κ (d 0)) σ ⊆ κ.target) :
    JoinedDiscs d (round κ (κ (d 0)) σ) := by
  obtain ⟨a, b, hab, hLab⟩ := exists_eq_mul_add_mul_conj hpos
  set c := κ (d 0)
  set K := ‖a‖ + ‖b‖ + 1
  have hK : 0 < K := by positivity
  -- a radius on which the disc is close to its derivative
  obtain ⟨ε, hε, hsmall⟩ : ∃ ε > 0, ∀ z ∈ ball (0 : ℂ) ε,
      d z ∈ κ.source ∧ ‖κ (d z) - c - L z‖ ≤ ‖z‖ := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), d z ∈ κ.source :=
      (hc.continuousAt (ball_mem_nhds 0 one_pos)).preimage_mem_nhds (κ.open_source.mem_nhds h0)
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖κ (d z) - c - L z‖ ≤ 1 * ‖z‖ := by
      simpa [c] using hL.isLittleO.def one_pos
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
    exact ⟨ε, hε, fun z hz => ⟨(h z hz).1, by simpa using (h z hz).2⟩⟩
  -- the scale of the disc
  set ρ := min (min ε 1) (σ / K)
  have hρ : 0 < ρ := lt_min (lt_min hε one_pos) (by positivity)
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hρε : ρ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hρK : ρ * K ≤ σ := (le_div_iff₀ hK).1 (min_le_right _ _)
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hscale : ∀ z ∈ ball (0 : ℂ) 1, (ρ : ℂ) * z ∈ ball (0 : ℂ) ρ := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ hz
  set T := (ContinuousLinearMap.toSpanSingleton ℂ (ρ : ℂ)).restrictScalars ℝ
  have hTz : ∀ z, T z = (ρ : ℂ) * z := fun z => by simp [T, mul_comm]
  have hab' : ‖(ρ : ℂ) * b‖ < ‖(ρ : ℂ) * a‖ := by
    rw [norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_left hab (by simpa using hρc)
  have hLT : ∀ z, L (T z) = (ρ : ℂ) * a * z + (ρ : ℂ) * b * conj z := fun z => by
    rw [hTz, hLab, map_mul, Complex.conj_ofReal]
    ring
  refine (joinedDiscs_scale hc hi hρ hρ1).trans ?_
  have hd : JoinedDiscs (fun z => κ.symm (c + (L.comp T) z)) fun z => d ((ρ : ℂ) * z) := by
    have h := joinedDiscs_dilation (d := fun z => d ((ρ : ℂ) * z)) (σ := σ) (K := ρ * K)
      (hc.comp (by fun_prop) fun z hz => ball_subset_ball hρ1 (hscale z hz))
      (fun z hz z' hz' e => mul_left_cancel₀ hρc (hi (ball_subset_ball hρ1 (hscale z hz))
        (ball_subset_ball hρ1 (hscale z' hz')) e))
      (κ := κ) (fun z hz => (hsmall _ (ball_subset_ball hρε (hscale z hz))).1) (L := L.comp T)
      (fun z z' e => (mul_add_mul_conj_spec hab').1 (by
        simpa only [← hLT, ContinuousLinearMap.comp_apply] using e))
      ?_ (fun z hz => ?_) hρK hσ (by simpa using hT)
    · simpa [c] using h
    · refine HasFDerivAt.comp (0 : ℂ) (g := fun w => κ (d w)) (by simpa using hL) ?_
      exact T.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun z => (hTz z).symm)
    · have h1 := (hsmall _ (ball_subset_ball hρε (hscale z hz))).2
      have h2 : ‖L ((ρ : ℂ) * z)‖ ≤ (‖a‖ + ‖b‖) * ‖(ρ : ℂ) * z‖ :=
        hLab _ ▸ (mul_add_mul_conj_spec hab).2 _
      simp only [mul_zero, ContinuousLinearMap.comp_apply, hTz]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le] at h1 h2
      calc _ ≤ ρ * ‖z‖ + (‖a‖ + ‖b‖) * (ρ * ‖z‖) := add_le_add h1 h2
        _ = ρ * K * ‖z‖ := by ring
  refine hd.symm.trans ?_
  simp only [ContinuousLinearMap.comp_apply, hLT]
  refine joinedDiscs_linear_round hab' ?_ hT
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  nlinarith

variable [RiemannSurface S]

omit [RiemannSurface S] in
/-- Each point has a radius within its own chart. -/
theorem exists_radius (q : S) :
    ∃ σ : ℝ, 0 < σ ∧ ball (chartAt ℂ q q) σ ⊆ (chartAt ℂ q).target :=
  Metric.isOpen_iff.1 (chartAt ℂ q).open_target _
    ((chartAt ℂ q).map_source (mem_chart_source ℂ q))

/-- The standard small round disc at a point. -/
def smallDisc (q : S) : ℂ → S :=
  round (chartAt ℂ q) (chartAt ℂ q q) (exists_radius q).choose

omit [RiemannSurface S] in
/-- A round disc of a positive chart is joined to the standard disc at its centre. -/
theorem joinedDiscs_round_smallDisc {χ : OpenPartialHomeomorph S ℂ} (hχ : IsPositive χ) {a : ℂ}
    {σ : ℝ} (hσ : 0 < σ) (hT : ball a σ ⊆ χ.target) :
    JoinedDiscs (round χ a σ) (smallDisc (χ.symm a)) := by
  set q := χ.symm a
  have ha := hT (mem_ball_self hσ)
  obtain ⟨L, hL, hLpos⟩ := hχ q (χ.map_target ha)
  obtain ⟨E, rfl⟩ := Cells.exists_equiv_of_area_ne_zero hLpos.ne'
  set κ := chartAt ℂ q
  have hκq : κ.symm (κ q) = q := κ.left_inv (mem_chart_source ℂ q)
  have hEpos : 0 < area (E.symm : ℂ →L[ℝ] ℂ) := by
    have h1 : area ((E : ℂ →L[ℝ] ℂ).comp (E.symm : ℂ →L[ℝ] ℂ)) = 1 := by
      rw [ContinuousLinearEquiv.coe_comp_coe_symm, Cells.area_id]
    rw [Cells.area_comp] at h1
    exact pos_of_mul_pos_right (h1.symm ▸ one_pos) hLpos.le
  set e := κ.symm.trans χ
  have hsrc : κ q ∈ e.source :=
    ⟨κ.map_source (mem_chart_source ℂ q), show κ.symm (κ q) ∈ χ.source by
      rw [hκq]; exact χ.map_target ha⟩
  have hea : e (κ q) = a := by
    show χ (κ.symm (κ q)) = a
    rw [hκq]; exact χ.right_inv ha
  have hsymm : e.symm a = κ q := hea ▸ e.left_inv hsrc
  have hinv : HasFDerivAt e.symm (E.symm : ℂ →L[ℝ] ℂ) a :=
    e.hasFDerivAt_symm (hea ▸ e.map_source hsrc) (by rw [hsymm]; exact hL)
  have hline : HasFDerivAt (fun z : ℂ => a + (σ : ℂ) * z)
      ((ContinuousLinearMap.toSpanSingleton ℂ (σ : ℂ)).restrictScalars ℝ) 0 := by
    have h := (((ContinuousLinearMap.toSpanSingleton ℂ (σ : ℂ)).restrictScalars ℝ).hasFDerivAt
      (x := (0 : ℂ))).const_add a
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [mul_comm]
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, a + (σ : ℂ) * z ∈ χ.target := fun z hz => hT (by
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hσ.le]
    exact mul_lt_of_lt_one_right hσ hz)
  have h0 : round χ a σ 0 = q := by simp [round, q]
  have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have hd : HasFDerivAt (fun z => κ (round χ a σ z))
      ((E.symm : ℂ →L[ℝ] ℂ).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (σ : ℂ)).restrictScalars ℝ)) 0 :=
    HasFDerivAt.comp (0 : ℂ) (g := e.symm) (by simpa using hinv) hline
  have := joinedDiscs_round (d := round χ a σ)
    (χ.continuousOn_symm.comp (by fun_prop) hmem)
    (fun z hz z' hz' h => mul_left_cancel₀ hσc
      (add_left_cancel (χ.symm.injOn (hmem z hz) (hmem z' hz') h)))
    (κ := κ) (by rw [h0]; exact mem_chart_source ℂ q) hd
    (by rw [Cells.area_comp]; exact mul_pos hEpos (Cells.area_mul_pos hσc))
    (exists_radius q).choose_spec.1 (by rw [h0]; exact (exists_radius q).choose_spec.2)
  rw [h0] at this
  exact this

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- Round discs slide within a ball of a chart. -/
theorem joinedDiscs_slide {χ : OpenPartialHomeomorph S ℂ} {a a' : ℂ} {σ : ℝ} (hσ : 0 < σ)
    (hT : ball a σ ⊆ χ.target) (ha : dist a' a < σ / 2) :
    JoinedDiscs (round χ a (σ / 2)) (round χ a' (σ / 2)) := by
  refine JoinedDiscs.of_chart (χ := χ)
    (G := fun t z => a + (t : ℂ) * (a' - a) + ((σ / 2 : ℝ) : ℂ) * z) (by fun_prop)
    (fun t _ z _ z' _ e => mul_left_cancel₀ (by exact_mod_cast (half_pos hσ).ne')
      (add_left_cancel e))
    (fun t ht z hz => hT ?_) (fun z _ => by simp [round]) fun z _ => by simp [round]
  rw [mem_ball_zero_iff] at hz
  rw [dist_eq_norm] at ha
  rw [mem_ball_iff_norm, show a + (t : ℂ) * (a' - a) + ((σ / 2 : ℝ) : ℂ) * z - a =
    (t : ℂ) * (a' - a) + ((σ / 2 : ℝ) : ℂ) * z by ring]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.1,
    Real.norm_of_nonneg (half_pos hσ).le]
  nlinarith [norm_nonneg (a' - a), ht.1, ht.2, norm_nonneg z]

/-- Standard discs at nearby points are joined. -/
theorem eventually_joinedDiscs (q₀ : S) :
    ∀ᶠ q in 𝓝 q₀, JoinedDiscs (smallDisc q₀) (smallDisc q) := by
  obtain ⟨σ, hσ, hT⟩ := exists_radius q₀
  set κ := chartAt ℂ q₀
  have hκ := CodeOrientation.isPositive_chartAt q₀
  filter_upwards [κ.open_source.mem_nhds (mem_chart_source ℂ q₀),
    (κ.continuousAt (mem_chart_source ℂ q₀)).preimage_mem_nhds
      (ball_mem_nhds (κ q₀) (half_pos hσ))] with q hq hd
  have hd' : dist (κ q) (κ q₀) < σ / 2 := hd
  have hsub : ball (κ q) (σ / 2) ⊆ κ.target := fun z hz => hT (by
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z (κ q) (κ q₀)])
  have h0 := joinedDiscs_round_smallDisc hκ (half_pos hσ)
    ((ball_subset_ball (half_le_self hσ.le)).trans hT)
  have h1 := joinedDiscs_round_smallDisc hκ (half_pos hσ) hsub
  rw [κ.left_inv (mem_chart_source ℂ q₀)] at h0
  rw [κ.left_inv hq] at h1
  exact h0.symm.trans ((joinedDiscs_slide hσ hT hd').trans h1)

/-- On a connected surface all standard discs are joined. -/
theorem joinedDiscs_smallDisc [PreconnectedSpace S] (p q : S) :
    JoinedDiscs (smallDisc p) (smallDisc q) := by
  have hrefl : JoinedDiscs (smallDisc p) (smallDisc p) := (eventually_joinedDiscs p).self_of_nhds
  have hcl : IsClopen {q | JoinedDiscs (smallDisc p) (smallDisc q)} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun q hq => ?_⟩, isOpen_iff_mem_nhds.2 fun q hq =>
      mem_of_superset (eventually_joinedDiscs q) fun r hr => hq.trans hr⟩
    filter_upwards [eventually_joinedDiscs q] with r hr hmem
    exact hq (hmem.trans hr.symm)
  rcases isClopen_iff.1 hcl with h | h
  · exact absurd hrefl (eq_empty_iff_forall_notMem.1 h p)
  · exact (h.symm.subset (mem_univ q) : _)

/-- **Positive charts are coherently oriented.**  On a connected Riemann surface positive charts
onto the unit disc induce one orientation. -/
theorem areCoherentlyOriented_of_isPositive [PreconnectedSpace S] {m : ℕ}
    {χ : Fin m → OpenPartialHomeomorph S ℂ} (hχ : ∀ p, IsPositive (χ p))
    (ht : ∀ p, (χ p).target = ball 0 1) :
    HeegaardFloer.AreCoherentlyOriented fun p => CornerChart.onUniv (χ p) := by
  intro p q
  have hjoin : ∀ p, JoinedDiscs (χ p).symm (smallDisc ((χ p).symm 0)) := fun p => by
    have h := joinedDiscs_round_smallDisc (hχ p) one_pos (a := 0) (by rw [ht])
    have he : round (χ p) 0 1 = (χ p).symm := funext fun z => by simp [round]
    rwa [he] at h
  obtain ⟨h, hc, hi, he⟩ :=
    (hjoin p).trans ((joinedDiscs_smallDisc _ _).trans (hjoin q).symm)
  exact ⟨h, hc, fun t ht' => ⟨hi t ht', fun _ _ => mem_univ _⟩, fun z hz => he z hz⟩

end FloerAnalysis.LSP
