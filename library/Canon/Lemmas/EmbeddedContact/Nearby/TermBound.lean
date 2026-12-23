/-
Bounds for the solutions of linear equations on a punctured surface, and regular equations.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Continuity
import Canon.Lemmas.EmbeddedContact.Nearby.SurfaceBound
import Canon.Lemmas.EmbeddedContact.Nearby.TermOperator

/-!
# Bounds for linear equations on a punctured surface

The solutions `k` of a regular linear equation `dk(Y) + i dk(i Y) = B (k, dk) + g` are bounded by
`g` and the integral of `θ k`.  We show that one constant serves for all equations of a segment of
regular ones, and that all equations of a segment are regular if there is such a constant and one
end is regular.

## Main definition

* `EmbeddedContact.HasTermBound hY θ B C`: the solutions are bounded, with the constant `C`.

## Main results

* `EmbeddedContact.exists_forall_hasTermBound`: one constant for a segment.
* `EmbeddedContact.isRegularTerm_of_hasTermBound`: the method of continuity.
-/

universe u

open Complex FarFloer.Taubes MeasureTheory Set Manifold
open FurtherProofs.InstantonKnot
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Y : v.Domain → ℂ} (hY : IsSurfaceField v σ l Y)

/-- The solutions `k` of the equation `dk(Y) + i dk(i Y) = B (k, dk) + g` are bounded by `g` and the
integral of `θ k`, with the constant `C`. -/
def HasTermBound (θ : v.Domain → ℂ) (B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ) (C : ℝ) : Prop :=
  ∀ (K : SobolevField hY) (g : SquareField hY), (∀ᵐ z ∂(surfaceMetric hY).volume,
    (weakJet hY K z).2.1 + I * (weakJet hY K z).2.2 = B z (weakJet hY K z) + g z) →
      ‖K‖ ≤ C * (‖g‖ +
        |∫ z : surface v, (θ z * (weakJet hY K z).1).re ∂(surfaceMetric hY).volume|)

variable {hY}

/-- Functions that are bounded by those of class `L²_1` and their derivatives. -/
theorem norm_le_mul_of_weakJet {f : SquareField hY} {K : SobolevField hY} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ᵐ z ∂(surfaceMetric hY).volume, ‖f z‖ ≤ ε * ‖weakJet hY K z‖) : ‖f‖ ≤ ε * ‖K‖ := by
  have h1 : ‖K‖ ^ 2 = ‖K.1.fst‖ ^ 2 + ‖K.1.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
  have h2 : AEMeasurable (fun z => ENNReal.ofReal (‖K.1.fst z‖ ^ 2)) (surfaceMetric hY).volume :=
    ((Lp.aestronglyMeasurable K.1.fst).norm.aemeasurable.pow_const 2).ennreal_ofReal
  refine (pow_le_pow_iff_left₀ (norm_nonneg f) (by positivity) two_ne_zero).1
    ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_)
  rw [mul_pow, h1, ENNReal.ofReal_mul (sq_nonneg ε), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ofReal_norm_sq (f := f) .rfl, ofReal_norm_sq (f := K.1.fst) .rfl,
    ofReal_norm_sq (f := K.1.snd) .rfl, ← lintegral_add_left' h2,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (h.mono fun z hz => ?_)
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg ε)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hz 2).trans ?_)
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have h3 : ‖weakJet hY K z‖ = max ‖K.1.fst z‖ (max ‖K.1.snd z 0‖ ‖K.1.snd z 1‖) := rfl
  rw [h3]
  have h4 := sq_nonneg ‖K.1.fst z‖
  have h5 := sq_nonneg ‖K.1.snd z 0‖
  have h6 := sq_nonneg ‖K.1.snd z 1‖
  rcases max_choice ‖K.1.fst z‖ (max ‖K.1.snd z 0‖ ‖K.1.snd z 1‖) with h | h <;> rw [h]
  · linarith
  · rcases max_choice ‖K.1.snd z 0‖ ‖K.1.snd z 1‖ with h | h <;> rw [h] <;> linarith

variable {θ : v.Domain → ℂ} {B B' : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {C ε : ℝ}

/-- The operator in terms of the equation. -/
theorem termOperator_eq_iff (hB : IsBoundedTerm v B) {K : SobolevField hY} {g : SquareField hY} :
    termOperator hY hB K = g ↔ ∀ᵐ z ∂(surfaceMetric hY).volume,
      (weakJet hY K z).2.1 + I * (weakJet hY K z).2.2 = B z (weakJet hY K z) + g z := by
  have h0 := ae_diracOperator_eq hY K
  have h1 := (exists_termMap hY hB.continuousOn hB.exists_norm_le).choose_spec K
  set D := (exists_termMap hY hB.continuousOn hB.exists_norm_le).choose
  set D₀ := (MetricBundle.trivial (surfaceMetric hY) ℂ).diracOperator ![.id ℝ ℂ, mulI] 0
  have h2 : termOperator hY hB K = D₀ K - D K := rfl
  rw [h2]
  refine ⟨fun h3 => ?_, fun h3 => Lp.ext ?_⟩
  · filter_upwards [h0, h1, Lp.coeFn_sub (D₀ K) (D K)] with z k1 k2 k3
    rw [h3, Pi.sub_apply, k1, k2] at k3
    rw [k3]
    simp
  · filter_upwards [h0, h1, Lp.coeFn_sub (D₀ K) (D K), h3] with z k1 k2 k3 k4
    rw [k3, Pi.sub_apply, k1, k2, k4]
    simp

/-- The bound in terms of the operator. -/
theorem hasTermBound_iff (hB : IsBoundedTerm v B) : HasTermBound hY θ B C ↔ ∀ K, ‖K‖ ≤
    C * (‖termOperator hY hB K‖ +
      |∫ z : surface v, (θ z * (weakJet hY K z).1).re ∂(surfaceMetric hY).volume|) := by
  refine ⟨fun h K => h K _ ((termOperator_eq_iff hB).1 rfl), fun h K g hK => ?_⟩
  rw [← (termOperator_eq_iff hB).2 hK]
  exact h K

/-- The operators of equations that are near each other. -/
theorem norm_termOperator_sub_le (hB : IsBoundedTerm v B) (hB' : IsBoundedTerm v B') (hε : 0 ≤ ε)
    (h : ∀ z ∈ v.interior, ‖B z - B' z‖ ≤ ε) (K : SobolevField hY) :
    ‖termOperator hY hB K - termOperator hY hB' K‖ ≤ ε * ‖K‖ := by
  refine norm_le_mul_of_weakJet hε ?_
  filter_upwards [(termOperator_eq_iff hB).1 (rfl : termOperator hY hB K = _),
    (termOperator_eq_iff hB').1 (rfl : termOperator hY hB' K = _),
    Lp.coeFn_sub (termOperator hY hB K) (termOperator hY hB' K)] with z h1 h2 h3
  have h4 : termOperator hY hB K z - termOperator hY hB' K z = -(B z - B' z) (weakJet hY K z) := by
    rw [sub_apply]
    linear_combination h2 - h1
  rw [h3, Pi.sub_apply, h4, norm_neg]
  exact (B z - B' z).le_of_opNorm_le (h z z.2) _

/-- Equations near one with a bound. -/
theorem HasTermBound.of_norm_sub_le (h : HasTermBound hY θ B C) (hB : IsBoundedTerm v B)
    (hB' : IsBoundedTerm v B') (hC : 0 ≤ C) (hε : 0 ≤ ε) (hCε : C * ε ≤ 1 / 2)
    (h' : ∀ z ∈ v.interior, ‖B z - B' z‖ ≤ ε) : HasTermBound hY θ B' (2 * C) := by
  rw [hasTermBound_iff hB] at h
  refine (hasTermBound_iff hB').2 fun K => ?_
  have h1 := h K
  have h2 := norm_le_norm_add_norm_sub' (termOperator hY hB K) (termOperator hY hB' K)
  have h3 := mul_le_mul_of_nonneg_left
    (h2.trans (add_le_add le_rfl (norm_termOperator_sub_le hB hB' hε h' K))) hC
  have h4 := mul_le_mul_of_nonneg_right hCε (norm_nonneg K)
  linarith

/-- Larger constants. -/
theorem HasTermBound.mono (h : HasTermBound hY θ B C) {C' : ℝ} (hC : C ≤ C') :
    HasTermBound hY θ B C' := fun K g hK =>
  (h K g hK).trans (mul_le_mul_of_nonneg_right hC (by positivity))

omit [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- The equations of a segment. -/
theorem IsBoundedTerm.segment (hB : IsBoundedTerm v B) (hB' : IsBoundedTerm v B') (t : ℝ) :
    IsBoundedTerm v fun z => (1 - t) • B z + t • B' z := by
  obtain ⟨b, hb⟩ := hB.exists_norm_le
  obtain ⟨b', hb'⟩ := hB'.exists_norm_le
  have h1 : ContinuousOn (fun z => (1 - t) • B z + t • B' z) v.interior :=
    (hB.continuousOn.const_smul (1 - t)).add (hB'.continuousOn.const_smul t)
  refine ⟨h1, |1 - t| * b + |t| * b', fun z hz => ?_⟩
  have h2 := norm_add_le ((1 - t) • B z) (t • B' z)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h2
  exact h2.trans (add_le_add (mul_le_mul_of_nonneg_left (hb z hz) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hb' z hz) (abs_nonneg _)))

omit [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- The distance of the equations of a segment. -/
private theorem exists_norm_segment_sub_le (hB : IsBoundedTerm v B) (hB' : IsBoundedTerm v B') :
    ∃ b > 0, ∀ (s t : ℝ), ∀ z ∈ v.interior,
      ‖((1 - s) • B z + s • B' z) - ((1 - t) • B z + t • B' z)‖ ≤ b * |s - t| := by
  obtain ⟨b, hb⟩ := hB.exists_norm_le
  obtain ⟨b', hb'⟩ := hB'.exists_norm_le
  refine ⟨|b| + |b'| + 1, by positivity, fun s t z hz => ?_⟩
  have h1 : ((1 - s) • B z + s • B' z) - ((1 - t) • B z + t • B' z) = (s - t) • (B' z - B z) := by
    module
  rw [h1, norm_smul, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  linarith [norm_sub_le (B' z) (B z), hb z hz, hb' z hz, le_abs_self b, le_abs_self b']

variable [CompactSpace v.Domain] [T2Space v.Domain]

/-- **One constant** for all equations of a segment of regular ones. -/
theorem exists_forall_hasTermBound (hθ : Continuous θ) (hθs : tsupport θ ⊆ v.interior)
    (hB : IsBoundedTerm v B) (hB' : IsBoundedTerm v B')
    (h : ∀ t ∈ Icc (0 : ℝ) 1, IsRegularTerm hY θ fun z => (1 - t) • B z + t • B' z) :
    ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) 1, HasTermBound hY θ (fun z => (1 - t) • B z + t • B' z) C := by
  obtain ⟨b, hb, hb'⟩ := exists_norm_segment_sub_le hB hB'
  refine isCompact_Icc.induction_on (p := fun U => ∃ C > 0, ∀ t ∈ U,
    HasTermBound hY θ (fun z => (1 - t) • B z + t • B' z) C) ⟨1, one_pos, by simp⟩
    (fun U V hUV ⟨C, hC, hV⟩ => ⟨C, hC, fun t ht => hV t (hUV ht)⟩)
    (fun U V ⟨C, hC, hU⟩ ⟨C', hC', hV⟩ => ⟨max C C', lt_max_of_lt_left hC, fun t ht => ht.elim
      (fun ht => (hU t ht).mono (le_max_left _ _)) fun ht => (hV t ht).mono (le_max_right _ _)⟩)
    fun t ht => ?_
  have h1 := hB.segment hB' t
  obtain ⟨c, hc, h2⟩ := (h t ht).exists_norm_le hY h1.continuousOn h1.exists_norm_le hθ hθs
  have h0 : 0 < 2 * c * b := by positivity
  refine ⟨Metric.ball t (1 / (2 * c * b)), nhdsWithin_le_nhds (Metric.ball_mem_nhds t
    (one_div_pos.2 h0)), 2 * c, by positivity, fun s hs => ?_⟩
  rw [Metric.mem_ball', Real.dist_eq, lt_div_iff₀ h0] at hs
  have h3 : HasTermBound hY θ (fun z => (1 - t) • B z + t • B' z) c := h2
  exact h3.of_norm_sub_le h1 (hB.segment hB' s) hc.le (ε := b * |t - s|) (by positivity)
    (by linarith) (hb' t s)

/-- The method of continuity for the other end of a segment. -/
private theorem isRegularTerm_left (hθ : Continuous θ) (hθs : tsupport θ ⊆ v.interior)
    (hB : IsBoundedTerm v B) (hB' : IsBoundedTerm v B') (hC : 0 < C)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HasTermBound hY θ (fun z => (1 - t) • B z + t • B' z) C)
    (h' : IsRegularTerm hY θ B') : IsRegularTerm hY θ B := by
  obtain ⟨L, hL⟩ := exists_weakPairing hY hθ hθs
  obtain ⟨b, hb, hb'⟩ := exists_norm_segment_sub_le hB hB'
  have hBt (t : ℝ) := hB.segment hB' t
  let G (t : ℝ) (K : SobolevField hY) : SquareField hY × ℝ := (termOperator hY (hBt (1 - t)) K, L K)
  have h1 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x y : SobolevField hY) :
      1 / (2 * C) * ‖x - y‖ ≤ ‖G t x - G t y‖ := by
    have h2 := (hasTermBound_iff (hBt (1 - t))).1
      (h (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (x - y)
    rw [← hL, map_sub, map_sub] at h2
    have h3 : ‖termOperator hY (hBt (1 - t)) x - termOperator hY (hBt (1 - t)) y‖ ≤
      ‖G t x - G t y‖ := norm_fst_le (G t x - G t y)
    have h4 : |L x - L y| ≤ ‖G t x - G t y‖ := norm_snd_le (G t x - G t y)
    have h5 := h2.trans (mul_le_mul_of_nonneg_left (add_le_add h3 h4) hC.le)
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have h2 {t : ℝ} {K : SobolevField hY} {p : SquareField hY × ℝ} : G t K = p ↔
      (∀ᵐ z ∂(surfaceMetric hY).volume, (weakJet hY K z).2.1 + I * (weakJet hY K z).2.2 =
        ((1 - (1 - t)) • B z + (1 - t) • B' z) (weakJet hY K z) + p.1 z) ∧
      ∫ z : surface v, (θ z * (weakJet hY K z).1).re ∂(surfaceMetric hY).volume = p.2 := by
    rw [Prod.ext_iff, ← termOperator_eq_iff (hBt (1 - t)), ← hL]
  have h3 : Function.Surjective (G 1) := by
    refine FloerAnalysis.surjective_of_forall_le_norm_sub (c := 1 / (2 * C)) (K := b)
      (by positivity) (fun p => ?_) (fun t ht => h1 ht) fun s _ t _ x y => ?_
    · obtain ⟨K, hK, -⟩ := h' p.1 p.2
      exact ⟨K, h2.2 (by simpa using hK)⟩
    · refine max_le ?_ ?_
      · have h3 := norm_termOperator_sub_le (hBt (1 - t)) (hBt (1 - s))
          (by positivity) (hb' (1 - t) (1 - s)) (x - y)
        rw [sub_sub_sub_cancel_left, abs_sub_comm, map_sub, map_sub, sub_sub_sub_comm] at h3
        exact h3
      · simp only [G, Prod.snd_sub, sub_self, norm_zero]
        positivity
  intro g c
  obtain ⟨K, hK⟩ := h3 (g, c)
  refine ⟨K, by simpa using h2.1 hK, fun K' hK' => ?_⟩
  have h4 : G 1 K' = (g, c) := h2.2 (by simpa using hK')
  have h5 := h1 (right_mem_Icc.2 zero_le_one) K' K
  rw [h4, hK, sub_self, norm_zero, mul_comm] at h5
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left h5 (by positivity)))

/-- **The method of continuity**: if all equations of a segment have bounded solutions, with one
constant, and one end is regular, then all are regular. -/
theorem isRegularTerm_of_hasTermBound (hθ : Continuous θ) (hθs : tsupport θ ⊆ v.interior)
    (hB : IsBoundedTerm v B) (hB' : IsBoundedTerm v B') (hC : 0 < C)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HasTermBound hY θ (fun z => (1 - t) • B z + t • B' z) C)
    (h' : IsRegularTerm hY θ B') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsRegularTerm hY θ fun z => (1 - t) • B z + t • B' z := by
  refine isRegularTerm_left hθ hθs (hB.segment hB' t) hB' hC (fun s hs => ?_) h'
  have h1 := h (t + s * (1 - t)) ⟨by nlinarith [ht.1, ht.2, hs.1], by nlinarith [ht.1, ht.2, hs.2]⟩
  refine (congrArg (HasTermBound hY θ · C) (funext fun z => ?_)).mp h1
  module

end EmbeddedContact
