/-
Exponential decay in time of all derivatives of maps on a half line times an open set.
-/
import Canon.Lemmas.Analysis.DecayInequality
import Canon.Lemmas.Riemannian.FlowLimit.SmoothLimit
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Exponential decay of derivatives

A map `f` of a time and a point of an open set `Q` has derivatives of order `m` decaying at the
rate `r` when on the times after one and every compact subset of `Q` they are at most
`C exp (-r t)`.  These bounds pass through linear and bilinear maps, are integrated in time, and,
when they hold in all orders for the time derivative, give a smooth limit as `t → ∞`.

## Main definitions

* `SmoothDecay.DecayBound`: the bound.

## Main results

* `SmoothDecay.DecayBound.bilinear`: the rule for bilinear maps.
* `SmoothDecay.decayBound_zero_of_timeDeriv`: decay of the time derivative gives boundedness.
* `SmoothDecay.exists_limit`: decay of all derivatives of the time derivative gives a smooth limit
  with all derivatives converging exponentially.
-/

open Set Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace SmoothDecay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Q : Set E} {m : ℕ} {r r' : ℝ}

/-- The derivatives of order `m` are at most `C exp (-r t)` on the times after one and every
compact subset of `Q`. -/
def DecayBound (Q : Set E) (m : ℕ) (r : ℝ) (f : ℝ × E → V) : Prop :=
  ∀ K ⊆ Q, IsCompact K → ∃ C, ∀ t ≥ (1 : ℝ), ∀ x ∈ K,
    ‖iteratedFDeriv ℝ m f (t, x)‖ ≤ C * Real.exp (-r * t)

/-- The constant of a bound may be taken nonnegative. -/
theorem DecayBound.exists_nonneg {f : ℝ × E → V} (h : DecayBound Q m r f) {K : Set E}
    (hKQ : K ⊆ Q) (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ t ≥ (1 : ℝ), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m f (t, x)‖ ≤ C * Real.exp (-r * t) := by
  obtain ⟨C, hC⟩ := h K hKQ hK
  exact ⟨max C 0, le_max_right _ _, fun t ht x hx =>
    (hC t ht x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩

/-- A bound holds at every smaller rate. -/
theorem DecayBound.mono {f : ℝ × E → V} (h : DecayBound Q m r f) (hr : r' ≤ r) :
    DecayBound Q m r' f := fun K hKQ hK => by
  obtain ⟨C, hC0, hC⟩ := h.exists_nonneg hKQ hK
  refine ⟨C, fun t ht x hx => (hC t ht x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC0

/-- A bound with a positive rate makes the derivatives tend to zero. -/
theorem DecayBound.tendsto_zero {f : ℝ × E → V} (h : DecayBound Q m r f) (hr : 0 < r) {x : E}
    (hx : x ∈ Q) : Tendsto (fun t => ‖iteratedFDeriv ℝ m f (t, x)‖) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := h {x} (singleton_subset_iff.2 hx) isCompact_singleton
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
    ((eventually_ge_atTop 1).mono fun t ht => hC t ht x rfl) ?_
  simpa using ((Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hr))).const_mul C)

variable (hQ : IsOpen Q)
include hQ

omit [NormedSpace ℝ E] in
/-- A point of positive time over the open set is inside the domain. -/
theorem domain_mem_nhds {t : ℝ} {x : E} (ht : 1 ≤ t) (hx : x ∈ Q) :
    Ioi (0 : ℝ) ×ˢ Q ∈ 𝓝 (t, x) :=
  (isOpen_Ioi.prod hQ).mem_nhds ⟨one_pos.trans_le ht, hx⟩

/-- A bound only depends on the map on the domain. -/
theorem DecayBound.congr {f g : ℝ × E → V} (h : DecayBound Q m r f)
    (hfg : EqOn g f (Ioi 0 ×ˢ Q)) : DecayBound Q m r g := fun K hKQ hK => by
  obtain ⟨C, hC⟩ := h K hKQ hK
  refine ⟨C, fun t ht x hx => ?_⟩
  rw [(((hfg.eventuallyEq_of_mem (domain_mem_nhds hQ ht (hKQ hx)))).iteratedFDeriv ℝ m).eq_of_nhds]
  exact hC t ht x hx

/-- A continuous linear map keeps a bound. -/
theorem DecayBound.clm_comp {f : ℝ × E → V} (h : DecayBound Q m r f)
    (hf : ContDiffOn ℝ ∞ f (Ioi 0 ×ˢ Q)) (L : V →L[ℝ] W) :
    DecayBound Q m r (fun p => L (f p)) := fun K hKQ hK => by
  obtain ⟨C, hC⟩ := h K hKQ hK
  refine ⟨‖L‖ * C, fun t ht x hx => ?_⟩
  refine (L.norm_iteratedFDeriv_comp_left (hf.contDiffAt (domain_mem_nhds hQ ht (hKQ hx)))
    (WithTop.coe_le_coe.2 le_top)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC t ht x hx) (norm_nonneg _)

/-- Finite sums keep a bound. -/
theorem DecayBound.sum {κ : Type*} (s : Finset κ) {f : κ → ℝ × E → V}
    (h : ∀ j ∈ s, DecayBound Q m r (f j)) (hf : ∀ j ∈ s, ContDiffOn ℝ ∞ (f j) (Ioi 0 ×ˢ Q)) :
    DecayBound Q m r (fun p => ∑ j ∈ s, f j p) := fun K hKQ hK => by
  choose C hC using fun j : s => h j j.2 K hKQ hK
  refine ⟨∑ j, C j, fun t ht x hx => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply (u := s) fun j hj =>
    ((hf j hj).contDiffAt (domain_mem_nhds hQ ht (hKQ hx))).of_le (WithTop.coe_le_coe.2 le_top)]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_coe_sort, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => hC j t ht x hx

/-- Differences keep a bound. -/
theorem DecayBound.sub {f g : ℝ × E → V} (h : DecayBound Q m r f) (h' : DecayBound Q m r g)
    (hf : ContDiffOn ℝ ∞ f (Ioi 0 ×ˢ Q)) (hg : ContDiffOn ℝ ∞ g (Ioi 0 ×ˢ Q)) :
    DecayBound Q m r (fun p => f p - g p) := fun K hKQ hK => by
  obtain ⟨C, hC⟩ := h K hKQ hK
  obtain ⟨C', hC'⟩ := h' K hKQ hK
  refine ⟨C + C', fun t ht x hx => ?_⟩
  have hn := domain_mem_nhds hQ ht (hKQ hx)
  rw [fun_iteratedFDeriv_sub_apply ((hf.contDiffAt hn).of_le (WithTop.coe_le_coe.2 le_top))
    ((hg.contDiffAt hn).of_le (WithTop.coe_le_coe.2 le_top)), add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hC t ht x hx) (hC' t ht x hx))

/-- A bilinear map of a bounded and of a decaying map decays. -/
theorem DecayBound.bilinear (B : V →L[ℝ] W →L[ℝ] X) {f : ℝ × E → V} {g : ℝ × E → W}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0 ×ˢ Q)) (hg : ContDiffOn ℝ ∞ g (Ioi 0 ×ˢ Q))
    (h : ∀ i ≤ m, DecayBound Q i 0 f) (h' : ∀ i ≤ m, DecayBound Q i r g) :
    DecayBound Q m r (fun p => B (f p) (g p)) := fun K hKQ hK => by
  choose C hC0 hC using fun i : Fin (m + 1) =>
    (h i (Nat.lt_succ_iff.1 i.2)).exists_nonneg hKQ hK
  choose C' hC'0 hC' using fun i : Fin (m + 1) =>
    (h' (m - i) (Nat.sub_le _ _)).exists_nonneg hKQ hK
  refine ⟨‖B‖ * ∑ i : Fin (m + 1), (m.choose i : ℝ) * C i * C' i, fun t ht x hx => ?_⟩
  have hO : IsOpen (Ioi (0 : ℝ) ×ˢ Q) := isOpen_Ioi.prod hQ
  have hmem : (t, x) ∈ Ioi (0 : ℝ) ×ˢ Q := ⟨one_pos.trans_le ht, hKQ hx⟩
  have hb := B.norm_iteratedFDerivWithin_le_of_bilinear hf hg hO.uniqueDiffOn hmem
    (n := m) (WithTop.coe_le_coe.2 le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hO hmem] at hb
  refine hb.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Finset.sum_mul, Finset.sum_range fun i => (m.choose i : ℝ) *
    ‖iteratedFDeriv ℝ i f (t, x)‖ * ‖iteratedFDeriv ℝ (m - i) g (t, x)‖]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := hC i t ht x hx
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at h1
  calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f (t, x)‖ * ‖iteratedFDeriv ℝ (m - i) g (t, x)‖
      ≤ (m.choose i : ℝ) * C i * (C' i * Real.exp (-r * t)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (hC' i t ht x hx)
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hC0 i))
    _ = _ := by ring

omit hQ

/-- A bound on the derivative of order `m` of the differential is one of order `m + 1`. -/
theorem DecayBound.of_fderiv {f : ℝ × E → V} (h : DecayBound Q m r (fderiv ℝ f)) :
    DecayBound Q (m + 1) r f := fun K hKQ hK => by
  obtain ⟨C, hC⟩ := h K hKQ hK
  exact ⟨C, fun t ht x hx => norm_iteratedFDeriv_fderiv.symm.trans_le (hC t ht x hx)⟩

include hQ

/-- Derivatives in time commute with iterated derivatives. -/
theorem hasDerivAt_iteratedFDeriv_time {f f' : ℝ × E → V}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0 ×ˢ Q))
    (hd : ∀ t > 0, ∀ x ∈ Q, HasDerivAt (fun s => f (s, x)) (f' (t, x)) t) {t : ℝ} {x : E}
    (ht : 1 ≤ t) (hx : x ∈ Q) :
    HasDerivAt (fun s => iteratedFDeriv ℝ m f (s, x)) (iteratedFDeriv ℝ m f' (t, x)) t := by
  have hsm : ContDiffOn ℝ ∞ (Function.uncurry fun (s : ℝ) (p : ℝ × E) => f ((s, (0 : E)) + p))
      (Ioi 0 ×ˢ (Ioi 0 ×ˢ Q)) :=
    hf.comp ((((contDiff_fst).prodMk contDiff_const).add contDiff_snd).contDiffOn) fun q hq =>
      ⟨by simpa using add_pos hq.1 hq.2.1, by simpa using hq.2.2⟩
  have h := (SmoothLimit.hasDerivAt_iteratedFDeriv (f' := fun s p => f' ((s, (0 : E)) + p))
    isOpen_Ioi (isOpen_Ioi.prod hQ) hsm (fun s hs p hp => ?_) m).2 (t - 1 / 2)
    (show 0 < t - 1 / 2 by linarith) (1 / 2, x) ⟨by norm_num, hx⟩
  · simp only [iteratedFDeriv_comp_add_left, Prod.mk_add_mk, zero_add, sub_add_cancel] at h
    have h2 := HasDerivAt.comp_sub_const (a := (1 / 2 : ℝ)) (x := t) h
    simpa only [sub_add_cancel] using h2
  · have h1 := hd (s + p.1) (add_pos hs hp.1) p.2 hp.2
    have h2 := h1.comp_add_const s p.1
    simpa [Prod.add_def] using h2

variable [CompleteSpace V]


/-- A map whose time derivative has a bound of positive rate has a limit in time of its derivative
of the same order, at an exponential rate. -/
theorem exists_limit_iteratedFDeriv {f f' : ℝ × E → V} (hf : ContDiffOn ℝ ∞ f (Ioi 0 ×ˢ Q))
    (hd : ∀ t > 0, ∀ x ∈ Q, HasDerivAt (fun s => f (s, x)) (f' (t, x)) t) (hr : 0 < r)
    (h : DecayBound Q m r f') :
    ∃ G : E → (ℝ × E) [×m]→L[ℝ] V, ∀ K ⊆ Q, IsCompact K → ∃ C, ∀ t ≥ (1 : ℝ), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m f (t, x) - G x‖ ≤ C * Real.exp (-r * t) := by
  have hder : ∀ t ≥ (1 : ℝ), ∀ x ∈ Q, HasDerivAt (fun s => iteratedFDeriv ℝ m f (s, x))
      (iteratedFDeriv ℝ m f' (t, x)) t :=
    fun t ht x hx => hasDerivAt_iteratedFDeriv_time hQ hf hd ht hx
  have hlim : ∀ (K : Set E), K ⊆ Q → ∀ C : ℝ, (∀ t ≥ (1 : ℝ), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m f' (t, x)‖ ≤ C * Real.exp (-r * t)) → ∀ x ∈ K,
      Tendsto (fun s => iteratedFDeriv ℝ m f (s, x)) atTop
        (𝓝 (limUnder atTop fun s => iteratedFDeriv ℝ m f (s, x))) ∧
      ∀ t ≥ (1 : ℝ), ‖iteratedFDeriv ℝ m f (t, x) -
        limUnder atTop (fun s => iteratedFDeriv ℝ m f (s, x))‖ ≤ C / r * Real.exp (-r * t) := by
    intro K hKQ C hC x hx
    obtain ⟨L, hL, hb⟩ := DecayInequality.exists_limit_of_deriv_exp_bound hr
      (fun t ht => (hder t ht x (hKQ hx)).hasDerivWithinAt)
      (fun t ht => (hder t ht x (hKQ hx)).continuousAt.continuousWithinAt)
      (fun t ht => hC t ht x hx)
    rw [hL.limUnder_eq]
    exact ⟨hL, hb⟩
  refine ⟨fun x => limUnder atTop fun s => iteratedFDeriv ℝ m f (s, x), fun K hKQ hK => ?_⟩
  obtain ⟨C, hC⟩ := h K hKQ hK
  exact ⟨C / r, fun t ht x hx => (hlim K hKQ C hC x hx).2 t ht⟩

/-- Decay of the time derivative at a positive rate gives boundedness. -/
theorem decayBound_zero_of_timeDeriv {f f' : ℝ × E → V} (hf : ContDiffOn ℝ ∞ f (Ioi 0 ×ˢ Q))
    (hd : ∀ t > 0, ∀ x ∈ Q, HasDerivAt (fun s => f (s, x)) (f' (t, x)) t) (hr : 0 < r)
    (h : DecayBound Q m r f') : DecayBound Q m 0 f := by
  obtain ⟨G, hG⟩ := exists_limit_iteratedFDeriv hQ hf hd hr h
  intro K hKQ hK
  obtain ⟨C, hC⟩ := hG K hKQ hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (f := fun x => iteratedFDeriv ℝ m f ((1 : ℝ), x)) <| by
      refine ContinuousOn.comp (t := Ioi (0 : ℝ) ×ˢ Q) (g := iteratedFDeriv ℝ m f)
        (fun p hp => ?_) (continuousOn_const.prodMk continuousOn_id)
        fun x hx => ⟨mem_Ioi.2 one_pos, hKQ hx⟩
      exact ((hf.contDiffAt ((isOpen_Ioi.prod hQ).mem_nhds hp)).differentiableAt_iteratedFDeriv
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top m))).continuousAt.continuousWithinAt
  refine ⟨2 * max C 0 + M, fun t ht x hx => ?_⟩
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
  have hle : ∀ s ≥ (1 : ℝ), ‖iteratedFDeriv ℝ m f (s, x) - G x‖ ≤ max C 0 := fun s hs =>
    (hC s hs x hx).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (le_max_right _ _) (Real.exp_le_one_iff.2 (by nlinarith))))
  calc ‖iteratedFDeriv ℝ m f (t, x)‖
      = ‖(iteratedFDeriv ℝ m f (t, x) - G x) - (iteratedFDeriv ℝ m f (1, x) - G x) +
          iteratedFDeriv ℝ m f (1, x)‖ := by simp
    _ ≤ max C 0 + max C 0 + M :=
        (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add (hle t ht) (hle 1 le_rfl))) (hM x hx))
    _ = _ := by ring

variable [FiniteDimensional ℝ E] in
/-- Decay of all derivatives of the time derivative at a positive rate gives a smooth limit, to
which the map converges in all derivatives at that rate. -/
theorem exists_limit {f f' : ℝ × E → V} (hf : ContDiffOn ℝ ∞ f (Ioi 0 ×ˢ Q))
    (hd : ∀ t > 0, ∀ x ∈ Q, HasDerivAt (fun s => f (s, x)) (f' (t, x)) t) (hr : 0 < r)
    (h : ∀ m, DecayBound Q m r f') :
    ∃ b : E → V, ContDiffOn ℝ ∞ b Q ∧ ∀ m, DecayBound Q m r (fun p => f p - b p.2) := by
  choose G hG using fun m => exists_limit_iteratedFDeriv hQ hf hd hr (h m)
  set U : Set (ℝ × E) := Ioi 1 ×ˢ Q
  have hU : IsOpen U := isOpen_Ioi.prod hQ
  have hshift : ∀ n : ℕ, ContDiffOn ℝ ∞ (fun p => f (((n : ℝ), (0 : E)) + p)) U := fun n =>
    hf.comp (contDiff_const.add contDiff_id).contDiffOn fun p hp =>
      ⟨by simpa using add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (one_pos.trans hp.1),
        by simpa using hp.2⟩
  have hconv : ∀ k, TendstoLocallyUniformlyOn
      (fun (n : ℕ) => iteratedFDeriv ℝ k fun p => f (((n : ℝ), (0 : E)) + p))
      (fun p => G k p.2) atTop U := by
    intro k
    have := FiniteDimensional.proper ℝ (ℝ × E)
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2 fun K hKU hK => ?_
    obtain ⟨C, hC⟩ := hG k (Prod.snd '' K) (fun x ⟨p, hp, e⟩ => e ▸ (hKU hp).2)
      (hK.image continuous_snd)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => max C 0 * Real.exp (-r * n)) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
          (neg_neg_of_pos hr))).const_mul (max C 0))
    filter_upwards [hlim.eventually_lt_const hε] with n hn p hp
    rw [dist_comm, dist_eq_norm, iteratedFDeriv_comp_add_left,
      show ((n : ℝ), (0 : E)) + p = ((n : ℝ) + p.1, p.2) by simp [Prod.add_def]]
    refine lt_of_le_of_lt ((hC _ ?_ _ (mem_image_of_mem _ hp)).trans
      (mul_le_mul (le_max_left C 0) ?_ (Real.exp_pos _).le (le_max_right _ _))) hn
    · linarith [mem_Ioi.1 (hKU hp).1, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    · exact Real.exp_le_exp.2 (by nlinarith [mem_Ioi.1 (hKU hp).1])
  set b : E → V := fun x => continuousMultilinearCurryFin0 ℝ (ℝ × E) V (G 0 x)
  obtain ⟨hb, hbG⟩ := SmoothLimit.contDiffOn_of_tendsto (g := fun p => b p.2) hU hshift
    (fun p hp => (((continuousMultilinearCurryFin0 ℝ (ℝ × E) V).continuous.tendsto _).comp
      ((hconv 0).tendsto_at hp)).congr fun n => by simp) _ hconv
  have hbs : ContDiffOn ℝ ∞ b Q :=
    hb.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx =>
      ⟨show (1 : ℝ) < 2 by norm_num, hx⟩
  have hb' : ContDiffOn ℝ ∞ (fun p : ℝ × E => b p.2) (Ioi 0 ×ˢ Q) :=
    hbs.comp contDiff_snd.contDiffOn fun p hp => hp.2
  refine ⟨b, hbs, fun k K hKQ hK => ?_⟩
  obtain ⟨C, hC⟩ := hG k K hKQ hK
  refine ⟨C, fun t ht x hx => ?_⟩
  have hn := domain_mem_nhds hQ ht (hKQ hx)
  -- the derivatives of the limit do not depend on the time
  have e : iteratedFDeriv ℝ k (fun p : ℝ × E => b p.2) (t, x) = G k x := by
    rw [← hbG k (2, x) ⟨show (1 : ℝ) < 2 by norm_num, hKQ hx⟩]
    have h1 := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun p : ℝ × E => b p.2) k
      (t - 2, (0 : E)) (2, x)
    simpa using h1.symm
  rw [fun_iteratedFDeriv_sub_apply ((hf.contDiffAt hn).of_le (WithTop.coe_le_coe.2 le_top))
    ((hb'.contDiffAt hn).of_le (WithTop.coe_le_coe.2 le_top)), e]
  exact hC t ht x hx

end SmoothDecay

end
