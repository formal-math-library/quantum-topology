/-
Exponential decay of all derivatives over a set of times.
-/
import Canon.Lemmas.Analysis.ExponentialSmoothDecay

/-!
# Exponential decay over a set of times

A map of a time and a point of an open set `Q` decays at the rate `δ` over the times in `T` when
each of its derivatives is at most `c exp (-δ |t|)` there, on every compact subset of `Q`.  Sums,
products and derivatives of such maps decay.

## Main definitions

* `SmoothDecay.DecaysOver`: the bounds.

## Main results

* `SmoothDecay.DecaysOver.bilinear`: the rates of factors add.
* `SmoothDecay.DecaysOver.fderiv_apply`: derivatives.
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
  {Q : Set E} {O T T' : Set ℝ} {δ δ' : ℝ}

/-- Every derivative is at most `c exp (-δ |t|)` for the times in `T`, on compact subsets of
`Q`. -/
def DecaysOver (Q : Set E) (T : Set ℝ) (δ : ℝ) (f : ℝ × E → V) : Prop :=
  ∀ C ⊆ Q, IsCompact C → ∀ k : ℕ, ∃ c : ℝ, ∀ t ∈ T, ∀ x ∈ C,
    ‖iteratedFDeriv ℝ k f (t, x)‖ ≤ c * Real.exp (-δ * |t|)

namespace DecaysOver

/-- The constants may be taken nonnegative. -/
theorem exists_nonneg {f : ℝ × E → V} (h : DecaysOver Q T δ f) {C : Set E} (hCQ : C ⊆ Q)
    (hC : IsCompact C) (k : ℕ) : ∃ c, 0 ≤ c ∧ ∀ t ∈ T, ∀ x ∈ C,
      ‖iteratedFDeriv ℝ k f (t, x)‖ ≤ c * Real.exp (-δ * |t|) := by
  obtain ⟨c, hc⟩ := h C hCQ hC k
  exact ⟨max c 0, le_max_right _ _, fun t ht x hx => (hc t ht x hx).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩

/-- Decay holds at smaller rates and over fewer times. -/
theorem mono {f : ℝ × E → V} (h : DecaysOver Q T δ f) (hδ : δ' ≤ δ) (hT : T' ⊆ T) :
    DecaysOver Q T' δ' f := fun C hCQ hC k => by
  obtain ⟨c, hc0, hc⟩ := h.exists_nonneg hCQ hC k
  refine ⟨c, fun t ht x hx => (hc t (hT ht) x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [abs_nonneg t])) hc0

/-- Decay depends on the map near the times and points in question. -/
theorem congr (hO : IsOpen O) (hT : T ⊆ O) (hQ : IsOpen Q) {f g : ℝ × E → V}
    (h : DecaysOver Q T δ f) (hfg : EqOn g f (O ×ˢ Q)) : DecaysOver Q T δ g :=
  fun C hCQ hC k => by
    obtain ⟨c, hc⟩ := h C hCQ hC k
    refine ⟨c, fun t ht x hx => ?_⟩
    rw [((hfg.eventuallyEq_of_mem ((hO.prod hQ).mem_nhds
      ⟨hT ht, hCQ hx⟩)).iteratedFDeriv ℝ k).eq_of_nhds]
    exact hc t ht x hx

/-- Zero decays at every rate. -/
theorem zero : DecaysOver Q T δ fun _ => (0 : V) := fun C _ _ k =>
  ⟨0, fun t _ x _ => by simp⟩

/-- A map that does not depend on the time is bounded with its derivatives. -/
theorem of_space [FiniteDimensional ℝ E] (hQ : IsOpen Q) {b : E → V} (hb : ContDiffOn ℝ ∞ b Q) :
    DecaysOver Q T 0 fun p => b p.2 := fun C hCQ hC k => by
  have hb' : ContDiffOn ℝ ∞ (fun p : ℝ × E => b p.2) (univ ×ˢ Q) :=
    hb.comp contDiff_snd.contDiffOn fun p hp => hp.2
  have hU : IsOpen ((univ : Set ℝ) ×ˢ Q) := isOpen_univ.prod hQ
  obtain ⟨c, hc⟩ := hC.exists_bound_of_continuousOn
    (f := fun x => iteratedFDeriv ℝ k (fun p : ℝ × E => b p.2) ((0 : ℝ), x)) <| by
      refine ContinuousOn.comp (t := univ ×ˢ Q)
        (g := iteratedFDeriv ℝ k fun p : ℝ × E => b p.2)
        (fun p hp => ?_) (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨trivial, hCQ hx⟩
      exact ((hb'.contDiffAt (hU.mem_nhds hp)).differentiableAt_iteratedFDeriv
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k))).continuousAt.continuousWithinAt
  refine ⟨c, fun t _ x hx => ?_⟩
  have h1 := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun p : ℝ × E => b p.2) k
    (t, (0 : E)) (0, x)
  simp only [Prod.snd_add, zero_add, Prod.mk_add_mk, add_zero] at h1
  rw [← h1]
  simpa using hc x hx

/-- Decay of a smooth map holds over a compact set of further times. -/
theorem union_isCompact (hO : IsOpen O) (hQ : IsOpen Q) {f : ℝ × E → V}
    (h : DecaysOver Q T δ f) (hf : ContDiffOn ℝ ∞ f (O ×ˢ Q)) {J : Set ℝ} (hJ : IsCompact J)
    (hJO : J ⊆ O) : DecaysOver Q (T ∪ J) δ f := fun C hCQ hC k => by
  obtain ⟨c, hc0, hc⟩ := h.exists_nonneg hCQ hC k
  obtain ⟨D, hD⟩ := (hJ.prod hC).exists_bound_of_continuousOn
    (f := fun p : ℝ × E => Real.exp (δ * |p.1|) • iteratedFDeriv ℝ k f p) <| by
      refine ContinuousOn.smul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_abs.comp continuous_fst))).continuousOn fun p hp => ?_
      exact ((hf.contDiffAt ((hO.prod hQ).mem_nhds
        ⟨hJO hp.1, hCQ hp.2⟩)).differentiableAt_iteratedFDeriv
          (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k))).continuousAt.continuousWithinAt
  refine ⟨max c D, fun t ht x hx => ?_⟩
  rcases ht with ht | ht
  · exact (hc t ht x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have h1 := hD (t, x) ⟨ht, hx⟩
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right c D) (Real.exp_pos _).le)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-δ * |t|)).le
    rwa [← mul_assoc, ← Real.exp_add, show -δ * |t| + δ * |t| = 0 by ring, Real.exp_zero, one_mul,
      mul_comm] at h2

/-- Sums decay. -/
theorem add (hO : IsOpen O) (hT : T ⊆ O) (hQ : IsOpen Q) {f g : ℝ × E → V}
    (h : DecaysOver Q T δ f) (h' : DecaysOver Q T δ g) (hf : ContDiffOn ℝ ∞ f (O ×ˢ Q))
    (hg : ContDiffOn ℝ ∞ g (O ×ˢ Q)) : DecaysOver Q T δ fun p => f p + g p := fun C hCQ hC k => by
  obtain ⟨c, hc⟩ := h C hCQ hC k
  obtain ⟨c', hc'⟩ := h' C hCQ hC k
  refine ⟨c + c', fun t ht x hx => ?_⟩
  have hn : O ×ˢ Q ∈ 𝓝 (t, x) := (hO.prod hQ).mem_nhds ⟨hT ht, hCQ hx⟩
  rw [fun_iteratedFDeriv_add_apply ((hf.contDiffAt hn).of_le (WithTop.coe_le_coe.2 le_top))
    ((hg.contDiffAt hn).of_le (WithTop.coe_le_coe.2 le_top)), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hc t ht x hx) (hc' t ht x hx))

/-- A continuous linear map keeps decay. -/
theorem clm_comp (hO : IsOpen O) (hT : T ⊆ O) (hQ : IsOpen Q) {f : ℝ × E → V}
    (h : DecaysOver Q T δ f) (hf : ContDiffOn ℝ ∞ f (O ×ˢ Q)) (L : V →L[ℝ] W) :
    DecaysOver Q T δ fun p => L (f p) := fun C hCQ hC k => by
  obtain ⟨c, hc⟩ := h C hCQ hC k
  refine ⟨‖L‖ * c, fun t ht x hx => ?_⟩
  refine (L.norm_iteratedFDeriv_comp_left (hf.contDiffAt ((hO.prod hQ).mem_nhds ⟨hT ht, hCQ hx⟩))
    (WithTop.coe_le_coe.2 le_top)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc t ht x hx) (norm_nonneg _)

/-- The rates of the factors of a bilinear map add. -/
theorem bilinear (hO : IsOpen O) (hT : T ⊆ O) (hQ : IsOpen Q) (B : V →L[ℝ] W →L[ℝ] X)
    {f : ℝ × E → V} {g : ℝ × E → W} (h : DecaysOver Q T δ f) (h' : DecaysOver Q T δ' g)
    (hf : ContDiffOn ℝ ∞ f (O ×ˢ Q)) (hg : ContDiffOn ℝ ∞ g (O ×ˢ Q)) :
    DecaysOver Q T (δ + δ') fun p => B (f p) (g p) := fun C hCQ hC k => by
  choose c hc0 hc using fun i => h.exists_nonneg hCQ hC i
  choose c' hc'0 hc' using fun i => h'.exists_nonneg hCQ hC i
  refine ⟨‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * c i * c' (k - i),
    fun t ht x hx => ?_⟩
  have hU : IsOpen (O ×ˢ Q) := hO.prod hQ
  have hmem : (t, x) ∈ O ×ˢ Q := ⟨hT ht, hCQ hx⟩
  have hb := B.norm_iteratedFDerivWithin_le_of_bilinear hf hg hU.uniqueDiffOn hmem
    (n := k) (WithTop.coe_le_coe.2 le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hmem] at hb
  refine hb.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f (t, x)‖ * ‖iteratedFDeriv ℝ (k - i) g (t, x)‖
      ≤ (k.choose i : ℝ) * (c i * Real.exp (-δ * |t|)) * (c' (k - i) * Real.exp (-δ' * |t|)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hc i t ht x hx) (Nat.cast_nonneg _))
          (hc' _ t ht x hx) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hc0 i) (Real.exp_pos _).le))
    _ = (k.choose i : ℝ) * c i * c' (k - i) * Real.exp (-(δ + δ') * |t|) := by
        rw [show -(δ + δ') * |t| = -δ * |t| + -δ' * |t| by ring, Real.exp_add]
        ring

/-- Directional derivatives decay. -/
theorem fderiv_apply (hO : IsOpen O) (hT : T ⊆ O) (hQ : IsOpen Q) {f : ℝ × E → V}
    (h : DecaysOver Q T δ f) (hf : ContDiffOn ℝ ∞ f (O ×ˢ Q)) (v : ℝ × E) :
    DecaysOver Q T δ fun p => fderiv ℝ f p v := by
  have h1 : DecaysOver Q T δ (fderiv ℝ f) := fun C hCQ hC k => by
    obtain ⟨c, hc⟩ := h C hCQ hC (k + 1)
    exact ⟨c, fun t ht x hx => norm_iteratedFDeriv_fderiv.trans_le (hc t ht x hx)⟩
  exact h1.clm_comp hO hT hQ (hf.fderiv_of_isOpen (hO.prod hQ) le_rfl)
    (ContinuousLinearMap.apply ℝ V v)

end DecaysOver

end SmoothDecay

end
