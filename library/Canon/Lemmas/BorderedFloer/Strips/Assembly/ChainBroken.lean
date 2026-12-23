/-
Sequences breaking into a chain of two maps come near the pair.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.BrokenNhds
import Canon.Lemmas.FloerAnalysis.CPT.Chain
import Canon.Lemmas.FloerAnalysis.NICE.VariationTranslate

/-!
# Chains of two maps and broken pairs

If the strip forms of maps of the disc converge to a chain of two, read in a metric space by a
continuous injection of a compact target, their orbits are eventually in every neighbourhood of
the pair.

## Main results

* `FloerAnalysis.Orbits.eventually_mem_brokenNhd`.
* `FloerAnalysis.IsChainLimit.shift`: the members of a chain may be moved.
* `FloerAnalysis.Orbits.eventually_mem_brokenNhd_translate`: the pair may be moved.
-/

open Metric Set Filter
open scoped Topology unitInterval

noncomputable section

namespace FloerAnalysis

/-- **The members of a chain may be moved.** -/
theorem IsChainLimit.shift {W : Type*} [PseudoMetricSpace W] {f : ℕ → ℝ × ℝ → W} {m : ℕ}
    {p : Fin (m + 1) → W} {v : Fin m → ℝ × ℝ → W} {c : ℕ → Fin m → ℝ}
    (h : IsChainLimit f m p v c) (τ : Fin m → ℝ) :
    IsChainLimit f m p (fun i z => v i (z.1, z.2 + τ i)) (fun n i => c n i + τ i) := by
  refine ⟨fun i j hij => ?_, fun i R ε hε => ?_, fun i ε hε => ?_, fun i ε hε => ?_, fun ε hε => ?_⟩
  · exact ((h.gap i j hij).atTop_add (tendsto_const_nhds (x := τ j - τ i))).congr fun n => by ring
  · filter_upwards [h.tendsto i (R + |τ i|) ε hε] with n hn z hz
    obtain ⟨hz₁, hz₂, hz₃⟩ := hz
    have hτ := abs_le.1 (le_refl |τ i|)
    rw [show z.2 + (c n i + τ i) = z.2 + τ i + c n i by ring]
    exact hn (z.1, z.2 + τ i) ⟨hz₁, by constructor <;> linarith [hτ.1, hτ.2]⟩
  · obtain ⟨R, hR⟩ := h.end_bot i ε hε
    exact ⟨R + |τ i|, fun z hz => hR (z.1, z.2 + τ i)
      ⟨hz.1, show z.2 + τ i ≤ -R by linarith [le_abs_self (τ i), mem_Iic.1 hz.2]⟩⟩
  · obtain ⟨R, hR⟩ := h.end_top i ε hε
    exact ⟨R + |τ i|, fun z hz => hR (z.1, z.2 + τ i)
      ⟨hz.1, show R ≤ z.2 + τ i by linarith [neg_abs_le (τ i), mem_Ici.1 hz.2]⟩⟩
  · obtain ⟨R, hR⟩ := h.neck ε hε
    have hτ : ∀ i, |τ i| ≤ ∑ a, |τ a| := fun i =>
      Finset.single_le_sum (f := fun a => |τ a|) (fun a _ => abs_nonneg _) (Finset.mem_univ i)
    refine ⟨R + ∑ i, |τ i|, hR.mono fun n hn j z hz ha hb => hn j z hz (fun i hi => ?_)
      fun i hi => ?_⟩
    · linarith [ha i hi, hτ i, neg_abs_le (τ i)]
    · linarith [hb i hi, hτ i, le_abs_self (τ i)]

namespace Orbits

open StripPath (stripPoint)

variable {X : Type*} [MetricSpace X] [CompactSpace X] (M : Set C(closedBall (0 : ℂ) 1, X))
  {G : Type*} [MetricSpace G]

/-- **Breaking into a pair.** -/
theorem eventually_mem_brokenNhd {e : X → G} (he : Continuous e) (he' : Function.Injective e)
    {w : ℕ → M} {Q : Fin 3 → X} {V : Fin 2 → ℝ × ℝ → X} {c : ℕ → Fin 2 → ℝ}
    (h : IsChainLimit (fun n z => e (stripForm (w n).1 z)) 2 (e ∘ Q) (fun i z => e (V i z)) c)
    {v : Fin 2 → C(closedBall (0 : ℂ) 1, X)}
    (hv : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (v i) z = V i z)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, mk M (w n) ∈ brokenNhd M (v 0) (v 1) ε := by
  -- nearness is seen by `e`
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ a b, dist (e a) (e b) < δ → dist a b ≤ ε / 2 := by
    have hS : IsCompact {q : X × X | ε / 2 ≤ dist q.1 q.2} :=
      (isClosed_le continuous_const continuous_dist).isCompact
    rcases eq_empty_or_nonempty {q : X × X | ε / 2 ≤ dist q.1 q.2} with h0 | h0
    · exact ⟨1, one_pos, fun a b _ => (not_le.1 (eq_empty_iff_forall_notMem.1 h0 (a, b))).le⟩
    obtain ⟨q, hq, hmin⟩ := hS.exists_isMinOn h0
      ((he.comp continuous_fst).dist (he.comp continuous_snd)).continuousOn
    refine ⟨dist (e q.1) (e q.2), dist_pos.2 fun hh => ?_, fun a b hab => ?_⟩
    · exact absurd hq (by simp [he' hh, hε])
    · by_contra! hlt
      exact absurd (hmin (show (a, b) ∈ _ from hlt.le)) (not_le.2 hab)
  obtain ⟨R₀, hR₀⟩ := h.neck (δ / 2) (by linarith)
  choose Rb hRb using fun i => h.end_bot i (δ / 2) (by linarith)
  choose Rt hRt using fun i => h.end_top i (δ / 2) (by linarith)
  set R := |R₀| + |Rb 0| + |Rb 1| + |Rt 0| + |Rt 1| with hR
  obtain ⟨r₀, r₁, r₂, r₃, r₄, rpos⟩ :
      R₀ ≤ R ∧ Rb 0 ≤ R ∧ Rb 1 ≤ R ∧ Rt 0 ≤ R ∧ Rt 1 ≤ R ∧ 0 ≤ R := by
    have := le_abs_self R₀
    have := le_abs_self (Rb 0)
    have := le_abs_self (Rb 1)
    have := le_abs_self (Rt 0)
    have := le_abs_self (Rt 1)
    simp only [hR]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [abs_nonneg R₀, abs_nonneg (Rb 0), abs_nonneg (Rb 1), abs_nonneg (Rt 0),
        abs_nonneg (Rt 1)]
  filter_upwards [hR₀, h.tendsto 0 R δ hδ, h.tendsto 1 R δ hδ,
    (h.gap 0 1 (by decide)).eventually_gt_atTop (ε⁻¹ + 2 * R)] with n hneck h0 h1 hgap
  refine ⟨w n, ⟨c n 0, c n 1, ε / 2, by linarith, by linarith, fun s t => ?_⟩, rfl⟩
  have hε' : (0 : ℝ) < ε⁻¹ := inv_pos.2 hε
  have hz : ∀ t : ℝ, ((s : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun t => ⟨s.2, mem_univ _⟩
  have hpt : ∀ (u : C(closedBall (0 : ℂ) 1, X)) (t : ℝ),
      u (stripPoint (t, s)) = stripForm u ((s : ℝ), t) := fun u t => by
    rw [← StripPath.stripArc_eq_stripForm, StripPath.stripArc_apply]
  rw [hpt, hpt, hpt, hv 0 _ (hz _), hv 1 _ (hz _)]
  -- near one of the three points
  have hj : ∀ j : Fin 3, (∀ i : Fin 2, i.castSucc < j → c n i + R ≤ t) →
      (∀ i : Fin 2, j ≤ i.castSucc → t ≤ c n i - R) →
      dist (e (stripForm (w n).1 ((s : ℝ), t))) (e (Q j)) < δ / 2 := fun j ha hb =>
    hneck j _ (hz t) (fun i hi => by linarith [ha i hi]) fun i hi => by linarith [hb i hi]
  have htri : ∀ {a b q : G}, dist a q < δ / 2 → dist b q < δ / 2 → dist a b < δ := fun ha hb =>
    lt_of_le_of_lt (dist_triangle_right _ _ _) (by linarith)
  refine ⟨fun ht => hsmall _ _ ?_, fun ht => hsmall _ _ ?_⟩
  · rcases lt_or_ge t (c n 0 - R) with hlo | hlo
    · exact htri (hj 0 (fun i hi => absurd hi (Fin.not_lt_zero _))
        fun i _ => by fin_cases i <;> simp <;> linarith)
        (hRb 0 _ ⟨s.2, show t - c n 0 ≤ -Rb 0 by linarith⟩)
    rcases le_or_gt t (c n 0 + R) with hhi | hhi
    · simpa using h0 ((s : ℝ), t - c n 0) ⟨s.2, by constructor <;> linarith⟩
    · refine htri (hj 1 (fun i hi => ?_) fun i hi => ?_)
        (hRt 0 _ ⟨s.2, show Rt 0 ≤ t - c n 0 by linarith⟩)
      · fin_cases i <;> simp at hi ⊢; linarith
      · fin_cases i <;> simp at hi ⊢; linarith
  · rcases lt_or_ge (c n 1 + R) t with hhi | hhi
    · exact htri (hj 2 (fun i _ => by fin_cases i <;> simp <;> linarith)
        fun i hi => by fin_cases i <;> simp at hi)
        (hRt 1 _ ⟨s.2, show Rt 1 ≤ t - c n 1 by linarith⟩)
    rcases le_or_gt (c n 1 - R) t with hlo | hlo
    · simpa using h1 ((s : ℝ), t - c n 1) ⟨s.2, by constructor <;> linarith⟩
    · refine htri (hj 1 (fun i hi => ?_) fun i hi => ?_)
        (hRb 1 _ ⟨s.2, show t - c n 1 ≤ -Rb 1 by linarith⟩)
      · fin_cases i <;> simp at hi ⊢; linarith
      · fin_cases i <;> simp at hi ⊢; linarith

/-- **Breaking into a moved pair.** -/
theorem eventually_mem_brokenNhd_translate {e : X → G} (he : Continuous e)
    (he' : Function.Injective e) {w : ℕ → M} {Q : Fin 3 → X} {V : Fin 2 → ℝ × ℝ → X}
    {c : ℕ → Fin 2 → ℝ}
    (h : IsChainLimit (fun n z => e (stripForm (w n).1 z)) 2 (e ∘ Q) (fun i z => e (V i z)) c)
    {v : Fin 2 → C(closedBall (0 : ℂ) 1, X)}
    (hv : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (v i) z = V i z) (τ : Fin 2 → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      mk M (w n) ∈ brokenNhd M (translate (τ 0) (v 0)) (translate (τ 1) (v 1)) ε :=
  eventually_mem_brokenNhd M he he' (V := fun i z => V i (z.1, z.2 + τ i))
    (v := fun i => translate (τ i) (v i)) (h.shift τ)
    (fun i _ hz => (NICE.stripForm_translate (τ i) (v i) hz).trans
      (hv i _ ⟨hz.1, mem_univ _⟩)) hε

end Orbits

end FloerAnalysis
