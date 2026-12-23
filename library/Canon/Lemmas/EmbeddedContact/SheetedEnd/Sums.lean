/-
Symmetric functions of the values of a holomorphic curve near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Symmetric functions of the values

A holomorphic curve near a closed orbit is given by functions with several values, without an order
of the values.  Symmetric functions of the values and their derivatives are smooth off the singular
points, and integrable if they are bounded by the squares of the derivatives.

## Main results

* `EmbeddedContact.Ends.IsSheetedOn.exists_localSheets`: symmetric functions and smooth sheets.
* `EmbeddedContact.Ends.IsSheeted.integrableOn`: integrable functions.
-/

open Complex Filter Topology Function Set MeasureTheory Metric
open scoped ContDiff

namespace EmbeddedContact.Ends

/-- A function that is continuous near a point, except there, and does not grow too fast towards it
is integrable near the point. -/
theorem integrableAtFilter_of_norm_le_rpow {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] [NormedAddCommGroup F] {G : E → F} {x : E} {C a : ℝ}
    (ha : -Module.finrank ℝ E < a)
    (h : ∀ᶠ x' in 𝓝[≠] x, ContinuousAt G x' ∧ ‖G x'‖ ≤ C * ‖x' - x‖ ^ a) :
    IntegrableAtFilter G (𝓝 x) μ := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h)
  refine ⟨ball x r, ball_mem_nhds x hr, ?_⟩
  have hs : MeasurableSet (ball (0 : E) r \ {0}) :=
    measurableSet_ball.diff (measurableSet_singleton 0)
  have h1 (z : E) (hz : z ∈ ball 0 r \ {0}) :
      ContinuousAt G (z + x) ∧ ‖G (z + x)‖ ≤ C * ‖z‖ ^ a := by
    simpa using h (z + x) (by simpa using hz.1) (by simpa using hz.2)
  have h2 : IntegrableOn ((ball 0 r \ {0}).indicator fun z => G (z + x)) (ball 0 r) μ := by
    refine integrableOn_ball_of_norm_le_rpow (C := max C 0) (α := -a) Module.finrank_pos
      (by linarith) (Eventually.of_forall fun z => ?_) ?_
    · by_cases hz : z ∈ ball 0 r \ {0}
      · rw [indicator_of_mem hz, neg_neg]
        exact (h1 z hz).2.trans (by gcongr; exact le_max_left _ _)
      · rw [indicator_of_notMem hz, norm_zero]
        positivity
    · refine (aestronglyMeasurable_indicator_iff hs).2 (ContinuousOn.aestronglyMeasurable ?_ hs)
      exact fun z hz => (ContinuousAt.comp (f := (· + x)) (h1 z hz).1
        (by fun_prop)).continuousWithinAt
  rw [← (measurePreserving_add_right μ x).integrableOn_comp_preimage
    (measurableEmbedding_addRight x)]
  have h3 : (· + x) ⁻¹' ball x r = ball 0 r := by ext; simp
  rw [h3]
  refine h2.congr_fun_ae ((ae_restrict_iff' measurableSet_ball).2 ?_)
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E))] with z hz hz'
  exact indicator_of_mem (show z ∈ ball 0 r \ {0} from ⟨hz', hz⟩) _

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s₀ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
  {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

/-- **Symmetric functions** of the values and their derivatives are, near a point where the values
are different, functions of smooth sheets. -/
theorem IsSheetedOn.exists_localSheets {S : Set ℝ} (h : IsSheetedOn K S y y') {x : ℝ × ℝ}
    (hx : x.1 ∈ S) (hi : Injective (y x)) : ∃ f : Fin n → ℝ × ℝ → ℂ,
      (∀ i, ContDiffAt ℝ ∞ (f i) x) ∧ Injective (fun i => f i x) ∧
      (∀ i, IsComplexSlope K (x.2, f i x) (fderiv ℝ (f i) x)) ∧
      ∀ {E : Type} (Φ : (Fin n → ℂ) → (Fin n → ℝ × ℝ →L[ℝ] ℂ) → ℝ × ℝ → E),
        (∀ (σ : Equiv.Perm (Fin n)) v w, Φ (v ∘ σ) (w ∘ σ) = Φ v w) →
          (fun x => Φ (y x) (y' x) x) =ᶠ[𝓝 x]
            fun x => Φ (fun i => f i x) (fun i => fderiv ℝ (f i) x) x := by
  obtain ⟨f, hf, hσ⟩ := h.exists_sheets x hx hi
  obtain ⟨σ, hσx⟩ := hσ.self_of_nhds
  refine ⟨f, hf, fun i j hij => σ.injective (hi ?_), fun i => ?_, fun Φ hΦ => ?_⟩
  · rw [(hσx i).1, (hσx j).1]
    exact hij
  · rw [← (hσx i).1, ← (hσx i).2]
    exact h.isComplexSlope x _ hx hi
  · filter_upwards [hσ] with x' ⟨σ, hσ⟩
    rw [← hΦ σ]
    exact congr_fun (congr_arg₂ Φ (funext fun i => (hσ i).1) (funext fun i => (hσ i).2)) x'

/-- Functions that are continuous off the singular points and bounded by the squares of the
derivatives are integrable. -/
theorem IsSheeted.integrableOn (h : IsSheeted K s₀ y y') {E : Type*} [NormedAddCommGroup E]
    {G : ℝ × ℝ → E} {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q) (hs : ∀ x ∈ Q, s₀ < x.1)
    (hc : ∀ x : ℝ × ℝ, s₀ < x.1 → Injective (y x) → ContinuousAt G x)
    (hb : ∀ x ∈ Q, ∃ C, ∀ᶠ x' in 𝓝[≠] x, ‖G x'‖ ≤ C * (1 + ∑ i, ‖y' x' i‖ ^ 2)) :
    IntegrableOn G Q := by
  refine LocallyIntegrableOn.integrableOn_isCompact (fun x hx => ?_) hQ
  refine IntegrableAtFilter.filter_mono nhdsWithin_le_nhds ?_
  obtain ⟨C, hC⟩ := hb x hx
  obtain ⟨B, hB⟩ := h.exists_norm_le x (hs x hx)
  have h1 : ∀ᶠ x' in 𝓝[≠] x, ContinuousAt G x' := by
    filter_upwards [h.eventually_injective x (hs x hx), nhdsWithin_le_nhds
      ((isOpen_lt continuous_const continuous_fst).mem_nhds (hs x hx))] with x' h1 h2
    exact hc x' h2 h1
  have h2 : ∀ᶠ x' in 𝓝[≠] x, ‖x' - x‖ ≤ 1 := nhdsWithin_le_nhds <| by
    filter_upwards [closedBall_mem_nhds x one_pos] with x' hx'
    rwa [← dist_eq_norm]
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · refine integrableAtFilter_of_norm_le_rpow (C := C) (a := 0) (by simp) ?_
    filter_upwards [hC, h1] with x' hC h1
    exact ⟨h1, by simpa using hC⟩
  · refine integrableAtFilter_of_norm_le_rpow (C := |C| * (1 + n * B ^ 2))
      (a := ((n : ℝ)⁻¹ - 1) * 2) ?_ ?_
    · have : 0 < (n : ℝ)⁻¹ := by positivity
      rw [Module.finrank_prod, Module.finrank_self]
      push_cast
      linarith
    · filter_upwards [hC, h1, h2, hB, self_mem_nhdsWithin] with x' hC h1 h2 hB h3
      have h4 : 0 < ‖x' - x‖ := norm_pos_iff.2 (sub_ne_zero.2 h3)
      have h5 : (n : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one n
      refine ⟨h1, hC.trans ?_⟩
      rw [Real.rpow_mul h4.le, Real.rpow_two]
      set N := ‖x' - x‖ ^ ((n : ℝ)⁻¹ - 1)
      have h6 : 1 ≤ N := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h4 h2 (by linarith)
      have h7 : ∑ i, ‖y' x' i‖ ^ 2 ≤ n * (B * N) ^ 2 := by
        refine (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hB i) 2).trans_eq ?_
        simp
      calc _ ≤ |C| * (N ^ 2 + n * (B * N) ^ 2) := by
            gcongr
            · exact le_abs_self C
            · exact one_le_pow₀ h6
        _ = _ := by ring

end EmbeddedContact.Ends
