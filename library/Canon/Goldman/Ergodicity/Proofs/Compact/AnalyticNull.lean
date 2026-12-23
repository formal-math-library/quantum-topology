/-
Zero sets of functions analytic along one-parameter subgroups of a compact group.
-/
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Topology

/-!
# Zero sets of functions that are analytic along one-parameter subgroups

On a compact group let `f` be continuous and analytic along the translates of one-parameter
subgroups that generate a dense subgroup, as a polynomial in the coefficients of a representation
is.  By Fubini almost every zero of `f` lies on lines of zeros, so the support of the measure on
the zero set is invariant under the generated subgroup: it is empty unless `f` is zero.  This
replaces a real analytic structure of the group in the arguments that a proper analytic subset is
null.

## Main results

* `Goldman.CompactErgodicity.measure_setOf_eq_zero_of_analytic_translates`
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Goldman.CompactErgodicity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G}

/-- Almost every zero of a continuous function that is analytic along the translates of a
one-parameter subgroup lies on a line of zeros. -/
theorem measure_setOf_eq_zero_diff_lines [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] {γ : ℝ → G}
    (hγ : Continuous γ) (hγ0 : γ 0 = 1) {f : G → ℝ} (hf : Continuous f)
    (hana : ∀ b, AnalyticOnNhd ℝ (fun t => f (γ t * b)) univ) :
    μ ({b | f b = 0} \ {b | ∀ t, f (γ t * b) = 0}) = 0 := by
  classical
  set Z := {b | f b = 0} with hZ
  set W := {b | ∀ t, f (γ t * b) = 0} with hW
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  have hν : ν univ = 1 := by simp [ν]
  have hWc : IsClosed W := by
    rw [hW, ofPred_forall]
    exact isClosed_iInter fun t =>
      isClosed_eq (hf.comp (continuous_const.mul continuous_id)) continuous_const
  have hS : MeasurableSet {p : G × ℝ | f (γ p.2 * p.1) = 0} :=
    (isClosed_eq (hf.comp ((hγ.comp continuous_snd).mul continuous_fst))
      continuous_const).measurableSet
  have h₁ : μ.prod ν {p : G × ℝ | f (γ p.2 * p.1) = 0} = μ Z := by
    rw [Measure.prod_apply_symm hS]
    have h : ∀ t : ℝ, μ ((fun b => (b, t)) ⁻¹' {p : G × ℝ | f (γ p.2 * p.1) = 0}) = μ Z :=
      fun t => measure_preimage_mul μ (γ t) Z
    simp only [h, lintegral_const, hν, mul_one]
  have h₂ : μ.prod ν {p : G × ℝ | f (γ p.2 * p.1) = 0} = μ W := by
    rw [Measure.prod_apply hS, ← lintegral_indicator_one hWc.measurableSet]
    refine lintegral_congr fun b => ?_
    by_cases hb : b ∈ W
    · rw [indicator_of_mem hb, Pi.one_apply, ← hν]
      exact congrArg ν (eq_univ_of_forall hb)
    · rw [indicator_of_notMem hb]
      rcases (hana b).eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
      · exact absurd (fun t => h (mem_univ t)) hb
      · have h' : ∀ᵐ t ∂(volume : Measure ℝ).restrict univ, f (γ t * b) ≠ 0 :=
          (ae_restrict_le_codiscreteWithin MeasurableSet.univ) h
        rw [Measure.restrict_univ] at h'
        exact nonpos_iff_eq_zero.1 ((Measure.restrict_le_self _).trans
          (le_of_eq (by simpa [ae_iff] using h')))
  have hsub : W ⊆ Z := fun b hb => show f b = 0 by simpa [hγ0] using hb 0
  rw [measure_sdiff hsub hWc.measurableSet.nullMeasurableSet (measure_ne_top μ W), ← h₁, h₂,
    tsub_self]

/-- **Zero sets are null.**  A continuous function on a compact group that is analytic along the
translates of one-parameter subgroups generating a dense subgroup is either zero or non-zero
almost everywhere for an invariant finite measure. -/
theorem measure_setOf_eq_zero_of_analytic_translates [CompactSpace G] [IsFiniteMeasure μ]
    [μ.IsMulLeftInvariant] {ι : Type*} {γ : ι → ℝ → G} (hγ : ∀ i, Continuous (γ i))
    (hγ0 : ∀ i, γ i 0 = 1) (hγadd : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hgen : Dense (Subgroup.closure (⋃ i, range (γ i)) : Set G))
    {f : G → ℝ} (hf : Continuous f)
    (hana : ∀ i b, AnalyticOnNhd ℝ (fun t => f (γ i t * b)) univ) (hne : ∃ b, f b ≠ 0) :
    μ {b | f b = 0} = 0 := by
  set Z := {b | f b = 0} with hZ
  have hZc : IsClosed Z := isClosed_eq hf continuous_const
  -- the support of the measure on the zero set
  set W := {b | ∀ U ∈ 𝓝 b, μ (Z ∩ U) ≠ 0} with hW
  have hWZ : W ⊆ Z := fun b hb => by
    by_contra h
    exact hb Zᶜ (hZc.isOpen_compl.mem_nhds h) (by simp)
  have hWc : IsClosed W := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro b hb
    simp only [hW, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hb
    obtain ⟨U, hU, hU0⟩ := hb
    obtain ⟨V, hVU, hV, hbV⟩ := mem_nhds_iff.1 hU
    exact ⟨V, fun c hc hcW => hcW V (hV.mem_nhds hc)
      (measure_mono_null (inter_subset_inter_right _ hVU) hU0), hV, hbV⟩
  have hmove : ∀ i t, ∀ b ∈ W, γ i t * b ∈ W := fun i t b hb U hU h0 => by
    have hline := measure_setOf_eq_zero_diff_lines (μ := μ) (hγ i) (hγ0 i) hf (hana i)
    refine hb ((fun c => γ i t * c) ⁻¹' U)
      ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds hU)
      (measure_mono_null (fun c hc => ?_) (measure_union_null hline
        ((measure_preimage_mul μ (γ i t) (Z ∩ U)).trans h0)))
    by_cases h : ∀ s, f (γ i s * c) = 0
    · exact Or.inr ⟨h t, hc.2⟩
    · exact Or.inl ⟨hc.1, h⟩
  have hsub : ∀ x ∈ Subgroup.closure (⋃ i, range (γ i)),
      (∀ b ∈ W, x * b ∈ W) ∧ ∀ b ∈ W, x⁻¹ * b ∈ W := fun x hx => by
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      refine ⟨hmove i t, fun b hb => ?_⟩
      rw [inv_eq_of_mul_eq_one_right (b := γ i (-t)) (by rw [← hγadd, add_neg_cancel, hγ0])]
      exact hmove i (-t) b hb
    | one => simp
    | mul x y _ _ hx hy =>
      exact ⟨fun b hb => by rw [mul_assoc]; exact hx.1 _ (hy.1 b hb),
        fun b hb => by rw [mul_inv_rev, mul_assoc]; exact hy.2 _ (hx.2 b hb)⟩
    | inv x _ hx => exact ⟨hx.2, by simpa using hx.1⟩
  have hempty : W = ∅ := by
    refine eq_empty_of_forall_notMem fun b hb => ?_
    obtain ⟨c, hc⟩ := hne
    refine hc (hWZ ?_)
    have h : c * b⁻¹ ∈ closure {x | x * b ∈ W} :=
      closure_mono (fun x hx => (hsub x hx).1 b hb) (hgen (c * b⁻¹))
    have h' : c * b⁻¹ * b ∈ W := closure_minimal (t := (fun x => x * b) ⁻¹' W)
      (fun x hx => hx) (hWc.preimage (continuous_mul_const b)) h
    rwa [inv_mul_cancel_right] at h'
  refine hZc.isCompact.induction_on (p := fun s => μ (Z ∩ s) = 0) (by simp)
    (fun s t hst h => measure_mono_null (inter_subset_inter_right _ hst) h)
    (fun s t hs ht => by rw [inter_union_distrib_left]; exact measure_union_null hs ht)
    (fun b _ => ?_) |> fun h => by simpa using h
  have hb : b ∉ W := by simp [hempty]
  simp only [hW, mem_ofPred_eq, not_forall, not_not] at hb
  obtain ⟨U, hU, hU0⟩ := hb
  exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hU0⟩

end Goldman.CompactErgodicity
