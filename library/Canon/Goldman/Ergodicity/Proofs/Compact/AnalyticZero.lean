/-
Zero sets of analytic functions on convex open sets are null.
-/
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Topology

/-!
# Zero sets of analytic functions

A real analytic function on a convex open subset of a finite-dimensional space that is not zero
everywhere vanishes on a null set: each zero is joined by a line of one of countably many dense
directions to a point where the function does not vanish, and such a line meets the zeros in a
null set.

## Main results

* `Goldman.CompactErgodicity.measure_setOf_mem_eq_zero_of_analyticOnNhd`
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Goldman.CompactErgodicity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [SFinite μ] [μ.IsAddLeftInvariant]

/-- **Zero sets of analytic functions are null.**  A function analytic on a convex open set that
does not vanish identically there vanishes on a null part of it. -/
theorem measure_setOf_mem_eq_zero_of_analyticOnNhd {B : Set F} (hB : IsOpen B) (hBc : Convex ℝ B)
    {f : F → ℝ} (hf : AnalyticOnNhd ℝ f B) (hne : ∃ x ∈ B, f x ≠ 0) :
    μ {x ∈ B | f x = 0} = 0 := by
  have hO : IsOpen (B ∩ f ⁻¹' {0}ᶜ) :=
    hf.continuousOn.isOpen_inter_preimage hB isOpen_compl_singleton
  have hline : ∀ (p v : F), Continuous fun t : ℝ => p + t • v := fun p v => by fun_prop
  set N : F → Set F := fun v => ⋃ t : ℝ, (fun p => p + t • v) ⁻¹' (B ∩ f ⁻¹' {0}ᶜ) with hN
  have hNo : ∀ v, IsOpen (N v) := fun v =>
    isOpen_iUnion fun t => hO.preimage (continuous_id.add continuous_const)
  have hnull : ∀ v, μ ({x ∈ B | f x = 0} ∩ N v) = 0 := fun v => by
    set Z := {x ∈ B | f x = 0} ∩ N v with hZ
    have hZm : MeasurableSet Z := by
      have h : {x ∈ B | f x = 0} = B \ (B ∩ f ⁻¹' {0}ᶜ) := by
        ext x
        exact ⟨fun h => ⟨h.1, fun h' => h'.2 h.2⟩,
          fun h => ⟨h.1, by_contra fun h' => h.2 ⟨h.1, h'⟩⟩⟩
      rw [hZ, h]
      exact (hB.measurableSet.diff hO.measurableSet).inter (hNo v).measurableSet
    let ν : Measure ℝ := volume.restrict (Ioo 0 1)
    have hν : ν univ = 1 := by simp [ν]
    have hS : MeasurableSet {q : F × ℝ | q.1 + q.2 • v ∈ Z} :=
      hZm.preimage (show Continuous fun q : F × ℝ => q.1 + q.2 • v by fun_prop).measurable
    have h₁ : μ.prod ν {q : F × ℝ | q.1 + q.2 • v ∈ Z} = μ Z := by
      rw [Measure.prod_apply_symm hS]
      have h : ∀ t : ℝ, μ ((fun p => (p, t)) ⁻¹' {q : F × ℝ | q.1 + q.2 • v ∈ Z}) = μ Z :=
        fun t => measure_preimage_add_right μ (t • v) Z
      simp only [h, lintegral_const, hν, mul_one]
    rw [← h₁, Measure.prod_apply hS]
    refine (lintegral_congr fun p => ?_).trans lintegral_zero
    refine nonpos_iff_eq_zero.1 ((Measure.restrict_le_self _).trans (le_of_eq ?_))
    rcases eq_empty_or_nonempty (Prod.mk p ⁻¹' {q : F × ℝ | q.1 + q.2 • v ∈ Z}) with h | h
    · rw [h, measure_empty]
    obtain ⟨t₀, -, ht₀⟩ := h
    obtain ⟨s, hsB, hs⟩ := mem_iUnion.1 ht₀
    set I := (fun t : ℝ => p + t • v) ⁻¹' B with hI
    have hIc : IsPreconnected I := by
      refine (Convex.isPreconnected fun a ha b hb c d hc hd hcd => ?_)
      have := hBc ha hb hc hd hcd
      simp only [hI, mem_preimage, smul_eq_mul] at this ⊢
      convert this using 1
      rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul, hcd,
        one_smul]
    have han : AnalyticOnNhd ℝ (fun t : ℝ => f (p + t • v)) I := fun t ht => by
      have h : AnalyticAt ℝ (fun t : ℝ => p + t • v) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      exact AnalyticAt.fun_comp (hf _ ht) h
    rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected hIc with h0 | h0
    · refine absurd ?_ hs
      have h := h0 (x := t₀ + s) (by
        simpa [hI, add_smul, add_assoc] using hsB)
      simpa [add_smul, add_assoc] using h
    · have hae : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, f (p + t • v) ≠ 0 :=
        (ae_restrict_le_codiscreteWithin (hB.preimage (hline p v)).measurableSet) h0
      rw [ae_iff, Measure.restrict_apply' (hB.preimage (hline p v)).measurableSet] at hae
      refine measure_mono_null (fun t ht => ?_) hae
      exact ⟨not_not.2 ht.1.2, ht.1.1⟩
  refine measure_mono_null (fun p hp => ?_)
    (measure_iUnion_null fun k => hnull (TopologicalSpace.denseSeq F k))
  obtain ⟨y, hy, hy0⟩ := hne
  have hopen : IsOpen ((fun w => p + w) ⁻¹' (B ∩ f ⁻¹' {0}ᶜ)) :=
    hO.preimage (continuous_const.add continuous_id)
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq F).exists_mem_open hopen
    ⟨y - p, by simpa using And.intro hy hy0⟩
  exact mem_iUnion.2 ⟨k, hp, mem_iUnion.2 ⟨1, by simpa using hk⟩⟩

end Goldman.CompactErgodicity
