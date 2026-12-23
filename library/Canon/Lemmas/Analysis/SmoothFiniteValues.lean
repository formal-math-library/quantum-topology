/-
Smooth functions with given values at finitely many points.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth functions with given values at finitely many points

A sum of bump functions has given values at finitely many points and vanishes on a closed set that
contains none of them.

## Main results

* `exists_contDiff_eq_of_finite`: the function.
-/

open Set Function
open scoped ContDiff

/-- A smooth function with compact support that has given values at finitely many points and is zero
on a closed set. -/
theorem exists_contDiff_eq_of_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F Z : Set E} (hF : F.Finite) (hZ : IsClosed Z) (hFZ : Disjoint F Z)
    (σ : E → ℝ) :
    ∃ a : E → ℝ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ (∀ q ∈ Z, a q = 0) ∧
      ∀ q ∈ F, a q = σ q := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨0, contDiff_const, .zero, by simp, by simp⟩
  | @insert q₀ F hq₀ hF ih =>
    obtain ⟨a, ha, has, haZ, haF⟩ := ih (hFZ.mono_left (subset_insert _ _))
    obtain ⟨f, hfs, hfc, hf, -, hf1⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (x := q₀)
      ((hF.isClosed.union hZ).isOpen_compl.mem_nhds fun h => h.elim hq₀
        (disjoint_left.1 hFZ (mem_insert _ _)))
    have hf0 : ∀ q ∈ F ∪ Z, f q = 0 := fun q hq =>
      image_eq_zero_of_notMem_tsupport fun h => hfs h hq
    refine ⟨fun q => a q + (σ q₀ - a q₀) * f q, ha.add (contDiff_const.mul hf),
      has.add (hfc.mul_left), fun q hq => ?_, ?_⟩
    · simp [haZ q hq, hf0 q (.inr hq)]
    · rintro q (rfl | hq)
      · simp [hf1]
      · simp [haF q hq, hf0 q (.inl hq)]
