/-
The content of a group that acts on a locally compact abelian group.
-/
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

/-!
# Continuity of the content

The factor `distribHaarChar` by which an element of a locally compact group scales the Haar measure
of a locally compact abelian group depends continuously on the element.
-/

open MeasureTheory MeasureTheory.Measure Topology
open scoped Pointwise NNReal

namespace ComplementaryLemmas.GLTwoIwasawa

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [AddCommGroup A] [DistribMulAction G A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [LocallyCompactSpace A] [ContinuousSMul G A]

/-- The factor by which the elements of a locally compact group scale the Haar measure of a locally
compact abelian group is continuous. -/
theorem continuous_distribHaarChar : Continuous fun g : G => (distribHaarChar A g : ℝ) := by
  borelize A
  obtain ⟨f, hf, hf0, hf1⟩ := exists_continuous_nonneg_pos (0 : A)
  have hpos : ∫ x, f x ∂(addHaar : Measure A) ≠ 0 :=
    (f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hf hf0 hf1).ne'
  have h (g : G) : (distribHaarChar A g : ℝ) =
      (∫ x, f (g⁻¹ • x) ∂(addHaar : Measure A)) / ∫ x, f x ∂(addHaar : Measure A) := by
    rw [← addHaarScalarFactor_smul_eq_distribHaarChar addHaar,
      addHaarScalarFactor_eq_integral_div _ _ f.continuous hf hpos, integral_domSMul]
    rfl
  simp_rw [h]
  refine Continuous.div_const (continuous_iff_continuousAt.2 fun g₀ => ?_) _
  obtain ⟨V, hV, hVg⟩ := exists_compact_mem_nhds g₀
  refine (continuousOn_integral_of_compact_support (k := V • tsupport f) (s := V)
    (hV.smul_set hf) (by fun_prop) fun g x hg hx => ?_).continuousAt hVg
  refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
  exact ⟨g, hg, _, h, smul_inv_smul g x⟩

end ComplementaryLemmas.GLTwoIwasawa
