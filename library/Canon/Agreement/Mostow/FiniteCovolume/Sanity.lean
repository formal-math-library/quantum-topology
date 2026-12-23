import Canon.Agreement.Mostow.FiniteCovolume
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.NoetherianSpace

/-!
# Tests for subgroups of finite covolume

* The integers have finite covolume in the real line.
* The trivial subgroup has no finite covolume in the infinite cyclic group, neither with the
  discrete nor with the cofinite topology; for the latter the space of cosets is compact.
-/

noncomputable section

namespace RefAgreement.Mostow.FiniteCovolumeTests

open MeasureTheory Set

/-- The integers inside the additive group of the reals, written multiplicatively. -/
def integers : Subgroup (Multiplicative ℝ) :=
  (AddSubgroup.zmultiples (1 : ℝ)).toSubgroup

/-- The integers have finite covolume in the real line. -/
theorem hasFiniteCovolume_integers : HasFiniteCovolume integers := by
  let _ : MeasurableSpace (Multiplicative ℝ ⧸ integers) := borel _
  have : BorelSpace (Multiplicative ℝ ⧸ integers) := ⟨rfl⟩
  have : CompactSpace (Multiplicative ℝ ⧸ integers) :=
    inferInstanceAs (CompactSpace (AddCircle (1 : ℝ)))
  have h : Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Multiplicative ℝ ⧸ integers))
      univ = 1 := Measure.haarMeasure_self
  refine ⟨Measure.haarMeasure ⊤, fun h₀ => ?_, h ▸ ENNReal.one_lt_top, ⟨fun g A _ => ?_⟩⟩
  · rw [h₀] at h
    exact zero_ne_one h
  · exact measure_preimage_mul _ (g : Multiplicative ℝ ⧸ integers) A

/-- The infinite cyclic group has no non-zero finite invariant Borel measure when its points are
closed. -/
theorem not_hasFiniteCovolume_of_isClosed (t : TopologicalSpace (Multiplicative ℤ))
    (ht : ∀ x : Multiplicative ℤ, IsClosed {x}) :
    ¬ HasFiniteCovolume (⊥ : Subgroup (Multiplicative ℤ)) := by
  rintro ⟨ν, hν, hfin, hinv⟩
  let Q := Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ))
  let _ : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  have hmk : Function.Injective (QuotientGroup.mk : Multiplicative ℤ → Q) := fun x y h => by
    rwa [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one] at h
  have : Infinite Q := Infinite.of_injective _ hmk
  have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  have : Countable Q := QuotientGroup.mk_surjective.countable
  have : MeasurableSingletonClass Q := ⟨fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    refine ((QuotientGroup.isQuotientMap_mk _).isClosed_preimage.1 ?_).measurableSet
    convert ht x using 1
    exact preimage_image_eq {x} hmk ▸ congrArg _ image_singleton.symm⟩
  have hpoint (q r : Q) : ν {q} = ν {r} := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective r
    rw [← hinv.measure_preimage_smul (x * y⁻¹) (measurableSet_singleton _)]
    congr 1
    ext z
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, MulAction.Quotient.smul_mk, hmk.eq_iff,
      hmk.eq_iff, smul_eq_mul, mul_assoc, mul_eq_left, inv_mul_eq_one, eq_comm]
  by_cases h : ν {1} = 0
  · refine hν (Measure.measure_univ_eq_zero.1 ?_)
    rw [← biUnion_of_singleton univ]
    exact (measure_biUnion_null_iff countable_univ).2 fun q _ => (hpoint q 1).trans h
  · exact hfin.ne (infinite_univ.meas_eq_top ⟨ν {1}, h, fun q _ => (hpoint 1 q).le⟩)

/-- The trivial subgroup of the infinite cyclic group has no finite covolume. -/
theorem not_hasFiniteCovolume_bot : ¬ HasFiniteCovolume (⊥ : Subgroup (Multiplicative ℤ)) :=
  not_hasFiniteCovolume_of_isClosed _ fun _ => isClosed_discrete _

/-- The infinite cyclic group with the cofinite topology. -/
abbrev cofiniteTopology : TopologicalSpace (Multiplicative ℤ) :=
  TopologicalSpace.induced CofiniteTopology.of inferInstance

/-- The trivial subgroup has no finite covolume for the cofinite topology either, although its
cosets form a compact space. -/
theorem not_hasFiniteCovolume_cofinite :
    letI := cofiniteTopology
    ¬ HasFiniteCovolume (⊥ : Subgroup (Multiplicative ℤ)) :=
  not_hasFiniteCovolume_of_isClosed cofiniteTopology fun x =>
    isClosed_induced_iff.2 ⟨{CofiniteTopology.of x}, isClosed_singleton, by ext; simp⟩

end RefAgreement.Mostow.FiniteCovolumeTests

end
