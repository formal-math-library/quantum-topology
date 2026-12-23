/-
The invariants of the construction of the global bases, in height zero.
-/
import Canon.Lemmas.Crystal.Global.Invariant
import Canon.Lemmas.Crystal.Global.Triangular
import Canon.Lemmas.Crystal.GlobalBasis
import Canon.Lemmas.Crystal.KashiwaraOperator
import Canon.Lemmas.Crystal.KashiwaraModule
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage
import Canon.Lemmas.Crystal.GlobalImage

/-!
# The global bases in height zero

The start of the induction on the height that constructs the global bases: in weight zero the
negative part `f` is the line through `1`, the module `V(λ)` is the line through `v_λ`, and the
invariants `QuantumGroup.LusztigAlgebraB.GlobalInv C 0` and
`QuantumGroup.IntegrableModule.RootForm.GlobalInv C n 0` hold, with the global bases `{1}` and `{v_λ}`.
-/

namespace QuantumGroup

open scoped Pointwise

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The unit `1` is a member of the global basis of `f`. -/
theorem one_mem_globalBasis : (1 : LusztigAlgebraB C) ∈ globalBasis C := by
  refine (mem_globalBasis_iff C).mpr ⟨one_mem _, ?_, map_one _, ?_⟩
  · have h := (smul_one_mem_crystalLattice_iff C 1).mpr (one_mem _)
    rwa [one_smul] at h
  · have h := (mk_smul_one_mem_crystalImage_iff C 1).mpr ⟨0, zero_mem _, by rw [mul_zero, add_zero]⟩
    rwa [one_smul] at h

/-- The invariant of the construction of the global basis of `f` holds in height `0`. -/
theorem globalInv_zero : GlobalInv C 0 := by
  have h0 : ∀ ξ : I →₀ ℕ, ξ.degree ≤ 0 → ξ = 0 := fun ξ hξ =>
    (Finsupp.degree_eq_zero_iff ξ).mp (Nat.le_zero.mp hξ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ξ hξ x hx hxξ hxq hxb
    rw [h0 ξ hξ, weightSpace_zero] at hxξ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxξ
    obtain ⟨y, hy, hay⟩ := (smul_one_mem_smul_crystalLattice_iff C a).mp hxq
    rw [bar_smul_one, smul_one_mem_crystalLattice_iff] at hxb
    rw [Crystal.eq_zero_of_mem_laurentSubalgebra_of_bar_mem
      ((smul_one_mem_integralForm_iff C (laurentSubalgebra ℚ ℚ) a).mp hx) hy hay hxb, zero_smul]
  · intro ξ hξ x hx hxξ
    rw [h0 ξ hξ]
    rw [h0 ξ hξ, weightSpace_zero] at hxξ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxξ
    exact Submodule.smul_mem _
      (⟨a, (smul_one_mem_integralForm_iff C (laurentSubalgebra ℚ ℚ) a).mp hx⟩ :
        laurentSubalgebra ℚ ℚ)
      (Submodule.subset_span ⟨one_mem_globalBasis C, one_mem_weightSpace C⟩)
  · intro w hw _
    have hw' : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    subst hw'
    refine ⟨1, one_mem_globalBasis C, ?_, ?_⟩
    · rw [LusztigFree.weight_nil]
      exact one_mem_weightSpace C
    · rw [mono_nil, sub_self]
      exact zero_mem _
  · intro ξ hξ G _ hGξ i
    left
    rw [h0 ξ hξ, weightSpace_zero] at hGξ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hGξ
    rw [map_smul, kashiwaraE_one, smul_zero]
    exact zero_mem _

end LusztigAlgebraB

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The highest weight vector is a member of the global basis of `V(λ)`. -/
theorem vector_mem_globalBasis : vector C n ∈ globalBasis C n :=
  (mem_globalBasis_iff C n).mpr
    ⟨vector_mem_dividedPowerSpan C n (laurentSubalgebra ℚ ℚ), vector_mem_crystalLattice C n,
      bar_vector C n, mk_vector_mem_crystalImage C n⟩

/-- The invariant of the construction of the global basis of `V(λ)` holds in height `0`. -/
theorem globalInv_zero : GlobalInv C n 0 := by
  have h0 : ∀ ξ : I →₀ ℕ, ξ.degree ≤ 0 → ξ = 0 := fun ξ hξ =>
    (Finsupp.degree_eq_zero_iff ξ).mp (Nat.le_zero.mp hξ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ξ hξ x hx hxξ hxq hxb
    rw [h0 ξ hξ, show weightSpace C n 0 = _ from weightSpace_zero C n] at hxξ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxξ
    obtain ⟨y, hy, hay⟩ := (ratFunc_smul_vector_mem_smul_crystalLattice_iff C n a).mp hxq
    rw [bar_smul, bar_vector, ratFunc_smul_vector_mem_crystalLattice_iff] at hxb
    rw [Crystal.eq_zero_of_mem_laurentSubalgebra_of_bar_mem
      ((smul_vector_mem_dividedPowerSpan_iff C n (laurentSubalgebra ℚ ℚ) a).mp hx) hy hay hxb,
      zero_smul]
  · intro ξ hξ x hx hxξ
    rw [h0 ξ hξ]
    rw [h0 ξ hξ, show weightSpace C n 0 = _ from weightSpace_zero C n] at hxξ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxξ
    exact Submodule.smul_mem _
      (⟨a, (smul_vector_mem_dividedPowerSpan_iff C n (laurentSubalgebra ℚ ℚ) a).mp hx⟩ :
        laurentSubalgebra ℚ ℚ)
      (Submodule.subset_span ⟨vector_mem_globalBasis C n, vector_mem_weightSpace C n⟩)
  · intro w hw _
    have hw' : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    subst hw'
    refine ⟨vector C n, vector_mem_globalBasis C n, ?_, ?_⟩
    · rw [LusztigFree.weight_nil]
      exact vector_mem_weightSpace C n
    · rw [mono_nil, sub_self]
      exact zero_mem _
  · intro ξ hξ G _ hGξ i
    left
    rw [h0 ξ hξ, show weightSpace C n 0 = _ from weightSpace_zero C n] at hGξ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hGξ
    rw [map_smul, kashiwaraE_vector, smul_zero]
    exact zero_mem _

end IntegrableModule.RootForm

end QuantumGroup
