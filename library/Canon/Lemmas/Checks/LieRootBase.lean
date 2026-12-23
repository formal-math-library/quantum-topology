/-
The bases of roots of a semisimple Lie algebra are the bases of its root system.
-/
import Canon.Lemmas.Checks.LieRoots
import Mathlib.LinearAlgebra.RootSystem.BaseExists

/-!
# Bases of roots and bases of the root system

For a semisimple Lie algebra with a splitting Cartan subalgebra the roots form a root system.  Its
bases in the sense of root systems are the systems of simple roots that `LieSubalgebra.IsRootBase`
describes by linear forms on the subalgebra.

## Main results

* `LieSubalgebra.isRootBase_iff_exists_rootSystem_base`: the two notions of a base agree.
-/

open LieModule LieAlgebra LieAlgebra.IsKilling

namespace LieSubalgebra

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L}

/-- A combination with integer coefficients of one sign is an element of the cone that the family
spans, or the opposite of one. -/
theorem exists_int_sum_iff_mem_closure {M ι : Type*} [AddCommGroup M] [Fintype ι] {v : ι → M}
    {x : M} : (∃ c : ι → ℤ, ((∀ i, 0 ≤ c i) ∨ (∀ i, c i ≤ 0)) ∧ x = ∑ i, c i • v i) ↔
      x ∈ AddSubmonoid.closure (Set.range v) ∨ -x ∈ AddSubmonoid.closure (Set.range v) := by
  simp only [← Submodule.span_nat_eq_addSubmonoidClosure, Submodule.mem_toAddSubmonoid,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, h | h, rfl⟩
    · refine .inl ⟨fun i => (c i).toNat, Finset.sum_congr rfl fun i _ => ?_⟩
      rw [← natCast_zsmul, Int.toNat_of_nonneg (h i)]
    · refine .inr ⟨fun i => (-c i).toNat, ?_⟩
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← natCast_zsmul, Int.toNat_of_nonneg (neg_nonneg.2 (h i)), neg_smul]
  · rintro (⟨c, h⟩ | ⟨c, h⟩)
    · exact ⟨fun i => c i, .inl fun i => Int.natCast_nonneg _, by simp [h]⟩
    · exact ⟨fun i => -c i, .inr fun i => by simp, by simp [h]⟩

variable [IsKilling K L] [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- The linear forms that are roots are the roots of the root system. -/
theorem isRootOf_top_iff_mem_range {β : Module.Dual K H} :
    H.IsRootOf ⊤ β ↔ β ∈ Set.range (rootSystem H).root := by
  constructor
  · rintro ⟨h0, x, -, hx0, hx⟩
    have hw : genWeightSpace L (β : H → K) ≠ ⊥ := fun e => by
      have h : x ∈ weightSpace L (β : H → K) := (mem_weightSpace ..).2 hx
      exact hx0 ((LieSubmodule.mem_bot _).1 (e ▸ weightSpace_le_genWeightSpace L _ h))
    have h : (⟨β, hw⟩ : Weight K H L).IsNonZero := fun e =>
      h0 (LinearMap.ext fun y => congrFun e y)
    exact ⟨⟨⟨β, hw⟩, by simpa using h⟩, rfl⟩
  · rintro ⟨⟨χ, hχ⟩, rfl⟩
    obtain ⟨x, hx0, hx⟩ := exists_forall_lie_eq_smul K H L χ
    refine ⟨(rootSystem H).ne_zero _, x, LieSubmodule.mem_top _, hx0, hx⟩

/-- The **bases of roots** `LieSubalgebra.IsRootBase` of a semisimple Lie algebra with a splitting
Cartan subalgebra are the bases of its root system, listed without repetition. -/
theorem isRootBase_iff_exists_rootSystem_base {ι : Type*} [Fintype ι] {α : ι → Module.Dual K H} :
    H.IsRootBase α ↔ Function.Injective α ∧ ∃ b : (rootSystem H).Base,
      Set.range α = (rootSystem H).root '' b.support := by
  rw [IsRootBase]
  simp only [exists_int_sum_iff_mem_closure, isRootOf_top_iff_mem_range, Set.forall_mem_range]
  constructor
  · rintro ⟨-, hα, hli, hsp⟩
    have h : (rootSystem H).root '' ((rootSystem H).root ⁻¹' Set.range α) = Set.range α :=
      Set.image_preimage_eq_of_subset (Set.range_subset_iff.2 hα)
    refine ⟨hli.injective, .mk' _ ((rootSystem H).root ⁻¹' Set.range α) ?_ (by rwa [h]), ?_⟩
    · rwa [linearIndepOn_iff_image (rootSystem H).root.injective.injOn, h,
        linearIndepOn_id_range_iff hli.injective]
    · simp [RootPairing.Base.mk', h]
  · rintro ⟨hα, b, hb⟩
    refine ⟨inferInstance, fun i => ?_, ?_, fun r => hb ▸ b.root_mem_or_neg_mem r⟩
    · obtain ⟨r, -, hr⟩ := hb ▸ Set.mem_range_self (f := α) i
      exact ⟨r, hr⟩
    · rw [← linearIndepOn_id_range_iff hα, hb]
      exact b.linearIndepOn_root.id_image

end LieSubalgebra
