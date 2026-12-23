/-
Bases of a finitely generated lattice over a valuation ring chosen among given generators.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Field.Basic

/-!
# Bases chosen among generators over a valuation ring

Let `A` be a subalgebra of a field `k` that contains `x` or `x⁻¹` for every `x`.  A finite family
of vectors of a `k`-module has a subfamily that is linearly independent over `k` and has the
same span over `A`.

* `Subalgebra.exists_linearIndepOn_span_eq`
-/

namespace Subalgebra

variable {R k : Type*} [CommRing R] [Field k] [Algebra R k] (A : Subalgebra R k)

/-- Among finitely many nonzero elements of the field one divides all the others. -/
theorem exists_forall_div_mem (hA : ∀ x : k, x ∈ A ∨ x⁻¹ ∈ A) {ι : Type*} (s : Finset ι)
    (f : ι → k) (hs : ∃ j ∈ s, f j ≠ 0) :
    ∃ j ∈ s, f j ≠ 0 ∧ ∀ l ∈ s, f l / f j ∈ A := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨j, hj, -⟩ := hs; simp at hj
  | insert a s ha ih =>
    by_cases h : ∃ j ∈ s, f j ≠ 0
    · obtain ⟨j, hj, hj0, hjs⟩ := ih h
      rcases hA (f a / f j) with h1 | h1
      · exact ⟨j, Finset.mem_insert_of_mem hj, hj0,
          (Finset.forall_mem_insert ..).mpr ⟨h1, hjs⟩⟩
      · rw [inv_div] at h1
        by_cases ha0 : f a = 0
        · exact ⟨j, Finset.mem_insert_of_mem hj, hj0,
            (Finset.forall_mem_insert ..).mpr ⟨by rw [ha0, zero_div]; exact zero_mem A, hjs⟩⟩
        · refine ⟨a, Finset.mem_insert_self a s, ha0, (Finset.forall_mem_insert ..).mpr ⟨?_, fun l hl => ?_⟩⟩
          · rw [div_self ha0]; exact one_mem A
          · rw [← div_mul_div_cancel₀ hj0]; exact mul_mem (hjs l hl) h1
    · obtain ⟨j, hj, hj0⟩ := hs
      obtain rfl : j = a := (Finset.mem_insert.mp hj).resolve_right fun h' => h ⟨j, h', hj0⟩
      refine ⟨j, Finset.mem_insert_self j s, hj0, (Finset.forall_mem_insert ..).mpr ⟨?_, fun l hl => ?_⟩⟩
      · rw [div_self hj0]; exact one_mem A
      · rw [show f l = 0 from by_contra fun h' => h ⟨l, hl, h'⟩, zero_div]; exact zero_mem A

/-- **Bases among generators.**  Over a valuation ring `A` of the field, a finite family has a
subfamily that is linearly independent over the field with the same span over `A`. -/
theorem exists_linearIndepOn_span_eq (hA : ∀ x : k, x ∈ A ∨ x⁻¹ ∈ A) {M : Type*}
    [AddCommGroup M] [Module k M] {ι : Type*} (v : ι → M) (s : Finset ι) :
    ∃ t ⊆ s, LinearIndepOn k v (t : Set ι) ∧
      Submodule.span A (v '' (t : Set ι)) = Submodule.span A (v '' (s : Set ι)) := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hli : LinearIndepOn k v (s : Set ι)
    · exact ⟨s, Finset.Subset.refl s, hli, rfl⟩
    rw [linearIndepOn_finset_iff] at hli
    push Not at hli
    obtain ⟨g, hg, hg0⟩ := hli
    obtain ⟨j, hj, hj0, hdiv⟩ := A.exists_forall_div_mem hA s g hg0
    have hmem : v j ∈ Submodule.span A (v '' (↑(s.erase j) : Set ι)) := by
      have h1 : v j = ∑ l ∈ s.erase j, (-(g l / g j)) • v l := by
        rw [← Finset.add_sum_erase _ _ hj] at hg
        have h2 := congrArg ((g j)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hg)
        simp only [inv_smul_smul₀ hj0, smul_neg, Finset.smul_sum, smul_smul] at h2
        rw [h2, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ => by rw [div_eq_inv_mul, neg_smul]
      rw [h1]
      refine Submodule.sum_mem _ fun l hl => ?_
      exact Submodule.smul_mem _ (⟨_, neg_mem (hdiv l (Finset.mem_of_mem_erase hl))⟩ : A)
        (Submodule.subset_span ⟨l, hl, rfl⟩)
    obtain ⟨t, ht, htli, hts⟩ := ih _ (Finset.erase_ssubset hj)
    refine ⟨t, ht.trans (Finset.erase_subset j s), htli, hts.trans ?_⟩
    refine le_antisymm (Submodule.span_mono (Set.image_mono (Finset.erase_subset j s)))
      (Submodule.span_le.mpr ?_)
    rintro _ ⟨l, hl, rfl⟩
    by_cases h : l = j
    · subst h; exact hmem
    · exact Submodule.subset_span ⟨l, Finset.mem_erase.mpr ⟨h, hl⟩, rfl⟩

end Subalgebra
