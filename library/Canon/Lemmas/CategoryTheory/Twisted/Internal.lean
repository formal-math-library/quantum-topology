/-
Internal gradings by submodules.
-/
import Mathlib.Algebra.DirectSum.Module

/-!
# Internal gradings

## Main results

* `CategoryTheory.isInternal_add`: degrees may be shifted.
* `CategoryTheory.isInternal_iSup`: independent submodules are a grading of their sum.
* `CategoryTheory.iSupIndep_of_components`: independence can be tested on components.
-/

namespace CategoryTheory

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {S : ℤ → Submodule R M}

/-- The degrees of an internal grading may be shifted. -/
theorem isInternal_add (h : DirectSum.IsInternal S) (s : ℤ) :
    DirectSum.IsInternal fun n => S (n + s) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  exact ⟨h.1.comp (add_left_injective s), (Equiv.iSup_comp (Equiv.addRight s)).trans h.2⟩

/-- Independent submodules are an internal grading of their sum. -/
theorem isInternal_iSup (h : iSupIndep S) :
    DirectSum.IsInternal fun n => (S n).comap (⨆ n, S n).subtype := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · refine Submodule.disjoint_def.2 fun f hf hf' => Subtype.ext ?_
    refine Submodule.disjoint_def.1 (h n) _ hf ?_
    have h' := Submodule.mem_map_of_mem (f := (⨆ n, S n).subtype) hf'
    simp only [Submodule.map_iSup] at h'
    exact (iSup₂_mono fun m _ => Submodule.map_comap_le _ _) h'
  · refine Submodule.map_injective_of_injective (⨆ n, S n).injective_subtype ?_
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    refine iSup_congr fun n => ?_
    rw [Submodule.map_comap_subtype, inf_eq_right.2 (le_iSup S n)]

/-- Submodules are independent if their images under the members of a family of linear maps that
separates elements lie in independent submodules. -/
theorem iSupIndep_of_components {κ : Type*} {N : κ → Type*} [∀ k, AddCommGroup (N k)]
    [∀ k, Module R (N k)] (E : ∀ k, M →ₗ[R] N k) (hE : ∀ x, (∀ k, E k x = 0) → x = 0)
    {T : ∀ k, ℤ → Submodule R (N k)} (hT : ∀ k, iSupIndep (T k))
    (h : ∀ n, ∀ x ∈ S n, ∀ k, E k x ∈ T k n) : iSupIndep S := fun n =>
  Submodule.disjoint_def.2 fun x hx hx' => hE x fun k => by
    refine Submodule.disjoint_def.1 (hT k n) _ (h n x hx k) ?_
    have h' := Submodule.mem_map_of_mem (f := E k) hx'
    simp only [Submodule.map_iSup] at h'
    exact (iSup₂_mono fun m _ => Submodule.map_le_iff_le_comap.2 fun x hx => h m x hx k) h'

end CategoryTheory
