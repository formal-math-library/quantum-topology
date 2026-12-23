import Canon.DerivedGeometry.DGCategory.Continuous
import Canon.Lemmas.InfinityCat.FunctorModule.Zero
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Presentable DG categories

A DG category in the sense of the library, a module over `Vect` in presentable infinity-categories
that is stable, is the same as a stable infinity-category with small colimits on which `Vect` acts,
preserving them in each variable, and that is presentable.

## Main results

* `DerivedGeometry.CocompleteDGCategory.isDGCategory_iff`.
* `DerivedGeometry.CocompleteDGCategory.ofIsDGCategory`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace DerivedGeometry.CocompleteDGCategory

variable {k : Type u} [CommRing k]

/-- A DG category is one in presentable infinity-categories exactly when its underlying
infinity-category is presentable. -/
theorem isDGCategory_iff (C : CocompleteDGCategory k) :
    IsDGCategory k C.toBase C.toVect ↔ ∃ _ : Quasicategory C.underlying.carrier,
      InfinityCat.IsPresentable.{u} C.underlying.carrier := by
  obtain ⟨e, he⟩ := C.isCommutativeModule.exists_isEquivalence_tensoredUnderlying
  have := he.1
  have := he.2.1
  refine ⟨fun ⟨⟨_, _, ⟨_, hp⟩, _⟩, _⟩ => ⟨he.2.1, he.isPresentable_iff.1 hp⟩, fun ⟨_, hp⟩ => ?_⟩
  exact ⟨⟨C.isCommutativeModule, C.isCommutativeModule.isLeftTensored,
    ⟨he.1, he.isPresentable_iff.2 hp⟩, C.preservesColimits⟩, C.isStableCategory⟩

/-- A DG category in presentable infinity-categories. -/
noncomputable def ofIsDGCategory {M : SSet.{u + 1}} {s : M ⟶ NMarked.{u + 1} Unit}
    {r : M ⟶ (Vect k : SSet.{u + 1})} (h : IsDGCategory k s r) : CocompleteDGCategory k where
  total := M
  toBase := s
  toVect := r
  isCommutativeModule := h.1.1
  isStableCategory := h.2
  hasSmallColimits := by
    obtain ⟨e, he⟩ := h.1.1.exists_isEquivalence_tensoredUnderlying
    obtain ⟨_, _, ⟨_, hp⟩, _⟩ := h.1
    exact he.hasSmallColimits_iff.1 hp.1
  preservesColimits := h.1.2.2.2

end DerivedGeometry.CocompleteDGCategory
