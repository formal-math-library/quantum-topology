import Canon.Algebra.Homology.DerivedCategory.Complex
import Mathlib.CategoryTheory.Core

universe u

namespace CategoryTheory

/-- The core of `Type u` (sets and bijections) satisfies `IsArtinianCategory`: in a groupoid
every monomorphism is an isomorphism, so each object has the one subobject `⊤`. Its isomorphism
classes are the cardinals, so it is not essentially small at level `u` (not proved in this file):
so no smallness is built into `IsArtinianCategory`.
Catalogue: rt-def-artinian-abelian-category. -/
theorem isArtinianCategory_core_type : IsArtinianCategory (Core (Type u)) :=
  ⟨fun X ↦ ObjectProperty.is_of_prop _ (by
    have : Subsingleton (Subobject X) :=
      ⟨fun P Q ↦ by rw [Subobject.eq_top_of_isIso_arrow P, Subobject.eq_top_of_isIso_arrow Q]⟩
    exact Finite.to_wellFoundedLT)⟩

end CategoryTheory
