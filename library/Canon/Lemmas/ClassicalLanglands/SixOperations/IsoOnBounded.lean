import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus
import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedDevissage
import Canon.Lemmas.ClassicalLanglands.SixOperations.HomologyIn

/-!
# Invertibility on bounded objects from single objects

A natural transformation between triangulated functors on a derived category, not assumed to be
compatible with the shifts, is invertible on the bounded objects with cohomology in a class as soon
as it is invertible on the objects of that class placed in every single degree.

## Main results

* `DerivedCategory.isIso_app_of_boundedHomologyIn`
-/

open CategoryTheory Limits

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] {D : Type*}
  [Category* D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F G : DerivedCategory C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated]
  [G.IsTriangulated]

/-- Invertibility on bounded objects, checked on single objects. -/
theorem isIso_app_of_boundedHomologyIn (τ : F ⟶ G) (S : ObjectProperty C)
    [S.IsClosedUnderIsomorphisms]
    (h : ∀ (n : ℤ) (M : C), S M → IsIso (τ.app ((singleFunctor C n).obj M)))
    (X : DerivedCategory C) (hX : boundedHomologyIn S X) : IsIso (τ.app X) := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hS⟩ := hX
  have hsingle : ∀ (n : ℤ) (M : C), S M → τ.shiftInvertible ((singleFunctor C n).obj M) :=
    fun n M hM m => (NatTrans.isIso_app_iff_of_iso τ
      (((singleFunctors C).shiftIso m (n - m) n (by omega)).app M)).2 (h (n - m) M hM)
  exact (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorZero (DerivedCategory C) ℤ).app X)).1
    (prop_of_homology_mem τ.shiftInvertible S hsingle X a b (fun i _ _ => hS i) 0)

end DerivedCategory
