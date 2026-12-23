import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedPlus
import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly

/-!
# Exact functors that together detect isomorphisms

If exact functors between abelian categories together detect isomorphisms, then so do the induced
functors of derived categories.
-/

open CategoryTheory Limits DerivedCategory

namespace CategoryTheory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] {I : Type*} {A : I → Type*}
  [∀ i, Category (A i)] [∀ i, Abelian (A i)] [∀ i, HasDerivedCategory (A i)] {G : ∀ i, C ⥤ A i}
  [∀ i, (G i).Additive] [∀ i, PreservesFiniteLimits (G i)] [∀ i, PreservesFiniteColimits (G i)]

/-- Exact functors that together detect isomorphisms also do so for complexes. -/
theorem JointlyReflectIsomorphisms.mapDerivedCategory (h : JointlyReflectIsomorphisms G) :
    JointlyReflectIsomorphisms fun i ↦ (G i).mapDerivedCategory where
  isIso φ _ := (DerivedCategory.isIso_iff _ φ).2 fun n ↦ (h.isIso_iff _).2 fun i ↦
    (NatIso.isIso_map_iff
      (ComparisonTheorems.GeometricCanonicalBasis.mapDerivedCategoryHomologyIso (G i) n) φ).1
        (inferInstanceAs (IsIso ((homologyFunctor _ n).map ((G i).mapDerivedCategory.map φ))))

end CategoryTheory
