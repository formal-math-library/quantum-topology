import Canon.Lemmas.Algebra.Homology.DerivedCategory.TopTriangle
import Canon.Lemmas.CategoryTheory.Abelian.NoetherianSerre
import Canon.Lemmas.EtaleDuality.Basic
import Canon.Lemmas.GeometricCanonicalBasis.Generation.Devissage

/-!
# Constructible complexes of étale sheaves

The constructible complexes are the bounded complexes whose cohomology sheaves are noetherian. They
form a triangulated subcategory, which the noetherian sheaves generate.

## Main definitions

* `EtaleDuality.EtaleComplex.IsConstructible`: the constructible complexes.

## Main results

* `EtaleDuality.EtaleComplex.IsConstructible.prop`: a triangulated property of constructible
  complexes holds if it holds for noetherian sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedCategory
open ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality.EtaleComplex

variable {κ : Type u} [CommRing κ] {X : Scheme.{u}}

/-- A complex of étale sheaves is constructible if it is bounded and its cohomology sheaves are
noetherian. -/
def IsConstructible : ObjectProperty (EtaleComplex κ X) := fun K ↦
  (∃ n : ℤ, K.IsLE n) ∧ ∀ i, isNoetherianObject ((Plus.homologyFunctor _ i).obj K)

instance : (IsConstructible (κ := κ) (X := X)).IsTriangulated :=
  isTriangulated_of_homology _

instance : (IsConstructible (κ := κ) (X := X)).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨⟨n, _⟩, h⟩ ↦ ⟨⟨n, Plus.TStructure.t.isLE_of_iso e n⟩, fun i ↦
    isNoetherianObject.prop_of_iso ((Plus.homologyFunctor _ i).mapIso e) (h i)⟩

/-- A noetherian sheaf is a constructible complex. -/
theorem isConstructible_single {F : EtaleSheaf κ X} (hF : isNoetherianObject F) (n : ℤ) :
    IsConstructible ((Plus.singleFunctor _ n).obj F) :=
  ⟨⟨n, inferInstance⟩, homology_single hF n⟩

/-- A triangulated property of constructible complexes holds if it holds for noetherian sheaves. -/
theorem IsConstructible.prop {P : ObjectProperty (EtaleComplex κ X)} [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] {K : EtaleComplex κ X} (hK : IsConstructible K)
    (h : ∀ F, isNoetherianObject F → P ((Plus.singleFunctor _ 0).obj F)) : P K := by
  obtain ⟨⟨b, hb⟩, hK⟩ := hK
  exact prop_of_homology P hb fun n ↦ P.prop_of_iso
    (((Plus.singleFunctors _).shiftIso (-n) n 0 (by lia)).app _) (P.le_shift (-n) _ (h _ (hK n)))

end EtaleDuality.EtaleComplex
