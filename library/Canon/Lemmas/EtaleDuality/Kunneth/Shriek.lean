import Canon.Lemmas.CategoryTheory.UniversalArrowActions
import Canon.Lemmas.EtaleDuality.Kunneth.Tensor
import Canon.Lemmas.EtaleDuality.ShriekBaseChange

/-!
# Tensor products of extensions by zero

Let `κ` be a field. The tensor product of a complex of étale sheaves of `κ`-modules with an
extension by zero is the extension by zero of the tensor product with the restriction. So the tensor
product of the extensions by zero of the constant sheaf from two open subschemes is the one from
their intersection.

## Main results

* `EtaleDuality.EtaleComplex.nonempty_tensor_shriek_iso`: the projection formula.
* `EtaleDuality.EtaleComplex.nonempty_shriek_tensor_shriek_iso`: two open subschemes.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality.EtaleComplex

attribute [local instance] hasDerivedCategory

/-- The extension by zero along a composition of étale morphisms. -/
def shriekComp {κ : Type u} [CommRing κ] {U V X : Scheme.{u}} {i : V ⟶ U} [Etale i] {j : U ⟶ X}
    [Etale j] {k : V ⟶ X} [Etale k] (w : i ≫ j = k) : shriek κ i ⋙ shriek κ j ≅ shriek κ k :=
  ((shriekPullAdj κ i).comp (shriekPullAdj κ j)).leftAdjointUniq
    ((shriekPullAdj κ k).ofNatIsoRight (pullComp w))

attribute [local instance] Sheaf.monoidalCategory Sheaf.symmetricCategory derivedMonoidal

variable {κ : Type u} [Field κ] {U W X : Scheme.{u}}

/-- **The projection formula** for extensions by zero. -/
theorem nonempty_tensor_shriek_iso (j : U ⟶ X) [Etale j] (K : EtaleComplex κ X)
    (L : EtaleComplex κ U) :
    Nonempty (K ⊗ (shriek κ j).obj L ≅ (shriek κ j).obj ((pull κ j).obj K ⊗ L)) := by
  obtain ⟨e, -⟩ := (isUniversalArrowTo_derivedPull j K.obj L.obj).exists_iso
    ((EtaleSheaf.shriekPullAdj κ j).mapDerived.isUniversalArrowTo_unit _)
  exact ⟨ObjectProperty.isoMk _ e⟩

variable (κ)

/-- The inverse image of the extension by zero of the constant sheaf on an open subscheme. -/
theorem nonempty_pull_shriek_iso (p : W ⟶ X) (V : X.Opens) :
    Nonempty ((pull κ p).obj ((shriek κ V.ι).obj (𝟙_ _)) ≅ (shriek κ (p ⁻¹ᵁ V).ι).obj (𝟙_ _)) :=
  ⟨(shriekPullIso (isPullback_morphismRestrict p V).flip).app _ ≪≫
    (shriek κ (p ⁻¹ᵁ V).ι).mapIso (pullUnitIso _)⟩

/-- The tensor product of the extensions by zero of the constant sheaf from two open subschemes is
the one from their intersection. -/
theorem nonempty_shriek_tensor_shriek_iso (V V' : X.Opens) :
    Nonempty ((shriek κ V.ι).obj (𝟙_ _) ⊗ (shriek κ V'.ι).obj (𝟙_ _) ≅
      (shriek κ (V ⊓ V').ι).obj (𝟙_ _)) := by
  obtain ⟨e⟩ := nonempty_tensor_shriek_iso V'.ι ((shriek κ V.ι).obj (𝟙_ _)) (𝟙_ _)
  exact ⟨e ≪≫ (shriek κ V'.ι).mapIso (ρ_ _ ≪≫ (shriekPullIso (isPullback_opens_inf V V').flip).app _
    ≪≫ (shriek κ _).mapIso (pullUnitIso _)) ≪≫ (shriekComp (Scheme.homOfLE_ι _ _)).app _⟩

end EtaleDuality.EtaleComplex
