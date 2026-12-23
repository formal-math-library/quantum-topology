import Canon.Lemmas.EtaleDuality.Tensor.Projection
import Canon.Lemmas.Homology.DerivedBaseChange

/-!
# Extension by zero and base change, for complexes

In a cartesian square of schemes with étale vertical morphisms, inverse images of complexes of étale
sheaves keep universal arrows to the inverse images along the vertical morphisms: extension by zero
commutes with base change.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

variable {κ : Type u} [CommRing κ] {X X' Y Y' : Scheme.{u}} {g' : Y' ⟶ Y} {f : Y ⟶ X}
  {f' : Y' ⟶ X'} {g : X' ⟶ X}

/-- Inverse images of complexes keep universal arrows to inverse images along étale morphisms. -/
theorem isUniversalArrowTo_map_squareIso [Etale g] (sq : IsPullback g' f' f g)
    {M : DerivedCategory (EtaleSheaf κ X')} {N : DerivedCategory (EtaleSheaf κ X)}
    {η : M ⟶ (EtaleSheaf.pull κ g).mapDerivedCategory.obj N}
    (hη : (EtaleSheaf.pull κ g).mapDerivedCategory.IsUniversalArrowTo η) :
    (EtaleSheaf.pull κ g').mapDerivedCategory.IsUniversalArrowTo
      ((EtaleSheaf.pull κ f').mapDerivedCategory.map η ≫
        (DerivedTensor.squareIso (EtaleSheaf.pullSquareIso κ sq.w).symm).inv.app N) := by
  have := comp_preservesFiniteLimits (EtaleSheaf.pull κ g) (EtaleSheaf.pull κ f')
  have := comp_preservesFiniteColimits (EtaleSheaf.pull κ g) (EtaleSheaf.pull κ f')
  have : Etale g' := MorphismProperty.of_isPullback sq.flip ‹_›
  refine DerivedTensor.isUniversalArrowTo_map_derived (EtaleSheaf.shriekPullAdj κ g)
    (EtaleSheaf.shriekPullAdj κ g') (Iso.refl _) (EtaleSheaf.pullSquareIso κ sq.w).symm (fun M ↦ ?_)
    hη
  have h := EtaleSheaf.isUniversalArrowTo_pull sq
    ((EtaleSheaf.shriekPullAdj κ g).isUniversalArrowTo_unit M)
  exact (congrArg (EtaleSheaf.pull κ g').IsUniversalArrowTo (congrArg (_ ≫ ·)
    (Category.id_comp _))).mpr h

end EtaleDuality
