import Canon.Lemmas.EtaleDuality.EtaleBaseChange

/-!
# Base change of the extension by zero

The extension by zero of étale sheaves, and of their complexes, along an étale morphism commutes
with inverse images.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

variable {κ : Type u} [CommRing κ] {X X' Y Y' : Scheme.{u}} {g' : Y' ⟶ Y} {f : Y ⟶ X}
  {f' : Y' ⟶ X'} {g : X' ⟶ X} [Etale g] [Etale g'] (sq : IsPullback g' f' f g)

/-- The inverse image of an extension by zero is the extension by zero of the inverse image. -/
def EtaleSheaf.shriekPullIso : shriek κ g ⋙ pull κ f ≅ pull κ f' ⋙ shriek κ g' :=
  have := isIso_baseChange_of_etale (κ := κ) sq
  have : IsIso (baseChange (κ := κ) sq.w) := NatIso.isIso_of_isIso_app _
  (conjugateIsoEquiv ((pullPushAdj κ f').comp (shriekPullAdj κ g'))
    ((shriekPullAdj κ g).comp (pullPushAdj κ f))).symm (asIso (baseChange sq.w)).symm

/-- The inverse image of an extension by zero of complexes is the extension by zero of the inverse
image. -/
def EtaleComplex.shriekPullIso : shriek κ g ⋙ pull κ f ≅ pull κ f' ⋙ shriek κ g' :=
  have := isIso_baseChange_of_etale (κ := κ) sq
  have : IsIso (baseChange (κ := κ) sq.w) := NatIso.isIso_of_isIso_app _
  (conjugateIsoEquiv ((pullPushAdj κ f').comp (shriekPullAdj κ g'))
    ((shriekPullAdj κ g).comp (pullPushAdj κ f))).symm (asIso (baseChange sq.w)).symm

end EtaleDuality
