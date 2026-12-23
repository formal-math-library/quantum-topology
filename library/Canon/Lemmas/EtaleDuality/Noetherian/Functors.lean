import Canon.Lemmas.EtaleDuality.Constructible
import Canon.Lemmas.EtaleDuality.EtaleShriek
import Canon.Lemmas.EtaleDuality.Noetherian.Generator

/-!
# Inverse images and extensions by zero of constructible complexes

Over a finite ring, inverse images of noetherian étale sheaves and their extensions by zero along
étale morphisms are noetherian. So these functors preserve constructible complexes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme

set_option backward.isDefEq.respectTransparency false

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

variable {κ : Type u} [CommRing κ] [Finite κ] {X Y : Scheme.{u}} [IsLocallyNoetherian X]

namespace EtaleSheaf

/-- The inverse image of a noetherian sheaf on a noetherian scheme is noetherian. -/
instance isNoetherianObject_pull [IsNoetherian Y] (f : Y ⟶ X) (F : EtaleSheaf κ X)
    [IsNoetherianObject F] : IsNoetherianObject ((pull κ f).obj F) :=
  isNoetherianObject_of_adjunction (pullPushAdj κ f) (fun U _ ↦ by
    have : QuasiCompact (X := U.left) (Y := X) U.hom := inferInstance
    exact inferInstanceAs (CompactSpace ↥(pullback U.hom f))) F

/-- The extension by zero of a noetherian sheaf is noetherian. -/
instance isNoetherianObject_shriek (j : Y ⟶ X) [Etale j] (F : EtaleSheaf κ Y)
    [IsNoetherianObject F] : IsNoetherianObject ((shriek κ j).obj F) :=
  isNoetherianObject_of_adjunction (shriekRestrictAdj κ j) (fun _ h ↦ h) F

end EtaleSheaf

namespace EtaleComplex

/-- The inverse image of a constructible complex on a noetherian scheme is constructible. -/
theorem IsConstructible.pull [IsNoetherian Y] (f : Y ⟶ X) {K : EtaleComplex κ X}
    (hK : IsConstructible K) : IsConstructible ((pull κ f).obj K) :=
  hK.prop (P := IsConstructible.inverseImage (EtaleComplex.pull κ f)) fun F hF ↦
    have : IsNoetherianObject F := ⟨hF⟩
    IsConstructible.prop_of_iso ((pullSingleIso κ f 0).symm.app F)
      (isConstructible_single (isNoetherianObject.prop_of_is _) 0)

/-- The extension by zero of a constructible complex is constructible. -/
theorem IsConstructible.shriek (j : Y ⟶ X) [Etale j] {K : EtaleComplex κ Y}
    (hK : IsConstructible K) : IsConstructible ((shriek κ j).obj K) :=
  hK.prop (P := IsConstructible.inverseImage (EtaleComplex.shriek κ j)) fun F hF ↦
    have : IsNoetherianObject F := ⟨hF⟩
    IsConstructible.prop_of_iso ((shriekSingleIso κ j 0).symm.app F)
      (isConstructible_single (isNoetherianObject.prop_of_is _) 0)

end EtaleComplex

end EtaleDuality
