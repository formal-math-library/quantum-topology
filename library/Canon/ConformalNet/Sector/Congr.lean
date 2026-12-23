/-
Sectors carried along isomorphisms of defects.
-/
import Canon.FieldTheoryResults.ConformalNets.Basic

/-!
# Sectors carried along isomorphisms of defects

An isomorphism of defects over the identities of the two nets makes a sector of the one defect a
sector of the other.

## Main definitions

* `ConformalNet.Sector.congrUpper`, `ConformalNet.Sector.congrLower`.
-/

open VonNeumannAlgebra FieldTheoryResults.ConformalNets

noncomputable section

namespace ConformalNet.Sector

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B : Net} {D E : BicolouredNet A B}

/-- A sector pulled back along an isomorphism of the upper defects. -/
def congrUpper {D' : BicolouredNet A B} (α : DefectIsoOver (NetIso.id A) (NetIso.id B) D D')
    (H : Sector D' E) : Sector D E where
  space := H.space
  white := H.white
  black := H.black
  upper I h := (H.upper I h).comp (α.hom I).toStarAlgHom
  lower := H.lower
  white_normal := H.white_normal
  black_normal := H.black_normal
  upper_normal I h := isNormalMap_comp (φ := fun x => (α.hom I).toStarAlgHom x)
    (α.hom I).isNormal (H.upper_normal I h)
  lower_normal := H.lower_normal
  white_incl := H.white_incl
  black_incl := H.black_incl
  upper_incl hI hK h₁ h₂ x := by
    show H.upper _ hK (α.hom _ (D.map _ x)) = H.upper _ hI (α.hom _ x)
    rw [α.natural, H.upper_incl hI hK]
  lower_incl := H.lower_incl
  upper_white hJ hI h x :=
    (congrArg (H.upper _ hI) (α.natural_white _ x)).trans (H.upper_white hJ hI h x)
  upper_black hJ hI h x :=
    (congrArg (H.upper _ hI) (α.natural_black _ x)).trans (H.upper_black hJ hI h x)
  lower_white := H.lower_white
  lower_black := H.lower_black
  white_white_comm := H.white_white_comm
  black_black_comm := H.black_black_comm
  white_black_comm := H.white_black_comm
  white_upper_comm hJ hI h x y := H.white_upper_comm hJ hI h x _
  black_upper_comm hJ hI h x y := H.black_upper_comm hJ hI h x _
  white_lower_comm := H.white_lower_comm
  black_lower_comm := H.black_lower_comm
  upper_lower_comm hI hK h₁ h₂ x y := H.upper_lower_comm hI hK h₁ h₂ _ y

/-- A sector pulled back along an isomorphism of the lower defects. -/
def congrLower {E' : BicolouredNet A B} (α : DefectIsoOver (NetIso.id A) (NetIso.id B) E E')
    (H : Sector D E') : Sector D E where
  space := H.space
  white := H.white
  black := H.black
  upper := H.upper
  lower I h := (H.lower I h).comp (α.hom I).toStarAlgHom
  white_normal := H.white_normal
  black_normal := H.black_normal
  upper_normal := H.upper_normal
  lower_normal I h := isNormalMap_comp (φ := fun x => (α.hom I).toStarAlgHom x)
    (α.hom I).isNormal (H.lower_normal I h)
  white_incl := H.white_incl
  black_incl := H.black_incl
  upper_incl := H.upper_incl
  lower_incl hI hK h₁ h₂ x := by
    show H.lower _ hK (α.hom _ (E.map _ x)) = H.lower _ hI (α.hom _ x)
    rw [α.natural, H.lower_incl hI hK]
  upper_white := H.upper_white
  upper_black := H.upper_black
  lower_white hJ hI h x :=
    (congrArg (H.lower _ hI) (α.natural_white _ x)).trans (H.lower_white hJ hI h x)
  lower_black hJ hI h x :=
    (congrArg (H.lower _ hI) (α.natural_black _ x)).trans (H.lower_black hJ hI h x)
  white_white_comm := H.white_white_comm
  black_black_comm := H.black_black_comm
  white_black_comm := H.white_black_comm
  white_upper_comm := H.white_upper_comm
  black_upper_comm := H.black_upper_comm
  white_lower_comm hJ hI h x y := H.white_lower_comm hJ hI h x _
  black_lower_comm hJ hI h x y := H.black_lower_comm hJ hI h x _
  upper_lower_comm hI hK h₁ h₂ x y := H.upper_lower_comm hI hK h₁ h₂ x _

end ConformalNet.Sector
