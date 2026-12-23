/-
Restrictions to the families of disks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.Setup
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve

/-!
# Restrictions to the families of disks

The part of the surfaces on the families of disks is the subcategory of disks, so a map on the
disks is one on that part, and an equivalence of a restriction to the disks is one of the
restriction to the part.

## Main definitions and results

* `FactorizationHomology.Mfld2Op.disksVertexMap`
* `FactorizationHomology.Mfld2Op.areNaturallyEquivalentOver_disksVertex`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

noncomputable section

namespace FactorizationHomology.Mfld2Op

variable (s : Bool) {V : SSet.{u + 1}}

/-- A map on the disks as a map on the part of the surfaces on the families of disks. -/
abbrev disksVertexMap (A : (Disk2Op.{u} s false : SSet.{u + 1}) ⟶ V) :
    ((Mfld2Op.{u} s).1.fullSubcomplex_o (IsDisksVertex s) : SSet.{u + 1}) ⟶ V :=
  Subcomplex.homOfLE (fullSubcomplex_isDisksVertex s).le ≫ A

variable {s} {q : V ⟶ NFin.{u + 1}}

/-- Maps equivalent over pointed finite sets on the disks are so on the families of disks. -/
theorem areNaturallyEquivalentOver_disksVertex [Quasicategory V]
    {A : (Disk2Op.{u} s false : SSet.{u + 1}) ⟶ V} {F : (Mfld2Op.{u} s).1 ⟶ V}
    (h : AreNaturallyEquivalentOver q ((Disk2Op.{u} s false).ι ≫ F) A) :
    AreNaturallyEquivalentOver q
      (((Mfld2Op.{u} s).1.fullSubcomplex_o (IsDisksVertex s)).ι ≫ F) (disksVertexMap s A) :=
  h.precomp_of_quasicategory (Subcomplex.homOfLE (fullSubcomplex_isDisksVertex s).le)

end FactorizationHomology.Mfld2Op
