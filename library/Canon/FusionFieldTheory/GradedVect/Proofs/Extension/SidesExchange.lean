/-
The two sides of an oriented boundary have two different arrows across them together.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SideMembers
import Canon.FusionFieldTheory.Proofs.Extension.MemberPins

/-!
# The exchange of the two sides

Two different arrows between the values on the rows of a pinned oriented square depend on the
component of the square alone. The square of the lower side lies in the component of the minimum,
that of the upper side in the one of the maximum, and each saddle in that of a box of a birth. So
when they are the same at the two boxes of either birth and at the two saddles, two different
arrows pass across the square of the lower edge of the boundary exactly when they pass across that
of the upper edge.

## Main results

* `FusionFieldTheory.Extension.hasSquareTwoCells_lowerMember_iff_upperMember`: **the exchange.**
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism HigherCat.Bridge
open HigherCat hiding cellIndex mapSpace
open CobordismLow CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Values
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex)

noncomputable section

namespace FusionFieldTheory.Extension

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Z}
  {φ : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ Z}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ φ)
  {W : joinIndex ⋙ fieldBord (frameType 1 1) ⟶ onLevels shiftLevels ⋙ Z}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (diagramCells Z)) 0}
  (hW : IsStrictBoundary φ W 1 h₀) (hu : imageAt (pinnedι _) u = headValue h₀ 0)
  (hF : Canon.IsInjectivelyFibrant Z)
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : i ≫ s = 𝟙 _) (ht : i ≫ t = 𝟙 _) {e : LabelBicat hZ oneLabel}

/-- Two different arrows are the same at some pinned squares in the components of two members. -/
abbrev HaveSameTwoCells
    (g g' : ((fieldBord (structureClassType 2 (Signs 2))).obj
      (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌) (e : LabelBicat hZ oneLabel) : Prop :=
  ∃ z z' : ((orientedMembers h 1).Pins 1 1) _⦋0⦌,
    SSet.π₀.mk ((pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) =
        SSet.π₀.mk g ∧
      SSet.π₀.mk ((pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z') =
        SSet.π₀.mk g' ∧
      ((orientedMembers h 1).HasSquareTwoCells (hA := hA) hW hu hF hs ht z e ↔
        (orientedMembers h 1).HasSquareTwoCells (hA := hA) hW hu hF hs ht z' e)

/-- A property of components passes to all pinned squares over the two members. -/
theorem HaveSameTwoCells.iff (hue : markOf (pinnedMark _) u = e.mark)
    {g g' : ((fieldBord (structureClassType 2 (Signs 2))).obj
      (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌}
    (H : HaveSameTwoCells (hA := hA) h hW hu hF hs ht g g' e)
    {z z' : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hz : SSet.π₀.mk ((pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) =
      SSet.π₀.mk g)
    (hz' : SSet.π₀.mk ((pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z') =
      SSet.π₀.mk g') :
    (orientedMembers h 1).HasSquareTwoCells (hA := hA) hW hu hF hs ht z e ↔
      (orientedMembers h 1).HasSquareTwoCells (hA := hA) hW hu hF hs ht z' e := by
  obtain ⟨a, a', ha, ha', key⟩ := H
  exact ((orientedMembers h 1).hasSquareTwoCells_iff_of_member hW hu hF hs ht hue
    (hz.trans ha.symm)).trans (key.trans
      ((orientedMembers h 1).hasSquareTwoCells_iff_of_member hW hu hF hs ht hue
        (ha'.trans hz'.symm)))

/-- **The exchange of the two sides.** If two different arrows are the same at the minimum and the
upper left box of the first births, at the two saddles, and at the corner and the maximum of the
second births, then they are the same at all pinned squares over the lower and the upper side. -/
theorem hasSquareTwoCells_lowerMember_iff_upperMember (hue : markOf (pinnedMark _) u = e.mark)
    (hmin : HaveSameTwoCells (hA := hA) h hW hu hF hs ht minimumMember
      ((birthOriented.app _).app (op ⦋0⦌) upperLeftMember) e)
    (hsaddle : HaveSameTwoCells (hA := hA) h hW hu hF hs ht
      ((birthOriented.app _).app (op ⦋0⦌) (saddleSide 0))
      ((birthOriented.app _).app (op ⦋0⦌) (saddleSide 1)) e)
    (hmax : HaveSameTwoCells (hA := hA) h hW hu hF hs ht
      ((birthOriented.app _).app (op ⦋0⦌) cornerMember) maximumMember e)
    {z z' : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hz : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z = lowerMember)
    (hz' : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z' =
      upperMember) :
    (orientedMembers h 1).HasSquareTwoCells (hA := hA) hW hu hF hs ht z e ↔
      (orientedMembers h 1).HasSquareTwoCells (hA := hA) hW hu hF hs ht z' e := by
  obtain ⟨b, b', hb, hb', key⟩ := hsaddle
  have h₁ := congrArg (SSet.mapπ₀ (birthOriented.app _)) π₀_mk_upperLeftMember
  have h₂ := congrArg (SSet.mapπ₀ (birthOriented.app _)) π₀_mk_cornerMember
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₁ h₂
  exact (hmin.iff h hW hu hF hs ht hue ((congrArg SSet.π₀.mk hz).trans π₀_mk_lowerMember)
      (hb.trans h₁.symm)).trans (key.trans
    (hmax.iff h hW hu hF hs ht hue (hb'.trans h₂.symm)
      ((congrArg SSet.π₀.mk hz').trans π₀_mk_upperMember)))

end FusionFieldTheory.Extension
