/-
Labels along commuting squares of maps of targets, and powers along maps of parameters.
-/
import Canon.FusionFieldTheory.Proofs.Extension.LabelNaturality
import Canon.FusionFieldTheory.Proofs.Powers.PowerTarget

/-!
# Selections along maps of parameters

A commuting square of maps of targets, one side of which comes from a map of targets one level
higher, carries objects, 1-morphisms and 2-morphisms over labels to those over the images of the
labels. The map from a power of a target to the power of its fibrant model gives such squares, as
it is natural in the simplicial set of parameters.

## Main results

* `FusionFieldTheory.Extension.targetMap_obj_square`: objects.
* `FusionFieldTheory.Extension.targetHom_obj_square`: 1-morphisms.
* `FusionFieldTheory.Extension.cellArrowOf_targetHom_square`,
  `FusionFieldTheory.Extension.exists_map_eq_of_square`: **2-morphisms.**
* `FusionFieldTheory.Extension.truncationPowerUnit_pre`: naturality in the parameters.
-/

open CategoryTheory MonoidalClosed Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)

noncomputable section

namespace FusionFieldTheory.Extension

/-- Edges along two equal composites of maps of targets. -/
theorem targetCellsMap_square {C₁ C₂ C₃ C₄ : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {F : C₁ ⟶ C₂} {G : C₂ ⟶ C₄} {F' : C₁ ⟶ C₃} {G' : C₃ ⟶ C₄} (e : F ≫ G = F' ≫ G') :
    targetCellsMap F ≫ targetCellsMap G = targetCellsMap F' ≫ targetCellsMap G' := by
  have h : ∀ {A B E : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (a : A ⟶ B) (b : B ⟶ E),
      targetCellsMap a ≫ targetCellsMap b = targetCellsMap (a ≫ b) := fun a b => by
    unfold targetCellsMap
    rw [Bridge.pinnedMap_comp]
    rfl
  rw [h, h, e]

section Square

variable {E E' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (φ : E' ⟶ E)
  {M M' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {F : E' ⋙ truncation 2 1 ⟶ M'} {G : M' ⟶ M}
  {H : E ⋙ truncation 2 1 ⟶ M} (e : F ≫ G = Functor.whiskerRight φ (truncation 2 1) ≫ H)
  {hM : IsSymmetricMonoidalComplete M} {hM' : IsSymmetricMonoidalComplete M'}

include e in
/-- Along a square of maps of targets the images of an object over a label go to those of an object
over its image. -/
theorem targetMap_obj_square {hS : IsSymmetricMonoidalComplete (E' ⋙ truncation 2 1)}
    {hK : IsSymmetricMonoidalComplete (E ⋙ truncation 2 1)} {x : (E'.obj oneLabel).Obj}
    {x' : (E.obj oneLabel).Obj} (hx : objMap (φ.app oneLabel) x = x')
    {p : LabelBicat hS oneLabel} {q : LabelBicat hK oneLabel} {a : LabelBicat hM' oneLabel}
    {a' : LabelBicat hM oneLabel} (hp : p.mark = labelMark (D := E') x)
    (hq : q.mark = labelMark (D := E) x') (ha : (targetMap hS hM' F oneLabel).obj p = a)
    (ha' : (targetMap hK hM H oneLabel).obj q = a') :
    (targetMap hM' hM G oneLabel).obj a = a' := by
  rw [← ha, ← ha']
  refine (targetMap_obj_trans _ e p).trans ((targetMap_obj_trans (hC' := hK) _ rfl p).symm.trans
    (congrArg _ ?_))
  exact congrArg MarkedBicat.mk ((congrArg (mapPoint _) hp).trans
    ((mapPoint_labelMark_map φ hx).trans hq.symm))

variable {a b : LabelBicat hM' oneLabel} {a' b' : LabelBicat hM oneLabel}
  (ha : (targetMap hM' hM G oneLabel).obj a = a') (hb : (targetMap hM' hM G oneLabel).obj b = b')
  {x y : (E'.obj oneLabel).Obj} {x' y' : (E.obj oneLabel).Obj}
  {hx : objMap (φ.app oneLabel) x = x'} {hy : objMap (φ.app oneLabel) y = y'}
  {u v : ((E'.obj oneLabel).homSpace x y).Obj} {u₀ v₀ : ((E.obj oneLabel).homSpace x' y').Obj}
  (hu : objMap (homSpaceMapOfEq (φ.app oneLabel) hx hy) u = u₀)
  (hv : objMap (homSpaceMapOfEq (φ.app oneLabel) hx hy) v = v₀) {f g : a ⟶ b}

include e hu in
/-- Along a square of maps of targets an edge over a label goes to that over its image. -/
theorem targetHom_obj_square (hf : f.edge = mapPoint (targetCellsMap F) (labelEdge E' u))
    {f' : a' ⟶ b'} (hf' : f'.edge = mapPoint (targetCellsMap H) (labelEdge E u₀)) :
    (targetHom G ha hb).obj f = f' := by
  refine MarkedArr.ext' (((edge_targetHom _ ha hb f).trans ((congrArg (mapPoint _) hf).trans ?_)))
  refine (Bridge.mapPoint_comp _ _ _).symm.trans
    ((congrArg (fun χ ↦ mapPoint χ _) (targetCellsMap_square e)).trans ?_)
  exact ((Bridge.mapPoint_comp _ _ _).trans
    (congrArg (mapPoint _) (mapPoint_labelEdge_map φ _ _ hu))).trans hf'.symm

include e in
/-- Along a square of maps of targets the arrow of a label goes to that of its image. -/
theorem cellArrowOf_targetHom_square (P : (((E'.obj oneLabel).homSpace x y).homSpace u v).Obj)
    {p : f ⟶ g} (hp : cellArrowOf hM' p =
      (labelArrow E' (appendObj ⦋0⦌ _ P)).map ((targetCellsMap F).app (op ⦋1⦌))) :
    cellArrowOf hM ((targetHom G ha hb).map p) = (labelArrow E (appendObj ⦋0⦌ _
        (objMap (homSpaceMapOfEq (homSpaceMapOfEq (φ.app oneLabel) hx hy) hu hv) P))).map
      ((targetCellsMap H).app (op ⦋1⦌)) := by
  refine (cellArrowOf_targetHom _ ha hb p).trans ((congrArg (fun t ↦ HoArrow.map _ t) hp).trans ?_)
  refine (HoArrow.map_map _ _ _).trans ?_
  refine (congrArg (fun χ ↦ HoArrow.map χ _) (NatTrans.congr_app
    (targetCellsMap_square e) (op ⦋1⦌))).trans ?_
  exact (HoArrow.map_map _ _ _).symm.trans (congrArg (fun t ↦ HoArrow.map _ t)
    (labelArrow_appendObj_map φ _ _ hu hv P))

include e in
/-- Along a square of maps of targets a cell over a label is the image of that of its image. -/
theorem exists_map_eq_of_square {Ψ : hoCat ((E.obj oneLabel).homSpace x' y') ⥤ (a' ⟶ b')}
    (hΨ : ∀ {q r} (P : (((E.obj oneLabel).homSpace x' y').homSpace q r).Obj),
      cellArrowOf hM (Ψ.map (hoCat.homMk P)) =
        (labelArrow E (appendObj ⦋0⦌ _ P)).map ((targetCellsMap H).app (op ⦋1⦌)))
    (ef : (targetHom G ha hb).obj f = Ψ.obj (hoCat.mk u₀))
    (eg : (targetHom G ha hb).obj g = Ψ.obj (hoCat.mk v₀))
    {P : (((E'.obj oneLabel).homSpace x y).homSpace u v).Obj} {p : f ⟶ g}
    (hp : cellArrowOf hM' p =
      (labelArrow E' (appendObj ⦋0⦌ _ P)).map ((targetCellsMap F).app (op ⦋1⦌))) :
    ∃ P₀ : (((E.obj oneLabel).homSpace x' y').homSpace u₀ v₀).Obj,
      P₀ = objMap (homSpaceMapOfEq (homSpaceMapOfEq (φ.app oneLabel) hx hy) hu hv) P ∧
      (targetHom G ha hb).map p = eqToHom ef ≫ Ψ.map (hoCat.homMk P₀) ≫ eqToHom eg.symm :=
  ⟨_, rfl, (conj_eqToHom_iff_heq _ _ ef eg).2 (heq_of_cellArrowOf_eq hM _ _ ef eg
    ((cellArrowOf_targetHom_square φ e ha hb hu hv P hp).trans (hΨ _).symm))⟩

end Square

variable {S K : SSet.{0}} (r : K ⟶ S) (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- Families of values of a target restricted along a map of parameters. -/
abbrev powerTargetPre : (powerTarget S).obj D ⟶ (powerTarget K).obj D :=
  Functor.whiskerLeft D ((Functor.whiskeringRight _ _ _).map (pre r))

/-- The map to powers of models is natural in the parameters. -/
theorem truncationPowerUnit_pre :
    truncationPowerUnit S D ≫ Functor.curry.map
        (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre r)) =
      Functor.whiskerRight (powerTargetPre r D) (truncation 2 1) ≫ truncationPowerUnit K D :=
  NatTrans.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦ (pre r).naturality _))

end FusionFieldTheory.Extension
