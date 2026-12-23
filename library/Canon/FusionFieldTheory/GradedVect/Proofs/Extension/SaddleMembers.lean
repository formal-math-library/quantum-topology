/-
Pinned oriented bordisms over the members of the saddle passing a cusp.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ExchangeColumns
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedLabels
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SaddleComponents
import Canon.FusionFieldTheory.Proofs.Extension.PinnedPoints

/-!
# Pinned members of the saddles

A theory on oriented bordisms reads the saddles as oriented at the positive sign. So pins over
the value at a labelled member of the saddles are pins of an oriented member, uniquely, and the
faces and images under maps of labels of these are pins over the faces and images of the member.

## Main definitions

* `FusionFieldTheory.Extension.saddleOriented`, `saddleReading`: the saddles oriented, and read.
* `FusionFieldTheory.Extension.IsSaddlePins`: pins over a member of the saddles.

## Main results

* `FusionFieldTheory.Extension.exists_isSaddlePins`, `IsSaddlePins.unique`: the pins.
* `FusionFieldTheory.Extension.IsSaddlePins.row`, `IsSaddlePins.face`, `IsSaddlePins.label`:
  **faces and images**.
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism HigherCat.Bridge
open HigherCat hiding cellIndex mapSpace
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (saddleSub birthSub_le saddleSub_le maximumSub_le)
open CobordismLow.Sites.Exchange (labelIndex firstIndex secondIndex)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.CircleValue (cellMap)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Extension

/-- A natural map commutes with the operators of an index. -/
private theorem app_map_eq {A B : Local.Diagram 2} (c : A ⟶ B) {d d' : Local.Index 2}
    {f f' : d ⟶ d'} (e : f = f') {n : ℕ} {x : (A.obj d) _⦋n⦌} {y : (B.obj d) _⦋n⦌}
    (hy : y = (c.app d).app (op ⦋n⦌) x) :
    (B.map f).app (op ⦋n⦌) y = (c.app d').app (op ⦋n⦌) ((A.map f').app (op ⦋n⦌) x) := by
  subst e hy
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (c.naturality f) (op ⦋n⦌)) x).symm

/-- The saddles, oriented by the positive sign. -/
abbrev saddleOriented : saddleSub.toDiagram ⟶ fieldBord (structureClassType 2 (Signs 2)) :=
  Local.Sub.homOfLE saddleSub_le ≫ birthOriented

variable {Z : Local.Diagram 2} (G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Z)

/-- An oriented theory on the saddles. -/
abbrev saddleReading : (mapSpace saddleSub.toDiagram Z) _⦋0⦌ :=
  (mapSpace.precomp (Local.Sub.homOfLE (saddleSub_le.trans (birthSub_le.trans maximumSub_le)))
    Z).app (op ⦋0⦌) (framedReading G)

variable {m a b n : ℕ}

/-- The value at a member of the saddles is that of the oriented member. -/
theorem saddleValue_saddleReading
    (x : (saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a b))) _⦋n⦌) :
    saddleValue (saddleReading G) x =
      (G.app _).app (op ⦋n⦌) ((saddleOriented.app _).app (op ⦋n⦌) x) := by
  rw [saddleValue, Generation.vertexApp, saddleReading, mapSpace.precomp_ofHom]
  rfl

variable {G} {φ : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ Z}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ φ)

/-- A pinned oriented member over a member of the saddles, with given pins. -/
def IsSaddlePins (k : ((pinned (labelCells Z m) _⦋a⦌) _⦋b⦌) _⦋n⦌)
    (x : (saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a b))) _⦋n⦌)
    (z : ((orientedMembers h m).Pins a b) _⦋n⦌) : Prop :=
  (pullback.fst _ _ : (orientedMembers h m).Pins a b ⟶ _).app (op ⦋n⦌) z = k ∧
    (pullback.snd _ _ : (orientedMembers h m).Pins a b ⟶ _).app (op ⦋n⦌) z =
      (saddleOriented.app _).app (op ⦋n⦌) x

/-- **Pins over the value at a member are pins of the member.** -/
theorem exists_isSaddlePins {k : ((pinned (labelCells Z m) _⦋a⦌) _⦋b⦌) _⦋n⦌}
    {x : (saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a b))) _⦋n⦌}
    (hk : imageAt (pinnedι _) k = saddleValue (saddleReading G) x) :
    ∃ z, IsSaddlePins h k x z :=
  (orientedMembers h m).exists_pinsAt (hk.trans (saddleValue_saddleReading G x))

variable {h}

/-- The pins of a member are determined. -/
theorem IsSaddlePins.unique {k : ((pinned (labelCells Z m) _⦋a⦌) _⦋b⦌) _⦋n⦌}
    {x x' : (saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a b))) _⦋n⦌}
    {z z' : ((orientedMembers h m).Pins a b) _⦋n⦌} (hz : IsSaddlePins h k x z)
    (hz' : IsSaddlePins h k x' z') (hx : x = x') : z = z' :=
  (orientedMembers h m).pins_ext (hz.1.trans hz'.1.symm) (hz.2.trans (hx ▸ hz'.2.symm))

/-- **Rows of pins are pins of rows.** -/
theorem IsSaddlePins.row {k : ((pinned (labelCells Z m) _⦋a⦌) _⦋b⦌) _⦋n⦌}
    {x : (saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a b))) _⦋n⦌}
    {z : ((orientedMembers h m).Pins a b) _⦋n⦌} (hz : IsSaddlePins h k x z) {b' : ℕ}
    (β : ⦋b'⦌ ⟶ ⦋b⦌) :
    IsSaddlePins h (rowAt β k) ((saddleSub.toDiagram.map (secondIndex m a β)).app (op ⦋n⦌) x)
      (((orientedMembers h m).pinMap (𝟙 ⦋a⦌) β).app (op ⦋n⦌) z) := by
  refine ⟨(RowMembers.fst_pinMap_app _ _ _ z).trans ?_,
    (RowMembers.snd_pinMap_app _ _ _ z).trans ?_⟩
  · rw [hz.1, faceAt_id]
  · refine app_map_eq saddleOriented (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))) hz.2
    fin_cases i <;> rfl

/-- **Faces of pins are pins of faces.** -/
theorem IsSaddlePins.face {k : ((pinned (labelCells Z m) _⦋a⦌) _⦋b⦌) _⦋n⦌}
    {x : (saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a b))) _⦋n⦌}
    {z : ((orientedMembers h m).Pins a b) _⦋n⦌} (hz : IsSaddlePins h k x z) {a' : ℕ}
    (α : ⦋a'⦌ ⟶ ⦋a⦌) :
    IsSaddlePins h (faceAt α k) ((saddleSub.toDiagram.map (firstIndex m α b)).app (op ⦋n⦌) x)
      (((orientedMembers h m).pinMap α (𝟙 ⦋b⦌)).app (op ⦋n⦌) z) := by
  refine ⟨(RowMembers.fst_pinMap_app _ _ _ z).trans ?_,
    (RowMembers.snd_pinMap_app _ _ _ z).trans ?_⟩
  · rw [hz.1]
    exact congrArg (fun t ↦ t.app (op ⦋n⦌) (faceAt α k))
      ((pinned (labelCells Z m) _⦋a'⦌).map_id (op ⦋b⦌))
  · refine app_map_eq saddleOriented (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))) hz.2
    fin_cases i <;> rfl

/-- **Images of pins are pins of images.** -/
theorem IsSaddlePins.label {k : ((pinned (labelCells Z m) _⦋a⦌) _⦋b⦌) _⦋n⦌}
    {x : (saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a b))) _⦋n⦌}
    {z : ((orientedMembers h m).Pins a b) _⦋n⦌} (hz : IsSaddlePins h k x z) {m' : ℕ}
    (g : @Quiver.Hom SegalGamma _ m m') :
    IsSaddlePins h (labelImage g k)
      ((saddleSub.toDiagram.map (labelIndex g (cellIndex a b))).app (op ⦋n⦌) x)
      (((orientedLabelMap g h).pins a b).app (op ⦋n⦌) z) := by
  refine ⟨(RowMembers.LabelMap.fst_pins_app _ z).trans (congrArg (labelPin g) hz.1),
    (RowMembers.LabelMap.snd_pins_app _ z).trans ?_⟩
  exact app_map_eq saddleOriented rfl hz.2

/-- The rows of pins over a member lie over the values of curves. -/
theorem IsSaddlePins.imageAt_eq {k : ((pinned (labelCells Z m) _⦋a⦌) _⦋0⦌) _⦋n⦌}
    {x : (saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a 0))) _⦋n⦌}
    {z : ((orientedMembers h m).Pins a 0) _⦋n⦌} (hz : IsSaddlePins h k x z) :
    imageAt (pinnedι _) k = (curveCells φ m a 0).app (op ⦋n⦌)
      (((orientedMembers h m).curve a).app (op ⦋n⦌) z) :=
  hz.1 ▸ (orientedMembers h m).imageAt_fst z

end FusionFieldTheory.Extension
