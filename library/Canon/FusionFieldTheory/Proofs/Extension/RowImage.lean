/-
The images of rows with values under maps of labels, as arrows under the units.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowLabel
import Canon.FusionFieldTheory.Proofs.Extension.RowRepins
import Canon.FusionFieldTheory.Proofs.LaxCoslice.TensorBridge

/-!
# Images of rows under maps of labels

A map of labels carries the pins of a row to those of the image row, the boundaries to boundaries
and the arrow of the row to that of its image.

## Main results

* `FusionFieldTheory.Extension.markOf_labelPin`, `imageAt_labelPin_eq`: images of pins.
* `FusionFieldTheory.Extension.IsBoundary.map_labelHom`: images of boundaries.
* `FusionFieldTheory.Extension.exists_pushRow`: **the image of the arrow of a row**.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex lineMap)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {m m' n : ℕ}
  (g : @Quiver.Hom SegalGamma _ m m')

/-- The cells of a theory of curves are natural in the labels. -/
theorem curveCells_label (a b : ℕ) :
    curveCells φ m a b ≫ M.map
        ((g, 𝟙 _) : Local.Index.mk m (DimensionTwo.DualPart.cellIndex a b) ⟶
          Local.Index.mk m' (DimensionTwo.DualPart.cellIndex a b)) =
      F.map (labelLine g ⦋a⦌) ≫ curveCells φ m' a b := by
  rw [Category.assoc, ← φ.naturality]
  show F.map (lineCell m a b) ≫ F.map _ ≫ φ.app _ = _
  rw [← Category.assoc, ← F.map_comp, ← Category.assoc, ← F.map_comp]
  refine congrArg (F.map · ≫ _) (Prod.ext ((Category.id_comp g).trans (Category.comp_id g).symm)
    (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
  fin_cases i
  rfl

/-- The image of a pinned cell over a curve lies over the image curve. -/
theorem imageAt_labelPin_eq {K : levelPoint (pinned (labelCells M m)) n}
    {κ : (F.obj (lineIndex m ⦋n⦌)) _⦋0⦌}
    (hK : mapPoint (pinnedι _) K = (curveCells φ m n 0).app (op ⦋0⦌) κ) :
    mapPoint (pinnedι _) (labelPin g K) =
      (curveCells φ m' n 0).app (op ⦋0⦌) (labelCut g κ) :=
  (imageAt_labelPin g K).trans ((congrArg (imageAt _) hK).trans
    (congrArg (fun t : F.obj (lineIndex m ⦋n⦌) ⟶ _ ↦ t.app (op ⦋0⦌) κ) (curveCells_label g n 0)))

/-- The mark of the image of a pin is the image of its mark. -/
theorem markOf_labelPin {a : LabelBicat hM m} {a' : LabelBicat hM m'}
    (ha : (labelMap hM g).obj a = a') {x : levelPoint (pinned (labelCells M m)) 0}
    (hx : markOf (pinnedMark _) x = a.mark) :
    markOf (pinnedMark _) (labelPin g x) = a'.mark := by
  subst ha
  exact ((labelMarkMap hM g).markOf_mapPoint x).trans (congrArg (labelMarkMap hM g).marks hx)

variable {e a b : LabelBicat hM m} {e' a' b' : LabelBicat hM m'}

/-- The ends of the image of an edge are the images of its ends. -/
theorem ends_labelHom (ha : (labelMap hM g).obj a = a') (hb : (labelMap hM g).obj b = b')
    (R : a ⟶ b) : ((labelHom hM g ha hb).obj R).edge = labelPin g R.edge ∧
      startOf ((labelHom hM g ha hb).obj R).edge = labelPin g (startOf R.edge) ∧
      endOf ((labelHom hM g ha hb).obj R).edge = labelPin g (endOf R.edge) := by
  have h : ((labelHom hM g ha hb).obj R).edge = labelPin g R.edge := edge_labelHom hM g ha hb R
  exact ⟨h, (congrArg startOf h).trans (levelMap_mapPoint _ _ _),
    (congrArg endOf h).trans (levelMap_mapPoint _ _ _)⟩

variable {u : levelPoint (pinned (labelCells M m)) 0}
  {u' : levelPoint (pinned (labelCells M m')) 0} (hu : labelPin g u = u')
include hu

/-- Maps of labels carry boundaries to boundaries. -/
theorem IsBoundary.map_labelHom (he : (labelMap hM g).obj e = e')
    (ha : (labelMap hM g).obj a = a') {κ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌}
    {x : levelPoint (pinned (labelCells M m)) 0} {Fa : e ⟶ a}
    (h : IsBoundary W u κ x Fa.edge) :
    IsBoundary W u' (labelCut g κ) (labelPin g x) ((labelHom hM g he ha).obj Fa).edge := by
  rw [(ends_labelHom g he ha Fa).1, ← hu]
  exact h.map_label g

variable {U : ∀ m : SegalGamma, LabelBicat hM m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hM g).obj (U m) = U m')

/-- **The image of the arrow of a row** is the arrow of the image row. -/
theorem exists_pushRow {x y : LabelBicat hM m} {Fx : U m ⟶ x} {Fy : U m ⟶ y} {R : x ⟶ y}
    (hx : (labelMap hM g).obj x = a') (hy : (labelMap hM g).obj y = b')
    {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌}
    (hR : mapPoint (pinnedι _) R.edge = (curveCells φ m 1 0).app (op ⦋0⦌) κ)
    {V : Fx ≫ R ⟶ Fy} (hV : IsRowValue W u κ V) :
    ∃ V' : (labelHom hM g (hU g) hx).obj Fx ≫ (labelHom hM g hx hy).obj R ⟶
        (labelHom hM g (hU g) hy).obj Fy,
      mapPoint (pinnedι _) ((labelHom hM g hx hy).obj R).edge =
          (curveCells φ m' 1 0).app (op ⦋0⦌) (labelCut g κ) ∧
      IsRowValue W u' (labelCut g κ) V' ∧
      (UnderUnits.push hU g).map
          (BicatCoslice.homMk (X := (⟨x, Fx⟩ : BicatCoslice (U m))) (Y := ⟨y, Fy⟩) R V) =
        eqToHom (UnderUnits.push_obj_mk hU g hx Fx) ≫
          BicatCoslice.homMk (X := (⟨a', _⟩ : BicatCoslice (U m'))) (Y := ⟨b', _⟩)
            ((labelHom hM g hx hy).obj R) V' ≫
          eqToHom (UnderUnits.push_obj_mk hU g hy Fy).symm := by
  refine ⟨_, ?_, hu ▸ hV.map_label g (hU g) hx hy, UnderUnits.push_map_mk hU g hx hy R V⟩
  rw [(ends_labelHom g hx hy R).1]
  exact imageAt_labelPin_eq g hR

end FusionFieldTheory.Extension
