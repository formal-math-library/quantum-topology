/-
The curves of the oriented rows of the fold of an exchange are open curves with the lists of caps.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ExchangeElbow
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedCurves
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SaddleMembers
import Canon.FusionFieldTheory.Proofs.Extension.ListSnake
import Canon.FusionFieldTheory.Proofs.Extension.RowLabel
import Canon.FusionFieldTheory.Proofs.Extension.RowRestrict

/-!
# The curves of oriented elbows

Oriented by the positive sign, a saddle without critical points has as curve the slice of its
frames.  The fold alone on a level is an open curve whose lists are a cap, and its two ends, with
one label each, are open curves whose lists are the two points; so the curves of these oriented
rows are images of open framed curves with the lists of a cap, cut to the fold of its two points.

## Main results

* `FusionFieldTheory.Extension.rowCurves_saddleOriented`: curves of oriented saddles.
* `FusionFieldTheory.Extension.exists_openCurves_elbowRow`: **the curves of oriented elbows.**
-/

open CategoryTheory Simplicial Opposite HigherBord Canon.Bordism
open HigherCat hiding cellIndex
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (saddleSub)
open CobordismLow.DimensionOne (openBord openBordι openBordSub openFieldι framesFieldIso
  fst_framesFieldIso_inv HasNoCompactPiece toListBord)
open CobordismLow.DimensionOne.Lists (capFamily capPoints Name familyVertex map_familyVertex
  listsDiagram Family)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites.Exchange (labelIndex firstIndex)
open FusionFieldTheory.CircleValue (cellMap)
open CobordismLow.Slices (forgetLast colouredFrameType forgetOpen recolour curveSlice Directions
  elbowRow elbowEnds)
open FusionFieldTheory.Codiagonal (lineIndex)

noncomputable section

namespace FusionFieldTheory.Extension

/-- Open coloured curves, recoloured, forget to their open framed curves. -/
theorem forgetOpen_openBordι (X : Type) [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]
    (f : C(X, Y)) :
    (openFieldι (colouredFrameType X) ≫ recolour f) ≫ forgetColour Y =
      forgetOpen X ≫ openBordι ≫ framesFieldIso.hom := by
  have h : forgetOpen X ≫ openBordι = openFieldι (colouredFrameType X) ≫
      Opens.fieldBordMap (E := frameType 1 1) ⟨Prod.fst, continuous_fst⟩ (fun _ _ h ↦ h.1) ≫
        framesFieldIso.inv := by
    unfold CobordismLow.Slices.forgetOpen
    refine Local.Sub.lift_ι _ openBordSub ?_
    exact fun {_ _} y ↦ (congrArg HasNoCompactPiece (fst_framesFieldIso_inv _)).mpr y.2
  rw [reassoc_of% h]
  simp only [Iso.inv_hom_id, Category.comp_id]
  rfl

/-- An open framed curve is the slice read without its colour. -/
theorem forgetOpen_image {X : Type} [TopologicalSpace X] (f : C(X, Directions))
    {d : DimensionOne.Index}
    (c : ((DimensionOne.openFieldBord (colouredFrameType X)).obj d) _⦋0⦌)
    {y : ((fieldBord (colouredFrameType Directions)).obj d) _⦋0⦌}
    (e : y = ((openFieldι (colouredFrameType X) ≫ recolour f).app d).app (op ⦋0⦌) c) :
    ((openBordι ≫ framesFieldIso.hom).app d).app (op ⦋0⦌)
        (((forgetOpen X).app d).app (op ⦋0⦌) c) =
      ((forgetColour Directions).app d).app (op ⦋0⦌) y :=
  e ▸ (congrArg (fun t : DimensionOne.openFieldBord (colouredFrameType X) ⟶ _ ↦
    (t.app d).app (op ⦋0⦌) c) (forgetOpen_openBordι X f)).symm

/-- The line of cuts of a cell, backwards. -/
theorem inv_lineCell (m a b : ℕ) :
    inv (lineCell m a b) = ((𝟙 _, Quiver.Hom.op fun i ↦ match i with
      | 0 => (𝟙 ⦋a⦌ : _)) :
        forgetLast.obj (Local.Index.mk m (cellIndex a b)) ⟶ lineIndex m ⦋a⦌) := by
  refine IsIso.inv_eq_of_hom_inv_id (Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj
    (funext fun i ↦ ?_)))
  fin_cases i
  exact Category.id_comp (𝟙 ⦋a⦌)

/-- The curve of a saddle without critical points, oriented by the positive sign. -/
theorem rowCurves_saddleOriented {m a : ℕ}
    (x : (saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a 0))) _⦋0⦌)
    (hx : Generation.noCriticalSub.Mem x.1) :
    (rowCurves m a).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌) x) =
      ((forgetColour Directions).app _ ≫
          (fieldBord (frameType 1 1)).map (inv (lineCell m a 0))).app (op ⦋0⦌)
        ((curveSlice (Local.Index.mk m (cellIndex a 0))).app (op ⦋0⦌) ⟨x.1, hx⟩) :=
  rowCurves_oriented (L := op ⦋0⦌) ⟨x.1, hx⟩

/-- A vertex of curves, along the line of cuts of its cell. -/
abbrev cellRow {F : Local.Diagram 1} {m a : ℕ}
    (c : (F.obj (forgetLast.obj (Local.Index.mk m (cellIndex a 0)))) _⦋0⦌) :
    (F.obj (lineIndex m ⦋a⦌)) _⦋0⦌ :=
  (F.map (inv (lineCell m a 0))).app (op ⦋0⦌) c

/-- Lines of cuts backwards are natural. -/
theorem map_inv_lineCell {F : Local.Diagram 1} {m a m' a' : ℕ}
    {u : lineIndex m ⦋a⦌ ⟶ lineIndex m' ⦋a'⦌}
    {w : forgetLast.obj (Local.Index.mk m (cellIndex a 0)) ⟶
      forgetLast.obj (Local.Index.mk m' (cellIndex a' 0))}
    (h : lineCell m a 0 ≫ w = u ≫ lineCell m' a' 0)
    (c : (F.obj (forgetLast.obj (Local.Index.mk m (cellIndex a 0)))) _⦋0⦌) :
    (F.map u).app (op ⦋0⦌) ((F.map (inv (lineCell m a 0))).app (op ⦋0⦌) c) =
      (F.map (inv (lineCell m' a' 0))).app (op ⦋0⦌) ((F.map w).app (op ⦋0⦌) c) :=
  congrArg (fun t : F.obj _ ⟶ F.obj (lineIndex m' ⦋a'⦌) ↦ t.app (op ⦋0⦌) c)
    ((F.map_comp _ _).symm.trans ((congrArg F.map
      (by rw [IsIso.inv_comp_eq, ← Category.assoc, h, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id])).trans (F.map_comp _ _)))

/-- Images of curves are natural in the indices. -/
theorem imageCurve_map {F T : Local.Diagram 1} (t : F ⟶ T) {d d' : Local.Index 1} (u : d ⟶ d')
    (c : (F.obj d) _⦋0⦌) :
    imageCurve t ((F.map u).app (op ⦋0⦌) c) = (T.map u).app (op ⦋0⦌) (imageCurve t c) :=
  congrArg (fun s : F.obj d ⟶ T.obj d' ↦ s.app (op ⦋0⦌) c) (t.naturality u)

/-- Images of rows are rows of images. -/
theorem imageCurve_cellRow {F T : Local.Diagram 1} (t : F ⟶ T) {m a : ℕ}
    (c : (F.obj (forgetLast.obj (Local.Index.mk m (cellIndex a 0)))) _⦋0⦌) :
    imageCurve t (cellRow c) =
      (T.map (inv (lineCell m a 0))).app (op ⦋0⦌) ((t.app _).app (op ⦋0⦌) c) :=
  imageCurve_map t (inv (lineCell m a 0)) c

/-- A family at the levels of a cell, along its line of cuts. -/
theorem map_inv_lineCell_familyVertex {m a : ℕ} (X : Family m a) :
    (listsDiagram.map (inv (lineCell m a 0))).app (op ⦋0⦌) (familyVertex X) = listRow X := by
  let u : DimensionOne.Index.mk m a ⟶ DimensionOne.Index.mk m a :=
    (𝟙 _, Quiver.Hom.op fun i ↦ match i with
      | 0 => (𝟙 ⦋a⦌ : _))
  refine Eq.trans ?_ ((map_familyVertex u X).trans ((congrArg
    (fun φ ↦ familyVertex (X.pull φ OrderHom.id)) (DimensionOne.Lists.labelMap_id
      (m : SegalGamma))).trans (congrArg familyVertex X.pull_id)))
  rw [inv_lineCell]
  rfl

/-- **The curves of the oriented rows of the fold of an exchange**: they are images of an open
framed curve with the lists of a cap and of its two ends, and the source of the curve is the
fold of the ends. -/
theorem exists_openCurves_elbowRow {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v)
    (j i : Fin 2) :
    ∃ (g : Fin 3 → Option (Fin 2))
      (_ : g = ![some 0, some 1, none] ∨ g = ![some 1, some 0, none])
      (κc : (openBord.obj (lineIndex 1 ⦋1⦌)) _⦋0⦌)
      (κP : (openBord.obj (lineIndex 2 ⦋0⦌)) _⦋0⦌)
      (a b : Name) (hab : a ≠ b),
      cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κc = labelCut gammaFold κP ∧
        imageCurve toListBord κc = listRow (capFamily hab) ∧
        imageCurve toListBord κP = listRow (capPoints hab) ∧
        imageCurve (openBordι ≫ framesFieldIso.hom) κc =
          (rowCurves 1 1).app (op ⦋0⦌)
            ((saddleOriented.app _).app (op ⦋0⦌) (elbowRow hv j i)) ∧
        imageCurve (openBordι ≫ framesFieldIso.hom) κP =
          (rowCurves 2 0).app (op ⦋0⦌)
            ((saddleOriented.app _).app (op ⦋0⦌) (elbowEnds hv j i g)) := by
  obtain ⟨g, hg, h₁, h₂, f, c, c₂, a, b, hab, e₁, e₂, l₁, l₂, hcut⟩ :=
    CobordismLow.Slices.exists_openCurve_elbowRow hv j i
  refine ⟨g, hg, cellRow (((forgetOpen ℝ).app _).app (op ⦋0⦌) c),
    cellRow (((forgetOpen ℝ).app _).app (op ⦋0⦌) c₂), a, b, hab, ?_, ?_, ?_, ?_, ?_⟩
  · refine (map_inv_lineCell (lineCell_map _ (𝟙 ⦋0⦌)) _).trans
      (Eq.trans (congrArg _ ?_) (map_inv_lineCell (F := openBord)
        (w := forgetLast.map (labelIndex gammaFold (cellIndex 0 0))) (Prod.ext
          ((Category.id_comp _).trans (Category.comp_id _).symm)
          (Quiver.Hom.unop_inj (funext fun q ↦ by fin_cases q; rfl))) _).symm)
    have hf : cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌) =
        firstIndex 1 (SimplexCategory.δ (1 : Fin 2)) 0 :=
      Prod.ext rfl (Quiver.Hom.unop_inj (funext fun q ↦ by fin_cases q <;> decide))
    rw [hf]
    have n := fun {d d'} (u : d ⟶ d') (c) ↦ ConcreteCategory.congr_hom
      (NatTrans.congr_app ((forgetOpen ℝ).naturality u) (op ⦋0⦌)) c
    exact (n _ c).symm.trans
      ((congrArg (((forgetOpen ℝ).app _).app (op ⦋0⦌)) hcut).trans (n _ c₂))
  · exact (imageCurve_cellRow _ _).trans
      ((congrArg _ l₁).trans (map_inv_lineCell_familyVertex _))
  · exact (imageCurve_cellRow _ _).trans
      ((congrArg _ l₂).trans (map_inv_lineCell_familyVertex _))
  · exact (imageCurve_cellRow _ _).trans ((congrArg _ (forgetOpen_image f c e₁)).trans
      (rowCurves_saddleOriented _ h₁).symm)
  · exact (imageCurve_cellRow _ _).trans ((congrArg _ (forgetOpen_image f c₂ e₂)).trans
      (rowCurves_saddleOriented _ h₂).symm)

end FusionFieldTheory.Extension
