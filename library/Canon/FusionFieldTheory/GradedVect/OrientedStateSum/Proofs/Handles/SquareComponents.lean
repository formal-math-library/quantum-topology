/-
The components of the squares under cells of the pinned space.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.EdgeClasses
import Canon.FusionFieldTheory.Framed.Proofs.Labels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ConjugateEdges
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.PartModel

/-!
# The components of the squares under cells

A cell of the pinned space of a bisimplicial space `Y` lies over a square of `Y`, whose path
component only depends on the cell. When the rows are complete, invertible cells composed on
either side do not change it, and neither does composition with an edge in the component of an
idle one: such an edge is invertible, and composition with it is a triangle with an idle side in
the column of squares. Maps of spaces carry the component along.

## Main definitions and results

* `FusionFieldTheory.Handles.squareClass`: the component of the square under a cell.
* `FusionFieldTheory.Handles.cellClass_whiskerLeft`, `cellClass_whiskerRight`: composition
  with invertible 1-morphisms.
* `FusionFieldTheory.Handles.cellClass_toModelReading_two`: **the square of a label**.
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open HigherCat.Bridge (mapPoint pinnedι pinned pinnedMap levelPoint levelMap IsPinned)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

section Classes

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{0})}

/-- The component of the square under a cell between pinned edges. -/
def squareClass {hW : IsPinned (pinned Y)} {f g : levelPoint (pinned Y) 1} (φ : hW.Cell f g) :
    SSet.π₀ ((Y _⦋1⦌) _⦋1⦌) :=
  ((HoPoint.arrow φ).map ((pinnedι Y).app (op ⦋1⦌))).edgeClass

variable {hW : IsPinned (pinned Y)} {f g : levelPoint (pinned Y) 1}

/-- The component under a cell with the arrow of a square is that of the image of the square. -/
theorem squareClass_of_arrow_eq (φ : hW.Cell f g) (s : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hs : HoPoint.arrow φ = HoArrow.ofEdge s) :
    squareClass φ = SSet.π₀.mk (imageAt (pinnedι Y) s) := by
  rw [squareClass, hs, HoArrow.map_ofEdge, HoArrow.edgeClass_ofEdge]

variable (hc : ∀ m, IsCompleteSegalSpace (Y.obj m))

include hc in
/-- Invertible cells composed on the left do not change the component. -/
theorem squareClass_comp_left {h : levelPoint (pinned Y) 1} (φ : hW.Cell f g) [IsIso φ]
    (ψ : hW.Cell g h) : squareClass (show hW.Cell f h from φ ≫ ψ) = squareClass ψ := by
  let G := HoPoint.map (hZ := hW.segal 1) (hZ' := (hc (op ⦋1⦌)).1) ((pinnedι Y).app (op ⦋1⦌))
  refine (congrArg HoArrow.edgeClass (HoPoint.arrow_map (hZ' := (hc (op ⦋1⦌)).1) _ _)).symm.trans
    (Eq.trans ?_ (congrArg HoArrow.edgeClass (HoPoint.arrow_map (hZ' := (hc (op ⦋1⦌)).1) _ ψ)))
  exact (congrArg (fun t => (HoPoint.arrow t).edgeClass) (G.map_comp φ ψ)).trans
    (edgeClass_comp_left (hc (op ⦋1⦌)) (G.map φ) (G.map ψ))

include hc in
/-- Invertible cells composed on the right do not change the component. -/
theorem squareClass_comp_right {h : levelPoint (pinned Y) 1} (φ : hW.Cell f g)
    (ψ : hW.Cell g h) [IsIso ψ] : squareClass (show hW.Cell f h from φ ≫ ψ) = squareClass φ := by
  let G := HoPoint.map (hZ := hW.segal 1) (hZ' := (hc (op ⦋1⦌)).1) ((pinnedι Y).app (op ⦋1⦌))
  refine (congrArg HoArrow.edgeClass (HoPoint.arrow_map (hZ' := (hc (op ⦋1⦌)).1) _ _)).symm.trans
    (Eq.trans ?_ (congrArg HoArrow.edgeClass (HoPoint.arrow_map (hZ' := (hc (op ⦋1⦌)).1) _ φ)))
  exact (congrArg (fun t => (HoPoint.arrow t).edgeClass) (G.map_comp φ ψ)).trans
    (edgeClass_comp_right (hc (op ⦋1⦌)) (G.map φ) (G.map ψ))

variable (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- The square under a face of a cell is the face of one under the cell. -/
theorem squareClass_face {a : ℕ} {x y : levelPoint (pinned Y) a} (θ : ⦋1⦌ ⟶ ⦋a⦌)
    {x' y' : levelPoint (pinned Y) 1} (hx : levelMap θ x = x') (hy : levelMap θ y = y')
    (w : hW.Cell x y) :
    squareClass (hW.face θ hx hy w) = SSet.mapπ₀ ((Y.map θ.op).app (op ⦋1⦌))
      ((HoPoint.arrow w).map ((pinnedι Y).app (op ⦋a⦌))).edgeClass := by
  rw [squareClass, hW.arrow_face, ← edgeClass_map, HoArrow.map_map, HoArrow.map_map]
  exact congrArg (fun t => ((HoPoint.arrow w).map t).edgeClass) ((pinnedι Y).naturality θ.op)

include hc in
/-- An invertible cell over an edge in the component of an idle one lies over a square in the
component of an idle one. -/
theorem exists_squareClass_eq_idle {i i' : levelPoint (pinned Y) 1} (α : hW.Cell i i') [IsIso α]
    {x : levelPoint Y 0}
    (hi : SSet.π₀.mk (mapPoint (pinnedι Y) i) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x)) :
    ∃ z : ((Y _⦋0⦌) _⦋1⦌) _⦋0⦌, squareClass α = SSet.π₀.mk
      (((Y.map (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋1⦌)).app (op ⦋0⦌) z) := by
  let G := HoPoint.map (hZ := hW.segal 1) (hZ' := (hc (op ⦋1⦌)).1) ((pinnedι Y).app (op ⦋1⦌))
  refine ⟨((Y _⦋0⦌).σ 0).app (op ⦋0⦌) x, ?_⟩
  refine (congrArg HoArrow.edgeClass (HoPoint.arrow_map (hZ' := (hc (op ⦋1⦌)).1) _ α)).symm.trans
    ?_
  have e : (HoPoint.arrow (G.map α ≫ inv (G.map α))).edgeClass =
      (HoPoint.arrow (G.map α)).edgeClass := edgeClass_comp_right (hc (op ⦋1⦌)) _ _
  rw [IsIso.hom_inv_id, HoPoint.arrow_id, HoArrow.id_eq_ofEdge, HoArrow.edgeClass_ofEdge] at e
  refine e.symm.trans ?_
  have h := congrArg (SSet.mapπ₀ ((Y _⦋1⦌).σ 0)) hi
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  refine h.trans (congrArg SSet.π₀.mk ?_)
  exact (congrArg (fun k : (Y _⦋0⦌) _⦋0⦌ ⟶ (Y _⦋1⦌) _⦋1⦌ => k.app (op ⦋0⦌) x)
    ((Y.map (SimplexCategory.σ (0 : Fin 1)).op).naturality (SimplexCategory.σ (0 : Fin 1)).op)).symm

include hc hcols in
/-- The long side of a cell over a triangle lies over the square of the second side, when the
first side is invertible over an edge in the component of an idle one. -/
theorem squareClass_long_of_first {s t : levelPoint (pinned Y) 2}
    {x₂ y₂ x₁ y₁ x₀ y₀ : levelPoint (pinned Y) 1}
    (hs₂ : levelMap (SimplexCategory.δ (2 : Fin 3)) s = x₂)
    (ht₂ : levelMap (SimplexCategory.δ (2 : Fin 3)) t = y₂)
    (hs₁ : levelMap (SimplexCategory.δ (1 : Fin 3)) s = x₁)
    (ht₁ : levelMap (SimplexCategory.δ (1 : Fin 3)) t = y₁)
    (hs₀ : levelMap (SimplexCategory.δ (0 : Fin 3)) s = x₀)
    (ht₀ : levelMap (SimplexCategory.δ (0 : Fin 3)) t = y₀) (w : hW.Cell s t)
    [IsIso (hW.face _ hs₂ ht₂ w)] {x : levelPoint Y 0}
    (hx : SSet.π₀.mk (mapPoint (pinnedι Y) x₂) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x)) :
    squareClass (hW.face _ hs₁ ht₁ w) = squareClass (hW.face _ hs₀ ht₀ w) := by
  obtain ⟨z, hz⟩ := exists_squareClass_eq_idle hc (hW.face _ hs₂ ht₂ w) hx
  rw [squareClass_face] at hz
  rw [squareClass_face, squareClass_face]
  revert hz
  obtain ⟨T, hT⟩ := SSet.π₀.mk_surjective
    ((HoPoint.arrow w).map ((pinnedι Y).app (op ⦋2⦌))).edgeClass
  rw [← hT, SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact fun hz => π₀_δ_one_eq_δ_zero (hcols (op ⦋1⦌)) T hz

include hc hcols in
/-- The long side of a cell over a triangle lies over the square of the first side, when the
second side is invertible over an edge in the component of an idle one. -/
theorem squareClass_long_of_second {s t : levelPoint (pinned Y) 2}
    {x₂ y₂ x₁ y₁ x₀ y₀ : levelPoint (pinned Y) 1}
    (hs₂ : levelMap (SimplexCategory.δ (2 : Fin 3)) s = x₂)
    (ht₂ : levelMap (SimplexCategory.δ (2 : Fin 3)) t = y₂)
    (hs₁ : levelMap (SimplexCategory.δ (1 : Fin 3)) s = x₁)
    (ht₁ : levelMap (SimplexCategory.δ (1 : Fin 3)) t = y₁)
    (hs₀ : levelMap (SimplexCategory.δ (0 : Fin 3)) s = x₀)
    (ht₀ : levelMap (SimplexCategory.δ (0 : Fin 3)) t = y₀) (w : hW.Cell s t)
    [IsIso (hW.face _ hs₀ ht₀ w)] {x : levelPoint Y 0}
    (hx : SSet.π₀.mk (mapPoint (pinnedι Y) x₀) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x)) :
    squareClass (hW.face _ hs₁ ht₁ w) = squareClass (hW.face _ hs₂ ht₂ w) := by
  obtain ⟨z, hz⟩ := exists_squareClass_eq_idle hc (hW.face _ hs₀ ht₀ w) hx
  rw [squareClass_face] at hz
  rw [squareClass_face, squareClass_face]
  revert hz
  obtain ⟨T, hT⟩ := SSet.π₀.mk_surjective
    ((HoPoint.arrow w).map ((pinnedι Y).app (op ⦋2⦌))).edgeClass
  rw [← hT, SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact fun hz => π₀_δ_one_eq_δ_two (hcols (op ⦋1⦌)) T hz

end Classes

section Bicategory

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {hC' : IsSymmetricMonoidalComplete C'} {m : SegalGamma}

/-- The component of the square under a 2-morphism of the bicategory of a label. -/
abbrev cellClass {a b : LabelBicat hC m} {f g : a ⟶ b} (φ : f ⟶ g) :
    SSet.π₀ ((((C.obj m).cells 1) _⦋1⦌) _⦋1⦌) :=
  squareClass (hW := (isMarked_label hC m).isPinned) (f := f.edge) (g := g.edge) φ

/-- The edge of an invertible 1-morphism lies over one in the component of an idle one. -/
theorem exists_π₀_pinnedι_eq_idle {a b : LabelBicat hC m} {f : a ⟶ b} (hf : IsInvertible f) :
    ∃ x : levelPoint ((C.obj m).cells 1) 0, SSet.π₀.mk (mapPoint (pinnedι _) f.edge) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x) := by
  refine ⟨mapPoint (pinnedι _) (basePoint b), ?_⟩
  refine ((Colour.π₀_pinnedι_eq_of_iso (ρ_ f).symm).trans
    (Colour.π₀_pinnedι_comp_left hf (𝟙 b))).trans (congrArg SSet.π₀.mk ?_)
  refine (edgeOf_map (pinnedι ((C.obj m).cells 1)) (basePoint b) 0 0).symm.trans
    ?_
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => levelMap θ _) (Subsingleton.elim _ _)

variable {a b c : LabelBicat hC m}

/-- Isomorphisms composed on the left do not change the component. -/
theorem cellClass_iso_comp {f g h : a ⟶ b} (i : f ≅ g) (φ : g ⟶ h) :
    cellClass (i.hom ≫ φ) = cellClass φ :=
  haveI : IsIso (C := HoPoint ((isMarked_label hC m).isPinned.segal 1)) (X := MarkedArr.point f)
      (Y := MarkedArr.point g) i.hom := ⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩
  squareClass_comp_left (CobordismLow.DimensionTwo.DualPart.isCompleteSegalSpace_cells_row hC m)
    (hW := (isMarked_label hC m).isPinned) i.hom φ

/-- Isomorphisms composed on the right do not change the component. -/
theorem cellClass_comp_iso {f g h : a ⟶ b} (φ : f ⟶ g) (i : g ≅ h) :
    cellClass (φ ≫ i.hom) = cellClass φ :=
  haveI : IsIso (C := HoPoint ((isMarked_label hC m).isPinned.segal 1)) (X := MarkedArr.point g)
      (Y := MarkedArr.point h) i.hom := ⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩
  squareClass_comp_right (CobordismLow.DimensionTwo.DualPart.isCompleteSegalSpace_cells_row hC m)
    (hW := (isMarked_label hC m).isPinned) φ i.hom

/-- An invertible 1-morphism composed on the left does not change the component. -/
theorem cellClass_whiskerLeft {i : a ⟶ b} (hi : IsInvertible i) {g g' : b ⟶ c} (φ : g ⟶ g') :
    cellClass (Bicategory.whiskerLeft i φ) = cellClass φ := by
  obtain ⟨x, hx⟩ := exists_π₀_pinnedι_eq_idle hi
  let h := isMarked_label hC m
  let hc := CobordismLow.DimensionTwo.DualPart.isCompleteSegalSpace_cells_row hC m
  let α := (fillerFirst i g).hom ≫ 𝟙 _ ≫ (fillerFirst i g').inv
  let β := (fillerSecond i g).hom ≫ φ ≫ (fillerSecond i g').inv
  obtain ⟨w, hw₂, hw₀⟩ := (h.isPinned.existsUnique_two
    (IsPinned.levelMap_δ_two (filler i g) 0 1 2)
    (IsPinned.levelMap_δ_zero (filler i g) (by decide : (0 : Fin 3) ≤ 1)
      (by decide : (1 : Fin 3) ≤ 2))
    (IsPinned.levelMap_δ_two (filler i g') 0 1 2)
    (IsPinned.levelMap_δ_zero (filler i g') (by decide : (0 : Fin 3) ≤ 1)
      (by decide : (1 : Fin 3) ≤ 2)) α β).exists
  have e : Bicategory.whiskerLeft i φ = h.isPinned.face _
      (IsPinned.levelMap_δ_one (filler i g) (by decide : (0 : Fin 3) ≤ 1)
        (by decide : (1 : Fin 3) ≤ 2))
      (IsPinned.levelMap_δ_one (filler i g') (by decide : (0 : Fin 3) ≤ 1)
        (by decide : (1 : Fin 3) ≤ 2)) w :=
    paste_eq_face h.isPinned (hij := (by decide : (0 : Fin 3) ≤ 1))
      (hjk := (by decide : (1 : Fin 3) ≤ 2)) (hij' := (by decide : (0 : Fin 3) ≤ 1))
      (hjk' := (by decide : (1 : Fin 3) ≤ 2)) w (hw₂.trans (Category.assoc _ _ _).symm)
      (hw₀.trans (Category.assoc _ _ _).symm)
  have : IsIso α := inferInstance
  have : IsIso (h.isPinned.face _ _ _ w) := hw₂ ▸ ‹IsIso α›
  refine (congrArg (squareClass (hW := h.isPinned)) e).trans
    ((squareClass_long_of_first hc (isSegalSpace_cells_column hC m)
      (IsPinned.levelMap_δ_two (filler i g) 0 1 2) (IsPinned.levelMap_δ_two (filler i g') 0 1 2)
      _ _ (IsPinned.levelMap_δ_zero (filler i g) (by decide : (0 : Fin 3) ≤ 1)
        (by decide : (1 : Fin 3) ≤ 2))
      (IsPinned.levelMap_δ_zero (filler i g') (by decide : (0 : Fin 3) ≤ 1)
        (by decide : (1 : Fin 3) ≤ 2)) w (x := x)
      ((π₀_mapPoint_eq_of_iso (isSegalSpace_cells_row hC m) (isSegalSpace_cells_column hC m)
        (hc (op ⦋1⦌)) (fillerFirst i g)).trans hx)).trans ?_)
  rw [hw₀]
  exact (squareClass_comp_left hc _ _).trans (squareClass_comp_right hc φ _)

/-- An invertible 1-morphism composed on the right does not change the component. -/
theorem cellClass_whiskerRight {f f' : a ⟶ b} (φ : f ⟶ f') {j : b ⟶ c} (hj : IsInvertible j) :
    cellClass (Bicategory.whiskerRight φ j) = cellClass φ := by
  obtain ⟨x, hx⟩ := exists_π₀_pinnedι_eq_idle hj
  let h := isMarked_label hC m
  let hc := CobordismLow.DimensionTwo.DualPart.isCompleteSegalSpace_cells_row hC m
  let α := (fillerFirst f j).hom ≫ φ ≫ (fillerFirst f' j).inv
  let β := (fillerSecond f j).hom ≫ 𝟙 _ ≫ (fillerSecond f' j).inv
  obtain ⟨w, hw₂, hw₀⟩ := (h.isPinned.existsUnique_two
    (IsPinned.levelMap_δ_two (filler f j) 0 1 2)
    (IsPinned.levelMap_δ_zero (filler f j) (by decide : (0 : Fin 3) ≤ 1)
      (by decide : (1 : Fin 3) ≤ 2))
    (IsPinned.levelMap_δ_two (filler f' j) 0 1 2)
    (IsPinned.levelMap_δ_zero (filler f' j) (by decide : (0 : Fin 3) ≤ 1)
      (by decide : (1 : Fin 3) ≤ 2)) α β).exists
  have e : Bicategory.whiskerRight φ j = h.isPinned.face _
      (IsPinned.levelMap_δ_one (filler f j) (by decide : (0 : Fin 3) ≤ 1)
        (by decide : (1 : Fin 3) ≤ 2))
      (IsPinned.levelMap_δ_one (filler f' j) (by decide : (0 : Fin 3) ≤ 1)
        (by decide : (1 : Fin 3) ≤ 2)) w :=
    paste_eq_face h.isPinned (hij := (by decide : (0 : Fin 3) ≤ 1))
      (hjk := (by decide : (1 : Fin 3) ≤ 2)) (hij' := (by decide : (0 : Fin 3) ≤ 1))
      (hjk' := (by decide : (1 : Fin 3) ≤ 2)) w (hw₂.trans (Category.assoc _ _ _).symm)
      (hw₀.trans (Category.assoc _ _ _).symm)
  have : IsIso β := inferInstance
  have : IsIso (h.isPinned.face _ _ _ w) := hw₀ ▸ ‹IsIso β›
  refine (congrArg (squareClass (hW := h.isPinned)) e).trans
    ((squareClass_long_of_second hc (isSegalSpace_cells_column hC m)
      (IsPinned.levelMap_δ_two (filler f j) 0 1 2) (IsPinned.levelMap_δ_two (filler f' j) 0 1 2)
      _ _ (IsPinned.levelMap_δ_zero (filler f j) (by decide : (0 : Fin 3) ≤ 1)
        (by decide : (1 : Fin 3) ≤ 2))
      (IsPinned.levelMap_δ_zero (filler f' j) (by decide : (0 : Fin 3) ≤ 1)
        (by decide : (1 : Fin 3) ≤ 2)) w (x := x)
      ((π₀_mapPoint_eq_of_iso (isSegalSpace_cells_row hC m) (isSegalSpace_cells_column hC m)
        (hc (op ⦋1⦌)) (fillerSecond f j)).trans hx)).trans ?_)
  rw [hw₂]
  exact (squareClass_comp_left hc _ _).trans (squareClass_comp_right hc φ _)

/-- A map of targets carries the component along. -/
theorem cellClass_targetMap (F : C ⟶ C') {f g : a ⟶ b} (φ : f ⟶ g) :
    cellClass ((Extension.targetMap hC hC' F m).map₂ φ) =
      SSet.mapπ₀ (((Bridge.cellsMap 1 (F.app m)).app (op ⦋1⦌)).app (op ⦋1⦌)) (cellClass φ) := by
  refine (congrArg (fun u => (HoArrow.map ((pinnedι _).app (op ⦋1⦌)) u).edgeClass)
    (IsPinned.arrow_mapCell (isMarked_label hC m).isPinned (isMarked_label hC' m).isPinned
      (pinnedMap (Bridge.cellsMap 1 (F.app m))) (hx := rfl) (hy := rfl) φ)).trans ?_
  rw [cellClass, squareClass, ← edgeClass_map, HoArrow.map_map, HoArrow.map_map]
  exact congrArg (fun t => ((HoPoint.arrow (p := MarkedArr.point f) (q := MarkedArr.point g) φ).map
    t).edgeClass) (congrArg (fun t => t.app (op ⦋1⦌))
      (Bridge.pinnedMap_comp_pinnedι (Bridge.cellsMap 1 (F.app m))))

end Bicategory

section Labels

open CobordismLow.Local (model)
open TensorCat.TCPresentation (doubleArrowMap)

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TensorCat.TCPresentation k A) {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}

/-- The pinned edge class of the class of a bimodule functor lies over its label. -/
theorem edgeClass_pinnedι_twoClass {C D : TensorCat.FinTensorCat.{0, 0, 1} k}
    {M N : TensorCat.FinBimodCat k C D} (f : M ⟶ N) :
    ((HoPoint.arrow ((arrFunctor P.complete (P.obj C) (P.obj D)).map (twoClass P f))).map
        ((pinnedι ((A.obj (1 : ℕ)).cells 1)).app (op ⦋1⦌))).edgeClass =
      SSet.π₀.mk (((A.obj (1 : ℕ)).map (Bridge.cellPlaceInv (n := 1) ⦋1⦌ ⦋1⦌).op).app (op ⦋0⦌)
        (objMap (doubleArrowMap _ (P.one M) (P.one N)) (P.two f))) := by
  let X := A.obj (1 : ℕ)
  let H := TensorCat.oneHom X (P.obj C) (P.obj D)
  have h₁ : HoPoint.arrow ((arrFunctor P.complete (P.obj C) (P.obj D)).map (twoClass P f)) =
      (zeroArrow (P.two f)).map (pairPins X (P.obj C) (P.obj D)) :=
    (HoPoint.arrow_map _ _).trans (congrArg (HoArrow.map (pairPins X (P.obj C) (P.obj D)))
      (Dualizable.arrow_zeroFunctor_map_homMk _ _))
  rw [h₁, edgeClass_map, edgeClass_map]
  refine (congrArg (fun t => SSet.mapπ₀ _ (SSet.mapπ₀ _ t))
    (SSet.mapπ₀_mk (hoPullback.fst _ _) (P.two f))).trans ?_
  refine (congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ _)).trans ((SSet.mapπ₀_mk _ _).trans ?_)
  exact congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌)
    (objMap (TensorCat.TCPresentation.homSpaceArrow H (P.one M) (P.one N)) (P.two f)))
      (pinnedι_pairPins X (P.obj C) (P.obj D) (op ⦋1⦌)))

/-- **The square of a label.** A bimodule functor is read in the model over its label. -/
theorem cellClass_toModelReading_two
    (hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1))))
    {C D : TensorCat.FinTensorCat.{0, 0, 1} k} {M N : TensorCat.FinBimodCat k C D} (f : M ⟶ N) :
    cellClass ((toModelReading hN (labelReading P hA₂)).two f) =
      SSet.mapπ₀ (((Bridge.cellsMap 1 ((Extension.toModel (A ⋙ truncation 2 1)).app oneLabel)).app
          (op ⦋1⦌)).app (op ⦋1⦌))
        (SSet.mapπ₀ (((truncationCells (A.obj (1 : ℕ))).hom.app (op ⦋1⦌)).app (op ⦋1⦌))
          (SSet.π₀.mk (((A.obj (1 : ℕ)).map (Bridge.cellPlaceInv (n := 1) ⦋1⦌ ⦋1⦌).op).app (op ⦋0⦌)
            (objMap (doubleArrowMap (A.obj (1 : ℕ)) (P.one M) (P.one N)) (P.two f))))) := by
  refine (cellClass_targetMap (hC := hA₂) (hC' := hN) (Extension.toModel _) _).trans
    (congrArg _ ?_)
  refine (congrArg (fun u => (HoArrow.map ((pinnedι _).app (op ⦋1⦌)) u).edgeClass)
    (IsPinned.arrow_mapCell (isMarked_cells P.complete).isPinned
      (isMarked_label hA₂ oneLabel).isPinned
      (pinnedMap (truncationCells (A.obj (1 : ℕ))).hom) (hx := rfl) (hy := rfl)
      ((arrFunctor P.complete _ _).map (twoClass P f)))).trans ?_
  refine Eq.trans ?_ (congrArg (SSet.mapπ₀ _) (edgeClass_pinnedι_twoClass P f))
  rw [← edgeClass_map, HoArrow.map_map, HoArrow.map_map]
  exact congrArg (fun t => (HoArrow.map t (HoPoint.arrow
    ((arrFunctor P.complete _ _).map (twoClass P f)))).edgeClass)
    (congrArg (fun t => t.app (op ⦋1⦌))
      (Bridge.pinnedMap_comp_pinnedι (truncationCells (A.obj (1 : ℕ))).hom))

end Labels

end FusionFieldTheory.Handles
