/-
Composable pairs of arrows of the undercategory from cells out of the unit.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.PairReading
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.RealisedParts

/-!
# Pairs of cells out of the unit

A cell out of the unit and a square of such cells at its second vertex give an edge with a square
in the décalage and an arrow of the total simplicial space with these sides, which is the
composite of the horizontal and the vertical arrow of the diagonal. Shifted, the edge and the
square are the cells themselves in the replacement.

## Main definitions

* `FusionFieldTheory.Codiagonal.cellsInto`: a map into cells in the uncurried functor.
* `FusionFieldTheory.Codiagonal.unitSpace`, `unitInto`: cells out of the unit in the décalage.

## Main results

* `FusionFieldTheory.Codiagonal.exists_coneEdge`: **the arrow with given sides.**
* `FusionFieldTheory.Codiagonal.shiftedValue_cone`: shifted, the sides are the cells.
* `FusionFieldTheory.Codiagonal.exists_conePair`: the input of `EdgePairs.π₀_mk_read_eq`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat hiding cellIndex
open HigherCat.Bridge
open CobordismLow
open CobordismLow.Local (Index IsTarget model vertexIndex)
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open FusionFieldTheory.CircleValue (cellMap shiftedCell shiftedValue decalageShift)

noncomputable section

namespace FusionFieldTheory.Codiagonal

open MarkedDecalage PinnedDecalage

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The uncurried functor on the maps of cells at one label. -/
theorem uncurry_map_cellMap (r : ℕ) {a b a' b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) :
    (Functor.uncurry.obj D).map (cellMap r θ θ') =
      ((((D.obj (r : SegalGamma)).cells 1).map θ.op).app (op ⦋b⦌) ≫
        (((D.obj (r : SegalGamma)).cells 1).obj (op ⦋a'⦌)).map θ'.op) := by
  refine Eq.trans ?_ (cells_map_entries (D.obj (r : SegalGamma)) θ θ').symm
  change (D.map (𝟙 _)).app _ ≫ _ = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
  refine (Category.id_comp _).trans (congrArg (D.obj (r : SegalGamma)).map
    (Quiver.Hom.unop_inj (entries_ext ?_ ?_)))
  · rfl
  · rfl

variable {T : SimplicialObject (SimplicialObject SSet.{0})} (r : ℕ)
  (ψ : T ⟶ (D.obj (r : SegalGamma)).cells 1)

/-- A level of a map into cells, into the uncurried functor. -/
def cellsInto (a b : ℕ) :
    (T.obj (op ⦋a⦌)).obj (op ⦋b⦌) ⟶ (Functor.uncurry.obj D).obj (Index.mk r (cellIndex a b)) :=
  (ψ.app (op ⦋a⦌)).app (op ⦋b⦌)

/-- The levels of a map into cells commute with the maps of cells. -/
theorem cellsInto_map {a b a' b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) :
    cellsInto r ψ a b ≫ (Functor.uncurry.obj D).map (cellMap r θ θ') =
      (T.map θ.op).app (op ⦋b⦌) ≫ (T.obj (op ⦋a'⦌)).map θ'.op ≫ cellsInto r ψ a' b' := by
  rw [uncurry_map_cellMap]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (congrArg (fun t ↦ t.app (op ⦋b⦌)) (ψ.naturality θ.op)).symm).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((ψ.app (op ⦋a'⦌)).naturality θ'.op).symm)

/-- A side, as a cell, is the level of the map before the unit. -/
theorem intoLevels_sideCell (a b : ℕ) :
    intoLevels D r ψ ⦋a⦌ ⦋b⦌ ≫ (model D).map (sideCell r a b) =
      cellsInto r ψ a b ≫
        (Canon.InjectiveReplacement.unit (Functor.uncurry.obj D)).app
          (Index.mk r (cellIndex a b)) := by
  let u := Canon.InjectiveReplacement.unit (Functor.uncurry.obj D)
  let X := D.obj (r : SegalGamma)
  refine (Category.assoc _ _ _).trans (congrArg ((ψ.app (op ⦋a⦌)).app (op ⦋b⦌) ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (u.naturality (sideCell r a b)).symm).trans ((Category.assoc _ _ _).symm.trans ?_))
  refine (congrArg (· ≫ u.app (Index.mk r (cellIndex a b))) ?_).trans (Category.id_comp _)
  change X.map _ ≫ (D.map (𝟙 _)).app _ ≫ X.map _ = 𝟙 _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, ← X.map_comp]
  refine (congrArg X.map ?_).trans (X.map_id _)
  refine Quiver.Hom.unop_inj (entries_ext ?_ ?_)
  · exact Category.id_comp (𝟙 ⦋a⦌)
  · exact Category.id_comp (𝟙 ⦋b⦌)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  (e : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌)

/-- The cells out of the unit. -/
abbrev unitSpace : SimplicialObject (SimplicialObject SSet.{0}) :=
  space (pinnedMark ((C.obj (r : SegalGamma)).cells 1)) (unitPoint C e r)

/-- The cells out of the unit, in the cells of the décalage. -/
abbrev unitInto : unitSpace r e ⟶ ((decalage C).obj (r : SegalGamma)).cells 1 :=
  toCone (unitPoint C e r) ≫ coneCells e r

/-- **The arrow with given sides.** It is the composite of the horizontal arrow of its edge and
the vertical one of its square. -/
theorem exists_coneEdge (t : ((unitSpace r e _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (x : ((unitSpace r e _⦋0⦌) _⦋1⦌) _⦋0⦌)
    (h : (((unitSpace r e).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌)).app (op ⦋0⦌) t =
      ((unitSpace r e _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) x) :
    ∃ (E : ((total (decalage C) r) _⦋1⦌) _⦋0⦌) (S : ((total (decalage C) r) _⦋2⦌) _⦋0⦌),
      (horEdge (decalage C) r).app (op ⦋0⦌) E = (coneLevels r e ⦋1⦌ ⦋0⦌).app (op ⦋0⦌) t ∧
      (verEdge (decalage C) r).app (op ⦋0⦌) E = ((coneVertical r e).app (op ⦋1⦌)).app (op ⦋0⦌) x ∧
      ((total (decalage C) r).δ (2 : Fin 3)).app (op ⦋0⦌) S =
        ((diagonalTotal C e r).app (op ⦋1⦌)).app (op ⦋0⦌)
          (((horizontalMap (unitSpace r e)).app (op ⦋1⦌)).app (op ⦋0⦌) t) ∧
      ((total (decalage C) r).δ (0 : Fin 3)).app (op ⦋0⦌) S =
        ((diagonalTotal C e r).app (op ⦋1⦌)).app (op ⦋0⦌)
          (((verticalMap (unitSpace r e)).app (op ⦋1⦌)).app (op ⦋0⦌) x) ∧
      ((total (decalage C) r).δ (1 : Fin 3)).app (op ⦋0⦌) S = E := by
  let ψ := unitInto r e
  let θ₁ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1
  let θ₀ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
  have hfst := intoLevels_map (decalage C) r ψ θ₁ (𝟙 ⦋0⦌)
  rw [op_id, CategoryTheory.Functor.map_id, Category.id_comp] at hfst
  have hsnd := intoLevels_map (decalage C) r ψ (𝟙 ⦋0⦌) θ₀
  rw [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at hsnd
  obtain ⟨E, hH, hV⟩ := exists_edge_of_sides (C := decalage C) (r := r)
    (H := (coneLevels r e ⦋1⦌ ⦋0⦌).app (op ⦋0⦌) t)
    (V := ((coneVertical r e).app (op ⦋1⦌)).app (op ⦋0⦌) x)
    ((EdgePairs.app_app_of_comp_eq hfst.symm t).trans
      ((congrArg ((intoLevels (decalage C) r ψ ⦋0⦌ ⦋0⦌).app (op ⦋0⦌)) h).trans
        (EdgePairs.app_app_of_comp_eq hsnd.symm x).symm))
  let E₁ := ((diagonalTotal C e r).app (op ⦋1⦌)).app (op ⦋0⦌)
    (((horizontalMap (unitSpace r e)).app (op ⦋1⦌)).app (op ⦋0⦌) t)
  have hE₁ : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (hb : IsBelow f g),
      (restrict (decalage C) r f g hb).app (op ⦋0⦌) E₁ =
        (levMap (decalage C) r f (g ≫ collapse ⦋1⦌)).app (op ⦋0⦌)
          ((coneLevels r e ⦋1⦌ ⦋0⦌).app (op ⦋0⦌) t) := fun f g hb ↦
    congrArg (fun p ↦ p.app (op ⦋0⦌) t) (horizontalMap_diagonalTotal r e f g hb)
  have hh₁ : (horEdge (decalage C) r).app (op ⦋0⦌) E₁ =
      (coneLevels r e ⦋1⦌ ⦋0⦌).app (op ⦋0⦌) t := by
    refine (hE₁ _ _ _).trans ?_
    rw [SimplexCategory.isTerminalZero.hom_ext
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ collapse ⦋1⦌) (𝟙 _), levMap, pairHom_id, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨S, h₂, h₀, h₁⟩ := exists_triangle_of_edge E E₁ (hH.trans hh₁.symm) (by
    refine (hE₁ _ _ _).trans (Eq.trans ?_ (congrArg _ hh₁.symm))
    rw [SimplexCategory.isTerminalZero.hom_ext (𝟙 ⦋1⦌ ≫ collapse ⦋1⦌)
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)])
  refine ⟨E, S, hH, hV, h₂, h₀.trans ?_, h₁⟩
  refine (congrArg (((verticalTotal (decalage C) r).app (op ⦋1⦌)).app (op ⦋0⦌)) hV).trans ?_
  exact congrArg (fun p ↦ (p.app (op ⦋1⦌)).app (op ⦋0⦌) x) (verticalMap_diagonalTotal r e).symm

/-- The cells of the cone, shifted, are their cells. -/
theorem coneCellsApp_decalageShift (a b : ℕ) :
    coneCellsApp e (r : SegalGamma) ⦋a⦌ ⦋b⦌ ≫
        (decalageShift C).app (Index.mk r (cellIndex a b)) =
      hoPullback.fst _ _ ≫ shiftCell C (r : SegalGamma) ⦋a⦌ ⦋b⦌ :=
  hoPullback.map_fst (shiftCell C (r : SegalGamma) ⦋a⦌ ⦋b⦌)
    (rowCell C (r : SegalGamma) ⦋a⦌ ⦋b⦌ ⊗ₘ SSet.const e)
    (𝟙 _ ⊗ₘ colCell C (r : SegalGamma) ⦋a⦌ ⦋b⦌) (coneSource_cells (r : SegalGamma) ⦋a⦌ ⦋b⦌)
    (coneTarget_cells e (r : SegalGamma) ⦋a⦌ ⦋b⦌)

/-- A level of a composite into cells. -/
theorem cellsInto_comp {T' : SimplicialObject (SimplicialObject SSet.{0})} (φ : T' ⟶ T)
    (ψ : T ⟶ (D.obj (r : SegalGamma)).cells 1) (a b : ℕ) :
    cellsInto r (φ ≫ ψ) a b = (φ.app (op ⦋a⦌)).app (op ⦋b⦌) ≫ cellsInto r ψ a b :=
  rfl

/-- A level of a map given by levels. -/
theorem cellsInto_ofLevels
    (φ : ∀ a q : SimplexCategory, (T.obj (op a)).obj (op q) ⟶
      (((D.obj (r : SegalGamma)).cells 1).obj (op a)).obj (op q))
    (h₁ : ∀ {a a' q : SimplexCategory} (θ : a' ⟶ a), (T.map θ.op).app (op q) ≫ φ a' q =
      φ a q ≫ (((D.obj (r : SegalGamma)).cells 1).map θ.op).app (op q))
    (h₂ : ∀ {a q q' : SimplexCategory} (σ : q' ⟶ q), (T.obj (op a)).map σ.op ≫ φ a q' =
      φ a q ≫ (((D.obj (r : SegalGamma)).cells 1).obj (op a)).map σ.op) (a b : ℕ) :
    cellsInto r (ofLevels φ h₁ h₂) a b = φ ⦋a⦌ ⦋b⦌ :=
  rfl

/-- The cells of the cone are given by their levels. -/
theorem cellsInto_coneCells (a b : ℕ) :
    cellsInto r (coneCells e (r : SegalGamma)) a b = coneCellsApp e (r : SegalGamma) ⦋a⦌ ⦋b⦌ :=
  cellsInto_ofLevels r _ _ _ a b

/-- The cell of a point of the cone. -/
theorem toCone_fst (a b : ℕ) :
    ((toCone (unitPoint C e (r : SegalGamma))).app (op ⦋a⦌)).app (op ⦋b⦌) ≫ hoPullback.fst _ _ =
      ((forget (pinnedMark ((C.obj (r : SegalGamma)).cells 1)) (unitPoint C e r) ≫
          Functor.whiskerLeft coneFunctor.op
            (pinnedι ((C.obj (r : SegalGamma)).cells 1))).app (op ⦋a⦌)).app (op ⦋b⦌) :=
  congrArg (fun p ↦ (p.app (op ⦋a⦌)).app (op ⦋b⦌))
    (rowsMk_fst (a := forget _ (unitPoint C e (r : SegalGamma)) ≫
        Functor.whiskerLeft coneFunctor.op (pinnedι _))
      (b := coneSnd (unitPoint C e r)) (p := conePaths (unitPoint C e r))
      (conePaths_ev_zero (unitPoint C e r)) (conePaths_ev_one (unitPoint C e r)))

/-- **Shifted, the sides are the cells.** -/
theorem shiftedValue_cone {M : Index 2 ⥤ SSet.{0}} (q : Functor.uncurry.obj C ⟶ M) (a b : ℕ) :
    cellsInto r (unitInto r e) a b ≫ shiftedValue (decalageShift C ≫ Functor.whiskerLeft
        (onLevels shiftLevels) q) r a b =
      ((forget (pinnedMark ((C.obj (r : SegalGamma)).cells 1)) (unitPoint C e r) ≫
          Functor.whiskerLeft coneFunctor.op
            (pinnedι ((C.obj (r : SegalGamma)).cells 1))).app (op ⦋a⦌)).app (op ⦋b⦌) ≫
        q.app (Index.mk r (cellIndex (a + 1) b)) := by
  let d := Index.mk r (cellIndex a b)
  let F := ((forget (pinnedMark ((C.obj (r : SegalGamma)).cells 1)) (unitPoint C e r) ≫
    Functor.whiskerLeft coneFunctor.op
      (pinnedι ((C.obj (r : SegalGamma)).cells 1))).app (op ⦋a⦌)).app (op ⦋b⦌)
  have h₁ : cellsInto r (unitInto r e) a b ≫ (decalageShift C).app d =
      F ≫ shiftCell C (r : SegalGamma) ⦋a⦌ ⦋b⦌ := by
    rw [cellsInto_comp, cellsInto_coneCells]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (coneCellsApp_decalageShift r e a b)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (toCone_fst r e a b))))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ M.map (shiftedCell r a b))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q.app _) h₁))).trans ?_)
  refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (F ≫ ·) ?_))
  refine (congrArg (shiftCell C (r : SegalGamma) ⦋a⦌ ⦋b⦌ ≫ ·)
    (q.naturality (shiftedCell r a b)).symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ q.app (Index.mk r (cellIndex (a + 1) b))) ?_).trans (Category.id_comp _)
  let X := C.obj (r : SegalGamma)
  change X.map _ ≫ (C.map (𝟙 _)).app _ ≫ X.map _ = 𝟙 _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, ← X.map_comp]
  refine (congrArg X.map ?_).trans (X.map_id _)
  refine Quiver.Hom.unop_inj (entries_ext ?_ ?_)
  · exact Category.id_comp (𝟙 ⦋a + 1⦌)
  · exact Category.id_comp (𝟙 ⦋b⦌)

variable (t : Fin 2 → ((unitSpace r e _⦋1⦌) _⦋0⦌) _⦋0⦌)
  (x : Fin 2 → ((unitSpace r e _⦋0⦌) _⦋1⦌) _⦋0⦌)
  (h : ∀ k, (((unitSpace r e).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌)).app (op ⦋0⦌)
      (t k) = ((unitSpace r e _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) (x k))
  (hm : ((unitSpace r e _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) (x 0) =
    (((unitSpace r e).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌) (t 1))

/-- The restrictions of an edge out of the unit in the décalage. -/
theorem cellsInto_vertex (t : ((unitSpace r e _⦋1⦌) _⦋0⦌) _⦋0⦌) (i : Fin 2) :
    (SSet.const ((cellsInto r (unitInto r e) 1 0).app (op ⦋0⦌) t) : Δ[0] ⟶ _) ≫
        EdgePairs.vertex (Functor.uncurry.obj (decalage C)) r i =
      SSet.const ((cellsInto r (unitInto r e) 0 0).app (op ⦋0⦌)
        ((((unitSpace r e).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)).app
          (op ⦋0⦌) t)) := by
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  refine (EdgePairs.app_app_of_comp_eq (cellsInto_map r (unitInto r e)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋0⦌)) t).trans ?_
  rw [op_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- The restrictions of a square out of the unit in the décalage. -/
theorem cellsInto_row (x : ((unitSpace r e _⦋0⦌) _⦋1⦌) _⦋0⦌) (j : Fin 2) :
    (SSet.const ((cellsInto r (unitInto r e) 0 1).app (op ⦋0⦌) x) : Δ[0] ⟶ _) ≫
        EdgePairs.row (Functor.uncurry.obj (decalage C)) r j =
      SSet.const ((cellsInto r (unitInto r e) 0 0).app (op ⦋0⦌)
        (((unitSpace r e _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) x)) := by
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  refine (EdgePairs.app_app_of_comp_eq (cellsInto_map r (unitInto r e)
    (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) x).trans ?_
  rw [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rfl

include h hm in
/-- **The pair in the décalage of two edges with squares out of the unit**, with the two arrows
which have these sides. -/
theorem exists_conePair :
    ∃ (pt : (EdgePairs.pairs (Functor.uncurry.obj (decalage C)) r) _⦋0⦌)
      (E : Fin 2 → ((total (decalage C) r) _⦋1⦌) _⦋0⦌)
      (S : Fin 2 → ((total (decalage C) r) _⦋2⦌) _⦋0⦌),
      (∀ k, (EdgePairs.edge _ r k).app (op ⦋0⦌) pt =
        (cellsInto r (unitInto r e) 1 0).app (op ⦋0⦌) (t k)) ∧
      (∀ k, (EdgePairs.square _ r k).app (op ⦋0⦌) pt =
        (cellsInto r (unitInto r e) 0 1).app (op ⦋0⦌) (x k)) ∧
      (∀ k, ((model (decalage C)).map (sideCell r 1 0)).app (op ⦋0⦌)
          ((horEdge (decalage C) r).app (op ⦋0⦌) (E k)) =
        ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj (decalage C))).app _).app (op ⦋0⦌)
          ((EdgePairs.edge _ r k).app (op ⦋0⦌) pt)) ∧
      (∀ k, ((model (decalage C)).map (sideCell r 0 1)).app (op ⦋0⦌)
          ((verEdge (decalage C) r).app (op ⦋0⦌) (E k)) =
        ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj (decalage C))).app _).app (op ⦋0⦌)
          ((EdgePairs.square _ r k).app (op ⦋0⦌) pt)) ∧
      ∀ k, ((total (decalage C) r).δ (2 : Fin 3)).app (op ⦋0⦌) (S k) =
          ((diagonalTotal C e r).app (op ⦋1⦌)).app (op ⦋0⦌)
            (((horizontalMap (unitSpace r e)).app (op ⦋1⦌)).app (op ⦋0⦌) (t k)) ∧
        ((total (decalage C) r).δ (0 : Fin 3)).app (op ⦋0⦌) (S k) =
          ((diagonalTotal C e r).app (op ⦋1⦌)).app (op ⦋0⦌)
            (((verticalMap (unitSpace r e)).app (op ⦋1⦌)).app (op ⦋0⦌) (x k)) ∧
        ((total (decalage C) r).δ (1 : Fin 3)).app (op ⦋0⦌) (S k) = E k := by
  choose E S hH hV h₂ h₀ h₁ using fun k ↦ exists_coneEdge r e (t k) (x k) (h k)
  let P := cellsInto r (unitInto r e)
  let p : (Δ[0] : SSet.{0}) ⟶ EdgePairs.pairs (Functor.uncurry.obj (decalage C)) r :=
    EdgePairs.mk (fun k ↦ SSet.const ((P 1 0).app (op ⦋0⦌) (t k)))
      (fun k ↦ SSet.const ((P 0 1).app (op ⦋0⦌) (x k)))
      (fun k ↦ (cellsInto_vertex r e (t k) 1).trans ((congrArg (fun z ↦ SSet.const
        ((P 0 0).app (op ⦋0⦌) z)) (h k)).trans (cellsInto_row r e (x k) 0).symm))
      ((cellsInto_row r e (x 0) 1).trans ((congrArg (fun z ↦ SSet.const
        ((P 0 0).app (op ⦋0⦌) z)) hm).trans (cellsInto_vertex r e (t 1) 0).symm))
  have he : ∀ k, (EdgePairs.edge _ r k).app (op ⦋0⦌) (SSet.yonedaEquiv p) =
      (P 1 0).app (op ⦋0⦌) (t k) := fun k ↦
    (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (EdgePairs.mk_edge _ _ _ _ k)).trans (SSet.yonedaEquiv_const _))
  have hs : ∀ k, (EdgePairs.square _ r k).app (op ⦋0⦌) (SSet.yonedaEquiv p) =
      (P 0 1).app (op ⦋0⦌) (x k) := fun k ↦
    (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (EdgePairs.mk_square _ _ _ _ k)).trans (SSet.yonedaEquiv_const _))
  refine ⟨SSet.yonedaEquiv p, E, S, he, hs, fun k ↦ ?_, fun k ↦ ?_,
    fun k ↦ ⟨h₂ k, h₀ k, h₁ k⟩⟩
  · rw [he k, hH k]
    exact EdgePairs.app_app_of_comp_eq (intoLevels_sideCell r (unitInto r e) 1 0) (t k)
  · rw [hs k, hV k]
    exact EdgePairs.app_app_of_comp_eq (intoLevels_sideCell r (unitInto r e) 0 1) (x k)

end FusionFieldTheory.Codiagonal
