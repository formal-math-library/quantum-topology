/-
Classes of 2-morphisms of the homotopy 2-category among the cells.
-/
import Canon.CobordismLurie.DualizablePart.Proofs.Bicat.Classes
import Canon.CobordismLurie.HomotopyBicategory.Proofs.AdjunctionTransfer
import Canon.CobordismLurie.HomotopyBicategory.Proofs.Comparison
import Canon.Lemmas.HigherCat.HomSpaceSegal

/-!
# Classes of 2-morphisms of the homotopy 2-category among the cells

In a complete space the comparison of the homotopy 2-category with the pinned cells takes the
class of an arrow between two arrows to a cell in the component of that arrow. So an adjunction
whose unit and counit are classes of 1-morphisms with two-sided adjoints gives an adjunction of
cells of the bar construction.

## Main definitions

* `FieldTheoryResults.IsAmbidextrousCell`, `FieldTheoryResults.HasCellAdjunction`: the adjunctions that occur.

## Main results

* `FieldTheoryResults.exists_cells_of_hasCellAdjunction`
* `FieldTheoryResults.raise_cellClass_cellOf`, `FieldTheoryResults.arrClass_eq_cellsComparison`
* `FieldTheoryResults.exists_unitCounitCellOf_comparison`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLurie CobordismLurie.DualizablePart
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable

noncomputable section

namespace FieldTheoryResults

/-- The 2-morphism of the homotopy 2-category with a given component of arrows. -/
def homOfComponent {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X}
    {a b : HomotopyBicategory X hX} {f g : a ⟶ b}
    (t : ((X.homSpace a.obj b.obj).homSpace (HomotopyBicategory.Hom.arrow f)
      (HomotopyBicategory.Hom.arrow g)).Obj) : f ⟶ g :=
  (SSet.π₀.mk t : SSet.π₀ (((X.homSpace a.obj b.obj).homSpace (HomotopyBicategory.Hom.arrow f)
    (HomotopyBicategory.Hom.arrow g)).obj (op (zeroIndex n))))

/-- The two readings of a level of arrows in the cells agree. -/
theorem arrowsPlace_eq_simplexToPinned {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    (x y : X.Obj) (b : SimplexCategoryᵒᵖ) (t : ((X.homSpace x y).zeroSlice.obj b) _⦋0⦌) :
    (((simplexToPinned X ![x, y] ≫ (pinnedι (X.cells 1)).app (op ⦋1⦌))).app b).app (op ⦋0⦌) t =
      (arrowsPlace x y b).app (op ⦋0⦌) t := by
  refine Eq.trans ?_ (arrowsPlace_apply b t).symm
  rw [simplexToPinned_comp_pinnedι]
  refine congrArg (fun v : (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, b.unop) ⟶
      (consFunctor (n + 1)).obj (⦋1⦌, (onePlace n).obj b.unop) =>
    (X.map v.op).app (op ⦋0⦌) (((X.underArrow x y).app
      ((onePlace n).op.obj b)).app (op ⦋0⦌) t)) ?_
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ j =>
    induction j using Fin.cases with
    | zero => rfl
    | succ k => rfl

/-- **The component under the image of the class of an arrow between two arrows.** -/
theorem cellClass_cellsComparison_map {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {W : SimplicialObject (SimplicialObject SSet.{u})}
    (Φ : X.cells 1 ⟶ W) {a b : HomotopyBicategory X hX.1} {f g : a ⟶ b}
    (t : ((X.homSpace a.obj b.obj).homSpace (HomotopyBicategory.Hom.arrow f)
      (HomotopyBicategory.Hom.arrow g)).Obj) :
    cellClass (pinnedι (X.cells 1) ≫ Φ)
        (((HomotopyBicategory.cellsComparison hX.1).hom a b).map (homOfComponent t)) =
      cellClass (pinnedι (X.cells 1) ≫ Φ) ((arrFunctor hX a.obj b.obj).map (hoCat.homMk t)) := by
  refine Eq.trans ?_ (cellClass_arrFunctor_map hX Φ t).symm
  have h : HoPoint.arrow (((HomotopyBicategory.cellsComparison hX.1).hom a b).map
      (homOfComponent t)) = (zeroArrow t).map (simplexToPinned X ![a.obj, b.obj]) :=
    HoPoint.arrow_map (hZ := isSegalSpace_simplexSpace hX.1 ![a.obj, b.obj])
      (simplexToPinned X ![a.obj, b.obj]) (FirstHoCat.toPoints.map (homOfComponent t))
  refine (congrArg (fun w : HoArrow ((pinned (X.cells 1)) _⦋1⦌) =>
    (w.map ((pinnedι (X.cells 1) ≫ Φ).app (op ⦋1⦌))).edgeClass) h).trans ?_
  refine (FusionFieldTheory.edgeClass_map _ _).trans ((congrArg (SSet.mapπ₀ _)
    (FusionFieldTheory.edgeClass_map _ _)).trans ?_)
  obtain ⟨c, hc⟩ := (zeroArrow t).edgeClass.mk_surjective
  refine ((congrArg (fun c => SSet.mapπ₀ _ (SSet.mapπ₀ _ c)) hc.symm).trans
    ((congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ _)).trans (SSet.mapπ₀_mk _ _))).trans ?_
  refine Eq.trans ?_ ((congrArg (fun c => SSet.mapπ₀ _ (SSet.mapπ₀ _ c)) hc.symm).trans
    ((congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ _)).trans (SSet.mapπ₀_mk _ _))).symm
  exact congrArg (fun e => SSet.π₀.mk (((Φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) e))
    (arrowsPlace_eq_simplexToPinned a.obj b.obj (op ⦋1⦌) c)

/-- The class of an arrow is the component under the image of its 1-morphism. -/
theorem arrClass_eq_cellsComparison {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {W : SimplicialObject (SimplicialObject SSet.{u})}
    (Φ : X.cells 1 ⟶ W) {a b : HomotopyBicategory X hX.1} (f : a ⟶ b) :
    arrClass hX Φ (HomotopyBicategory.Hom.arrow f) = SSet.π₀.mk (mapPoint (pinnedι (X.cells 1) ≫ Φ)
      (MarkedArr.edge (((HomotopyBicategory.cellsComparison hX.1).hom a b).obj f))) :=
  congrArg (fun e => SSet.π₀.mk (((Φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) e))
    (arrowsPlace_eq_simplexToPinned a.obj b.obj (op ⦋0⦌)
      ((X.homSpace a.obj b.obj).objZero (HomotopyBicategory.Hom.arrow f))).symm

/-- A 1-morphism between two objects as an arrow between them. -/
def arrowOf {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 2)} {hY : IsNFoldSegal Y} {x y : Y.Obj}
    (v : (⟨x⟩ : HomotopyBicategory Y hY) ⟶ ⟨y⟩) : (Y.homSpace x y).Obj :=
  HomotopyBicategory.Hom.arrow v

/-- The 2-morphism of a 1-morphism between arrows: its class. -/
def cellOf {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1 + 2)} {hX : IsNFoldSegal X}
    {a b : HomotopyBicategory X hX} {hY : IsNFoldSegal (X.homSpace a.obj b.obj)} {f g : a ⟶ b}
    (v : (⟨HomotopyBicategory.Hom.arrow f⟩ : HomotopyBicategory (X.homSpace a.obj b.obj) hY) ⟶
      ⟨HomotopyBicategory.Hom.arrow g⟩) : f ⟶ g :=
  homOfComponent (arrowOf v)

/-- The class of a 1-morphism between arrows among the 3-cells of the bar construction. -/
def innerArrClass {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1 + 2)}
    (hC : IsCompleteNFoldSegal (C.obj (1 : ℕ))) {a b : HomotopyBicategory (C.obj (1 : ℕ)) hC.1}
    {hY : IsNFoldSegal ((C.obj (1 : ℕ)).homSpace a.obj b.obj)}
    {p q : ((C.obj (1 : ℕ)).homSpace a.obj b.obj).Obj}
    (w : (⟨p⟩ : HomotopyBicategory ((C.obj (1 : ℕ)).homSpace a.obj b.obj) hY) ⟶ ⟨q⟩) :
    SSet.π₀ ((((deloopingSpace C).cells (1 + 1 + 1)) _⦋1⦌) _⦋0⦌) :=
  arrClass (n := n)
    (X := NUpleSimplicialSpace.homSpace (n := n + 1 + 1) (C.obj (1 : ℕ)) a.obj b.obj)
    (isCompleteNFoldSegal_homSpace (n := n + 1 + 1) hC a.obj b.obj)
    (homCells (N := n + 1 + 1) (C.obj (1 : ℕ)) a.obj b.obj one_pos ≫
      deloopingCells C (j := 1 + 1) (by omega)) (arrowOf w)

/-- **The component under the cell of a 1-morphism between arrows is the class of its arrow.** -/
theorem raise_cellClass_cellOf {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1 + 2)}
    (hC : IsCompleteNFoldSegal (C.obj (1 : ℕ))) {a b : HomotopyBicategory (C.obj (1 : ℕ)) hC.1}
    {hY : IsNFoldSegal ((C.obj (1 : ℕ)).homSpace a.obj b.obj)} {f g : a ⟶ b}
    (v : (⟨HomotopyBicategory.Hom.arrow f⟩ :
        HomotopyBicategory ((C.obj (1 : ℕ)).homSpace a.obj b.obj) hY) ⟶
      ⟨HomotopyBicategory.Hom.arrow g⟩) :
    raise (cellClass (pinnedι ((C.obj (1 : ℕ)).cells 1) ≫ deloopingCells C one_pos)
        (((HomotopyBicategory.cellsComparison hC.1).hom a b).map (cellOf v))) =
      innerArrClass hC v :=
  (congrArg raise (cellClass_cellsComparison_map hC _ (arrowOf v))).trans
    (raise_cellClass_arrFunctor_map hC (arrowOf v))

/-- Isomorphisms around a 2-morphism keep the component under its image. -/
theorem cellClass_map_conj {W W' : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} (φ : W ⟶ W')
    (hc : IsCompleteSegalSpace (W' _⦋1⦌)) {B : Type u} [Bicategory.{u, u} B]
    (M : HomotopyBicategory.MarkedComparison B h) {a b : B} {f f' g' g : a ⟶ b} (i : f ≅ f')
    (c : f' ⟶ g') (j : g' ≅ g) :
    cellClass φ ((M.hom a b).map (i.hom ≫ c ≫ j.hom)) = cellClass φ ((M.hom a b).map c) := by
  rw [Functor.map_comp, Functor.map_comp]
  exact (cellClass_comp_left φ hc ((M.hom a b).mapIso i) _).trans
    (cellClass_comp_right φ hc _ ((M.hom a b).mapIso j))

/-- **Invertible zigzags give an adjunction cell through a comparison**, with the components of
the images of the unit and the counit. -/
theorem exists_unitCounitCellOf_comparison {W W' : SimplicialObject (SimplicialObject SSet.{u})}
    {S : Type u} {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} (φ : W ⟶ W')
    (hc : IsCompleteSegalSpace (W' _⦋1⦌)) {B : Type u} [Bicategory.{u, u} B]
    (M : HomotopyBicategory.MarkedComparison B h) {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) [IsIso (Bicategory.leftZigzag η ε)]
    [IsIso (Bicategory.rightZigzag η ε)] :
    ∃ (ω : levelPoint W' 4) (u v : HoArrow (W' _⦋1⦌)), UnitCounitCellOf W' ω u v ∧
      SSet.π₀.mk (edgeOf W' ω 1 2) = SSet.π₀.mk (mapPoint φ (M.edge f).edge) ∧
      SSet.π₀.mk (edgeOf W' ω 2 3) = SSet.π₀.mk (mapPoint φ (M.edge g).edge) ∧
      u.edgeClass = cellClass φ ((M.hom a a).map η) ∧
      v.edgeClass = cellClass φ ((M.hom b b).map ε) := by
  obtain ⟨adj, e, hu, hv⟩ := exists_adjunction_of_isIso_zigzag η ε
  obtain ⟨ω, u, v, hω, h₁, h₂, h₃, h₄⟩ :=
    exists_unitCounitCellOf φ hc (M.pseudofunctor.mapAdjunction adj)
  refine ⟨ω, u, v, hω, h₁, h₂, h₃.trans ?_, h₄.trans ?_⟩
  · refine ((cellClass_comp_left φ hc (M.unit a).symm _).trans
      (cellClass_comp_right φ hc _ (M.comp f g))).trans ?_
    refine (congrArg (cellClass φ) ((congrArg (M.hom a a).map hu).trans
      ((M.hom a a).map_comp η e.hom))).trans ?_
    exact cellClass_comp_right φ hc _ ((M.hom a a).mapIso e)
  · exact ((cellClass_comp_left φ hc (M.comp g f).symm _).trans
      (cellClass_comp_right φ hc _ (M.unit b))).trans
        (congrArg (fun c => cellClass φ ((M.hom b b).map c)) hv)

/-- Invertible zigzags of the homotopy 2-category give an adjunction cell of the cells. -/
theorem exists_arrClass_cells_of_zigzag {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {W : SimplicialObject (SimplicialObject SSet.{u})}
    (Φ : X.cells 1 ⟶ W) (hc : IsCompleteSegalSpace (W _⦋1⦌))
    {a b : HomotopyBicategory X hX.1} {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g)
    (ε : g ≫ f ⟶ 𝟙 b) [IsIso (Bicategory.leftZigzag η ε)]
    [IsIso (Bicategory.rightZigzag η ε)] :
    ∃ (ω : levelPoint W 4) (u v : HoArrow (W _⦋1⦌)), UnitCounitCellOf W ω u v ∧
      SSet.π₀.mk (edgeOf W ω 1 2) = arrClass hX Φ (HomotopyBicategory.Hom.arrow f) ∧
      SSet.π₀.mk (edgeOf W ω 2 3) = arrClass hX Φ (HomotopyBicategory.Hom.arrow g) ∧
      u.edgeClass = cellClass (pinnedι (X.cells 1) ≫ Φ)
        (((HomotopyBicategory.cellsComparison hX.1).hom a a).map η) ∧
      v.edgeClass = cellClass (pinnedι (X.cells 1) ≫ Φ)
        (((HomotopyBicategory.cellsComparison hX.1).hom b b).map ε) := by
  obtain ⟨ω, u, v, hω, h₁, h₂, hu, hv⟩ := exists_unitCounitCellOf_comparison
    (pinnedι (X.cells 1) ≫ Φ) hc (HomotopyBicategory.cellsComparison hX.1) η ε
  exact ⟨ω, u, v, hω, h₁.trans (arrClass_eq_cellsComparison hX Φ f).symm,
    h₂.trans (arrClass_eq_cellsComparison hX Φ g).symm, hu, hv⟩

/-- An adjunction of the homotopy 2-category gives an adjunction cell of the cells. -/
theorem exists_arrClass_cells_of_adjunction {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {W : SimplicialObject (SimplicialObject SSet.{u})}
    (Φ : X.cells 1 ⟶ W) (hc : IsCompleteSegalSpace (W _⦋1⦌)) {hX' : IsNFoldSegal X}
    {a b : HomotopyBicategory X hX'} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g) :
    ∃ (ω : levelPoint W 4) (u v : HoArrow (W _⦋1⦌)), UnitCounitCellOf W ω u v ∧
      SSet.π₀.mk (edgeOf W ω 1 2) = arrClass hX Φ (HomotopyBicategory.Hom.arrow f) ∧
      SSet.π₀.mk (edgeOf W ω 2 3) = arrClass hX Φ (HomotopyBicategory.Hom.arrow g) := by
  obtain ⟨ω, u, v, hω, h₁, h₂, -, -⟩ := exists_unitCounitCellOf (pinnedι (X.cells 1) ≫ Φ) hc
    ((HomotopyBicategory.cellsComparison hX.1).pseudofunctor.mapAdjunction adj)
  exact ⟨ω, u, v, hω, h₁.trans (arrClass_eq_cellsComparison hX Φ f).symm,
    h₂.trans (arrClass_eq_cellsComparison hX Φ g).symm⟩

/-- The component under a 2-morphism that is the class of a 1-morphism between arrows, up to
isomorphisms, is the class of that arrow. -/
theorem raise_cellClass_conj {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1 + 2)}
    (hC : IsCompleteNFoldSegal (C.obj (1 : ℕ)))
    (hc : IsCompleteSegalSpace (((deloopingSpace C).cells (1 + 1)) _⦋1⦌))
    {a b : HomotopyBicategory (C.obj (1 : ℕ)) hC.1}
    {hY : IsNFoldSegal ((C.obj (1 : ℕ)).homSpace a.obj b.obj)} {f f' g' g : a ⟶ b} (i : f ≅ f')
    (v : (⟨HomotopyBicategory.Hom.arrow f'⟩ :
        HomotopyBicategory ((C.obj (1 : ℕ)).homSpace a.obj b.obj) hY) ⟶
      ⟨HomotopyBicategory.Hom.arrow g'⟩) (j : g' ≅ g) :
    raise (cellClass (pinnedι ((C.obj (1 : ℕ)).cells 1) ≫ deloopingCells C one_pos)
        (((HomotopyBicategory.cellsComparison hC.1).hom a b).map (i.hom ≫ cellOf v ≫ j.hom))) =
      innerArrClass hC v :=
  (congrArg raise (cellClass_map_conj _ hc (HomotopyBicategory.cellsComparison hC.1) i _ j)).trans
    (raise_cellClass_cellOf hC v)

/-- A 2-morphism that is, up to isomorphisms, the class of a 1-morphism with one adjoint on
both sides. -/
def IsAmbidextrousCell {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1 + 2)}
    {hX : IsNFoldSegal X} {a b : HomotopyBicategory X hX} {f g : a ⟶ b}
    (η : f ⟶ g) : Prop :=
  ∃ (f' g' : a ⟶ b) (i : f ≅ f') (j : g' ≅ g)
    (w : (⟨HomotopyBicategory.Hom.arrow f'⟩ : HomotopyBicategory (X.homSpace a.obj b.obj)
        (hX.homSpace a.obj b.obj)) ⟶ ⟨HomotopyBicategory.Hom.arrow g'⟩)
    (v : (⟨HomotopyBicategory.Hom.arrow g'⟩ : HomotopyBicategory (X.homSpace a.obj b.obj)
        (hX.homSpace a.obj b.obj)) ⟶ ⟨HomotopyBicategory.Hom.arrow f'⟩),
    Nonempty (Bicategory.Adjunction w v) ∧ Nonempty (Bicategory.Adjunction v w) ∧
      η = i.hom ≫ cellOf w ≫ j.hom

/-- Invertible zigzags between two 1-morphisms through cells with two-sided adjoints. -/
def HasCellAdjunction {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1 + 2)}
    {hX : IsNFoldSegal X} {a b : HomotopyBicategory X hX} (f : a ⟶ b) (g : b ⟶ a) :
    Prop :=
  ∃ (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b), IsIso (Bicategory.leftZigzag η ε) ∧
    IsIso (Bicategory.rightZigzag η ε) ∧ IsAmbidextrousCell η ∧ IsAmbidextrousCell ε

/-- A class of 3-cells of the bar construction that is the class of a 1-morphism between arrows
with one adjoint on both sides. -/
def IsAdjointableClass {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1 + 2)}
    (hC : IsCompleteNFoldSegal (C.obj (1 : ℕ)))
    (c : SSet.π₀ ((((deloopingSpace C).cells (1 + 1 + 1)) _⦋1⦌) _⦋0⦌)) : Prop :=
  ∃ (a b : HomotopyBicategory (C.obj (1 : ℕ)) hC.1)
    (p q : ((C.obj (1 : ℕ)).homSpace a.obj b.obj).Obj)
    (w : (⟨p⟩ : HomotopyBicategory ((C.obj (1 : ℕ)).homSpace a.obj b.obj)
        (isCompleteNFoldSegal_homSpace hC a.obj b.obj).1) ⟶ ⟨q⟩)
    (v : (⟨q⟩ : HomotopyBicategory ((C.obj (1 : ℕ)).homSpace a.obj b.obj)
        (isCompleteNFoldSegal_homSpace hC a.obj b.obj).1) ⟶ ⟨p⟩),
    Nonempty (Bicategory.Adjunction w v) ∧ Nonempty (Bicategory.Adjunction v w) ∧
      c = innerArrClass hC w

/-- **An adjunction through cells with two-sided adjoints**, among the cells of the bar
construction: the unit and the counit give adjointable classes. -/
theorem exists_cells_of_hasCellAdjunction {n : ℕ}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1 + 2)}
    (hC : IsCompleteNFoldSegal (C.obj (1 : ℕ)))
    (hc : IsCompleteSegalSpace (((deloopingSpace C).cells (1 + 1)) _⦋1⦌))
    {a b : HomotopyBicategory (C.obj (1 : ℕ)) hC.1} {f : a ⟶ b} {g : b ⟶ a}
    (h : HasCellAdjunction f g) :
    ∃ (ω : levelPoint ((deloopingSpace C).cells (1 + 1)) 4)
      (u v : HoArrow (((deloopingSpace C).cells (1 + 1)) _⦋1⦌)),
      UnitCounitCellOf ((deloopingSpace C).cells (1 + 1)) ω u v ∧
      SSet.π₀.mk (edgeOf ((deloopingSpace C).cells (1 + 1)) ω 1 2) =
        arrClass hC (deloopingCells C one_pos) (HomotopyBicategory.Hom.arrow f) ∧
      SSet.π₀.mk (edgeOf ((deloopingSpace C).cells (1 + 1)) ω 2 3) =
        arrClass hC (deloopingCells C one_pos) (HomotopyBicategory.Hom.arrow g) ∧
      IsAdjointableClass hC (raise u.edgeClass) ∧ IsAdjointableClass hC (raise v.edgeClass) := by
  obtain ⟨η, ε, hl, hr, hη, hε⟩ := h
  obtain ⟨ω, u, v, hω, h₁, h₂, hu, hv⟩ :=
    exists_arrClass_cells_of_zigzag hC (deloopingCells C one_pos) hc η ε
  obtain ⟨η₁, η₂, i, j, w, w₁, hw, hw₁, rfl⟩ := hη
  obtain ⟨ε₁, ε₂, k, l, w', w₂, hw', hw₂, rfl⟩ := hε
  exact ⟨ω, u, v, hω, h₁, h₂,
    ⟨a, a, _, _, w, w₁, hw, hw₁, (congrArg raise hu).trans (raise_cellClass_conj hC hc i w j)⟩,
    ⟨b, b, _, _, w', w₂, hw', hw₂, (congrArg raise hv).trans (raise_cellClass_conj hC hc k w' l)⟩⟩

end FieldTheoryResults
