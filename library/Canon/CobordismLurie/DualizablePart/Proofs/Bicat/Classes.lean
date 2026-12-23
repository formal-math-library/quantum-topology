import Canon.Bridge.Proofs.HigherCat.Cells.Strict
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Iterated
import Canon.CobordismLurie.DualizablePart.Proofs.Bicat.NamedCell
import Canon.CobordismLurie.DualizablePart.Proofs.Generators.Cells
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.Lemmas.HigherCat.UnderArrow

/-!
# Classes of arrows among the cells of a space and of its bar construction

The cells of a space of arrows are cells of one degree more, and those of `C⟨1⟩` are cells of one
degree more of the bar construction. An arrow between two objects thereby has a class of
morphisms, which only depends on its isomorphism class, and the component under a 2-cell of the
homotopy bicategory is the class of the arrow it comes from.

## Main definitions and results

* `CobordismLurie.DualizablePart.homCells`, `deloopingCells`
* `CobordismLurie.DualizablePart.arrClass`, with `arrClass_eq_of_iso`
* `CobordismLurie.DualizablePart.raise_cellClass_arrFunctor_map`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable

noncomputable section

namespace CobordismLurie.DualizablePart

/-- The level `1` of the first direction, with that entry put back. -/
def curryLevel {N : ℕ} (Y : NUpleSimplicialSpace.{u} (N + 1)) :
    Y.curry _⦋1⦌ ⟶ (Prod.sectR ⦋1⦌ _ ⋙ Canon.MultiSimplex.cons N).op ⋙ Y where
  app k := Y.map ((consIso N).hom.app (⦋1⦌, k.unop)).op
  naturality k l ψ := by
    refine (Y.map_comp _ _).symm.trans (Eq.trans ?_ (Y.map_comp _ _))
    exact congrArg (fun v => Y.map (Quiver.Hom.op v))
      ((consIso N).hom.naturality (Prod.mkHom (𝟙 ⦋1⦌) ψ.unop)).symm

/-- The cells of a space of arrows, as cells of one degree more. -/
def homCells {N : ℕ} (Y : NUpleSimplicialSpace.{u} (N + 1)) (x y : Y.Obj) {j : ℕ} (hj : 0 < j) :
    (Y.homSpace x y).cells j ⟶ Y.cells (j + 1) :=
  cellsMap j (Y.underArrow x y ≫ curryLevel Y) ≫ Functor.curry.map
    (Functor.whiskerLeft _ (Functor.whiskerRight (NatTrans.op (cellIndexSuccIso j N hj).inv) Y))

/-- The cells of the value at `⟨1⟩`, as cells of one degree more of the bar construction. -/
def deloopingCells {N : ℕ} (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} N) {j : ℕ} (hj : 0 < j) :
    (C.obj (1 : ℕ)).cells j ⟶ (deloopingSpace C).cells (j + 1) :=
  joinFirstCellsMap hj (SegalGamma.ofSimplex ⋙ C)

/-- The image of a degenerate level among the cells of one degree more. -/
theorem homCells_app_map {N : ℕ} (Y : NUpleSimplicialSpace.{u} (N + 1)) (x y : Y.Obj) {j : ℕ}
    (hj : 0 < j) (a b : SimplexCategory) {K : Fin N → SimplexCategory}
    (μ : (cellIndexFunctor j N).obj (a, b) ⟶ K) (z : ((Y.homSpace x y).obj (op K)) _⦋0⦌) :
    (((homCells Y x y hj).app (op a)).app (op b)).app (op ⦋0⦌)
        (((Y.homSpace x y).map μ.op).app (op ⦋0⦌) z) =
      (Y.map ((cellIndexSuccIso j N hj).inv.app (a, b) ≫
          (consIso N).hom.app (⦋1⦌, (cellIndexFunctor j N).obj (a, b)) ≫
          (consFunctor N).map (Prod.mkHom (𝟙 ⦋1⦌) μ)).op).app (op ⦋0⦌)
        (((Y.underArrow x y).app (op K)).app (op ⦋0⦌) z) := by
  let T := Y.underArrow x y
  refine Eq.trans (congrArg (fun e => (Y.map ((cellIndexSuccIso j N hj).inv.app (a, b)).op).app
    (op ⦋0⦌) (((curryLevel Y).app (op ((cellIndexFunctor j N).obj (a, b)))).app (op ⦋0⦌) e))
    (congrArg (fun k => k.app (op ⦋0⦌) z) (T.naturality μ.op))) ?_
  exact congrArg (fun k => k.app (op ⦋0⦌) ((T.app (op K)).app (op ⦋0⦌) z))
    (show (Y.map ((consFunctor N).map (Prod.mkHom (𝟙 ⦋1⦌) μ)).op ≫
        Y.map ((consIso N).hom.app (⦋1⦌, (cellIndexFunctor j N).obj (a, b))).op) ≫
        Y.map ((cellIndexSuccIso j N hj).inv.app (a, b)).op = _ from
      (congrArg (· ≫ _) (Y.map_comp _ _).symm).trans (Y.map_comp _ _).symm)

/-- The image of a degenerate level among the cells of the bar construction. -/
theorem deloopingCells_app_map {N : ℕ} (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} N) {j : ℕ}
    (hj : 0 < j) (a b : SimplexCategory) {K : Fin N → SimplexCategory}
    (μ : (cellIndexFunctor j N).obj (a, b) ⟶ K) (z : ((C.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    (((deloopingCells C hj).app (op a)).app (op b)).app (op ⦋0⦌)
        (((C.obj (1 : ℕ)).map μ.op).app (op ⦋0⦌) z) =
      ((deloopingSpace C).map ((cellIndexSuccIso j N hj).inv.app (a, b) ≫
          (Canon.MultiSimplex.cons N).map (Prod.mkHom (𝟙 ⦋1⦌) μ)).op).app (op ⦋0⦌)
        (((joinFirstLevel (SegalGamma.ofSimplex ⋙ C)).app (op K)).app (op ⦋0⦌) z) := by
  let J := joinFirstLevel (SegalGamma.ofSimplex ⋙ C)
  refine Eq.trans (congrArg (fun e => ((deloopingSpace C).map
    ((cellIndexSuccIso j N hj).inv.app (a, b)).op).app (op ⦋0⦌) e)
    (congrArg (fun k => k.app (op ⦋0⦌) z) (J.naturality μ.op))) ?_
  exact congrArg (fun k => k.app (op ⦋0⦌) ((J.app (op K)).app (op ⦋0⦌) z))
    (show (deloopingSpace C).map ((Canon.MultiSimplex.cons N).map (Prod.mkHom (𝟙 ⦋1⦌) μ)).op ≫
      (deloopingSpace C).map ((cellIndexSuccIso j N hj).inv.app (a, b)).op = _ from
        ((deloopingSpace C).map_comp _ _).symm)

/-- Operators of a space compose on points. -/
theorem map_map_app_point {N : ℕ} (Z : NUpleSimplicialSpace.{u} N) {K L M : Fin N → SimplexCategory}
    (f : K ⟶ L) (g : M ⟶ K) (z : (Z.obj (op L)) _⦋0⦌) :
    (Z.map g.op).app (op ⦋0⦌) ((Z.map f.op).app (op ⦋0⦌) z) =
      (Z.map (g ≫ f).op).app (op ⦋0⦌) z :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_comp f.op g.op) (op ⦋0⦌)) z).symm

/-- A composite of maps of cells on points. -/
theorem comp_app_point {A B D : SimplicialObject (SimplicialObject SSet.{u})} (f : A ⟶ B)
    (g : B ⟶ D) {a b : SimplexCategoryᵒᵖ} (z : ((A.obj a).obj b) _⦋0⦌) :
    (((f ≫ g).app a).app b).app (op ⦋0⦌) z =
      ((g.app a).app b).app (op ⦋0⦌) (((f.app a).app b).app (op ⦋0⦌) z) :=
  rfl

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsCompleteNFoldSegal X)
  {W : SimplicialObject (SimplicialObject SSet.{u})} (Φ : X.cells 1 ⟶ W)

/-- The class of morphisms of an arrow between two objects. -/
def arrClass {x y : X.Obj} (p : (X.homSpace x y).Obj) : SSet.π₀ ((W _⦋1⦌) _⦋0⦌) :=
  SSet.π₀.mk (mapPoint (pinnedι (X.cells 1) ≫ Φ) ((arrFunctor hX x y).obj (hoCat.mk p)).edge)

/-- **Isomorphic arrows have one class**, the cells between 1-morphisms of the target being
complete. -/
theorem arrClass_eq_of_iso (hc : IsCompleteSegalSpace (W _⦋1⦌)) {x y : X.Obj}
    {p q : (X.homSpace x y).Obj} (i : hoCat.mk p ≅ hoCat.mk q) :
    arrClass hX Φ p = arrClass hX Φ q :=
  π₀_eq_of_isIso_arrow hc
    ((HoPoint.arrow ((edgeFunctor hX x y).map i.hom)).map
      ((pinnedι (X.cells 1) ≫ Φ).app (op ⦋1⦌)))
    (((HoPoint.isIso_iff _).1 inferInstance).map _)

/-- The levels of the arrows between two objects, as levels of the cells. -/
abbrev arrowsPlace (x y : X.Obj) (b : SimplexCategoryᵒᵖ) :
    (X.homSpace x y).zeroSlice.obj b ⟶ ((X.cells 1).obj (op ⦋1⦌)).obj b :=
  (pairPins X x y).app b ≫ ((pinnedι (X.cells 1)).app (op ⦋1⦌)).app b

/-- The component under the cell of an arrow between two arrows. -/
theorem cellClass_arrFunctor_map {x y : X.Obj} {p q : (X.homSpace x y).Obj}
    (a : ((X.homSpace x y).homSpace p q).Obj) :
    cellClass (pinnedι (X.cells 1) ≫ Φ) ((arrFunctor hX x y).map (hoCat.homMk a)) =
      SSet.mapπ₀ ((Φ.app (op ⦋1⦌)).app (op ⦋1⦌))
        (SSet.mapπ₀ (arrowsPlace x y (op ⦋1⦌)) (zeroArrow a).edgeClass) := by
  have hc : HoPoint.arrow ((edgeFunctor hX x y).map (hoCat.homMk a)) =
      (zeroArrow a).map (pairPins X x y) :=
    (HoPoint.arrow_map _ _).trans (congrArg (HoArrow.map (pairPins X x y))
      (arrow_zeroFunctor_map_homMk (isCompleteNFoldSegal_homSpace hX x y) a))
  refine (congrArg (fun u : HoArrow ((pinned (X.cells 1)) _⦋1⦌) =>
    (u.map ((pinnedι (X.cells 1) ≫ Φ).app (op ⦋1⦌))).edgeClass) hc).trans ?_
  rw [FusionFieldTheory.edgeClass_map, FusionFieldTheory.edgeClass_map, ← SSet.mapπ₀_comp_apply,
    ← SSet.mapπ₀_comp_apply]
  exact congrArg (SSet.mapπ₀ · (zeroArrow a).edgeClass) (Category.assoc _ _ _).symm

/-- A level of an arrow, as a level of the cells. -/
theorem arrowsPlace_apply {x y : X.Obj} (b : SimplexCategoryᵒᵖ)
    (t : ((X.homSpace x y).zeroSlice.obj b) _⦋0⦌) :
    (arrowsPlace x y b).app (op ⦋0⦌) t =
      ((placeInv X (op ⦋1⦌)).app b).app (op ⦋0⦌)
        (((X.underArrow x y).app ((onePlace n).op.obj b)).app
          (op ⦋0⦌) t) :=
  congrArg (fun k => k.app (op ⦋0⦌) t) (pinnedι_pairPins X x y b)

/-- The class of an arrow, at its point in the space. -/
theorem arrClass_eq {x y : X.Obj} (p : (X.homSpace x y).Obj) :
    arrClass hX Φ p = SSet.π₀.mk (((Φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((X.map (cellPlaceInv ⦋1⦌ ⦋0⦌ ≫ (consFunctor (n + 1)).map
          (Prod.mkHom (𝟙 ⦋1⦌) (toZero ((onePlace n).obj ⦋0⦌)))).op).app (op ⦋0⦌)
        (((X.underArrow x y).app (op (zeroIndex (n + 1)))).app
          (op ⦋0⦌) p))) := by
  refine congrArg (fun e => SSet.π₀.mk (((Φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) e)) ?_
  refine (arrowsPlace_apply (op ⦋0⦌) ((X.homSpace x y).objZero p)).trans ?_
  refine (congrArg (((placeInv X (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))
    (congrArg (fun k => k.app (op ⦋0⦌) p)
      ((X.underArrow x y).naturality
        (toZero ((onePlace n).obj ⦋0⦌)).op))).trans ?_
  exact congrArg (fun k => k.app (op ⦋0⦌)
    (((X.underArrow x y).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) p))
    (show (X.curry.obj (op ⦋1⦌)).map (toZero ((onePlace n).obj ⦋0⦌)).op ≫
        (placeInv X (op ⦋1⦌)).app (op ⦋0⦌) =
      X.map (cellPlaceInv ⦋1⦌ ⦋0⦌ ≫ (consFunctor (n + 1)).map
        (Prod.mkHom (𝟙 ⦋1⦌) (toZero ((onePlace n).obj ⦋0⦌)))).op from (X.map_comp _ _).symm)

/-- The component under an arrow between two arrows, at the point under the arrow. -/
theorem edgeClass_zeroArrow {Y : NUpleSimplicialSpace.{u} (n + 1)} {p q : Y.Obj}
    (a : (Y.homSpace p q).Obj) :
    (zeroArrow a).edgeClass =
      SSet.π₀.mk (((Y.underArrow p q).app
        (op (zeroIndex n))).app (op ⦋0⦌) a) :=
  SSet.mapπ₀_mk _ _

/-- A cell between arrows among the cells of the bar construction, raised. -/
theorem raise_deloopingCells_arrowsPlace {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)}
    {x y : (C.obj (1 : ℕ)).Obj}
    (t : (((C.obj (1 : ℕ)).homSpace x y).zeroSlice _⦋1⦌) _⦋0⦌) :
    raise (SSet.mapπ₀ (((deloopingCells C one_pos).app (op ⦋1⦌)).app (op ⦋1⦌))
        (SSet.mapπ₀ (arrowsPlace x y (op ⦋1⦌)) (SSet.π₀.mk t))) =
      SSet.π₀.mk (((deloopingSpace C).map
          (eqToHom (Functor.congr_obj (sectR_one_eq_sectL_succ (1 + 1) (n + 2 + 1)) ⦋1⦌).symm ≫
            (cellIndexSuccIso 1 (n + 2) one_pos).inv.app (⦋1⦌, ⦋1⦌) ≫
              (Canon.MultiSimplex.cons (n + 2)).map
                (Prod.mkHom (𝟙 ⦋1⦌) (cellPlaceInv ⦋1⦌ ⦋1⦌))).op).app (op ⦋0⦌)
        (((joinFirstLevel (SegalGamma.ofSimplex ⋙ C)).app _).app (op ⦋0⦌)
          ((((C.obj (1 : ℕ)).underArrow x y).app
            (op ((onePlace n).obj ⦋1⦌))).app (op ⦋0⦌) t))) := by
  refine ((congrArg raise ((congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ _)).trans
    (SSet.mapπ₀_mk _ _))).trans ((SSet.mapπ₀_mk _ _).trans ?_))
  refine congrArg SSet.π₀.mk ?_
  refine (congrArg (fun e => ((deloopingSpace C).map _).app (op ⦋0⦌)
    ((((deloopingCells C one_pos).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) e))
    (arrowsPlace_apply (op ⦋1⦌) t)).trans ?_
  refine (congrArg (((deloopingSpace C).map _).app (op ⦋0⦌))
    (deloopingCells_app_map C one_pos ⦋1⦌ ⦋1⦌ (cellPlaceInv ⦋1⦌ ⦋1⦌) _)).trans ?_
  exact map_map_app_point (deloopingSpace C) _ _ _

/-- A degenerate level of a space of arrows among the cells of the bar construction. -/
theorem deloopingCells_homCells {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (N + 1)}
    {x y : (C.obj (1 : ℕ)).Obj} {K : Fin N → SimplexCategory}
    (μ : (cellIndexFunctor 1 N).obj (⦋1⦌, ⦋0⦌) ⟶ K)
    (z : (((C.obj (1 : ℕ)).homSpace x y).obj (op K)) _⦋0⦌) :
    (((homCells (C.obj (1 : ℕ)) x y one_pos ≫ deloopingCells C (j := 1 + 1) (by omega)).app
      (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((((C.obj (1 : ℕ)).homSpace x y).map μ.op).app (op ⦋0⦌) z) =
      ((deloopingSpace C).map ((cellIndexSuccIso (1 + 1) (N + 1) (by omega)).inv.app (⦋1⦌, ⦋0⦌) ≫
          (Canon.MultiSimplex.cons (N + 1)).map (Prod.mkHom (𝟙 ⦋1⦌)
            ((cellIndexSuccIso 1 N one_pos).inv.app (⦋1⦌, ⦋0⦌) ≫
              (consIso N).hom.app (⦋1⦌, (cellIndexFunctor 1 N).obj (⦋1⦌, ⦋0⦌)) ≫
              (consFunctor N).map (Prod.mkHom (𝟙 ⦋1⦌) μ)))).op).app (op ⦋0⦌)
        (((joinFirstLevel (SegalGamma.ofSimplex ⋙ C)).app _).app (op ⦋0⦌)
          ((((C.obj (1 : ℕ)).underArrow x y).app (op K)).app
            (op ⦋0⦌) z)) := by
  refine (comp_app_point (homCells (C.obj (1 : ℕ)) x y one_pos)
    (deloopingCells C (j := 1 + 1) (by omega)) _).trans ?_
  refine (congrArg ((((deloopingCells C (j := 1 + 1) (by omega)).app (op ⦋1⦌)).app
    (op ⦋0⦌)).app (op ⦋0⦌)) (homCells_app_map (C.obj (1 : ℕ)) x y one_pos ⦋1⦌ ⦋0⦌ μ z)).trans ?_
  exact deloopingCells_app_map C (by omega) ⦋1⦌ ⦋0⦌ _ _

section Bridge

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1 + 2)}
  (hX' : IsCompleteNFoldSegal (C.obj (1 : ℕ))) {x y : (C.obj (1 : ℕ)).Obj}
  {p q : ((C.obj (1 : ℕ)).homSpace x y).Obj}
  (a : (((C.obj (1 : ℕ)).homSpace x y).homSpace p q).Obj)

/-- **The component under the cell of an arrow between two arrows is the class of that arrow.** -/
theorem raise_cellClass_arrFunctor_map :
    raise (cellClass (pinnedι ((C.obj (1 : ℕ)).cells 1) ≫ deloopingCells C one_pos)
        ((arrFunctor hX' x y).map (hoCat.homMk a))) =
      arrClass (n := n) (X := NUpleSimplicialSpace.homSpace (n := n + 1 + 1) (C.obj (1 : ℕ)) x y)
        (isCompleteNFoldSegal_homSpace (n := n + 1 + 1) hX' x y)
        (homCells (N := n + 1 + 1) (C.obj (1 : ℕ)) x y one_pos ≫
          deloopingCells C (j := 1 + 1) (by omega)) a := by
  refine (congrArg raise (cellClass_arrFunctor_map hX' _ a)).trans ?_
  refine Eq.trans ?_ (arrClass_eq _ _ a).symm
  refine (congrArg (fun c => raise (SSet.mapπ₀ _ (SSet.mapπ₀ _ c)))
    (edgeClass_zeroArrow a)).trans ?_
  refine (raise_deloopingCells_arrowsPlace _).trans (congrArg SSet.π₀.mk ?_)
  refine Eq.trans ?_ (deloopingCells_homCells (N := n + 1 + 1) (C := C) (x := x) (y := y) _ _).symm
  refine congrArg (fun v => ((deloopingSpace C).map (Quiver.Hom.op v)).app (op ⦋0⦌) _) ?_
  funext i
  rw [Pi.comp_apply, CategoryTheory.Functor.eqToHom_proj]
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      induction i using Fin.cases with
      | zero => rfl
      | succ i => exact Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _

end Bridge

end CobordismLurie.DualizablePart
