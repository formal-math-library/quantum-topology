/-
The 1-cells of composition witnesses and of identities.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.ArrowCells

/-!
# The 1-cells of composition witnesses and of identities

A composition witness of a fold Segal space gives a triangle of its 1-cells whose edges are
the 1-cells of its three sides, and an identity arrow gives a degenerate edge.

* `BraidedDualizability.Reading.cellOfWitness` and its three edges.
* `BraidedDualizability.Reading.cellOfArrow_idHom`
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open TensorCat.TCPresentation (homSpaceArrow)

namespace BraidedDualizability.Reading

variable {n : ℕ}

/-- Operators of the first direction commute with the identification of indices. -/
theorem simplexIndexIso_natural {a b : SimplexCategory} (θ : a ⟶ b) :
    (cellIndexFunctor 1 (n + 2)).map (Prod.mkHom θ (𝟙 (⦋0⦌ : SimplexCategory))) ≫
        (simplexIndexIso n b).hom =
      (simplexIndexIso n a).hom ≫
        (consFunctor (n + 1)).map (Prod.mkHom θ (𝟙 (zeroIndex (n + 1)))) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (Category.comp_id θ).trans (Category.id_comp θ).symm
  · exact ((SimplexCategory.eq_const_to_zero _).trans (SimplexCategory.eq_const_to_zero _).symm)

variable {X : NUpleSimplicialSpace.{v} (n + 2)}

/-- A point of a level of the first direction as a point of that level of the 1-cells. -/
def simplexOfPoint {k : ℕ} (p : (X.curry _⦋k⦌).Obj) : levelPoint (X.cells 1) k :=
  (X.map (simplexIndexIso n ⦋k⦌).hom.op).app (op ⦋0⦌) p

/-- Taking points as simplices of 1-cells commutes with operators of the first direction. -/
theorem levelMap_simplexOfPoint {k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) (p : (X.curry _⦋k⦌).Obj) :
    levelMap θ (simplexOfPoint p) = simplexOfPoint (objMap (X.curry.map θ.op) p) := by
  refine (map_app_map_app X _ _ p).trans (Eq.trans ?_ (map_app_map_app X _ _ p).symm)
  exact congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) p) (simplexIndexIso_natural θ)

/-- The triangle of 1-cells of a composition witness. -/
def cellOfWitness {x y z : X.Obj} (t : (X.compSpace x y z).Obj) : levelPoint (X.cells 1) 2 :=
  simplexOfPoint (X := X) ((hoPullback.fst _ _).app (op ⦋0⦌) t)

/-- The underlying triangle of a witness has the edges under its three sides. -/
theorem compSpace_fst_comp (x y z : X.Obj) (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    (X.compFirst x y z).app k ≫ (homSpaceArrow X x y).app k =
        hoPullback.fst _ _ ≫ (X.curry.map (SimplexCategory.δ 2).op).app k ∧
      (X.compSecond x y z).app k ≫ (homSpaceArrow X y z).app k =
        hoPullback.fst _ _ ≫ (X.curry.map (SimplexCategory.δ 0).op).app k ∧
      (X.compComposite x y z).app k ≫ (homSpaceArrow X x z).app k =
        hoPullback.fst _ _ ≫ (X.curry.map (SimplexCategory.δ 1).op).app k := by
  dsimp only [compFirst, compSecond, compComposite, hoPullbackFunctor.map,
    TensorCat.TCPresentation.homSpaceArrow, SimplicialObject.δ]
  exact ⟨hoPullback.map_fst _ _ _ _ _, hoPullback.map_fst _ _ _ _ _, hoPullback.map_fst _ _ _ _ _⟩

/-- The first edge of the triangle. -/
theorem edgeOf_cellOfWitness_first {x y z : X.Obj} (t : (X.compSpace x y z).Obj) :
    edgeOf (X.cells 1) (cellOfWitness t) 0 1 = cellOfArrow (objMap (X.compFirst x y z) t) := by
  refine (levelMap_simplexOfPoint (SimplexCategory.mkOfLe (0 : Fin 3) (0 ⊔ 1) le_sup_left)
    _).trans (congrArg simplexOfPoint ?_)
  rw [show SimplexCategory.mkOfLe (0 : Fin 3) (0 ⊔ 1) le_sup_left = SimplexCategory.δ 2 by
    decide]
  exact (congrArg (fun f : _ ⟶ (X.curry _⦋1⦌).obj (op (zeroIndex (n + 1))) => f.app (op ⦋0⦌) t)
    (compSpace_fst_comp x y z (op (zeroIndex (n + 1)))).1).symm

/-- The second edge of the triangle. -/
theorem edgeOf_cellOfWitness_second {x y z : X.Obj} (t : (X.compSpace x y z).Obj) :
    edgeOf (X.cells 1) (cellOfWitness t) 1 2 = cellOfArrow (objMap (X.compSecond x y z) t) := by
  refine (levelMap_simplexOfPoint (SimplexCategory.mkOfLe (1 : Fin 3) (1 ⊔ 2) le_sup_left)
    _).trans (congrArg simplexOfPoint ?_)
  rw [show SimplexCategory.mkOfLe (1 : Fin 3) (1 ⊔ 2) le_sup_left = SimplexCategory.δ 0 by
    decide]
  exact (congrArg (fun f : _ ⟶ (X.curry _⦋1⦌).obj (op (zeroIndex (n + 1))) => f.app (op ⦋0⦌) t)
    (compSpace_fst_comp x y z (op (zeroIndex (n + 1)))).2.1).symm

/-- The long edge of the triangle. -/
theorem edgeOf_cellOfWitness_composite {x y z : X.Obj} (t : (X.compSpace x y z).Obj) :
    edgeOf (X.cells 1) (cellOfWitness t) 0 2 =
      cellOfArrow (objMap (X.compComposite x y z) t) := by
  refine (levelMap_simplexOfPoint (SimplexCategory.mkOfLe (0 : Fin 3) (0 ⊔ 2) le_sup_left)
    _).trans (congrArg simplexOfPoint ?_)
  rw [show SimplexCategory.mkOfLe (0 : Fin 3) (0 ⊔ 2) le_sup_left = SimplexCategory.δ 1 by
    decide]
  exact (congrArg (fun f : _ ⟶ (X.curry _⦋1⦌).obj (op (zeroIndex (n + 1))) => f.app (op ⦋0⦌) t)
    (compSpace_fst_comp x y z (op (zeroIndex (n + 1)))).2.2).symm

/-- The 1-cell of an identity arrow is degenerate. -/
theorem cellOfArrow_idHom (x : X.Obj) :
    ∃ w : levelPoint (X.cells 1) 0,
      cellOfArrow (X.idHom x) = levelMap (SimplexCategory.σ (0 : Fin 1)) w := by
  refine ⟨simplexOfPoint
    (((X.objPoint x).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))),
    Eq.trans (congrArg simplexOfPoint ?_) (levelMap_simplexOfPoint _ _).symm⟩
  refine ((SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _))).trans ?_
  exact ((congrArg SSet.yonedaEquiv (Category.id_comp _).symm).trans
    (SSet.yonedaEquiv_comp _ _)).trans rfl

end BraidedDualizability.Reading

end
