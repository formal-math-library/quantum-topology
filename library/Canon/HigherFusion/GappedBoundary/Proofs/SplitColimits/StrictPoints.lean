/-
Points with constant paths of the spaces of witnesses and of triples, and their images.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.CellWhisker
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.StrictLift
import Canon.Lemmas.HigherCat.TripleSpace

/-!
# Points with constant paths

A cell of first index `3` with degenerate vertices is a composable triple with constant paths,
whose faces are the witnesses of its faces. Maps of spaces carry points with constant paths to
such points, and the values of lifted strict diagrams are such points.

## Main definitions

* `HigherFusion.SplitColimits.imageCell`: the image of a cell.
* `HigherFusion.SplitColimits.tripleAt`: the triple of a cell.

## Main results

* `HigherFusion.SplitColimits.tripleFace₀_tripleAt` and the other three faces.
* `HigherFusion.SplitColimits.compSpaceMap_witnessAt`
* `HigherFusion.SplitColimits.witnessLift_app`, `HigherFusion.SplitColimits.arrowsLift_app`
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open HigherFusion.Condensation HigherFusion.BarResolution

namespace HigherFusion.SplitColimits

variable {n : ℕ} {S X : NUpleSimplicialSpace.{0} (n + 1)} {K : (Fin n → SimplexCategory)ᵒᵖ}

/-- The image of a cell under a map. -/
abbrev imageCell (f : S ⟶ X) {m : ℕ} (v : ((S.curry _⦋m⦌).obj K) _⦋0⦌) :
    ((X.curry _⦋m⦌).obj K) _⦋0⦌ :=
  (((curryMap f).app (op ⦋m⦌)).app K).app (op ⦋0⦌) v

/-- A face of an image is the image of the face. -/
theorem map_imageCell (f : S ⟶ X) {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌)
    (v : ((S.curry _⦋b⦌).obj K) _⦋0⦌) :
    ((X.curry.map θ.op).app K).app (op ⦋0⦌) (imageCell f v) =
      imageCell f (((S.curry.map θ.op).app K).app (op ⦋0⦌) v) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    ((curryMap f).naturality θ.op).symm K) (op ⦋0⦌)) v

/-- The image of a degenerate vertex is degenerate. -/
theorem imageCell_objVertex (f : S ⟶ X) (x : S.Obj) :
    imageCell f (objVertex S x K) = objVertex X (objMap f x) K :=
  (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
    (congrArg (fun t => t.app K) (objPoint_comp_curryMap f x)))

/-- The vertices of an image. -/
theorem cellEnd_imageCell (f : S ⟶ X) {m : ℕ} (j : Fin (m + 1)) {x : S.Obj}
    {v : ((S.curry _⦋m⦌).obj K) _⦋0⦌} (h : cellEnd S j v = objVertex S x K) :
    cellEnd X j (imageCell f v) = objVertex X (objMap f x) K :=
  (map_imageCell f _ v).trans ((congrArg (imageCell f) h).trans (imageCell_objVertex f x))

variable {x y z w : X.Obj}

/-- A cell with first index `3` over four objects, with constant paths. -/
def tripleAt (v : ((X.curry _⦋3⦌).obj K) _⦋0⦌)
    (h : ∀ j, cellEnd X j v = objVertex X (![x, y, z, w] j) K) :
    ((X.tripleSpace x y z w).obj K) _⦋0⦌ :=
  fibreVertex v (Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (h 3))))

section Faces

variable (v : ((X.curry _⦋3⦌).obj K) _⦋0⦌)
  (h : ∀ j, cellEnd X j v = objVertex X (![x, y, z, w] j) K)

include h in
theorem cellEnd_tripleFace (i : Fin 4) (j : Fin 3) :
    cellEnd X j (((X.curry.δ i).app K).app (op ⦋0⦌) v) =
      objVertex X (![x, y, z, w] (i.succAbove j)) K :=
  (cellEnd_map X (SimplexCategory.δ i) j v).trans (h _)

theorem tripleFace₃_tripleAt :
    ((X.tripleFace₃ x y z w).app K).app (op ⦋0⦌) (tripleAt v h) =
      witnessAt (((X.curry.δ 3).app K).app (op ⦋0⦌) v) (fun j => (cellEnd_tripleFace v h 3 j).trans
        (by fin_cases j <;> rfl)) :=
  hoPullbackFunctor_map_fibreVertex _ _ v _ _

theorem tripleFace₂_tripleAt :
    ((X.tripleFace₂ x y z w).app K).app (op ⦋0⦌) (tripleAt v h) =
      witnessAt (((X.curry.δ 2).app K).app (op ⦋0⦌) v) (fun j => (cellEnd_tripleFace v h 2 j).trans
        (by fin_cases j <;> rfl)) :=
  hoPullbackFunctor_map_fibreVertex _ _ v _ _

theorem tripleFace₁_tripleAt :
    ((X.tripleFace₁ x y z w).app K).app (op ⦋0⦌) (tripleAt v h) =
      witnessAt (((X.curry.δ 1).app K).app (op ⦋0⦌) v) (fun j => (cellEnd_tripleFace v h 1 j).trans
        (by fin_cases j <;> rfl)) :=
  hoPullbackFunctor_map_fibreVertex _ _ v _ _

theorem tripleFace₀_tripleAt :
    ((X.tripleFace₀ x y z w).app K).app (op ⦋0⦌) (tripleAt v h) =
      witnessAt (((X.curry.δ 0).app K).app (op ⦋0⦌) v) (fun j => (cellEnd_tripleFace v h 0 j).trans
        (by fin_cases j <;> rfl)) :=
  hoPullbackFunctor_map_fibreVertex _ _ v _ _

end Faces

/-- Witnesses with constant paths over equal cells agree. -/
theorem witnessAt_congr {v v' : ((X.curry _⦋2⦌).obj K) _⦋0⦌} (e : v = v') (h h') :
    witnessAt (x := x) (y := y) (z := z) v h = witnessAt v' h' :=
  fibreVertex_congr e _ _

/-- The image of a witness with constant paths has constant paths. -/
theorem compSpaceMap_witnessAt (f : S ⟶ X) {a b c : S.Obj} (v : ((S.curry _⦋2⦌).obj K) _⦋0⦌)
    (h : ∀ j, cellEnd S j v = objVertex S (![a, b, c] j) K)
    (h' : ∀ j, cellEnd X j (imageCell f v) =
      objVertex X (![objMap f a, objMap f b, objMap f c] j) K) :
    ((compSpaceMap f a b c).app K).app (op ⦋0⦌) (witnessAt v h) = witnessAt (imageCell f v) h' :=
  hoPullbackFunctor_map_fibreVertex _ _ v _ _

section Lifts

variable {B : NUpleSimplicialSpace.{0} 3} {W : NUpleSimplicialSpace.{0} 2} {p q r : B.Obj}

/-- A value of a lifted strict diagram of arrows has constant paths. -/
theorem arrowsLift_app (F : W ⟶ B.curry _⦋1⦌) (hF : HasEnds F p q)
    {K : (Fin 2 → SimplexCategory)ᵒᵖ} (σ : (W.obj K) _⦋0⦌)
    (h : ∀ j, cellEnd B j ((F.app K).app (op ⦋0⦌) σ) = objVertex B (![p, q] j) K) :
    ((arrowsLift F hF).app K).app (op ⦋0⦌) σ = arrowAt ((F.app K).app (op ⦋0⦌) σ) h := by
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.surjective σ
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine (hoPullback.comp_lift (NatTrans.congr_app hF K) s).trans (hoPullback.lift_congr _ ?_
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  exact SSet.yonedaEquiv.injective
    ((SSet.yonedaEquiv_comp _ _).trans (Equiv.apply_symm_apply _ _).symm)

/-- A value of a lifted strict diagram of witnesses has constant paths. -/
theorem witnessLift_app (T : W ⟶ B.curry _⦋2⦌) (hT : HasVertices T p q r)
    {K : (Fin 2 → SimplexCategory)ᵒᵖ} (σ : (W.obj K) _⦋0⦌)
    (h : ∀ j, cellEnd B j ((T.app K).app (op ⦋0⦌) σ) = objVertex B (![p, q, r] j) K) :
    ((witnessLift T hT).app K).app (op ⦋0⦌) σ = witnessAt ((T.app K).app (op ⦋0⦌) σ) h := by
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.surjective σ
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine (hoPullback.comp_lift (NatTrans.congr_app (show T ≫ lift _ (lift _ _) =
    toPointShape W ≫ triplePoint B p q r by
      rw [triplePoint, comp_lift, comp_lift, comp_lift, comp_lift, hT.1, hT.2.1, hT.2.2]) K)
    s).trans (hoPullback.lift_congr _ ?_
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  exact SSet.yonedaEquiv.injective
    ((SSet.yonedaEquiv_comp _ _).trans (Equiv.apply_symm_apply _ _).symm)

/-- The vertices of a value of a diagram of witnesses with constant vertices. -/
theorem HasVertices.cellEnd_app {T : W ⟶ B.curry _⦋2⦌} (hT : HasVertices T p q r)
    {K : (Fin 2 → SimplexCategory)ᵒᵖ} (σ : (W.obj K) _⦋0⦌) (j : Fin 3) :
    cellEnd B j ((T.app K).app (op ⦋0⦌) σ) = objVertex B (![p, q, r] j) K := by
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.surjective σ
  have key : ∀ (i : Fin 3) (o : B.Obj),
      T ≫ B.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op = toPointShape W ≫ B.objPoint o →
      cellEnd B i ((T.app K).app (op ⦋0⦌) (SSet.yonedaEquiv s)) = objVertex B o K := fun i o e => by
    refine (SSet.yonedaEquiv_comp s _).symm.trans ((congrArg SSet.yonedaEquiv
      (congrArg (s ≫ ·) (NatTrans.congr_app e K))).trans (congrArg SSet.yonedaEquiv ?_))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _))
  fin_cases j
  exacts [key 0 _ hT.1, key 1 _ hT.2.1, key 2 _ hT.2.2]

end Lifts

end HigherFusion.SplitColimits
