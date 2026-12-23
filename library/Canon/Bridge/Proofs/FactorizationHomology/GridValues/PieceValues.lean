/-
The values of a map on families of pieces over grids and over boxes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Agree.OpensSections
import Canon.Bridge.Proofs.FactorizationHomology.GridValues.PiecesIso
import Canon.Bridge.Proofs.InfinityCat.Rectification.Transformations
import Canon.Lemmas.HigherCat.Nerve

/-!
# Values at pieces over grids

The chains of tuples of open pieces over boxes lie over the cells of the boxes, and a map on
families of pieces takes the renumbering of the pieces over grids to an invertible transformation
whose tracks renumber the cells.

## Main results

* `Canon.DiscsAndOpens.pieces_ofOpens_toNerve`
* `HigherBord.PBordFrGamma.exists_transformation_pieces`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat
open FactorizationHomology (FrFam FrOp)

noncomputable section

namespace Canon.DiscsAndOpens

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Bordism in
/-- The open pieces over boxes lie over the cells of the boxes. -/
theorem pieces_ofOpens_toNerve (M : FramedSubmanifold n (E × (Fin n → ℝ))) (k : MultiSimplex n)
    (I : IntervalGrid (fun i ↦ (k i).len) 0) :
    (nerveMap (CutBoxes.pieces M k I) ≫ (ofOpens M).ofNerve) ≫ (toGamma M).toNerve =
      nerveMap (CutBoxes.toOver k I ⋙ (Over.forget k).op ⋙ SegalGamma.ofSimplices n) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      ((Category.id_comp _).trans (Category.comp_id _)).symm

end Canon.DiscsAndOpens

namespace InfinityCat

/-- An isomorphism is an equivalence in the nerve. -/
theorem isEquivalenceEdge_mk₁_of_iso {C : Type u} [Category.{0} C] {a b : C} (e : a ≅ b) :
    IsEquivalenceEdge_o (X := nerve C) (Edge.mk' (ComposableArrows.mk₁ e.hom)) := by
  obtain ⟨h₁⟩ := (nerve.nonempty_compStruct_iff e.hom e.inv (𝟙 a)).2 e.hom_inv_id
  obtain ⟨h₂⟩ := (nerve.nonempty_compStruct_iff e.inv e.hom (𝟙 b)).2 e.inv_hom_id
  rw [nerve.edgeMk_id] at h₁ h₂
  exact isEquivalenceEdge_of_edge_eq (e := nerve.edgeMk e.hom) rfl
    ⟨⟨nerve.edgeMk e.inv, h₁, h₂⟩⟩

/-- The track of the homotopy of a transformation of functors is its component. -/
theorem track_nerveHomotopyMap {C D : Type u} [Category.{0} C] [Category.{0} D] {P R : C ⥤ D}
    (α : P ⟶ R) (v : (nerve C) _⦋0⦌) :
    (HigherCat.nerveHomotopyMap α).app (op ⦋1⦌)
        ((nerve C).σ 0 v, stdSimplex.objMk₁ (n := 1) 1) =
      ComposableArrows.mk₁ (α.app ((v : ComposableArrows C 0).obj 0)) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  show α.app _ ≫ R.map ((v : ComposableArrows C 0).map _) = _
  refine (congrArg (fun g => α.app _ ≫ R.map g) ((v : ComposableArrows C 0).map_id 0)).trans ?_
  exact (congrArg (α.app _ ≫ ·) (R.map_id _)).trans (Category.comp_id _)

end InfinityCat

namespace HigherBord.PBordFrGamma

variable {n : ℕ} {K : Fin n → SimplexCategory}
  (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)

/-- A map on families of pieces takes the pieces over grids, renumbered, to an invertible
transformation over the renumbering of the cells. -/
theorem exists_transformation_pieces {V : SSet.{u}} [Quasicategory V] {q : V ⟶ NFin.{u}}
    (F : FrOp.{u} n ⟶ V) (hF : F ≫ q = FrOp.proj n) :
    ∃ H : nerve (FactorizationHomology.Grid.{u} K (leftEnd x) (rightEnd x)) ⊗ Δ[1] ⟶ V,
      ι₀ ≫ H = nerveMap (restrictedPieces.{u} x) ≫ FrOp.ofNerve n ≫ F ∧
      ι₁ ≫ H = nerveMap (pieces.{u} x) ≫ FrOp.ofNerve n ≫ F ∧
      IsInvertibleTransformation H ∧
      ∀ v, q.app _ (track H v) = ComposableArrows.mk₁
        (FrFam.Hom.index ((piecesIso.{u} x).hom.app
          ((v : ComposableArrows (FactorizationHomology.Grid.{u} K (leftEnd x) (rightEnd x)) 0).obj
            0)) :
          (FrFam.indexFunctor n).obj _ ⟶ (FrFam.indexFunctor n).obj _) := by
  refine ⟨HigherCat.nerveHomotopyMap (piecesIso.{u} x).hom ≫ FrOp.ofNerve n ≫ F, ?_, ?_,
    (isInvertibleTransformation_iff_edges _).2 fun v => ?_, fun v => ?_⟩
  · rw [← Category.assoc, HigherCat.nerveHomotopyMap_ι₀]
  · rw [← Category.assoc, HigherCat.nerveHomotopyMap_ι₁]
  · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
      (isEquivalenceEdge_mk'_app (isEquivalenceEdge_mk₁_of_iso
        ((piecesIso.{u} x).app ((v : ComposableArrows _ 0).obj 0))) (FrOp.ofNerve n ≫ F))
    exact congrArg ((FrOp.ofNerve n ≫ F).app (op ⦋1⦌))
      (track_nerveHomotopyMap (piecesIso.{u} x).hom v).symm
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (show (FrOp.ofNerve n ≫ F) ≫ q = nerveMap (FrFam.indexFunctor.{u} n) by
        rw [Category.assoc, hF, FrOp.ofNerve_comp_proj]) (op ⦋1⦌)) _).trans ?_
    refine (congrArg ((nerveMap (FrFam.indexFunctor.{u} n)).app (op ⦋1⦌))
      (track_nerveHomotopyMap (piecesIso.{u} x).hom v)).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end HigherBord.PBordFrGamma
