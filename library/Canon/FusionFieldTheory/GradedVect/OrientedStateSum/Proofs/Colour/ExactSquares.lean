/-
Pinned squares with columns standing still and a given cell.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactColumns
import Canon.CobordismGeneral.Algebras.Proofs.ArrowClasses
import Canon.FusionFieldTheory.Proofs.LaxCoslice.PinnedSquareRows
import Canon.FusionFieldTheory.Proofs.Extension.RowPasting

/-!
# Exact squares of given cells

In the pinned space of an injectively fibrant diagram with Segal rows a square whose corners are
pins is moved, fixing its rows, to one whose columns stand still at these pins: the columns with
given ends are contractible. So a cell between pinned edges with the same pins is the cell of a
square with columns standing still.

## Main results

* `FusionFieldTheory.BicatCoslice.exists_exactSquare`: **squares with columns standing still.**
* `FusionFieldTheory.BicatCoslice.exists_exactEdgeHom`: **the exact square of a cell.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat.Bridge HomotopicalAlgebra
open HigherCat hiding cellIndex
open CobordismLow CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Algebras
open FusionFieldTheory.Extension
open MonoidalCategory CartesianMonoidalCategory SSet.modelCategoryQuillen
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.BicatCoslice

variable {Z : Local.Diagram 2} (hF : Canon.IsInjectivelyFibrant Z)
  (hrows : ∀ a, IsSegalSpace ((diagramCells Z).obj a))

include hF hrows in
/-- **Squares with columns standing still.** A pinned square with given pins at its corners has
the cell of one whose columns stand still at these pins. -/
theorem exists_exactSquare (x : Fin 2 → levelPoint (pinned (diagramCells Z)) 0)
    (k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hk : ∀ i l, rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) (columnAt i k) = x i) :
    ∃ k' : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌,
      (∀ i, columnAt i k' = degenerateColumn 1 (x i)) ∧
      HoArrow.ofEdge (X := pinned (diagramCells Z) _⦋1⦌) k' = HoArrow.ofEdge k := by
  let P := pinned (diagramCells Z)
  let ι := pinnedι (diagramCells Z)
  let ι₀₁ := (ι.app (op ⦋0⦌)).app (op ⦋1⦌)
  let q := arrowEndsMap (P _⦋0⦌)
  have := fun i => kanComplex_columnLoops hF (x i)
  have := kanComplex_stdSimplex_zero.{0}
  -- the two columns in the columns with given ends
  have hends : ∀ i (c : ((P _⦋0⦌) _⦋1⦌) _⦋0⦌),
      (∀ l, rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) c = x i) →
        (SSet.const c : Δ[0] ⟶ _) ≫ q = 𝟙 _ ≫ lift (SSet.const (x i)) (SSet.const (x i)) := by
    intro i c h
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [q, arrowEndsMap, Category.id_comp, SSet.const_comp]
    exacts [congrArg SSet.const (h 0), congrArg SSet.const (h 1)]
  have hdeg : ∀ i l, rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) (degenerateColumn 1 (x i)) = x i :=
    fun i l => (rowAt_degenerateColumn _ _).trans (degenerateColumn_zero _)
  let pt : ∀ i (c : ((P _⦋0⦌) _⦋1⦌) _⦋0⦌),
      (∀ l, rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) c = x i) → (columnLoops (x i)) _⦋0⦌ :=
    fun i c h => SSet.yonedaEquiv (pullback.lift (SSet.const c) (𝟙 _) (hends i c h))
  have hpt : ∀ i c h, (SSet.const (pt i c h) : Δ[0] ⟶ _) ≫ pullback.fst _ _ = SSet.const c := by
    intro i c h
    rw [SSet.const_comp]
    refine congrArg SSet.const ?_
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hedge : ∀ i, Nonempty (SSet.Edge (pt i _ (hk i)) (pt i _ (hdeg i))) := fun i =>
    nonempty_edge_of_π₀_mk_eq _
      ((isWeakEquivalence_columnLoops hF hrows (x i)).bijective_mapπ₀.1 ((SSet.mapπ₀_mk _ _).trans
        ((congrArg SSet.π₀.mk
          ((SSet.stdSimplex.objEquiv (n := ⦋0⦌) (m := op ⦋0⦌)).injective
            (Subsingleton.elim _ _))).trans (SSet.mapπ₀_mk _ _).symm)))
  let g : ∀ i, Δ[1] ⟶ (P _⦋0⦌) _⦋1⦌ := fun i =>
    SSet.yonedaEquiv.symm (hedge i).some.edge ≫ pullback.fst _ _
  have hg₀ : ∀ i, intervalVertex 0 ≫ g i = SSet.const (columnAt i k) := fun i => by
    rw [← Category.assoc, intervalVertex_zero_comp_edge, hpt i _ (hk i)]
  have hg₁ : ∀ i, intervalVertex 1 ≫ g i = SSet.const (degenerateColumn 1 (x i)) := fun i => by
    rw [← Category.assoc, intervalVertex_one_comp_edge, hpt i _ (hdeg i)]
  have hgr : ∀ i l, g i ≫ (P _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ l).op =
      SSet.const (x i) := by
    intro i l
    have h := pullback.condition (f := q)
      (g := (lift (SSet.const (x i)) (SSet.const (x i)) : Δ[0] ⟶ _))
    have h' : pullback.fst _ _ ≫ (P _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ l).op =
        (SSet.const (x i) : columnLoops (x i) ⟶ _) := by
      fin_cases l
      · exact (congrArg (pullback.fst _ _ ≫ ·) (lift_fst _ _)).symm.trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) h).trans
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
              (SSet.comp_const _ _)))))
      · exact (congrArg (pullback.fst _ _ ≫ ·) (lift_snd _ _)).symm.trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) h).trans
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
              (SSet.comp_const _ _)))))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans (SSet.comp_const _ _))
  -- the square moved along them, with its rows
  let rim : ∀ i, Δ[1] ⟶ Z.obj (rimPiece i) := fun i ↦
    match i with
    | .inl l => SSet.const (imageAt ι (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) k))
    | .inr i => g i ≫ ι₀₁
  obtain ⟨w, hw₀, hw⟩ := exists_path_of_faces hF rimFace rimDeg rimDeg_rimFace rim
    (fun f i j hi hj => comp_rimDeg_eq rim (fun l i => by
      change SSet.const _ ≫ Z.map (columnHom 0 i) = (g i ≫ ι₀₁) ≫ Z.map (rowHom 0 l)
      refine (SSet.const_comp _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        ((congrArg (g i ≫ ·)
          ((ι.app (op ⦋0⦌)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ l).op).symm).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hgr i l)).trans
              (SSet.const_comp _ _))))).symm)
      exact congrArg SSet.const ((columnAt_imageAt ι i _).trans
        (congrArg (imageAt ι) ((columnAt_rowAt _ i k).trans (hk i l))))) f i j hi hj)
    (imageAt ι k) (by
      rintro (l | i)
      · exact (SSet.comp_const _ _).trans ((congrArg SSet.const (rowAt_imageAt ι _ k).symm).trans
          (SSet.const_comp _ _).symm)
      · change intervalVertex 0 ≫ g i ≫ ι₀₁ = _
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ι₀₁) (hg₀ i)).trans
          ((SSet.const_comp _ _).trans ((congrArg SSet.const (columnAt_imageAt ι i k).symm).trans
            (SSet.const_comp _ _).symm))))
  -- with its pins
  let G : Fin 2 → ((P _⦋0⦌) _⦋1⦌) _⦋1⦌ := fun i => SSet.yonedaEquiv (g i)
  obtain ⟨K, hK, hKc⟩ := exists_pinned_gridFamily (Y := diagramCells Z) (a := 1) (b := 1) (n := 1)
    (SSet.yonedaEquiv w) G fun i =>
      ((SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv (hw (.inr i))).trans
        (SSet.yonedaEquiv_comp _ _))).symm
  have hconst : ∀ {A : SSet.{0}} (a : A _⦋0⦌),
      SSet.yonedaEquiv (SSet.const a : Δ[1] ⟶ A) =
        A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a := fun a => rfl
  have hrowG : ∀ l i, rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) (G i) =
      ((P _⦋0⦌) _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (x i) := fun l i =>
    (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv (hgr i l)).trans
      (hconst _))
  have himage : ∀ j : Fin 2, imageAt ι (((P _⦋1⦌) _⦋1⦌).δ j K) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ w) := fun j => by
    refine (SSet.δ_naturality_apply ((ι.app (op ⦋1⦌)).app (op ⦋1⦌)) j K).trans ?_
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg (((diagramCells Z _⦋1⦌) _⦋1⦌).δ j) hK
  have hcolumn : ∀ (j : Fin 2) i, columnAt i (((P _⦋1⦌) _⦋1⦌).δ j K) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ g i) := fun j i => by
    refine (SSet.δ_naturality_apply
      ((P.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋1⦌)) j K).trans ?_
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg (((P _⦋0⦌) _⦋1⦌).δ j) (hKc i)
  have hv : ∀ {A : SSet.{0}} (p : Δ[1] ⟶ A) (j : Fin 2) (a : A _⦋0⦌),
      intervalVertex (1 - j) ≫ p = SSet.const a → SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ p) = a :=
    fun p j a h => by
      have e : SSet.stdSimplex.δ j = intervalVertex (1 - j) := by
        fin_cases j
        exacts [SSet.stdSimplex.δ_zero_eq_const, SSet.stdSimplex.δ_one_eq_const]
      rw [e, h, SSet.yonedaEquiv_const]
  have hsrc : ((P _⦋1⦌) _⦋1⦌).δ 1 K = k := pinned_gridFamily_ext
    ((himage 1).trans (hv w 1 _ hw₀)) fun i => (hcolumn 1 i).trans (hv (g i) 1 _ (hg₀ i))
  refine ⟨((P _⦋1⦌) _⦋1⦌).δ 0 K, fun i => (hcolumn 0 i).trans (hv (g i) 0 _ (hg₁ i)), ?_⟩
  have hrow : ∀ l, rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) K =
      ((P _⦋1⦌) _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) k) := fun l => by
    refine pinned_gridFamily_ext ?_ fun i => ?_
    · refine (rowAt_imageAt ι _ K).symm.trans ((congrArg (rowAt _) hK).trans ?_)
      refine ((SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
        (hw (.inl l))).trans (hconst _))).trans ?_
      exact (NatTrans.naturality_apply ((ι.app (op ⦋1⦌)).app (op ⦋0⦌))
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _).symm
    · refine (columnAt_rowAt _ i K).trans ((congrArg (rowAt _) (hKc i)).trans
        ((hrowG l i).trans ?_))
      refine Eq.trans (congrArg _ ((columnAt_rowAt _ i k).trans (hk i l)).symm) ?_
      exact (NatTrans.naturality_apply ((P.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌))
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _).symm
  have := fibration_arrowEndsMap_pinned hF
  exact (ofEdge_eq_ofEdge_iff.2 ⟨SSet.Edge.mk K hsrc rfl, hrow 0, hrow 1⟩).symm

variable (hcols : ∀ b, IsSegalSpace (diagramCells Z ⋙ (evaluation _ _).obj b))

include hF in
/-- **The exact square of a cell** between two 1-morphisms with the same pins: its columns stand
still at the pins. -/
theorem exists_exactEdgeHom {a b : MarkedBicat (isMarked_pinned hrows hcols)} {F G : a ⟶ b}
    {x : Fin 2 → levelPoint (pinned (diagramCells Z)) 0}
    (hFx : ∀ i, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) F.edge = x i)
    (hGx : ∀ i, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) G.edge = x i) (β : F ⟶ G) :
    ∃ (k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (hs : edgeSource (pinned (diagramCells Z) _⦋1⦌) k = F.edge)
      (ht : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k = G.edge),
      (∀ i, columnAt i k = degenerateColumn 1 (x i)) ∧
      (HoPoint.edgeHom (p := F.point) (q := G.point) k hs ht : F ⟶ G) = β := by
  have := fibration_arrowEndsMap_pinned hF
  obtain ⟨k, hs, ht, rfl⟩ := CobordismGeneral.Algebras.exists_π₀_mk_point_eq
    (X := pinned (diagramCells Z) _⦋1⦌) β
  have hk : ∀ i l, rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) (columnAt i k) = x i := by
    intro i l
    refine (columnAt_rowAt _ i k).symm.trans ?_
    fin_cases l
    exacts [(congrArg (columnAt i) hs).trans (hFx i), (congrArg (columnAt i) ht).trans (hGx i)]
  obtain ⟨k', hk', he⟩ := exists_exactSquare hF hrows x k hk
  refine ⟨k', (congrArg HoArrow.src he).trans hs, (congrArg HoArrow.tgt he).trans ht, hk',
    HoPoint.arrow_injective ?_⟩
  exact (HoPoint.arrow_edgeHom _ _ _).trans (he.trans (HoPoint.arrow_edgeHom _ hs ht).symm)

end FusionFieldTheory.BicatCoslice

end
