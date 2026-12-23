/-
Horizontal parts of simplices in the strict line.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LinePoints
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Lowering
import Canon.Lemmas.HigherCat.InvertibleComponent

/-!
# Horizontal parts of simplices in the strict line

The first short side of a split arrow of the undercategory has degenerate vertical side, and a
simplex of the undercategory of the first two directions in the strict line has, at the grid
without steps, that simplex as its undercategory part. So the first sides of split arrows are
horizontal edges of the strict line.

## Main results

* `FusionFieldTheory.CosliceTwo.linePoint_underAt`: the undercategory part.
* `FusionFieldTheory.CosliceTwo.isHorizontalEdge_linePoint_split`: **horizontal edges
  of the strict line.**
-/

open CategoryTheory Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (total lineFunctor lineIndex diagramMap decalageMap splitEdge
  skewMap_restrict skewMap_diagramMap restrict restrict_levMap restrict_congr map_restrict verEdge)
open SimplexCategory (σ δ const)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ)

/-- **The first side of a split arrow is horizontal.** -/
theorem isHorizontalEdge_split
    (e : ((total (Codiagonal.decalage C) r) _⦋1⦌) _⦋0⦌) :
    IsHorizontalEdge C r ((splitEdge r (Codiagonal.decalage C) ≫
      (total (Codiagonal.decalage C) r).map (δ (2 : Fin 3)).op).app (op ⦋0⦌) e) := by
  let D := Codiagonal.decalage C
  have h : Codiagonal.IsBelow (const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) (const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) :=
    Codiagonal.isBelow_const_last _ _
  have hK : (splitEdge r D ≫ (total D r).map (δ (2 : Fin 3)).op) ≫ verEdge D r =
      restrict D r (const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) (const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) h ≫
        Codiagonal.levMap D r (𝟙 ⦋0⦌) (σ (0 : Fin 1)) := by
    rw [Category.assoc, map_restrict, skewMap_restrict]
    exact (restrict_congr (by decide) (by decide) _).trans (restrict_levMap _ _ _ _ _).symm
  delta IsHorizontalEdge
  rw [← NatTrans.comp_app_apply, hK, NatTrans.comp_app_apply]
  exact isInvertible_degenerate _ _

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The section of the first row is over the undercategory. -/
theorem zeroPinned_toUnder (n : SimplexCategory) :
    ((zeroPinned Z).app (m : SegalGamma)).app (op n) ≫
        (((toUnder Z).app (op n)).app (m : SegalGamma)).app (op (zeroIndex 2)) = 𝟙 _ := by
  rw [toUnder_app_app_app, zeroPinned_app_app]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (pinObjects_ι ((basePinned Z).obj (m : SegalGamma)) (op n))).trans
      (Category.id_comp _)))).trans (hoPullback.lift_fst (congrArg
        (fun t ↦ t.app ((m : SegalGamma), op n)) (zeroBase_spec Z))))

/-- The undercategory of the first two directions at the grid of the strict line. -/
abbrev pointGridMap : firstTwo.obj Z ⟶ pointGrid Z :=
  (gridPowerZeroIso Z).hom ≫ (gridPower Z).map (toZero pointGridIndex).op

/-- **A simplex in the strict line has that simplex as its undercategory part.** -/
theorem linePoint_underAt (n : SimplexCategory) :
    linePoint Z m n ≫ underAt Z m n pointGridIndex =
      (diagramMap (decalageMap (pointGridMap Z))).app (lineIndex m n) := by
  let U := Codiagonal.underFunctor.map (gridPowerZeroIso Z).hom
  have hnat := (((toUnder Z).app (op n)).app (m : SegalGamma)).naturality
    (toZero pointGridIndex).op
  delta linePoint underAt
  refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hnat).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((U.app _).app _ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (zeroPinned_toUnder Z m n)).trans (Category.id_comp _)))).trans ?_
  refine Eq.trans ?_ (congrArg (fun t : Codiagonal.underFunctor.obj _ ⟶ _ ↦
    (t.app (m : SegalGamma)).app (op (lineFunctor.obj n)))
      (Codiagonal.underFunctor.map_comp (gridPowerZeroIso Z).hom
        ((gridPower Z).map (toZero pointGridIndex).op)).symm)
  rfl

variable {K : SSet.{0}}

/-- **The first sides of split arrows are horizontal edges of the strict line.** -/
theorem isHorizontalEdge_linePoint_split
    (e : K ⟶ (total (Codiagonal.decalage (firstTwo.obj Z)) m).obj (op ⦋1⦌)) (t : K _⦋0⦌) :
    IsHorizontalEdge (pointGrid Z) m (underEdge Z m pointGridIndex
      ((e ≫ (splitEdge m (Codiagonal.decalage (firstTwo.obj Z)) ≫
        (total (Codiagonal.decalage (firstTwo.obj Z)) m).map (δ (2 : Fin 3)).op) ≫
          linePoint Z m ⦋1⦌).app (op ⦋0⦌) t)) := by
  let α := decalageMap (pointGridMap Z)
  have hK : (e ≫ (splitEdge m (Codiagonal.decalage (firstTwo.obj Z)) ≫
      (total (Codiagonal.decalage (firstTwo.obj Z)) m).map (δ (2 : Fin 3)).op) ≫
        linePoint Z m ⦋1⦌) ≫ underAt Z m ⦋1⦌ pointGridIndex =
      (e ≫ (diagramMap α).app (lineIndex m ⦋1⦌)) ≫
        splitEdge m (Codiagonal.decalage (pointGrid Z)) ≫
          (total (Codiagonal.decalage (pointGrid Z)) m).map (δ (2 : Fin 3)).op := by
    rw [Category.assoc, Category.assoc, Category.assoc, linePoint_underAt]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (e ≫ ·) ?_
    refine (congrArg (_ ≫ ·) ((diagramMap α).naturality (Codiagonal.lineMap m _))).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (skewMap_diagramMap _ α)).trans (Category.assoc _ _ _))
  have key := isHorizontalEdge_split (pointGrid Z) m
    ((e ≫ (diagramMap α).app (lineIndex m ⦋1⦌)).app (op ⦋0⦌) t)
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hK (op ⦋0⦌)) t
  delta underEdge
  exact (congrArg (IsHorizontalEdge (pointGrid Z) m) e₂).mpr key

end FusionFieldTheory.CosliceTwo
