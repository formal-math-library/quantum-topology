/-
The value at the non-bounding circle is the dimension of the value at the point.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.FirstDirection
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.NonBounding.CurveDimension
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.NonBounding.CurveTheory
import Canon.Lemmas.FurtherProofs.TVRT.NonBounding.CirclePath

/-!
# The value at the non-bounding circle

Let a framed theory of dimension three take values in a symmetric monoidal complete space.  For
every exact pairing at its value at the point, coevaluation, braiding and evaluation compose to a
1-morphism in the class of the value at the non-bounding circle: this circle is the framed unit
circle times a plane, and the theory restricts to a theory of framed curves.

## Main results

* `FurtherProofs.TVRT.truncArrowClass_nonBoundingCircle`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord
open HigherCat.NUpleSimplicialSpace
open HigherFusion (nonBoundingCircle)
open CobordismLow.DimensionOne (levelEdge arrowLevel)
open CobordismLow.DualLink (hoArrow hoArrow_homMk)
open FusionFieldTheory.Dualizable

noncomputable section

namespace FurtherProofs.TVRT

/-- The two classes of edges of a morphism agree. -/
theorem edgeClass_hoArrow {X : NUpleSimplicialSpace.{0} 1} (h : IsSegalSpace X.zeroSlice)
    (hX : IsCompleteNFoldSegal X) {p q : hoCat X} (f : p ⟶ q) :
    (hoArrow h f).edgeClass = arrowClass hX (x := p.as) (y := q.as) f := by
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq h (x := p.as) (y := q.as) f
  exact (congrArg HoArrow.edgeClass (hoArrow_homMk h a)).trans
    ((SSet.mapπ₀_mk _ _).trans (arrowClass_homMk hX a).symm)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The place of the arrows of the truncation among the levels. -/
def truncArrow : truncArrowIndex ⟶ truncLevel fun _ => ⦋1⦌ :=
  (appendZeroFunctor 2 1).map ((appendZeroFunctor 1 1).map arrowLevel.2.unop)

/-- The edge of an arrow of the truncation is its restriction. -/
theorem levelEdge_truncOne (v : (((truncOne A).obj (1 : ℕ)).obj (op fun _ => ⦋1⦌)) _⦋0⦌) :
    levelEdge (G := Functor.uncurry.obj (truncOne A)) v =
      ((A.obj (1 : ℕ)).map truncArrow.op).app (op ⦋0⦌) v :=
  congrArg (fun t : (truncOne A).obj (1 : ℕ) ⟶ (truncOne A).obj (1 : ℕ) =>
    (t.app (op fun _ => ⦋1⦌) ≫ ((truncOne A).obj (1 : ℕ)).map arrowLevel.2).app (op ⦋0⦌) v)
      ((truncOne A).map_id _)

/-- **The value at the non-bounding circle is the dimension of the value at the point**: for every
exact pairing at the value at the point, the class of the value at the circle is that of the
composite of coevaluation, braiding and evaluation. -/
theorem truncArrowClass_nonBoundingCircle (hA : IsSymmetricMonoidalComplete A)
    [MonoidalCategory (hoCat ((truncOne A).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((truncOne A).obj (1 : ℕ)))]
    (hI : Nonempty (InducedComparisons (truncOne A)))
    (Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj) {X Y : hoCat ((truncOne A).obj (1 : ℕ))}
    (p : ExactPairing X Y)
    (hX : objClass X = SSet.π₀.mk ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z)) :
    truncArrowClass hA (p.coevaluation' ≫ (β_ X Y).hom ≫ p.evaluation') =
      SSet.mapπ₀ (edgeLevelMap (A.obj (1 : ℕ)))
        (SSet.π₀.mk ((symmMonoidalFun.evalAt A (op _) nonBoundingCircle).app (op ⦋0⦌) Z)) := by
  have hT := isSymmetricMonoidalComplete_truncOne hA
  have hpt : SSet.π₀.mk X.as =
      SSet.π₀.mk ((PBordFrGamma.evalPoint 1 (truncOne A)).app (op ⦋0⦌) (curveTheory Z)) :=
    (isWeakEquivalence_of_isIso ((A.obj (1 : ℕ)).map truncVertex.op)).bijective_mapπ₀.1
      (hX.trans ((objClass_curveTheory Z).symm.trans (SSet.mapπ₀_mk _ _).symm))
  let v := (symmMonoidalFun.evalAt A _ spaceCircle).app (op ⦋0⦌) Z
  have h : arrowClass (hT.2 (1 : ℕ)) (p.coevaluation' ≫ (β_ X Y).hom ≫ p.evaluation') =
      SSet.π₀.mk (((A.obj (1 : ℕ)).map truncArrow.op).app (op ⦋0⦌) v) :=
    (arrowClass_dimension hT hI (curveTheory Z) p hpt).trans (congrArg SSet.π₀.mk
      ((congrArg levelEdge (evalAt_curveTheory Z _ cutCircle)).trans (levelEdge_truncOne v)))
  have hc : SSet.π₀.mk ((symmMonoidalFun.evalAt A (op _) nonBoundingCircle).app (op ⦋0⦌) Z) =
      SSet.π₀.mk (((A.obj (1 : ℕ)).map levelHom.op).app (op ⦋0⦌) v) :=
    π₀_mk_evalAt_eq_map Z levelHom.op π₀_mk_nonBoundingCircle
  refine (congrArg (SSet.mapπ₀ ((A.obj (1 : ℕ)).map truncEdge.op))
    ((edgeClass_hoArrow _ (hT.2 (1 : ℕ)) _).trans h)).trans (Eq.trans ?_
      (congrArg (SSet.mapπ₀ (edgeLevelMap (A.obj (1 : ℕ)))) hc).symm)
  refine (mapπ₀_map_map truncArrow truncEdge v).trans (Eq.trans ?_
    (mapπ₀_map_map levelHom (columnIndex.hom.app ⦋1⦌) v).symm)
  exact congrArg (fun u : edgeIndex ⟶ truncLevel fun _ => ⦋1⦌ =>
    SSet.π₀.mk (((A.obj (1 : ℕ)).map u.op).app (op ⦋0⦌) v)) (hom_three_ext rfl
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))

end FurtherProofs.TVRT
