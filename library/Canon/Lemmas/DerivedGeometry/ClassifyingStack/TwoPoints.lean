import Canon.DerivedGeometry.ClassifyingStack
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Point
import Mathlib.CategoryTheory.Groupoid.Discrete

/-!
# The constant prestack with two points

The prestack with two points over every animated algebra, and a map to it from the classifying
prestack of an affine group.

## Main results

* `DerivedGeometry.twoPointPrestack`: the constant prestack with two points.
* `DerivedGeometry.twoPointPrestack.isEmpty_edge`: no edge joins the two points.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The constant prestack with two points. -/
def twoPointPrestack : Prestack k :=
  ⟨Over.mk (fst (animatedAlgebras k) (nerve (Discrete (ULift.{u + 1} Bool)))), by
    have : SSet.KanComplex (nerve (Discrete (ULift.{u + 1} Bool))) :=
      HigherCat.kanComplex_nerve_of_groupoid _
    exact MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (IsPullback.of_is_product' (tensorProductIsBinaryProduct _ _)
        SSet.stdSimplex.isTerminalObj₀).flip
      (InfinityFoundations.leftFibrations_toPoint _)⟩

namespace twoPointPrestack

/-- The point named by `b`, over every algebra. -/
def sect (b : Bool) : Prestack.point k ⟶ twoPointPrestack k :=
  ObjectProperty.homMk (Over.homMk
    (lift (𝟙 (animatedAlgebras k)) (SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up b)))))
    (lift_fst _ _))

/-- The map from the classifying prestack of an affine group to the point named by `b`. -/
def ofClassifying (H : Type u) [CommRing H] [HopfAlgebra k H] (b : Bool) :
    classifyingPoints k H ⟶ (twoPointPrestack k).obj :=
  Over.homMk
    (lift (classifyingPoints k H).hom
      (SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up b)))))
    (lift_fst _ _)

variable {k}

/-- No edge joins the two points. -/
theorem isEmpty_edge {x y : (twoPointPrestack k).points _⦋0⦌}
    (hx : x.2 = nerveEquiv.symm (Discrete.mk (ULift.up false)))
    (hy : y.2 = nerveEquiv.symm (Discrete.mk (ULift.up true))) : IsEmpty (SSet.Edge x y) := by
  refine ⟨fun e => ?_⟩
  let f : SSet.Edge x.2 y.2 := e.map (snd _ _)
  have h : (f.edge.obj 0 : Discrete (ULift.{u + 1} Bool)).as = (f.edge.obj 1).as :=
    Discrete.eq_of_hom (f.edge.map' 0 1)
  have a : f.edge.obj 0 = Discrete.mk (ULift.up false) := congrArg nerveEquiv (f.src_eq.trans hx)
  have b : f.edge.obj 1 = Discrete.mk (ULift.up true) := congrArg nerveEquiv (f.tgt_eq.trans hy)
  rw [a, b] at h
  exact Bool.false_ne_true (congrArg ULift.down h)

/-- The trivial torsor sent to one point is not the section named by the other. -/
theorem not_isTrivialTorsorPoint (H : Type u) [CommRing H] [HopfAlgebra k H] :
    ¬ IsTrivialTorsorPoint k H (ofClassifying k H false) (sect k true) := fun ⟨e⟩ => by
  refine (isEmpty_edge ?_ ?_).false e
  · change (SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up false))) :
      (classifyingPoints k H).left ⟶ nerve (Discrete (ULift.{u + 1} Bool))).app (op ⦋0⦌)
        (trivialTorsor k H) = _
    exact InfinityCat.const_app_zero _ _
  · change (SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up true))) :
      animatedAlgebras k ⟶ nerve (Discrete (ULift.{u + 1} Bool))).app (op ⦋0⦌)
        ((toAnimated k).app _ (algebraVertex (groundSemifree k))) = _
    exact InfinityCat.const_app_zero _ _

end twoPointPrestack

end DerivedGeometry

end
