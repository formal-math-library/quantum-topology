import Canon.CobordismSingularities.Structured.Evaluation
import Canon.CobordismSingularities.Structured.OfFramed
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Comparing the cones of a framed datum with those of its structured datum

The cone on the link at a label of a framed singularity datum is a cell of its bordisms; that of
the structured datum is the product of the half-interval with the link, moved by a smoothing, at
the standard frame over the label.  A span of maps of bordisms sends cones to cones up to paths
when one cell of its apex goes into the component of the first by one leg and into that of the
second by the other.

## Main definitions

* `CobordismSingularities.SendsConesToCones X f g`: the span `(f, g)` sends the cones of `X` to
  those of its structured datum, up to paths.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

namespace CobordismSingularities

/-- A span of maps `f` to the bordisms of a framed datum `X` of length `k + 1` and `g` to those of
its structured datum sends the cone on the link at every label `x` of the greatest codimension to
the cones there: the standard frame over `x` has a smoothing, and some cell of the apex goes by `f`
into the component of that cone and by `g`, at every smoothing of this frame, into the component of
the product of the half-interval with the smoothed link.  So the cones at the smoothings of the
standard frame have one component, that of the image of the cell.

See more: lurie-classification-tft-cobordism-hypothesis p.98
See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: a single map is the span with f = id; the frame at a label is the standard basis of the trivial bundle; it is required to have a smoothing, so the condition is vacuous at no label; components are π₀ of the space of cells of multi-index (1, …, 1, 0, …, 0) with k + 1 ones. -/
def SendsConesToCones {n k : ℕ} (X : SingularityDatum n (k + 1))
    {W : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (f : W ⟶ X.bord)
    (g : W ⟶ X.toStructured.bord) : Prop :=
  ∀ x : X.Label (Fin.last (k + 1)),
    let standardFrame : X.toStructured.TopFrame :=
      ⟨WithTopology.toTopology ⊥ x, EuclideanSpace.basisFun (Fin (n - (k + 1))) ℝ⟩
    (∃ s, X.toStructured.forgetSmoothing.app (op ⦋0⦌) s =
        ContinuousMap.const (ExtSimplex 0) standardFrame) ∧
    ∃ w : ((W.obj (1 : ℕ)).obj (op (morphismIndex n (k + 1)))) _⦋0⦌,
      SSet.π₀.mk (((f.app (1 : ℕ)).app (op (morphismIndex n (k + 1)))).app (op ⦋0⦌) w) =
          SSet.π₀.mk (X.cone x) ∧
        ∀ s, X.toStructured.forgetSmoothing.app (op ⦋0⦌) s =
            ContinuousMap.const (ExtSimplex 0) standardFrame →
          SSet.π₀.mk (((g.app (1 : ℕ)).app (op (morphismIndex n (k + 1)))).app (op ⦋0⦌) w) =
            SSet.π₀.mk (X.toStructured.cone s)

end CobordismSingularities
