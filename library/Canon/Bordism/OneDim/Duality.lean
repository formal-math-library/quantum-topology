/-
The coevaluation and evaluation bordisms of the oriented bordism category of dimension one, and
the evaluation and coevaluation maps of a one-dimensional oriented topological quantum field
theory.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Cylinder
import Canon.Bordism.Relabel
import Canon.Bordism.TQFT
import Canon.Manifold.Orientation.Euclidean

/-!
# Duality in the oriented bordism category of dimension one

The oriented bordism category of dimension one has two connected objects, the point with its
positive and with its negative orientation, and its only connected bordism with boundary is the
interval.  Both end points of the interval can be put in the target, or both in the source:
these are the coevaluation and the evaluation bordism, which exhibit the negative point as the
dual of the positive point.  A one-dimensional oriented topological quantum field theory `Z`
sends the two readings of the interval to a pairing `Z(pt⁺) ⊗ Z(pt⁻) ⟶ 𝟙` and a copairing
`𝟙 ⟶ Z(pt⁻) ⊗ Z(pt⁺)`.

## Main definitions

* `BordismB.positivePoint`, `BordismB.negativePoint`: the two oriented points.
* `BordismB.evaluationInterval`, `BordismB.coevaluationInterval`: the interval with both end
  points incoming, a bordism from `pt⁺ ⊔ pt⁻` to the empty manifold, and with both end points
  outgoing, a bordism from the empty manifold to `pt⁻ ⊔ pt⁺`.
* `BordismB.coevaluationEvaluation`: the pair of the coevaluation `∅ ⟶ pt⁺ ⊔ pt⁻` and the
  evaluation `pt⁺ ⊔ pt⁻ ⟶ ∅` of the bordism category.
* `BordismB.TQFT.evaluationCoevaluation Z`: the evaluation and the coevaluation map of `Z`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe v u

namespace BordismB

open ClosedOrientedManifold

/-- The point with positive orientation: the one-point manifold `ℝ⁰` with its standard
orientation. -/
def positivePoint : ClosedOrientedManifold 0 where
  carrier := EuclideanSpace ℝ (Fin 0)
  orientation := Manifold.Orientation.euclidean 0

/-- The point with negative orientation: the positive point with the opposite orientation. -/
abbrev negativePoint : ClosedOrientedManifold 0 :=
  positivePoint.reverse

/-- The interval with both end points incoming, a bordism from `pt⁺ ⊔ pt⁻` to the empty
manifold: the cylinder `[0, 1] × pt⁺`, whose end point `0` is the positive point and whose end
point `1`, bent to the incoming side, is the negative point. -/
def evaluationInterval :
    BordismB (positivePoint.sum negativePoint) (ClosedOrientedManifold.empty 0) :=
  (cylinder positivePoint).bendOut.relabelIn (sumComm positivePoint negativePoint)
    (preserves_sumComm positivePoint negativePoint)

/-- The interval with both end points outgoing, a bordism from the empty manifold to
`pt⁻ ⊔ pt⁺`: the cylinder `[0, 1] × pt⁺`, whose end point `1` is the positive point and whose
end point `0`, bent to the outgoing side, is the negative point. -/
def coevaluationInterval :
    BordismB (ClosedOrientedManifold.empty 0) (negativePoint.sum positivePoint) :=
  (cylinder positivePoint).bendIn.relabelOut (sumComm positivePoint negativePoint)
    (preserves_sumComm positivePoint negativePoint)

/-- The **coevaluation and evaluation bordisms** of the oriented bordism category of dimension
one, as the pair `(coev, ev)` of a morphism `coev` from the empty manifold to `pt⁺ ⊔ pt⁻` and a
morphism `ev` from `pt⁺ ⊔ pt⁻` to the empty manifold.  Both are classes of one oriented
interval, `[0, 1] × pt⁺` with its product orientation.  For `coev` the two end points are
outgoing: the end point `1` is the positive point and the end point `0` the negative point.
For `ev`, the time reversal of `coev`, the two end points of the same oriented interval are
incoming, with the opposite signs: the end point `0` is the positive point and the end point
`1` the negative point.

See more: freed-cobordism-hypothesis p.12
See more: freed-cobordism-hypothesis p.13
Convention: a morphism is a bordism up to orientation-preserving diffeomorphism compatible with the collars; the collar of an incoming end preserves the orientation of `ℝ≥0 × end` and that of an outgoing end reverses it, so an outgoing end is oriented by the outward normal. -/
def coevaluationEvaluation :
    (𝟙_ (ClosedOrientedManifold 0) ⟶ positivePoint ⊗ negativePoint) ×
      (positivePoint ⊗ negativePoint ⟶ 𝟙_ (ClosedOrientedManifold 0)) :=
  (Hom.mk (cylinder positivePoint).bendIn, Hom.mk evaluationInterval)

namespace TQFT

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-- The **evaluation and coevaluation maps** of a one-dimensional oriented topological quantum
field theory `Z`, as the pair `(B, B∨)`.  The evaluation `B : Z(pt⁺) ⊗ Z(pt⁻) ⟶ 𝟙` is the
value of `Z` on the interval with both end points incoming, and the coevaluation
`B∨ : 𝟙 ⟶ Z(pt⁻) ⊗ Z(pt⁺)` is its value on the interval with both end points outgoing; the
tensor and unit comparisons of `Z` identify the values of `Z` on `pt⁺ ⊔ pt⁻`, on `pt⁻ ⊔ pt⁺`
and on the empty manifold with the two tensor products and with the unit object.

See more: freed-remarks-chern-simons p.12
See more: freed-remarks-chern-simons p.11
Convention: the theory takes values in any symmetric monoidal category, the source's case being abelian groups with unit `ℤ`; the interval read with one end point on each side is an identity of the bordism category, so the source's assumption on it holds for every theory. -/
def evaluationCoevaluation (Z : TQFT 0 D) :
    (Z.obj positivePoint ⊗ Z.obj negativePoint ⟶ 𝟙_ D) ×
      (𝟙_ D ⟶ Z.obj negativePoint ⊗ Z.obj positivePoint) :=
  (μ Z.toFunctor positivePoint negativePoint ≫
      Z.map (Hom.mk evaluationInterval :
        positivePoint ⊗ negativePoint ⟶ 𝟙_ (ClosedOrientedManifold 0)) ≫
      η Z.toFunctor,
    ε Z.toFunctor ≫
      Z.map (Hom.mk coevaluationInterval :
        𝟙_ (ClosedOrientedManifold 0) ⟶ negativePoint ⊗ positivePoint) ≫
      δ Z.toFunctor negativePoint positivePoint)

end TQFT

end BordismB
