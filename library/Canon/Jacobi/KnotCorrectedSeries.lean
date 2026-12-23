/-
The series of configuration space integrals corrected by the anomaly.
-/
import Canon.Jacobi.KnotAnomaly
import Canon.RingTheory.GradedCompletionExp

/-!
# The corrected series of a knot

The integral of the diagram `θ` with one chord is the Gauss integral of the knot, which is no
invariant of isotopy.  The series `Z_CS(K) exp (-I(K; θ) α / 2)` is the one in which its change
is undone by the anomaly `α`.

## Main definitions

* `Jacobi.gaussSelfLinking`: the integral `I(K; θ)`.
* `Jacobi.anomalyCorrectedSeries`: the series `Z_CS(K) exp (-I(K; θ) α / 2)`.
-/

open scoped Manifold

noncomputable section

namespace Jacobi

/-- The **Gauss integral** `I(K; θ)` of a knot `K` in `ℝ³`: the integral over the pairs of
distinct points of the knot of the pull-back of the normalised area form by the direction from
the first to the second.

See more: ohtsuki-problems-invariants p.58
Convention: each unordered pair of points is counted with both its orders, so that the Gauss integral of an almost planar diagram is close to its writhe. -/
def gaussSelfLinking
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  Diagram.singleChord.knotConfigurationIntegral (K 0)

variable (k : Type*) [Field k] [CharZero k] [Algebra ℝ k]

/-- A series corrected for the Gauss integral `w`: the product with `exp (-(w/2) α)`. -/
def correctByAnomaly (w : ℝ)
    (Z : GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle))) :
    GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle)) :=
  Z * GradedCompletion.exp (algebraMap ℝ k (-w / 2) • bottTaubesAnomaly k)

/-- The series `Z_CS(K) · exp (-(I(K; θ)/2) α)` of configuration space integrals of a knot `K`
corrected by the Bott–Taubes anomaly `α`, in the completed algebra `A(S¹; k)` of Jacobi diagrams
on the circle, whose product is the connected sum.  It is `Z_CS(K)` when the Gauss integral
vanishes.

See more: ohtsuki-problems-invariants p.59
Convention: `k` is a field of characteristic zero that is a real algebra, the source's being `ℝ`; the algebra `A([0,1]; k)` is identified with `A(S¹; k)` by closing the line; the isotopy invariance is no part of the definition. -/
def anomalyCorrectedSeries
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle)) :=
  correctByAnomaly k (gaussSelfLinking K) (knotConfigurationSeries k K)

end Jacobi
