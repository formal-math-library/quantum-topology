/-
Quasi-conformal homeomorphisms of metric spaces, in Mostow's sense.
-/
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.EReal.Basic

/-!
# Quasi-conformal homeomorphisms

For a homeomorphism `f` of metric spaces the linear dilatation at a point `p` compares the
largest and the least displacement of the images of a small sphere about `p`. The map is
quasi-conformal if this is bounded, and `K`-quasi-conformal if moreover it is at most `K` almost
everywhere.

## Main definitions

* `RefAgreement.Mostow.linearDilatation f p`
* `RefAgreement.Mostow.IsQuasiConformal f`
* `RefAgreement.Mostow.IsKQuasiConformal μ K f`
-/

open scoped ENNReal Topology
open Filter MeasureTheory

noncomputable section

namespace RefAgreement.Mostow

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The linear dilatation of a homeomorphism `f` at the point `p`: the upper limit, as the radius
`t` decreases to `0`, of the supremum of `d(f p, f q)` over the sphere `d(p, q) = t` divided by
the infimum of the same numbers.

See more: Mostow 1968, §9
Convention: displacements are taken from the image of the centre p, as by Mostow, Gehring and Väisälä; Thurston compares opposite points, in general another number, but the same at points of Euclidean space with invertible derivative. Values are non-negative extended reals; on an empty sphere the ratio is 0. -/
def linearDilatation (f : X ≃ₜ Y) (p : X) : ℝ≥0∞ :=
  limsup (fun t : ℝ => (⨆ q ∈ Metric.sphere p t, edist (f p) (f q)) /
    ⨅ q ∈ Metric.sphere p t, edist (f p) (f q)) (𝓝[>] 0)

/-- A homeomorphism is quasi-conformal if its linear dilatation is bounded above by a real
number at all points.

See more: Mostow 1968, §9
Convention: sources differ, and this is the metric definition of Mostow, Gehring and Väisälä: displacements are measured from the image of p, where Thurston's notes compare opposite points, which in general gives another number, though the same at points of Euclidean space with invertible derivative. -/
def IsQuasiConformal (f : X ≃ₜ Y) : Prop :=
  ∃ C : ℝ, ∀ p, linearDilatation f p ≤ ENNReal.ofReal C

/-- A homeomorphism is `K`-quasi-conformal for the measure `μ` if it is quasi-conformal and its
linear dilatation is at most `K` at almost every point.

See more: Mostow 1968, §9
Convention: K is real and μ an argument. As in Mostow, the bound at all points is kept and the bound K holds μ-almost everywhere (for counting measure everywhere, as Thurston asks; for μ = 0 only the former is left); displacements are from the image of the centre, not between opposite points as in Thurston. -/
def IsKQuasiConformal [MeasurableSpace X] (μ : Measure X) (K : ℝ) (f : X ≃ₜ Y) : Prop :=
  IsQuasiConformal f ∧ ∀ᵐ p ∂μ, (linearDilatation f p : EReal) ≤ (K : EReal)

end RefAgreement.Mostow

end
