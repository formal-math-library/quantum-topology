/-
The volume of the hyperbolic cone structure on a space with a given singular locus.
-/
import Canon.Hyperbolic.ConeManifold
import Canon.Hyperbolic.Volume
import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# The volume of a hyperbolic structure with prescribed rotation about a knot

Let `K` be a knot in the 3-sphere whose complement carries a complete hyperbolic structure of
finite volume.  The complete structure deforms to hyperbolic structures on the complement that are
not complete: in them a meridian of `K` acts on hyperbolic space as a rotation by an angle `2πa`,
which is a matrix of `SL(2, ℂ)` with eigenvalues `exp (πia)` and `exp (-πia)`, and the metric
completion puts the knot back as the singular axis of a hyperbolic cone manifold with underlying
space the 3-sphere and cone angle `2π|a|`.  The volume of this structure is the quantity `Vol_a`
of the generalized volume conjecture.

## Main definitions

* `Hyperbolic.deformedVolume.metricVolume`: the three-dimensional volume of a metric space.
* `Hyperbolic.deformedVolume`: the volume `Vol_a` for a space `X`, a subset `Sing` and a real
  number `a`.
-/

open Real
open scoped ENNReal

noncomputable section

namespace Hyperbolic

/-- The three-dimensional volume of the metric space `Y`: the measure of the whole space for the
three-dimensional Hausdorff measure of its metric, normalised so as to be the Lebesgue measure on
Euclidean 3-space.  For a Riemannian 3-manifold with its distance this is the Riemannian
volume. -/
def deformedVolume.metricVolume (Y : Type*) [MetricSpace Y] : ℝ≥0∞ :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  MeasureTheory.Measure.euclideanHausdorffMeasure 3 (Set.univ : Set Y)

/-- The volume `Vol_a` of the hyperbolic structure on the complement of the subset `Sing` of the
space `X` in which a small loop around `Sing` acts as a rotation by the angle `2πa`, that is, by a
matrix with eigenvalues `exp (πia)` and `exp (-πia)`.  For `a = 0` this is the complete hyperbolic
structure on the complement of `Sing`, and the value is the hyperbolic volume of the complement.
For `a ≠ 0` the structure is not complete; its completion is a hyperbolic cone manifold structure
on `X` with singular locus `Sing` and cone angle `2π|a|` at every point of it, given here by a
complete metric on `X` that induces the topology of `X`, and the value is the infimum of the
volumes of `X` in such metrics.

For a hyperbolic knot `K` in the 3-sphere and every `a` near `0` there is a hyperbolic metric on the
complement of `K` itself whose meridian has a holonomy with the eigenvalues `exp (± π i a)`, and
this is the volume of every such metric: `RefinedNotions.eventually_deformedVolume_eq`.

See more: costantino-6j-hyperbolic-volume p.14
See more: purcell-hyperbolic-knot-theory p.121
Convention: the incomplete structure is given by its completion, a complete cone manifold of cone angle `2π|a|` for every `a ≠ 0` (the source has `a` near `0`, `X` the 3-sphere, `Sing` a knot); infimum over all such structures, with no choice of one, and `⊤` when there is none. -/
def deformedVolume {X : Type*} [t : TopologicalSpace X] (Sing : Set X) (a : ℝ) : ℝ≥0∞ :=
  if a = 0 then Hyperbolic.volume ↥(Singᶜ)
  else ⨅ m : {m : MetricSpace X // m.toUniformSpace.toTopologicalSpace = t ∧
      @CompleteSpace X m.toUniformSpace ∧ @IsConeManifold X m Sing fun _ => 2 * π * |a|},
    @deformedVolume.metricVolume X m.1

end Hyperbolic
