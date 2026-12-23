/-
Constructions of oriented manifolds in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Manifold.Orientation.Sum
import Canon.Other.Proofs.Manifold.Oriented

/-!
# Open parts and disjoint unions of oriented manifolds in the two parts of the library

Under `Manifold.Orientation.toOther` each construction of orientations of one library becomes the
construction of the same name in the other.

## Main results

* `Manifold.Orientation.toOther_restrictOpens`, `toOther_ofModel_halfSpace`, `toOther_sum`.
-/

open Module
open scoped Manifold Topology ContDiff

noncomputable section

namespace Manifold

universe u v u' v'

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type v'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- An orientation preserved by a map into a target is determined by the target, also when the
two structures of orientations are mixed. -/
theorem Orientation.toOther_eq_of_preserves {o : Orientation I M} {o' : Orientation I' M'}
    {p : Canon.ManifoldOrientation I M} {f : M → M'} (ho : o.Preserves o' f)
    (hp : Canon.IsOrientationPreserving p o'.toOther f) : o.toOther = p := by
  have hp' : (Orientation.ofOther p).Preserves o' f :=
    ((Orientation.ofOther p).preserves_toOther_iff o' f).1 hp
  rw [Orientation.Preserves.eq_left ho hp', Orientation.toOther_ofOther]

/-- The orientation of an open part is the same in both parts of the library. -/
theorem Orientation.toOther_restrictOpens (o : Orientation I M) (U : TopologicalSpace.Opens M) :
    (o.restrictOpens U).toOther = o.toOther.restrict U :=
  Orientation.toOther_eq_of_preserves (o.restrictOpens_preserves U)
    (o.toOther.isOrientationPreserving_restrict U)

/-- The standard orientation of a half-space is that of the ambient space at every point. -/
theorem Orientation.toOther_ofModel_halfSpace (n : ℕ) [NeZero n] :
    (Orientation.ofModel (𝓡∂ n) (Canon.euclideanOrientation n)).toOther =
      Canon.ManifoldOrientation.halfSpace n := rfl

variable {N : Type v} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

/-- The orientation of a disjoint union is the same in both parts of the library. -/
theorem Orientation.toOther_sum (o : Orientation I M) (o' : Orientation I N) :
    (o.sum o').toOther = o.toOther.sum o'.toOther := by
  ext1
  funext p
  cases p <;> rfl

end Manifold
