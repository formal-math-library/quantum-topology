import Canon.Skein.BoundaryTangle
import Canon.Skein.HomotopicMulticurves
import Canon.Skein.VerticalBand

/-!
# Diagrams of stated tangles

A stated tangle has a shadow in the surface, and an invariant of stated tangles does not see
isotopy.  A diagram in a surface is lifted to the thickened surface by choosing heights along its
curves, different ones for the two strands at each double point, and framing them vertically.

## Main definition

* `Export.IsVerticalLift`: the stated tangle is the lift of a diagram.
* `Export.tangleShadow`: the projection of a stated tangle to the surface.
* `Export.IsIsotopyInvariant`: a function of stated tangles takes one value on isotopic tangles.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Export

open Skein.HomotopicMulticurves (MarkedCurve.domain)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- The parameters `s` of the curve `i` and `t` of the curve `j` are the same point of a system
of curves: the curves are one and the parameters are equal, or differ by a period of a loop. -/
def IsSameParameter {n : ℕ} (loop : Fin n → Bool) (i : Fin n) (s : ℝ) (j : Fin n) (t : ℝ) : Prop :=
  i = j ∧ (s = t ∨ loop i = true ∧ ∃ z : ℤ, t = s + z)

/-- The stated tangle `T` is a **vertical lift of the diagram** with the curves `y i`, a loop of
period one when `loop i` and otherwise an arc on `[0, 1]`: the curves are smooth and immersed,
their only singular points are transverse double points off the boundary, and `T` consists of
the vertical bands of one width over them, at smooth heights.  At a double point the higher band
is the upper strand.

See more: le-triangular p.5
See more: le-triangular p.28
See more: bonahon-wong-quantum-traces p.13
Convention: heights range over the real line; the framing points upwards; the diagram is given by its curves, the over and under information and the order of the ends being read from the heights of `T`; the states are not part of the condition. -/
def IsVerticalLift (T : Skein.StatedSurfaceTangle I S) {n : ℕ} (loop : Fin n → Bool)
    (y : Fin n → ℝ → S) : Prop :=
  (∀ i, ContMDiffOn 𝓘(ℝ) I ∞ (y i) (MarkedCurve.domain (loop i)) ∧
    (∀ t ∈ MarkedCurve.domain (loop i),
      mfderivWithin 𝓘(ℝ) I (y i) (MarkedCurve.domain (loop i)) t ≠ 0) ∧
    (loop i = true → Function.Periodic (y i) 1)) ∧
  (∀ i, ∀ s ∈ MarkedCurve.domain (loop i), ∀ j, ∀ t ∈ MarkedCurve.domain (loop j),
    y i s = y j t → ¬ IsSameParameter loop i s j t →
      y i s ∉ I.boundary S ∧
      LinearIndependent ℝ
        (![mfderivWithin 𝓘(ℝ) I (y i) (MarkedCurve.domain (loop i)) s (1 : ℝ),
          mfderivWithin 𝓘(ℝ) I (y j) (MarkedCurve.domain (loop j)) t (1 : ℝ)] : Fin 2 → E) ∧
      ∀ k, ∀ u ∈ MarkedCurve.domain (loop k), y k u = y i s →
        IsSameParameter loop i s k u ∨ IsSameParameter loop j t k u) ∧
  ∃ (η : Fin n → ℝ → ℝ) (r : ℝ), 0 < r ∧
    (∀ i, ContDiffOn ℝ ∞ (η i) (MarkedCurve.domain (loop i)) ∧
      (loop i = true → Function.Periodic (η i) 1)) ∧
    T.1.1 = ⋃ i, Skein.verticalBand (y i) (η i) r ''
      (MarkedCurve.domain (loop i) ×ˢ Icc (-1) 1)

/-- The **shadow** of a stated tangle: the set of points of the surface over which it lies.

See more: le-triangular p.5
Convention: the shadow is that of the bands; for a vertically framed tangle it is the union of the projected curves. -/
def tangleShadow {X : Set S} {L : Type*} (T : Skein.StatedTangle I X L) : Set S :=
  Prod.fst '' T.1.1

/-- The function `f` of stated tangles is an **isotopy invariant**: it takes one value on any two
tangles that are isotopic through stated tangles, the ends keeping their states.

See more: le-triangular p.6 -/
def IsIsotopyInvariant {A : Type*} (f : Skein.StatedSurfaceTangle I S → A) : Prop :=
  ∀ T T', Skein.StatedTangle.IsotopicB T T' → f T = f T'

end Export
