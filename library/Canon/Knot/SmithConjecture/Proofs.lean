/-
The fixed point set of a periodic diffeomorphism of the 3-sphere is one circle: proof.
-/
import Canon.Knot.SmithConjecture.Statements
import Canon.Lemmas.Knot.PeriodicFixedCircle
import Canon.Lemmas.Manifold.Orientation.FixedPoint

/-!
# The fixed circle of a periodic map of the 3-sphere

* `SmithConjecture.fixedPoints_isKnot_proved`: the non-empty fixed point set of an
  orientation-preserving periodic diffeomorphism other than the identity is a smooth knot.
-/

open Metric Set
open scoped Manifold ContDiff

namespace SmithConjecture

/-- **The fixed point set of a periodic rotation-type map of the 3-sphere is one circle.**

Route: the source quotes Smith's theorem for prime periods on homology spheres. Departure: that
theorem is not used. The map is linearised at a fixed point by averaging a chart, so it is there a
rotation about an axis and the fixed set is a link (`Manifold.PeriodicMap.exists_rotation_chart`,
`BranchedCover.IsSmoothCurves.exists_link`). Connectedness is proved for all periods at once
(`Knot.Link.mem_carrier_of_fixed`): a circle-valued map on the complement of one component that
generates its cohomology differs from its composite with the map by the exponential of a real
function, whose sum over the iterates is a constant multiple of `2π` that is divisible by the period
at another fixed point and is not at the component. -/
theorem fixedPoints_isKnot_proved
    (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h)
    (n : ℕ) (hn : 1 ≤ n) (hper : (⇑h)^[n] = id) (hne : ⇑h ≠ id)
    (hfix : (Function.fixedPoints h).Nonempty) :
    IsCompact (Function.fixedPoints h) ∧ IsConnected (Function.fixedPoints h) ∧
      ∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        K.carrier = Function.fixedPoints h := by
  obtain ⟨K, hK⟩ := Knot.exists_knot_carrier_eq_fixedPoints h.contMDiff
    (Nat.one_le_iff_ne_zero.1 hn) hper hne (fun y hy A hA => hor.det_pos_of_fixed hy hA) hfix
  have hK' : K.carrier = Function.fixedPoints h := hK
  refine ⟨hK' ▸ K.isCompact_carrier, ?_, K, hK'⟩
  rw [← hK', show K.carrier = range (K 0) from ciSup_unique]
  exact isConnected_range (K.contMDiff 0).continuous

end SmithConjecture
