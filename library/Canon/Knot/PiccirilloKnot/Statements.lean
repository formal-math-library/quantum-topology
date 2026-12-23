/-
Rasmussen's invariant of Piccirillo's knot: statement.
-/
import Canon.Knot.PiccirilloKnot
import Canon.Knot.RasmussenInvariant

/-!
# Rasmussen's invariant of Piccirillo's knot

Piccirillo's trace partner of the Conway knot is not slice because its Rasmussen invariant does not
vanish.
-/

open scoped Manifold

namespace Knot

/-- **Piccirillo's knot has nonzero Rasmussen invariant.**  For the knot `K'` that Piccirillo
constructs from the Conway knot, `s(K') ≠ 0`: such a knot exists, and each has this property.

Catalogue: qt-thm-w-piccirillo-s-trace-partner-of-the-conway-knot-ha
First proved or stated (we believe): Piccirillo (2020), The Conway knot is not slice. -/
theorem piccirilloKnot_rasmussenInvariant_ne_zero :
    (∃ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsPiccirilloKnot K) ∧
      ∀ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        IsPiccirilloKnot K → rasmussenInvariant K ≠ 0 :=
  sorry

end Knot
