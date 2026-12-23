import Canon.Lemmas.BarNatan.WiringAlgebra

/-!
# The oriented planar algebra of a planar algebra

A planar algebra is regarded as an oriented planar algebra in exactly one way.

## Main result

* `BarNatan.PlanarAlgebraB.isOrientedForm_iff_eq_toOriented`
-/

universe u

namespace BarNatan.PlanarAlgebraB

variable {P : ℕ → Type u}

/-- **A planar algebra regarded as an oriented one** is `BarNatan.PlanarAlgebraB.toOriented`: the
sets are `P s.length` and the operations ignore the directions of the arcs. -/
theorem isOrientedForm_iff_eq_toOriented (A : PlanarAlgebraB P)
    (A' : OrientedPlanarAlgebra fun s => P s.length) :
    A.IsOrientedForm A' ↔ A' = A.toOriented := by
  refine ⟨fun h => ?_, fun h => h ▸ A.isOrientedForm_toOriented⟩
  cases A'
  unfold toOriented
  congr 1
  funext d ss s D x
  exact h D x

end BarNatan.PlanarAlgebraB
