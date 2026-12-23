/-
Unit-framed links.
-/
import Canon.Knot.Framing
import Mathlib.Algebra.Ring.Int.Units

/-!
# Unit-framed links

A framed link is given here as a link `L` in a 3-manifold together with a tube `T` around it:
the parallel of the tube on each component is the framing curve of that component, and the
component has framing `k` when the parallel is homologous to `k` times the meridian in the
complement of the component (`Knot.Tube.HasFraming`). The framed link is unit-framed when all
these framings are `+1` or `-1`.

## Main definitions

* `Knot.Tube.HasUnitFraming T`: the link framed by the tube `T` is unit-framed.
-/

open scoped Manifold

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The framed link given by a link `L` of `n` components in a 3-manifold and a tube `T` around
it is **unit-framed** when every one of its components carries the framing `+1` or `-1`: there
are signs `ε i`, one for each component and possibly different from component to component, such
that the `i`-th component has framing `ε i`. The signs are units of `ℤ`, which are `1` and `-1`.

See more: ohtsuki-problems-invariants p.145
See more: ohtsuki-problems-invariants p.145
Convention: framing `k` of a component means that its parallel is homologous to `k` times its meridian in the complement of that component (abelianised fundamental group); in an integral homology sphere, the source's case, this is the usual framing, and the same reading is used in any 3-manifold. -/
def Tube.HasUnitFraming (T : Tube L) : Prop :=
  ∃ ε : Fin n → ℤˣ, ∀ i, T.HasFraming i (ε i)

end Knot
