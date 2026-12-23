/-
Strands of the ends of curves at one orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Tube

/-!
# Strands

An end at the `m`-fold cover of a closed orbit is a graph over the cylinder of height and angle in
the coordinates of the cover.  In those of the orbit itself it has `m` strands, which the angle
permutes.  The ends of one sign at an orbit thus form a braid near the orbit, whose strands wind
round each other.

## Main definitions

* `EmbeddedContact.Ends.strand h m k`: the strands.
* `EmbeddedContact.Ends.HasWinding f N k`: `f` winds `k` times round the origin on `[0, N]`.
-/

open Complex

noncomputable section

namespace EmbeddedContact.Ends

/-- The strand with number `k` of an end at the `m`-fold cover of an orbit that is the graph of `h`
in the coordinates of the cover, as a function of height and angle for the orbit itself. -/
def strand (h : ℝ × ℝ → ℂ) (m k : ℕ) (z : ℝ × ℝ) : ℂ :=
  h (z.1 / m, (z.2 + k) / m)

/-- The map `f` has no zeros and turns `k` times round the origin on the interval from `0` to
`N`. -/
def HasWinding (f : ℝ → ℂ) (N : ℝ) (k : ℤ) : Prop :=
  (∀ t, f t ≠ 0) ∧ ∃ φ : ℝ → ℝ, Continuous φ ∧
    (∀ t, f t = ‖f t‖ * exp (2 * Real.pi * φ t * I)) ∧ φ N - φ 0 = k

end EmbeddedContact.Ends
