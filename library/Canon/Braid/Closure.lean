import Canon.Braid.Basic
import Canon.Braid.Geometric
import Canon.Lemmas.Braid.Geometric
import Canon.Knot.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The closure of a braid

The geometric braid of a word in the Artin generators and their inverses (`Braid.strand`) is
wrapped once around the vertical axis of `ℝ³`, so that the bottom ends of its strands come back
to the top ends; the strands then close up to a closed braid, an oriented link. The closure of a
braid is the oriented link type of the closed braids of its words.

## Main definitions

* `Braid.IsClosure β L`: the oriented link `L` is a closure of the braid `β`.

It is formed from one model curve for each word: `Braid.IsClosedBraid w L` says that the link `L`
is the closed braid of the word `w`, and `Braid.IsClosedBraidFrom w f L` also records the slots
`f c` in which its components start. The position of the strands of the closed braid is described
in cylindrical coordinates by the function `Braid.ClosedBraid.strandPos`. That every word has a
closed braid, and the other properties of these definitions, are proved in
`Canon.Lemmas.Braid.ClosedBraid`.
-/

open scoped Manifold

namespace Braid

variable {n : ℕ}

namespace ClosedBraid

/-- The place, in the half-plane of radius and height that starts at the axis, of the point
`p = x + y i` of the picture plane of a braid on `n` strands. The picture is seen from above with
the axis on its right: the point lies at distance `n - x` from the axis, at height `-y`. -/
def pagePos (n : ℕ) (p : ℂ) : ℝ × ℝ :=
  ((n : ℝ) - p.re, -p.im)

/-- The radius and height, at the angle `θ`, of the strand that lies in the slot `k` at the angle
`0`, when the geometric braid of the word `w` is performed once in every turn around the axis.
The depth in the braid is proportional to the angle, a full turn being the whole depth of the
braid, and after each full turn the strand goes on from the slot in which it arrived. -/
noncomputable def strandPos (w : List (Fin (n - 1) × Bool)) (k : Fin n) (θ : ℝ) : ℝ × ℝ :=
  pagePos n (strand w ((strandPerm w ^ ⌊θ / (2 * Real.pi)⌋) k)
    (w.length * Int.fract (θ / (2 * Real.pi))))

/-- The point of `ℝ³` at distance `p.1` from the vertical axis, at the angle `θ` around it and
at height `p.2`. -/
noncomputable def cyl (p : ℝ × ℝ) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1 * Real.cos θ, p.1 * Real.sin θ, p.2]

end ClosedBraid

open ClosedBraid in
/-- `IsClosedBraidFrom w f L` says that the link `L` in `ℝ³` is the closed braid of the word `w`
whose component `c` starts, at the angle `0`, in the slot `f c`. The slots `f c` are base slots
for the cycles of the permutation `strandPerm w` of the strands: every slot lies in the cycle of
exactly one of them. The component `c` follows the strand of the slot `f c` at constant angular
speed (see `ClosedBraid.strandPos`) through as many turns as its cycle has slots, which is once
around the closed curve that the strands of this cycle form. -/
def IsClosedBraidFrom (w : List (Fin (n - 1) × Bool)) {m : ℕ} (f : Fin m → Fin n)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) : Prop :=
  (∀ k : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (f c) k) ∧
    ∀ (c : Fin m) (t : ℝ),
      L c t = cyl (strandPos w (f c) (Function.minimalPeriod (strandPerm w) (f c) * t))
        (Function.minimalPeriod (strandPerm w) (f c) * t)

/-- `IsClosedBraid w L` says that the link `L` in `ℝ³` is the closed braid of the word `w` in the
Artin generators `σ₀, …, σₙ₋₂` of the braid group on `n` strands and their inverses. The letter
`(i, true)` of `w` is the generator `σᵢ` and the letter `(i, false)` is its inverse `σᵢ⁻¹`, as in
the words of a free group (`FreeGroup.mk`), so that `w` is a word for the braid
`BraidGroup.mk n (FreeGroup.mk w)`.

The closed braid is the geometric braid of `w`, drawn around the vertical axis so that its bottom
comes back to its top. There are `n` strands; each winds around the axis with increasing angle,
and during a turn it runs once through the braid of `w` (see `ClosedBraid.strandPos`). A strand
that starts a turn in the slot `k` ends it in the slot `strandPerm w k`, where the next turn
starts, so that the strands close up to one closed curve for each cycle of this permutation. The
components of `L` are these curves: the component `c` starts at the angle `0` in a slot `f c` of
its cycle and runs through the cycle once, at constant angular speed (see `IsClosedBraidFrom`).

This is one model curve for each word, the curve whose link type is the closure of the braid of
`w` (`IsClosure`). A generator gives a positive crossing and its inverse a negative one (seen
from above, the strand that moves away from the axis is over); the strands run counterclockwise;
the slot `0` is the outermost one, so that the closing arcs lie on the right of the braid.

See more: birman-brendle-braids-survey p.12
See more: murakami-intro-volume-conjecture p.3
Convention: the letter `(i, true)` is the Artin generator σ numbered `i` from `0` (the sources' σ_{i+1}), `(i, false)` its inverse; a generator closes to a positive crossing (X₊ of cdm-vassiliev-book p.31), its inverse to a negative one; strands run counterclockwise around the axis, slot `0` outermost. -/
def IsClosedBraid (w : List (Fin (n - 1) × Bool)) {m : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) : Prop :=
  ∃ f : Fin m → Fin n, IsClosedBraidFrom w f L

/-- `IsClosure β L` says that the oriented link `L` in `ℝ³` is a closure of the braid `β` on `n`
strands: some word that represents `β` has a closed braid (`IsClosedBraid`, its geometric braid
drawn once around the vertical axis) that is isotopic to `L`. The closed braid may be taken with
any numbering of its components, so the relation does not depend on the numbering of the
components of `L`.

See more: murakami-intro-volume-conjecture p.3
See more: cdm-vassiliev-book p.30
See more: birman-brendle-braids-survey p.12
Convention: links are taken in ℝ³, as parametrized links up to isotopy, oriented along the strands, which all run the same way around the axis; a generator of the braid group closes to a positive crossing (seen from above, the strand that moves away from the axis is over). -/
def IsClosure (β : BraidGroup n) {m : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) : Prop :=
  ∃ (w : List (Fin (n - 1) × Bool))
    (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
    BraidGroup.mk n (FreeGroup.mk w) = β ∧ IsClosedBraid w L' ∧ L'.IsotopicB L

end Braid
