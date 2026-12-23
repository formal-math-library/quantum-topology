/-
The closure of a braid in the 3-sphere, with the component through each strand position.
-/
import Canon.Braid.Closure
import Canon.Braid.Perm
import Canon.Export.FiniteType.CrossingCount
import Canon.Knot.IntFramed

/-!
# Closures of braids in the 3-sphere

Surgery presentations by braids take the closure of a braid in the 3-sphere and give each of its
components an integer. To say which integer goes where, one records for each strand position the
component of the closure that runs through it.

## Main definitions

* `Export.IsBraidClosureThrough β g L`: the link `L` in the 3-sphere is the closure of `β`, the
  component through the position `p` being `g p`.
* `Export.IsFramedBraidClosure β g L`: the framed link `L` is that closure with the blackboard
  framing of the closed braid.
-/

open scoped Manifold

namespace Export

open Braid

variable {n m : ℕ}

/-- The oriented link `L` in the 3-sphere is a closure of the braid `β` on `n` strands, and `g p`
is the component of `L` that runs through the position `p`: some word `w` for `β` has a closed
braid `L₀` in `ℝ³`, with component `c` starting in the slot `f c`, whose image in the 3-sphere is
isotopic to `L` component by component, and each position `p` lies in the cycle of `f (g p)` under
the permutation of `β`. A framed closure with prescribed framings `φ` is then a framed link `L`
with `IsBraidClosureThrough β g L.toLink` and `L.framing (g p) = φ p` at every position.

See more: murakami-intro-volume-conjecture p.3
See more: cdm-vassiliev-book p.30
See more: birman-brendle-braids-survey p.12
Convention: links are in the 3-sphere up to isotopy keeping numbering and directions of components, oriented along the strands; a generator closes to a positive crossing; g gives the component through each position; the closure has no framing: integer framings beside it are the given integers, not the writhe. -/
def IsBraidClosureThrough (β : BraidGroup n) (g : Fin n → Fin m)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) : Prop :=
  ∃ (w : List (Fin (n - 1) × Bool)) (f : Fin m → Fin n)
    (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
    BraidGroup.mk n (FreeGroup.mk w) = β ∧ IsClosedBraidFrom w f L₀ ∧
      L.IsotopicB L₀.toSphere ∧
      ∀ p, (BraidGroup.toPerm n β).SameCycle (f (g p)) p

/-- The framed oriented link `L` in the 3-sphere is the framed closure of the braid `β`: its link
is a closure of `β` with `g p` the component through the position `p`, and each component has the
blackboard framing of the closed braid, whose self-linking number is the writhe of the component,
the signed count of the crossings of its strands with each other. Closures with other framings,
as surgery on framed links uses, are `IsBraidClosureThrough` with a condition on the framings.

See more: murakami-intro-volume-conjecture p.3
See more: lyubashenko-invariants-mcg p.51
See more: lyubashenko-invariants-mcg p.52
Convention: positions and generators count from 0, a generator closes to a positive crossing, strands orient it; a framing is the linking number with the parallel, here blackboard (the component's writhe); other integer framings are stated beside the closure; links are up to isotopy in S³. -/
def IsFramedBraidClosure (β : BraidGroup n) (g : Fin n → Fin m)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) : Prop :=
  IsBraidClosureThrough β g L.toLink ∧ ∀ p, L.framing (g p) = crossingCount β g s(g p, g p)

end Export
