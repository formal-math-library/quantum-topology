import Canon.Braid.Closure

/-!
# The closure of a braid word

`Braid.IsWordClosure w L` says that the oriented link `L` in `ℝ³` is the closure of the braid on
`n` strands that the word `w` in the generators `σ₁, …, σₙ₋₁` and their inverses represents: the
link got from the geometric braid of `w` by joining its `i`-th top end point to its `i`-th bottom
end point, for every `i`, by `n` parallel arcs outside the braid.
-/

open scoped Manifold

namespace Braid

/-- The link `L` is the closure of the braid on `n` strands represented by the word `w` in the
generators of the braid group `Bₙ` and their inverses: the link obtained from the geometric braid
of `w` by attaching `n` further arcs, the `i`-th arc running from the `i`-th top end point around
the outside of the braid to the `i`-th bottom end point, so that the added arcs are parallel and
cross neither one another nor the braid.  For `n = 0` the word is empty and its closure is the
empty link.

Convention: the letter `(i, true)` is the generator `σ` numbered `i` from `0` and `(i, false)` its inverse; a link is a parametrized link in `ℝ³` with `m` numbered components, the closure is taken up to isotopy of such links and is oriented along the strands of the braid, and a generator closes to a positive crossing.

See more: murakami-intro-volume-conjecture p.3
See more: le-murakami-universal-vk p.23
See more: murakami-intro-volume-conjecture p.3 -/
def IsWordClosure {n : ℕ} (w : List (Fin (n - 1) × Bool)) {m : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) : Prop :=
  IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L

end Braid
