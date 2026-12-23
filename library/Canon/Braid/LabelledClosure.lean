import Canon.Braid.Closure

/-!
# Closures of braids with numbered components

A closure of a braid word together with the slots in which its components pass:
`Braid.IsLabelledClosure`. The cycles of the permutation of the braid then correspond to the
components of the link.
-/

open scoped Manifold

namespace Braid

variable {n : ℕ}

/-- `IsLabelledClosure w f L` says that the oriented link `L` in `ℝ³` is a closure of the braid
of the word `w` in which the component `c` is the one through the slot `f c`: there is a closed
braid of `w` whose component `c` starts in the slot `f c` and which is isotopic to `L`, component
by component.

See more: hogancamp-mellit-torus-link-homology p.4
See more: murakami-intro-volume-conjecture p.3
Convention: every slot lies in the cycle of exactly one `f c`; isotopy keeps the numbering of the components. -/
def IsLabelledClosure (w : List (Fin (n - 1) × Bool)) {m : ℕ} (f : Fin m → Fin n)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) : Prop :=
  ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
    IsClosedBraidFrom w f L' ∧ L'.IsotopicB L

end Braid
