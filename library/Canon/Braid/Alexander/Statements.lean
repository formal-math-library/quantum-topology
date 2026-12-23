import Canon.Braid.Closure

/-!
# Alexander's theorem: statement

Every oriented link in `ℝ³` is a closure of a braid.
-/

open scoped Manifold

namespace Braid

/-- Alexander's theorem: every link in `ℝ³`, with any number `m` of components, is a closure of
some braid `β` on some number `n` of strands.  The link is taken with the orientation of its
parametrisation, and it is isotopic to the closed braid of a word that represents `β`, whose
strands all run the same way around the axis; the statement for unoriented links follows.

Catalogue: qt-thm-alexander-s-theorem-every-link-is-a-braid-closure
First proved or stated (we believe): Alexander (1923), A lemma on systems of knotted curves. -/
theorem exists_isClosure {m : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ (n : ℕ) (β : BraidGroup n), IsClosure β L := sorry

end Braid
