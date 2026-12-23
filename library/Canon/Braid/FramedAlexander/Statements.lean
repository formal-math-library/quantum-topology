import Canon.Braid.BlackboardClosure

/-!
# Alexander's theorem for framed oriented links: statement

Every framed oriented link in `ℝ³` is a closure of a braid, with the blackboard framing.
-/

namespace Braid

/-- Alexander's theorem, framed oriented version: every framed oriented link in `ℝ³`, with any
number `m` of components, is a closure of some braid `β` on some number `n` of strands, with the
blackboard framing. The framed link is isotopic, as a framed link, to the closed braid of a word
that represents `β`, whose strands all run the same way around the axis, framed by the field
perpendicular to the plane of its diagram.

Catalogue: qt-thm-alexander-s-theorem
First proved or stated (we believe): Alexander (1923), A lemma on systems of knotted curves [without framings; first proof of the framed version unknown]. -/
theorem exists_isBlackboardClosure {m : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ (n : ℕ) (β : BraidGroup n), IsBlackboardClosure β L := sorry

end Braid
