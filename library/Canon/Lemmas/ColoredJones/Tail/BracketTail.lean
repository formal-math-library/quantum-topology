/-
The normalised decorated bracket of an adequate code is the tail of its vertex sum.
-/
import Canon.Lemmas.ColoredJones.Tail.BracketVertexSum
import Canon.Lemmas.ColoredJones.Tail.StateTurning
import Canon.Lemmas.ColoredJones.Tail.TailBracket
import Canon.Lemmas.LinkPoly.MultiBracket

/-!
# The tail of the decorated bracket

The decorated bracket of colour `N` of a code is the vertex sum of any of its turnings.  For an
`A`-adequate code its normalisation at the top is therefore the tail of the vertex sum, as a series
in `A ^ (-4)` (`Diagram.PD.topNormalised_decoratedBracket`).  So the tail does not depend on the
turning (`Diagram.PD.vertexTail_eq_vertexTail`).
-/

namespace Diagram.PD

variable {D : PD} {τ τ' : D.Dart → ℤ}

/-- **The decorated bracket of an `A`-adequate code, normalised at the top**, is the tail of the
vertex sum of a turning. -/
theorem topNormalised_decoratedBracket
    (hτ : CombinatorialMapB.IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) (hA : D.IsAAdequate)
    (N : ℕ) :
    LinkPoly.topNormalised (LinkPoly.decoratedBracket D N) =
      PowerSeries.expand 4 (by norm_num) (vertexTail τ N) := by
  refine topNormalised_eq_expand_vertexTail (IsStateTurning.of_isTurning D hτ) hA
    fun η A φ hη hφ => ?_
  rw [LinkPoly.decoratedBracket, LinkPoly.eval₂_multiBracket]
  simp only [Polynomial.Chebyshev.map_S]
  exact D.multiBracketAt_chebyshevS_eq_vertexSum hη hφ hτ N

/-- The tail of the vertex sum of an `A`-adequate code is the same for all turnings. -/
theorem vertexTail_eq_vertexTail
    (hτ : CombinatorialMapB.IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ)
    (hτ' : CombinatorialMapB.IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ')
    (hA : D.IsAAdequate) (N : ℕ) : vertexTail τ N = vertexTail τ' N := by
  ext j
  have h := congrArg (PowerSeries.coeff (4 * j)) ((topNormalised_decoratedBracket hτ hA N).symm.trans
    (topNormalised_decoratedBracket hτ' hA N))
  rwa [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at h

end Diagram.PD
