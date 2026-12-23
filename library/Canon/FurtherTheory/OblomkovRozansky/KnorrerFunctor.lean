import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Chain
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The Knörrer functor

The factorizations of the reduced potential on `𝔟 × G × 𝔫` pull back to the points of `𝒳_2` where
`Ad_{g₁}⁻¹ X` is upper triangular, and push forward from there to `𝒳_2`.  The push-forward along the
inclusion is the right adjoint of the restriction.

## Main definitions

* `FurtherTheory.knorrerFunctor n`: the functor.

## Main results

* `FurtherTheory.nonempty_knorrerAdjunction`: the Knörrer reduction is its right adjoint.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

variable (n : ℕ)

/-- The Knörrer functor `Φ = j_* π_y^*` from the factorizations on the reduced space `𝔟 × G × 𝔫` to
those of the potential of `𝒳_2`: the pullback along the projection `π_y` of the points of `𝒳_2`
where `Ad_{g₁}⁻¹ X` is upper triangular, followed by the push-forward along their inclusion `j`.

See more: oblomkov-rozansky-knot-homology-sheaves p.49; the space and its projection
See more: oblomkov-rozansky-knot-homology-sheaves p.50; the functor
See more: oblomkov-rozansky-knot-homology-sheaves p.44; the push-forward
Convention: `W` restricts to `-π_y^* W̄`, `W̄` the reduced potential of p.48: `Φ` starts from factorizations of `-W̄`. `G` acts trivially on the reduced space. The push-forward of p.44, by extensions of factorizations and lifts of maps, is right adjoint to the restriction, which determines it up to isomorphism. -/
def knorrerFunctor :
    LargeHomotopyCategory (reducedSpace n) (fun z => -reducedPotential n z) (split := false) ⥤
      LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false) :=
  upperPullback n ⋙ (exists_upperPushForward n).choose

/-- The Knörrer reduction is right adjoint to the Knörrer functor. -/
theorem nonempty_knorrerAdjunction : Nonempty (knorrerFunctor n ⊣ knorrerReductionHomotopy n) := by
  obtain ⟨R, ⟨adj⟩, ⟨adj'⟩⟩ := exists_upperExtension n
  exact ⟨knorrerAdjunction (adj'.ofNatIsoLeft (adj.rightAdjointUniq (upperAdjunction n)))⟩

instance isLeftAdjoint_knorrerFunctor : (knorrerFunctor n).IsLeftAdjoint :=
  (nonempty_knorrerAdjunction n).some.isLeftAdjoint

end FurtherTheory
