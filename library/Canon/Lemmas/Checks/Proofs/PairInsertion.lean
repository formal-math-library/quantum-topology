/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lasagna.CabledHomology.Proofs.LowDots
import Canon.Lasagna.KhovanovTheory.Proofs.Existence
import Canon.StatementNotions.PairInsertion

/-!
# The maps of dotted annuli are not zero

For the unknot framed `-1` some dotted annulus has a map that is not zero on `gl₂` homology.
Otherwise every class of a cable would vanish in the cabled homology, which is not zero.
-/

open scoped Manifold DirectSum
open Metric Lasagna

namespace Checks.PairInsertion

open StatementNotions

attribute [local instance] optionOrder

/-- **The zero maps are not induced by a dotted annulus**, for some cable of the unknot framed
`-1`. -/
theorem exists_not_isPairInsertion_zero (K : {A : Theory.{0} ℚ 2 // FoamCat.IsFoamKhRAlgebra A})
    {T : Knot.Tube Knot.SphereTube.greatCircle}
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1) :
    ∃ c : (Fin 1 → ℕ) × (Fin 1 → ℕ), ¬ IsPairInsertion K T (c := c) 0 fun _ => 0 := by
  by_contra! h
  have := FloerLinks.CabledHomology.nontrivial_minusOne_unknot
    (GlTwo.isKhRTwo_of_isFoamKhRAlgebra K.2) hT
  refine not_subsingleton (CabledHomology K.1 T fun _ => 1) ?_
  refine Submodule.Quotient.subsingleton_iff.2 (top_unique fun z _ => ?_)
  induction z using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | of q v =>
    obtain ⟨k, d⟩ := q
    obtain ⟨E, x, hx, hE⟩ := h k.1
    have h0 := DirectSum.of_injective _ ((hE d v).trans (by simp) : _ = DirectSum.of _ _ 0)
    refine Submodule.subset_span (.inr (.inl ⟨k, 0, E, x, d, v, hx.1, hx.2, ?_⟩))
    exact (sub_eq_self.2 ((congrArg _ h0).trans (map_zero _))).symm

end Checks.PairInsertion
