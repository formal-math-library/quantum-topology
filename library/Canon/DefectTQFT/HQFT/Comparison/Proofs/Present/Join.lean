/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.CouponFree
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Loose
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.GraphPresentation
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Exact.Exists

/-!
# Surgery presentations of closed connected fillings

Every closed connected filling has a surgery presentation: without coupons it is drawn as a closed
braid with blackboard framing, with coupons its graph is first drawn loosely and then exactly, and
an exact drawing gives a presentation.

## Main results

* `FieldTheoryResults.SurgeryHQFT.nonempty_surgeryPresentation`: the existence of a surgery presentation.
-/

open CategoryTheory TensorCat DefectTQFT HQFT
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A closed connected filling has a surgery presentation. -/
theorem nonempty_surgeryPresentation [PathConnectedSpace X] (P : Filling S φ)
    (h : IsEmpty P.surface.M) (hc : ConnectedSpace P.bare.W) :
    Nonempty (SurgeryPresentation P) := by
  rcases Nat.eq_zero_or_pos P.graph.coupons with hP | hP
  · obtain ⟨Q, hQ⟩ := exists_graphBraid_of_coupons_eq_zero P hP h hc
    exact Q.nonempty_surgeryPresentation hQ
  · obtain ⟨Q, hQ⟩ := exists_graphBraid_isLoose P hP h hc
    obtain ⟨Q', hQ'⟩ := Q.exists_isExact hQ
    exact Q'.nonempty_surgeryPresentation hQ'

end FieldTheoryResults.SurgeryHQFT
