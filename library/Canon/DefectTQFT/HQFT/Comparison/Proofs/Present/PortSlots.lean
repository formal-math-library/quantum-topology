/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Straight.Coupons

/-!
# The places of the inputs in the row of all coupons

The coupons of a filling stand in their order in one row, so their inputs, which name the arcs,
take the places `0, …, ports - 1`.  In the straight row the middle line of an arc crosses its
coupon along the line through the middle of the unit square of its place.

## Main results

* `FieldTheoryResults.SurgeryHQFT.Filling.exists_portEquiv`: arcs are numbered by their places.
* `FieldTheoryResults.SurgeryHQFT.straightCoupon_portPlace`: the line of a place across a straight coupon.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT
open scoped Topology

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace Filling

variable (P : Filling S φ)

/-- Along a list of coupons the inputs of a coupon end within the row. -/
theorem firstSlot_add_size_le : ∀ (l : List (Fin P.graph.coupons)), ∀ c ∈ l,
    P.firstSlot (l.map (Sum.inl (β := PUnit.{1}))) c + P.graph.size c ≤ (l.map P.graph.size).sum
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, c, h => by
    simp only [List.map_cons, Filling.firstSlot, List.sum_cons]
    by_cases hc : a = c
    · subst hc
      rw [if_pos rfl]
      omega
    · have := firstSlot_add_size_le l c ((List.mem_cons.1 h).resolve_left (Ne.symm hc))
      rw [if_neg hc]
      omega

/-- A coupon ends within the row. -/
theorem portStart_add_size_le_ports (c : Fin P.graph.coupons) :
    P.portStart c + P.graph.size c ≤ P.ports := by
  refine (P.firstSlot_add_size_le _ c (List.mem_finRange c)).trans (le_of_eq ?_)
  rw [ports, ← List.sum_toFinset _ (List.nodup_finRange _)]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- **The places of the arcs.**  The arcs are numbered by the places of their inputs in the row. -/
theorem exists_portEquiv :
    ∃ e : P.graph.Arc ≃ Fin P.ports, ∀ a, (e a : ℕ) = P.portStart a.1 + a.2 := by
  let f : P.graph.Arc → Fin P.ports := fun a =>
    ⟨P.portStart a.1 + a.2, (Nat.add_lt_add_left a.2.isLt _).trans_le
      (P.portStart_add_size_le_ports a.1)⟩
  have hinj : Function.Injective f := by
    rintro ⟨c, i⟩ ⟨c', i'⟩ h
    have hv : P.portStart c + i.val = P.portStart c' + i'.val := congrArg Fin.val h
    by_cases hc : c = c'
    · subst hc
      exact congrArg (Sigma.mk c) (Fin.ext (by omega))
    · have := P.portStart_separated hc
      omega
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, ?_⟩),
    fun a => rfl⟩
  rw [Fintype.card_sigma, Fintype.card_fin, ports]
  simp

/-- Without coupons there are no places, and with coupons there are some. -/
theorem ports_pos (hP : 0 < P.graph.coupons) : 0 < P.ports :=
  lt_of_lt_of_le (P.graph.size_pos ⟨0, hP⟩)
    ((Nat.le_add_left _ _).trans (P.portStart_add_size_le_ports ⟨0, hP⟩))

end Filling

/-- The line of a place of a straight coupon lies over the middle of the unit square of the
place. -/
theorem straightCoupon_portPlace (g p : ℕ) {r i : ℕ} (hi : i < r) (b s : ℝ) :
    straightCoupon g p r b (portPlace r i (1 / 2), s, 0) =
      !₂[(g : ℝ) + 1 / 2 - (p + i : ℕ), b * (1 - 2 * s), 0] := by
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_of_lt hi
  have h4 : 4 * (r : ℝ) - 1 ≠ 0 := by linarith
  unfold straightCoupon portPlace
  refine congrArg _ ?_
  push_cast
  congr 1
  · field_simp
    ring
  · simp

end FieldTheoryResults.SurgeryHQFT

end
