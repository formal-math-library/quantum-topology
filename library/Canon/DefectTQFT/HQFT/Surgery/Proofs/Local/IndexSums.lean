/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.NaturalWeight
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Pi

/-!
# Sums over choices at the pieces of an image

A choice at every piece of a set is a choice at the pieces of each of two complementary parts, and
the arcs and coupons of a disjoint union of fillings are those of the two fillings.

## Main results

* `ShortProofs.SurgeryHQFT.sum_piFinset_comp`, `sum_piFinset_sum`: the reindexed sums.
* `ShortProofs.SurgeryHQFT.bijective_arcImage`, `bijective_arcImage_sum`: the arcs of images.
-/

open Set Function CategoryTheory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open FurtherProofs.HQFTComparison

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

section Sums

variable {α β γ J R : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
  [DecidableEq γ] [AddCommMonoid R]

/-- Choices along a bijection. -/
theorem sum_piFinset_comp {e : α → β} (he : Bijective e) (s : β → Finset J) (s' : α → Finset J)
    (hs : ∀ a, s (e a) = s' a) (F : (α → J) → R) :
    ∑ κ ∈ Fintype.piFinset s, F (κ ∘ e) = ∑ κ ∈ Fintype.piFinset s', F κ := by
  let E := Equiv.ofBijective e he
  refine Finset.sum_nbij' (fun κ => κ ∘ e) (fun κ => κ ∘ E.symm) (fun κ hκ => ?_) (fun κ hκ => ?_)
    (fun κ _ => ?_) (fun κ _ => ?_) fun κ _ => rfl
  · exact Fintype.mem_piFinset.2 fun a => hs a ▸ Fintype.mem_piFinset.1 hκ (e a)
  · refine Fintype.mem_piFinset.2 fun b => ?_
    obtain ⟨a, rfl⟩ := he.2 b
    simpa [E, hs] using Fintype.mem_piFinset.1 hκ a
  · exact funext fun b => congrArg κ (E.apply_symm_apply b)
  · exact funext fun a => congrArg κ (E.symm_apply_apply a)

/-- Choices on two complementary parts. -/
theorem sum_piFinset_sum {e : α → γ} {e' : β → γ} (he : Bijective (Sum.elim e e'))
    (s : γ → Finset J) (s₁ : α → Finset J) (s₂ : β → Finset J) (hs₁ : ∀ a, s (e a) = s₁ a)
    (hs₂ : ∀ b, s (e' b) = s₂ b) (F : (α → J) → (β → J) → R) :
    ∑ κ ∈ Fintype.piFinset s, F (κ ∘ e) (κ ∘ e') =
      ∑ κ₁ ∈ Fintype.piFinset s₁, ∑ κ₂ ∈ Fintype.piFinset s₂, F κ₁ κ₂ := by
  rw [← Finset.sum_product']
  let E := Equiv.ofBijective _ he
  have hl : ∀ a, E.symm (e a) = Sum.inl a := fun a => E.symm_apply_apply (Sum.inl a)
  have hr : ∀ b, E.symm (e' b) = Sum.inr b := fun b => E.symm_apply_apply (Sum.inr b)
  refine Finset.sum_nbij' (fun κ => (κ ∘ e, κ ∘ e')) (fun p => Sum.elim p.1 p.2 ∘ E.symm)
    (fun κ hκ => ?_) (fun p hp => ?_) (fun κ _ => ?_) (fun p _ => ?_) fun κ _ => rfl
  · exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun a => hs₁ a ▸
      Fintype.mem_piFinset.1 hκ (e a), Fintype.mem_piFinset.2 fun b => hs₂ b ▸
      Fintype.mem_piFinset.1 hκ (e' b)⟩
  · obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
    refine Fintype.mem_piFinset.2 fun c => ?_
    obtain ⟨i, rfl⟩ := he.2 c
    rcases i with a | b
    · simpa [hl, hs₁] using Fintype.mem_piFinset.1 h₁ a
    · simpa [hr, hs₂] using Fintype.mem_piFinset.1 h₂ b
  · funext c
    obtain ⟨i, rfl⟩ := he.2 c
    rcases i with a | b <;> simp [hl, hr]
  · exact Prod.ext (funext fun a => by simp [hl]) (funext fun b => by simp [hr])

end Sums

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P P' Q : Filling S φ}
  {i : P.bare.W → Q.bare.W} {j : P'.bare.W → Q.bare.W}

/-- The arcs of an image with the same coupons are those of the graph. -/
theorem bijective_arcImage (F : P.GraphImage Q i) (h : Bijective F.index) :
    Bijective (arcImage F) :=
  ⟨arcImage_injective F, fun a => exists_arcImage F a (h.2 a.1)⟩

/-- The arcs of a disjoint union are those of the two parts. -/
theorem bijective_arcImage_sum (F : P.GraphImage Q i) (F' : P'.GraphImage Q j)
    (h : IsCompl (range F.index) (range F'.index)) :
    Bijective (Sum.elim (arcImage F) (arcImage F')) := by
  refine ⟨(arcImage_injective F).sumElim (arcImage_injective F') fun a b e =>
    disjoint_left.1 h.disjoint (mem_range_self a.1)
      ⟨b.1, (congrArg Sigma.fst e).symm⟩, fun a => ?_⟩
  obtain ⟨c | c, hc⟩ := (bijective_index F F' h).2 a.1
  · obtain ⟨b, hb⟩ := exists_arcImage F a ⟨c, hc⟩
    exact ⟨.inl b, hb⟩
  · obtain ⟨b, hb⟩ := exists_arcImage F' a ⟨c, hc⟩
    exact ⟨.inr b, hb⟩

end ShortProofs.SurgeryHQFT

end
