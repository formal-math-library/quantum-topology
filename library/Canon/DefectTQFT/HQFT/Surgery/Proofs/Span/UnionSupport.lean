/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FieldTheoryResults.SurgeryHQFT.Filling

/-!
# The graph of a disjoint union of fillings

## Main results

* `ShortProofs.SurgeryHQFT.support_subset_union`: it lies in the images of the two graphs.
-/

open Set CategoryTheory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The graph of a union is in the images of those of the two pieces. -/
theorem support_subset_union {P T U : Filling S φ} {i : P.bare.W → U.bare.W}
    {j : T.bare.W → U.bare.W} (F : P.GraphImage U i) (F' : T.GraphImage U j)
    (hc : IsCompl (range F.index) (range F'.index)) :
    U.graph.support ⊆ i '' P.graph.support ∪ j '' T.graph.support := by
  rintro y (hy | hy) <;> simp only [mem_iUnion, mem_image] at hy
  · obtain ⟨c, ⟨s, t, z⟩, hp, rfl⟩ := hy
    obtain ⟨hs, ht, rfl : z = 0⟩ := hp
    rcases ((Set.ext_iff.1 hc.sup_eq_top c).2 trivial : c ∈ range F.index ∪ range F'.index) with
      ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact Or.inl ⟨_, Or.inl (mem_iUnion.2 ⟨c, _, ⟨hs, ht, rfl⟩, rfl⟩),
        (F.coupon_eq c _ ⟨hs, ht, by norm_num⟩).symm⟩
    · exact Or.inr ⟨_, Or.inl (mem_iUnion.2 ⟨c, _, ⟨hs, ht, rfl⟩, rfl⟩),
        (F'.coupon_eq c _ ⟨hs, ht, by norm_num⟩).symm⟩
  · obtain ⟨⟨c, l⟩, ⟨s, t, z⟩, hp, rfl⟩ := hy
    obtain ⟨hs : s = 1 / 2, ht, rfl : z = 0⟩ := hp
    subst hs
    have hb : ((1 : ℝ) / 2, t, (0 : ℝ)) ∈ box :=
      ⟨⟨by norm_num, by norm_num⟩, ht, by norm_num⟩
    rcases ((Set.ext_iff.1 hc.sup_eq_top c).2 trivial : c ∈ range F.index ∪ range F'.index) with
      ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact Or.inl ⟨_, Or.inr (mem_iUnion.2 ⟨⟨c, Fin.cast (F.size_eq c).symm l⟩, (1 / 2, t, 0),
        ⟨rfl, ht, rfl⟩, rfl⟩), (F.arc_eq ⟨c, Fin.cast (F.size_eq c).symm l⟩ _ hb).symm⟩
    · exact Or.inr ⟨_, Or.inr (mem_iUnion.2 ⟨⟨c, Fin.cast (F'.size_eq c).symm l⟩, (1 / 2, t, 0),
        ⟨rfl, ht, rfl⟩, rfl⟩), (F'.arc_eq ⟨c, Fin.cast (F'.size_eq c).symm l⟩ _ hb).symm⟩

end ShortProofs.SurgeryHQFT

end
