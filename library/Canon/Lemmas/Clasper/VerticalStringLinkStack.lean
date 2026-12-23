/-
The links traced by the trivial string link in vertical position and by a stack.
-/
import Canon.Clasper.StringLinkStacking
import Canon.Clasper.TrivialStringLink
import Canon.Lemmas.Clasper.VerticalStringLinkLink

/-!
# The link of a stack of string links in vertical position

A string link in vertical position traces a link in the thickened manifold `S × [0, 1]`
(`Clasper.VerticalStringLink.toStringLink`).  This file compares the operations on string links
in vertical position with the notions for such links:

* `Clasper.VerticalStringLink.isTrivial_toStringLink_trivial`: the link of the trivial string
  link in vertical position is the trivial string link of `Clasper.StringLink.IsTrivial`;
* `Clasper.VerticalStringLink.isStacking_toStringLink_stack`: the link of the stack of two string
  links at the height `1 / 2` is the stacking of their links, in the sense of
  `Clasper.StringLink.IsStacking`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {x : Fin n ↪ I.interior S} [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]

namespace VerticalStringLink

/-- The link of the trivial string link in vertical position is trivial: its `i`-th arc is the
vertical arc over `x i`. -/
theorem isTrivial_toStringLink_trivial (x : Fin n ↪ I.interior S) :
    (trivial x).toStringLink.IsTrivial := by
  intro i
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    rw [toStringLink_trivial_arc]
    exact ⟨rfl, mem_univ _⟩
  · rintro ⟨h1, -⟩
    refine ⟨p.2, ?_⟩
    rw [toStringLink_trivial_arc]
    exact Prod.ext (Eq.symm h1) rfl

/-- In the lower half, the arc of the link of a stack is the squeezed arc of the link of the
lower string link. -/
theorem toStringLink_stack_arc_of_le (γ γ' : VerticalStringLink I x) (i : Fin n)
    (t s : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) (hs : (s : ℝ) = 2 * t) :
    (stack (1 / 2) one_half_pos one_half_lt_one γ γ').toStringLink.arc i t =
      lowerHalf (γ.toStringLink.arc i s) := by
  have hu : ((t : ℝ) - 0) / (1 / 2) = s := by rw [hs]; ring
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show (stack (1 / 2) one_half_pos one_half_lt_one γ γ').strand i t = γ.strand i s
    rw [stack_strand, if_pos ht, rescale_strand, hu]
  · rw [coe_toStringLink_arc_snd, stack_height, if_pos ht, rescale_height, hu]
    show 0 + 1 / 2 * γ.height i s = ((γ.toStringLink.arc i s).2 : ℝ) / 2
    rw [coe_toStringLink_arc_snd]
    ring

/-- In the upper half, the arc of the link of a stack is the squeezed arc of the link of the
upper string link. -/
theorem toStringLink_stack_arc_of_lt (γ γ' : VerticalStringLink I x) (i : Fin n)
    (t s : unitInterval) (ht : 1 / 2 < (t : ℝ)) (hs : (s : ℝ) = 2 * t - 1) :
    (stack (1 / 2) one_half_pos one_half_lt_one γ γ').toStringLink.arc i t =
      upperHalf (γ'.toStringLink.arc i s) := by
  have hu : ((t : ℝ) - 1 / 2) / (1 - 1 / 2) = s := by rw [hs]; ring
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show (stack (1 / 2) one_half_pos one_half_lt_one γ γ').strand i t = γ'.strand i s
    rw [stack_strand, if_neg (not_le.2 ht), rescale_strand, hu]
  · rw [coe_toStringLink_arc_snd, stack_height, if_neg (not_le.2 ht), rescale_height, hu]
    show 1 / 2 + (1 - 1 / 2) * γ'.height i s = 1 / 2 + ((γ'.toStringLink.arc i s).2 : ℝ) / 2
    rw [coe_toStringLink_arc_snd]
    ring

/-- The link of the stack of two string links in vertical position at the height `1 / 2` is the
stacking of their links: each arc is the union of the arc of the first, squeezed into the lower
half, and of the arc of the second, squeezed into the upper half. -/
theorem isStacking_toStringLink_stack (γ γ' : VerticalStringLink I x) :
    StringLink.IsStacking γ.toStringLink γ'.toStringLink
      (stack (1 / 2) one_half_pos one_half_lt_one γ γ').toStringLink := by
  intro i
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
    · exact Or.inl ⟨_, ⟨⟨2 * t, by constructor <;> linarith [t.2.1]⟩, rfl⟩,
        (toStringLink_stack_arc_of_le γ γ' i t _ ht rfl).symm⟩
    · exact Or.inr ⟨_, ⟨⟨2 * t - 1, by constructor <;> linarith [t.2.2]⟩, rfl⟩,
        (toStringLink_stack_arc_of_lt γ γ' i t _ ht rfl).symm⟩
  · rintro (⟨_, ⟨s, rfl⟩, rfl⟩ | ⟨_, ⟨s, rfl⟩, rfl⟩)
    · exact ⟨⟨s / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩,
        toStringLink_stack_arc_of_le γ γ' i _ s (by show (s : ℝ) / 2 ≤ 1 / 2; linarith [s.2.2])
          (by show (s : ℝ) = 2 * ((s : ℝ) / 2); ring)⟩
    · rcases s.2.1.eq_or_lt with h0 | h0
      · -- the lowest point of the upper arc is the highest point of the lower arc
        refine ⟨⟨1 / 2, by constructor <;> norm_num⟩, ?_⟩
        rw [toStringLink_stack_arc_of_le γ γ' i _ 1 le_rfl
          (by show ((1 : unitInterval) : ℝ) = 2 * (1 / 2); norm_num)]
        refine Prod.ext ?_ (Subtype.ext ?_)
        · show γ.strand i ((1 : unitInterval) : ℝ) = γ'.strand i s
          rw [← h0, Set.Icc.coe_one, γ.strand_of_one_le i le_rfl, γ'.strand_of_nonpos i le_rfl]
        · show ((γ.toStringLink.arc i 1).2 : ℝ) / 2 =
            1 / 2 + ((γ'.toStringLink.arc i s).2 : ℝ) / 2
          rw [coe_toStringLink_arc_snd, coe_toStringLink_arc_snd, ← h0, Set.Icc.coe_one,
            γ.height_of_one_le i le_rfl, γ'.height_of_nonpos i le_rfl]
          ring
      · exact ⟨⟨1 / 2 + s / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩,
          toStringLink_stack_arc_of_lt γ γ' i _ s
            (by show 1 / 2 < 1 / 2 + (s : ℝ) / 2; linarith)
            (by show (s : ℝ) = 2 * (1 / 2 + (s : ℝ) / 2) - 1; ring)⟩

end VerticalStringLink

end Clasper
