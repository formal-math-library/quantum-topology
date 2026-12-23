import Canon.Bridge.Proofs.PiecewiseLinear.Ends.StarFlip

/-!
# A frontier split in two

Two sets of vertices split the frontier of a third one when in each tetrahedron at most one of
them is mixed and the third is the first with the second taken away. The mixed simplices, and so
the Euler characteristics, are those of the two; linked tetrahedra stay in one of them; and when
the third is the flip of a set with connected frontier, both reach the tetrahedra at the vertex.

* `Canon.TriangleSurface.IsFrontierSplit`: the splitting.
* `Canon.TriangleSurface.IsFrontierSplit.eulerChar_eq`: additivity.
* `Canon.TriangleSurface.IsFrontierSplit.linked_right`: the classes.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [LinearOrder α]

/-- The set `A₂` is cut off from the frontier of `A'`, leaving that of `A₁`. -/
structure IsFrontierSplit (Q : Finset (Finset α)) (A' A₁ A₂ : Finset α) : Prop where
  disjoint : ∀ q ∈ Q, ∀ w ∈ q, w ∈ A₂ → w ∉ A'
  mem_iff : ∀ q ∈ Q, ∀ w ∈ q, (w ∈ A₁ ↔ w ∈ A' ∨ w ∈ A₂)
  subset_of_mixed : ∀ q ∈ Q, IsMixed A₂ q → q ⊆ A₁

variable {Q : Finset (Finset α)} {A' A₁ A₂ q q' s : Finset α}

namespace IsFrontierSplit

variable (h : IsFrontierSplit Q A' A₁ A₂)
include h

/-- A set in a tetrahedron mixed for the third set is mixed for exactly one of the two. -/
theorem isMixed_iff (hq : q ∈ Q) (hs : s ⊆ q) :
    (IsMixed A' s ↔ IsMixed A₁ s ∨ IsMixed A₂ s) ∧ ¬ (IsMixed A₁ s ∧ IsMixed A₂ s) := by
  have hmono : IsMixed A₂ s → IsMixed A₂ q := fun hm =>
    ⟨hm.1.mono (inter_subset_inter hs subset_rfl), hm.2.mono (sdiff_subset_sdiff hs subset_rfl)⟩
  refine ⟨⟨fun hm => ?_, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hm
    rw [mem_inter] at ha
    rw [mem_sdiff] at hb
    by_cases hb2 : b ∈ A₂
    · exact .inr ⟨⟨b, mem_inter.2 ⟨hb.1, hb2⟩⟩, ⟨a, mem_sdiff.2 ⟨ha.1, fun ha2 =>
        h.disjoint q hq a (hs ha.1) ha2 ha.2⟩⟩⟩
    · exact .inl ⟨⟨a, mem_inter.2 ⟨ha.1, (h.mem_iff q hq a (hs ha.1)).2 (.inl ha.2)⟩⟩,
        ⟨b, mem_sdiff.2 ⟨hb.1, fun hb1 => ((h.mem_iff q hq b (hs hb.1)).1 hb1).elim hb.2 hb2⟩⟩⟩
  · rintro (⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | hm)
    · rw [mem_inter] at ha
      rw [mem_sdiff] at hb
      have hb' : b ∉ A' ∧ b ∉ A₂ :=
        not_or.1 fun h' => hb.2 ((h.mem_iff q hq b (hs hb.1)).2 h')
      rcases (h.mem_iff q hq a (hs ha.1)).1 ha.2 with ha' | ha2
      · exact ⟨⟨a, mem_inter.2 ⟨ha.1, ha'⟩⟩, ⟨b, mem_sdiff.2 ⟨hb.1, hb'.1⟩⟩⟩
      · have := h.subset_of_mixed q hq (hmono ⟨⟨a, mem_inter.2 ⟨ha.1, ha2⟩⟩,
          ⟨b, mem_sdiff.2 ⟨hb.1, hb'.2⟩⟩⟩) (hs hb.1)
        exact absurd this hb.2
    · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := id hm
      rw [mem_inter] at ha
      rw [mem_sdiff] at hb
      have hb1 := h.subset_of_mixed q hq (hmono hm) (hs hb.1)
      exact ⟨⟨b, mem_inter.2 ⟨hb.1, ((h.mem_iff q hq b (hs hb.1)).1 hb1).resolve_right hb.2⟩⟩,
        ⟨a, mem_sdiff.2 ⟨ha.1, h.disjoint q hq a (hs ha.1) ha.2⟩⟩⟩
  · obtain ⟨b, hb⟩ := h1.2
    exact (mem_sdiff.1 hb).2 (h.subset_of_mixed q hq (hmono h2) (hs (mem_sdiff.1 hb).1))

/-- A set mixed for the first set is cut as for the third. -/
theorem inter_eq_of_mixed (hq : q ∈ Q) (hs : s ⊆ q) (hm : IsMixed A₁ s) :
    s ∩ A' = s ∩ A₁ ∧ s \ A' = s \ A₁ := by
  obtain ⟨b, hb⟩ := hm.2
  rw [mem_sdiff] at hb
  have hnone : ∀ w ∈ s, w ∉ A₂ := fun w hw hw2 => by
    have hb2 : b ∉ A₂ := fun hb2 => hb.2 ((h.mem_iff q hq b (hs hb.1)).2 (.inr hb2))
    exact hb.2 (h.subset_of_mixed q hq
      ⟨⟨w, mem_inter.2 ⟨hs hw, hw2⟩⟩, ⟨b, mem_sdiff.2 ⟨hs hb.1, hb2⟩⟩⟩ (hs hb.1))
  constructor <;> ext w <;> simp only [mem_inter, mem_sdiff] <;>
    by_cases hw : w ∈ s <;> simp [hw] <;>
    simp [h.mem_iff q hq w (hs hw), hnone w hw]

/-- The splitting passes to fewer tetrahedra. -/
theorem mono {R : Finset (Finset α)} (hR : R ⊆ Q) : IsFrontierSplit R A' A₁ A₂ :=
  ⟨fun q hq => h.disjoint q (hR hq), fun q hq => h.mem_iff q (hR hq),
    fun q hq => h.subset_of_mixed q (hR hq)⟩

/-- The Euler characteristics add up. -/
theorem eulerChar_eq (h4 : ∀ q ∈ Q, q.card = 4) :
    eulerChar (frontier Q A') = eulerChar (frontier Q A₁) + eulerChar (frontier Q A₂) := by
  simp only [eulerChar_frontier h4, alternatingCount, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨-, q, hq, hsq⟩ := mem_simplices.1 hs
  obtain ⟨hiff, hnot⟩ := h.isMixed_iff hq hsq
  by_cases h1 : IsMixed A₁ s
  · have h2 : ¬ IsMixed A₂ s := fun h2 => hnot ⟨h1, h2⟩
    rw [if_pos h1, if_neg h2, if_pos (hiff.2 (.inl h1)), add_zero]
  · by_cases h2 : IsMixed A₂ s
    · rw [if_neg h1, if_pos h2, if_pos (hiff.2 (.inr h2)), zero_add]
    · rw [if_neg h1, if_neg h2, if_neg fun h' => (hiff.1 h').elim h1 h2, add_zero]

/-- Linked tetrahedra of the third set are linked for the one of the two that the first is
mixed for. -/
theorem linked_right (hm : IsMixed A₂ q) (hl : Relation.ReflTransGen (Linked Q A') q q') :
    IsMixed A₂ q' ∧ Relation.ReflTransGen (Linked Q A₂) q q' := by
  induction hl with
  | refl => exact ⟨hm, .refl⟩
  | @tail r r' _ hr ih =>
    obtain ⟨hrQ, hrQ', t, ht, hmt, htr, htr'⟩ := hr
    have hn : ¬ IsMixed A₁ r := fun h1 => (h.isMixed_iff hrQ subset_rfl).2 ⟨h1, ih.1⟩
    have ht2 : IsMixed A₂ t := ((h.isMixed_iff hrQ htr).1.1 hmt).resolve_left fun h1 => hn
      ⟨h1.1.mono (inter_subset_inter htr subset_rfl), h1.2.mono (sdiff_subset_sdiff htr subset_rfl)⟩
    exact ⟨⟨ht2.1.mono (inter_subset_inter htr' subset_rfl),
      ht2.2.mono (sdiff_subset_sdiff htr' subset_rfl)⟩,
      ih.2.tail ⟨hrQ, hrQ', t, ht, ht2, htr, htr'⟩⟩

/-- Linked tetrahedra of the third set stay mixed for the first. -/
theorem linked_left (hm : IsMixed A₁ q) (hl : Relation.ReflTransGen (Linked Q A') q q') :
    IsMixed A₁ q' := by
  induction hl with
  | refl => exact hm
  | @tail r r' _ hr ih =>
    obtain ⟨hrQ, hrQ', t, ht, hmt, htr, htr'⟩ := hr
    have hn : ¬ IsMixed A₂ r := fun h2 => (h.isMixed_iff hrQ subset_rfl).2 ⟨ih, h2⟩
    have ht1 : IsMixed A₁ t := ((h.isMixed_iff hrQ htr).1.1 hmt).resolve_right fun h2 => hn
      ⟨h2.1.mono (inter_subset_inter htr subset_rfl), h2.2.mono (sdiff_subset_sdiff htr subset_rfl)⟩
    exact ⟨ht1.1.mono (inter_subset_inter htr' subset_rfl),
      ht1.2.mono (sdiff_subset_sdiff htr' subset_rfl)⟩

end IsFrontierSplit

end Canon.TriangleSurface
