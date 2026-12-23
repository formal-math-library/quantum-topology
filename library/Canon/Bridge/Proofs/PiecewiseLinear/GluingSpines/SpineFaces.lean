/-
The faces cut out by a circle, theta graph or tetrahedral graph in a sphere.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineGraphs

/-!
# Faces of spine links

Let sets of edges of a spine link be given, each even and nonempty, each edge in exactly two of
them, every even set a sum of some of them, as are the rims of the faces of the graph in a sphere.
Then there are two, three or four, and they are the whole circle, the complements of the arcs, or
the arcs which avoid a branch vertex.

## Main results

* `Canon.GluingSpines.IsFacePattern.of_count_zero`, `of_count_two`, `of_count_four`.
-/

noncomputable section

open Finset

namespace Canon.GluingSpines

variable {α ι : Type*} [DecidableEq α] {Γ : Finset (Finset α)} {n : ℕ} {C : Finset ι}
  {z : ι → Finset (Finset α)} {a : α} {f g : Finset α} {i : ι}

/-- Even nonempty sets of edges, each edge in two, spanning the even sets. -/
structure IsFacePattern (Γ : Finset (Finset α)) (C : Finset ι) (z : ι → Finset (Finset α)) :
    Prop where
  /-- The sets are even. -/
  even : ∀ i ∈ C, IsEvenSet Γ (z i)
  /-- None is empty. -/
  nonempty : ∀ i ∈ C, (z i).Nonempty
  /-- Each edge is in two. -/
  two : ∀ f ∈ Γ, (C.filter (f ∈ z ·)).card = 2
  /-- Every even set is a sum of some of them. -/
  span : ∀ w, IsEvenSet Γ w → ∃ D ⊆ C, ∀ f ∈ Γ, (f ∈ w ↔ Odd (D.filter (f ∈ z ·)).card)

namespace IsFacePattern

variable (hC : IsFacePattern Γ C z) (h : IsSpineLink Γ n)
include hC h

/-- A set has none or two of the edges at a branch vertex, and each pair is in exactly one. -/
theorem at_branch (ha : a ∈ branchVertices Γ) :
    (∀ i ∈ C, ∀ f ∈ z i, a ∈ f → ((z i).filter (a ∈ ·)).card = 2) ∧
      (∀ f ∈ Γ, ∀ g ∈ Γ, a ∈ f → a ∈ g → f ≠ g →
        (C.filter fun i ↦ f ∈ z i ∧ g ∈ z i).card = 1) ∧
      (C.filter fun i ↦ ∃ f ∈ z i, a ∈ f).card = 3 := by
  classical
  have h3 := h.branch_three a ha
  have htwo : ∀ i ∈ C, ∀ f ∈ z i, a ∈ f → ((z i).filter (a ∈ ·)).card = 2 := by
    intro i hi f hf haf
    have := card_pos.2 ⟨f, (mem_filter (p := fun g ↦ a ∈ g)).2 ⟨hf, haf⟩⟩
    have := card_le_card (filter_subset_filter (a ∈ ·) (hC.even i hi).1)
    obtain ⟨k, hk⟩ := (hC.even i hi).2 a
    omega
  obtain ⟨p, q, r, hpq, hpr, hqr, hpqr⟩ := card_eq_three.1 h3
  have hat : ∀ x, x ∈ Γ ∧ a ∈ x ↔ x = p ∨ x = q ∨ x = r := fun x ↦ by
    rw [← mem_filter (p := fun x ↦ a ∈ x), hpqr]
    simp
  have hone : ∀ i ∈ C,
      (p ∈ z i → (q ∈ z i ↔ r ∉ z i)) ∧ (q ∈ z i → (p ∈ z i ↔ r ∉ z i)) ∧
        (r ∈ z i → (p ∈ z i ↔ q ∉ z i)) := by
    intro i hi
    have heq : (z i).filter (a ∈ ·) = ({p, q, r} : Finset (Finset α)).filter (· ∈ z i) := by
      ext x
      simp only [mem_filter, mem_insert, mem_singleton]
      exact ⟨fun ⟨hx, hax⟩ ↦ ⟨(hat x).1 ⟨(hC.even i hi).1 hx, hax⟩, hx⟩,
        fun ⟨hx, hxz⟩ ↦ ⟨hxz, ((hat x).2 hx).2⟩⟩
    obtain ⟨k, hk⟩ := (hC.even i hi).2 a
    rw [heq] at hk
    by_cases hp : p ∈ z i <;> by_cases hq : q ∈ z i <;> by_cases hr : r ∈ z i <;>
      simp [filter_insert, filter_singleton, hp, hq, hr, hpq, hpr, hqr] at hk ⊢ <;> omega
  have hsum : ∀ (P : ι → Prop) [DecidablePred P],
      (C.filter P).card = ∑ i ∈ C, if P i then 1 else 0 := fun P _ ↦ card_filter _ _
  have hx := hC.two p ((hat p).2 (.inl rfl)).1
  have hy := hC.two q ((hat q).2 (.inr (.inl rfl))).1
  have hw := hC.two r ((hat r).2 (.inr (.inr rfl))).1
  have hpP : (C.filter (p ∈ z ·)).card = (C.filter fun i ↦ p ∈ z i ∧ q ∈ z i).card +
      (C.filter fun i ↦ p ∈ z i ∧ r ∈ z i).card := by
    simp only [hsum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨h1, -, -⟩ := hone i hi
    by_cases hp : p ∈ z i <;> by_cases hr : r ∈ z i <;> simp_all
  have hqP : (C.filter (q ∈ z ·)).card = (C.filter fun i ↦ p ∈ z i ∧ q ∈ z i).card +
      (C.filter fun i ↦ q ∈ z i ∧ r ∈ z i).card := by
    simp only [hsum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨-, h1, -⟩ := hone i hi
    by_cases hq : q ∈ z i <;> by_cases hr : r ∈ z i <;> simp_all
  have hrP : (C.filter (r ∈ z ·)).card = (C.filter fun i ↦ p ∈ z i ∧ r ∈ z i).card +
      (C.filter fun i ↦ q ∈ z i ∧ r ∈ z i).card := by
    simp only [hsum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨-, -, h1⟩ := hone i hi
    by_cases hp : p ∈ z i <;> by_cases hr : r ∈ z i <;> simp_all
  refine ⟨htwo, fun f hf g hg haf hag hfg ↦ ?_, ?_⟩
  · have hcomm : ∀ x y, (C.filter fun i ↦ x ∈ z i ∧ y ∈ z i).card =
        (C.filter fun i ↦ y ∈ z i ∧ x ∈ z i).card := fun x y ↦
      congrArg Finset.card (filter_congr fun i _ ↦ and_comm)
    rcases (hat f).1 ⟨hf, haf⟩ with rfl | rfl | rfl <;>
      rcases (hat g).1 ⟨hg, hag⟩ with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hfg
        | omega
        | (rw [hcomm]; omega)
  · have hall : (C.filter fun i ↦ ∃ f ∈ z i, a ∈ f).card =
        (C.filter fun i ↦ p ∈ z i ∧ q ∈ z i).card + (C.filter fun i ↦ p ∈ z i ∧ r ∈ z i).card +
          (C.filter fun i ↦ q ∈ z i ∧ r ∈ z i).card := by
      simp only [hsum, ← sum_add_distrib]
      refine sum_congr rfl fun i hi ↦ ?_
      obtain ⟨h1, h2, h4⟩ := hone i hi
      have hex : (∃ f ∈ z i, a ∈ f) ↔ p ∈ z i ∨ q ∈ z i ∨ r ∈ z i := by
        constructor
        · rintro ⟨e, he, hae⟩
          rcases (hat e).1 ⟨(hC.even i hi).1 he, hae⟩ with rfl | rfl | rfl
          exacts [.inl he, .inr (.inl he), .inr (.inr he)]
        · rintro (hx | hx | hx)
          exacts [⟨p, hx, ((hat p).2 (.inl rfl)).2⟩, ⟨q, hx, ((hat q).2 (.inr (.inl rfl))).2⟩,
            ⟨r, hx, ((hat r).2 (.inr (.inr rfl))).2⟩]
      by_cases hp : p ∈ z i <;> by_cases hq : q ∈ z i <;> by_cases hr : r ∈ z i <;> simp_all
    omega

/-- A circle has two faces, each bounded by all of it. -/
theorem of_count_zero (hn : n = 0) : C.card = 2 ∧ ∀ i ∈ C, z i = Γ := by
  have hall : ∀ i ∈ C, z i = Γ := fun i hi ↦ by
    obtain ⟨g, hg⟩ := hC.nonempty i hi
    exact subset_antisymm (hC.even i hi).1 fun f hf ↦
      (hC.even i hi).mem_of_linked (h.linked_of_count_zero hn ((hC.even i hi).1 hg) hf) hg
  obtain ⟨f, hf⟩ := h.nonempty
  refine ⟨?_, hall⟩
  rw [← hC.two f hf, filter_true_of_mem fun i hi ↦ by rw [hall i hi]; exact hf]

/-- A theta graph has a face for each arc, bounded by the two others. -/
theorem of_count_two (hn : n = 2) :
    (∀ f ∈ Γ, ∃! i, i ∈ C ∧ ∀ g ∈ Γ, (g ∈ z i ↔ ¬ ArcLinked Γ f g)) ∧
      ∀ i ∈ C, ∃ f ∈ Γ, ∀ g ∈ Γ, (g ∈ z i ↔ ¬ ArcLinked Γ f g) := by
  classical
  obtain ⟨a, ha⟩ := card_pos.1 (show 0 < (branchVertices Γ).card by rw [h.card_branch, hn]; simp)
  obtain ⟨htwo, hpair, -⟩ := hC.at_branch h ha
  -- a set without an edge at the vertex has the two others
  have key : ∀ i ∈ C, ∀ k ∈ Γ.filter (a ∈ ·), k ∉ z i →
      ∀ g ∈ Γ, (g ∈ z i ↔ ¬ ArcLinked Γ k g) := by
    intro i hi k hk hkz g hg
    obtain ⟨hk, hak⟩ := mem_filter.1 hk
    obtain ⟨e, ⟨hae, he⟩, -⟩ := h.existsUnique_edge_at hn ha hg
    refine ⟨fun hgz hl ↦ hkz ((hC.even i hi).mem_of_linked (ArcLinked.symm hl) hgz), fun hl ↦ ?_⟩
    have hek : e ≠ k := fun h' ↦ hl (ArcLinked.symm (h' ▸ he))
    obtain ⟨x, hx⟩ := hC.nonempty i hi
    obtain ⟨e', ⟨hae', he'⟩, -⟩ := h.existsUnique_edge_at hn ha ((hC.even i hi).1 hx)
    have he'z := (hC.even i hi).mem_of_linked he' hx
    have heq : (z i).filter (a ∈ ·) = (Γ.filter (a ∈ ·)).erase k := by
      refine eq_of_subset_of_card_le (fun y hy ↦ mem_erase.2
        ⟨fun h' ↦ hkz (h' ▸ (mem_filter.1 hy).1),
          mem_filter.2 ⟨(hC.even i hi).1 (mem_filter.1 hy).1, (mem_filter.1 hy).2⟩⟩) ?_
      rw [card_erase_of_mem (mem_filter.2 ⟨hk, hak⟩), h.branch_three a ha,
        htwo i hi e' he'z hae']
    exact (hC.even i hi).mem_of_linked (ArcLinked.symm he)
      (mem_filter.1 (heq.symm ▸ mem_erase.2 ⟨hek, mem_filter.2 ⟨he.mem hg, hae⟩⟩)).1
  refine ⟨fun f hf ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨k, ⟨hak, hk⟩, huniq⟩ := h.existsUnique_edge_at hn ha hf
    obtain ⟨g, g', hgg', hothers⟩ := card_eq_two.1 (show ((Γ.filter (a ∈ ·)).erase k).card = 2 by
      rw [card_erase_of_mem (mem_filter.2 ⟨hk.mem hf, hak⟩), h.branch_three a ha])
    obtain ⟨hgk, hg⟩ := mem_erase.1 (hothers ▸ mem_insert_self g {g'})
    obtain ⟨hg'k, hg'⟩ := mem_erase.1 (hothers ▸ mem_insert_of_mem (mem_singleton_self g'))
    obtain ⟨hg, hag⟩ := mem_filter.1 hg
    obtain ⟨hg', hag'⟩ := mem_filter.1 hg'
    obtain ⟨i, hone⟩ := card_eq_one.1 (hpair g hg g' hg' hag hag' hgg')
    obtain ⟨hi, hgi, hg'i⟩ := mem_filter.1 (hone ▸ mem_singleton_self i)
    have hnot : ∀ x ∈ Γ, a ∈ x → x ≠ k → ¬ ArcLinked Γ f x := fun x _ hax hxk hl ↦
      hxk (huniq x ⟨hax, hl⟩)
    have hkz : k ∉ z i := fun hkz ↦ by
      have := card_le_card (show ({k, g, g'} : Finset (Finset α)) ⊆ (z i).filter (a ∈ ·) by
        simp [insert_subset_iff, hkz, hgi, hg'i, hak, hag, hag'])
      rw [htwo i hi g hgi hag, card_insert_of_notMem (by simp [hgk.symm, hg'k.symm]),
        card_pair hgg'] at this
      omega
    refine ⟨i, ⟨hi, fun x hx ↦ (key i hi k (mem_filter.2 ⟨hk.mem hf, hak⟩) hkz x hx).trans
      (not_congr ⟨fun hl ↦ hk.trans hl, fun hl ↦ (ArcLinked.symm hk).trans hl⟩)⟩,
      fun j ⟨hj, hz⟩ ↦ ?_⟩
    exact mem_singleton.1 (hone ▸ mem_filter.2
      ⟨hj, (hz g hg).2 (hnot g hg hag hgk), (hz g' hg').2 (hnot g' hg' hag' hg'k)⟩)
  · obtain ⟨x, hx⟩ := hC.nonempty i hi
    obtain ⟨e, ⟨hae, he⟩, -⟩ := h.existsUnique_edge_at hn ha ((hC.even i hi).1 hx)
    obtain ⟨k, hk, hkn⟩ := exists_mem_notMem_of_card_lt_card
      (show ((z i).filter (a ∈ ·)).card < (Γ.filter (a ∈ ·)).card by
        rw [htwo i hi e ((hC.even i hi).mem_of_linked he hx) hae, h.branch_three a ha]; omega)
    exact ⟨k, (mem_filter.1 hk).1, key i hi k hk fun h' ↦
      hkn (mem_filter.2 ⟨h', (mem_filter.1 hk).2⟩)⟩

/-- A tetrahedral graph has a face for each branch vertex, bounded by the arcs avoiding it. -/
theorem of_count_four (hn : n = 4) :
    (∀ b ∈ branchVertices Γ, ∃! i, i ∈ C ∧ ∀ g ∈ Γ, (g ∈ z i ↔ b ∉ arcEnds Γ g)) ∧
      ∀ i ∈ C, ∃ b ∈ branchVertices Γ, ∀ g ∈ Γ, (g ∈ z i ↔ b ∉ arcEnds Γ g) := by
  classical
  set B := branchVertices Γ
  have hB : B.card = 4 := h.card_branch.trans hn
  -- the branch vertices a set passes
  set V : ι → Finset α := fun i ↦ B.filter fun a ↦ ∃ f ∈ z i, a ∈ f
  have hends : ∀ i ∈ C, ∀ f ∈ z i, ∀ p ∈ arcEnds Γ f, p ∈ V i := fun i hi f hf p hp ↦ by
    obtain ⟨hpB, e, he, hpe⟩ := hp
    exact mem_filter.2 ⟨hpB, e, (hC.even i hi).mem_of_linked he hf, hpe⟩
  have hnext : ∀ i ∈ C, ∀ p ∈ V i, ∀ other : Finset α → α,
      Set.InjOn other (Γ.filter (p ∈ ·) : Set (Finset α)) →
      (∀ f ∈ Γ.filter (p ∈ ·), other f ∈ B.erase p ∧ arcEnds Γ f = {p, other f}) →
      ((z i).filter (p ∈ ·)).image other ⊆ (V i).erase p ∧
        (((z i).filter (p ∈ ·)).image other).card = 2 := by
    intro i hi p hp other hinj hother
    obtain ⟨hpB, e, he, hpe⟩ := mem_filter.1 hp
    have hsub : (z i).filter (p ∈ ·) ⊆ Γ.filter (p ∈ ·) :=
      filter_subset_filter _ (hC.even i hi).1
    refine ⟨fun y hy ↦ ?_, ?_⟩
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 hy
      obtain ⟨h1, h2⟩ := hother g (hsub hg)
      exact mem_erase.2 ⟨ne_of_mem_erase h1,
        hends i hi g (mem_filter.1 hg).1 _ (by simp [h2])⟩
    · rw [card_image_of_injOn (hinj.mono (coe_subset.2 hsub))]
      exact (hC.at_branch h hpB).1 i hi e he hpe
  have hthree : ∀ i ∈ C, 3 ≤ (V i).card := by
    intro i hi
    obtain ⟨f, hf⟩ := hC.nonempty i hi
    obtain ⟨p, q, -, hpq⟩ := h.ends (by omega) f ((hC.even i hi).1 hf)
    have hp : p ∈ V i := hends i hi f hf p (by simp [hpq])
    obtain ⟨other, hbij, hother⟩ := h.arcEnds_at hn (mem_filter.1 hp).1
    obtain ⟨hs, hc⟩ := hnext i hi p hp other hbij.injOn
      fun g hg ↦ ⟨hbij.mapsTo hg, hother g hg⟩
    have := card_le_card hs
    rw [card_erase_of_mem hp] at this
    omega
  -- there are at least four sets, by the span
  have hfour : 4 ≤ C.card := by
    obtain ⟨f₀, hf₀⟩ := h.nonempty
    obtain ⟨i₀, hi₀⟩ := card_pos.1 (show 0 < C.card from lt_of_lt_of_le two_pos
      ((hC.two f₀ hf₀).ge.trans (card_filter_le _ _)))
    set W := insert ∅ (B.image fun b ↦ Γ.filter fun g ↦ b ∉ arcEnds Γ g)
    have hW : W.card = 5 := by
      rw [card_insert_of_notMem, card_image_of_injOn, hB]
      · intro b hb b' hb' heq
        by_contra hne
        obtain ⟨c, hc, hc'⟩ := exists_mem_notMem_of_card_lt_card
          (show ({b, b'} : Finset α).card < B.card by rw [hB, card_pair hne]; omega)
        simp only [mem_insert, mem_singleton, not_or] at hc'
        obtain ⟨g, hg, hgends⟩ := h.joined b hb c hc (Ne.symm hc'.1)
        have hmem : g ∈ Γ.filter fun g ↦ b' ∉ arcEnds Γ g :=
          mem_filter.2 ⟨hg, by simp [hgends, Ne.symm hne, Ne.symm hc'.2]⟩
        have := (Finset.ext_iff.1 heq g).2 hmem
        simp [hgends] at this
      · simp only [mem_image, not_exists, not_and]
        intro b hb heq
        obtain ⟨c, hc, hcb⟩ := exists_mem_ne (show 1 < B.card by omega) b
        obtain ⟨d, hd, hd'⟩ := exists_mem_notMem_of_card_lt_card
          (show ({b, c} : Finset α).card < B.card by rw [hB, card_pair hcb.symm]; omega)
        simp only [mem_insert, mem_singleton, not_or] at hd'
        obtain ⟨g, hg, hgends⟩ := h.joined c hc d hd (Ne.symm hd'.2)
        exact notMem_empty g (heq ▸ mem_filter.2
          ⟨hg, by simp [hgends, Ne.symm hcb, Ne.symm hd'.1]⟩)
    -- sums are the same for complementary parts
    set sum' : Finset ι → Finset (Finset α) := fun D ↦
      Γ.filter fun f ↦ Odd (D.filter (f ∈ z ·)).card
    have hsub : W ⊆ (C.erase i₀).powerset.image sum' := fun w hw ↦ by
      have hwe : IsEvenSet Γ w := by
        rcases mem_insert.1 hw with rfl | hw
        · exact ⟨empty_subset _, fun x ↦ by simp⟩
        · obtain ⟨b, hb, rfl⟩ := mem_image.1 hw
          exact h.isEvenSet_avoid hn hb
      obtain ⟨D, hD, hDw⟩ := hC.span w hwe
      have hw' : sum' D = w := by
        ext f
        simp only [sum', mem_filter]
        exact ⟨fun h' ↦ (hDw f h'.1).2 h'.2, fun h' ↦ ⟨hwe.1 h', (hDw f (hwe.1 h')).1 h'⟩⟩
      refine mem_image.2 ⟨if i₀ ∈ D then C \ D else D, ?_, ?_⟩
      · refine mem_powerset.2 fun x hx ↦ ?_
        split_ifs at hx with h0
        · exact mem_erase.2 ⟨fun h' ↦ (mem_sdiff.1 hx).2 (h' ▸ h0), (mem_sdiff.1 hx).1⟩
        · exact mem_erase.2 ⟨fun h' ↦ h0 (h' ▸ hx), hD hx⟩
      · split_ifs with h0
        · rw [← hw']
          refine filter_congr fun f hf ↦ ?_
          have hc : ((C \ D).filter (f ∈ z ·)).card + (D.filter (f ∈ z ·)).card = 2 := by
            rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint), ← filter_union,
              sdiff_union_of_subset hD, hC.two f hf]
          simp only [Nat.odd_iff]
          omega
        · exact hw'
    have hle := (card_le_card hsub).trans card_image_le
    rw [hW, card_powerset, card_erase_of_mem hi₀] at hle
    by_contra hlt
    have : 2 ^ (C.card - 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hcount : ∑ i ∈ C, (V i).card = 12 := by
    simp only [V, card_filter]
    rw [sum_comm, sum_congr rfl (g := fun _ ↦ 3) fun b hb ↦ by
      rw [← card_filter]; exact (hC.at_branch h hb).2.2, sum_const, hB, smul_eq_mul]
  have hle : 3 * C.card ≤ 12 := by
    rw [← hcount, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hthree
  have heq : ∀ i ∈ C, (V i).card = 3 := fun i hi ↦ by
    refine le_antisymm ?_ (hthree i hi)
    by_contra hlt
    have : ∑ _j ∈ C, 3 < ∑ j ∈ C, (V j).card := sum_lt_sum hthree ⟨i, hi, by omega⟩
    rw [sum_const, smul_eq_mul, hcount] at this
    omega
  have hmiss : ∀ i ∈ C, ∃ b, b ∈ B ∧ ∀ g ∈ Γ, (g ∈ z i ↔ b ∉ arcEnds Γ g) := by
    intro i hi
    obtain ⟨b, hb, hbV⟩ := exists_mem_notMem_of_card_lt_card
      (show (V i).card < B.card by rw [heq i hi, hB]; omega)
    refine ⟨b, hb, fun g hg ↦ ⟨fun hgz h' ↦ hbV (hends i hi g hgz b h'), fun hbg ↦ ?_⟩⟩
    have hVeq : V i = B.erase b := eq_of_subset_of_card_le
      (fun x hx ↦ mem_erase.2 ⟨fun h' ↦ hbV (h' ▸ hx), (mem_filter.1 hx).1⟩)
      (by rw [card_erase_of_mem hb, hB, heq i hi])
    obtain ⟨p, q, hpq, hgends⟩ := h.ends (by omega) g hg
    obtain ⟨hpB, e, hge, hpe⟩ : p ∈ arcEnds Γ g := by simp [hgends]
    have hqB : q ∈ B := (show q ∈ arcEnds Γ g by simp [hgends]).1
    have hp : p ∈ V i := hVeq ▸ mem_erase.2 ⟨fun h' ↦ hbg (by simp [hgends, h']), hpB⟩
    obtain ⟨other, hbij, hother⟩ := h.arcEnds_at hn hpB
    obtain ⟨hs, hc⟩ := hnext i hi p hp other hbij.injOn
      fun x hx ↦ ⟨hbij.mapsTo hx, hother x hx⟩
    have hall := eq_of_subset_of_card_le hs (by rw [card_erase_of_mem hp, heq i hi, hc])
    obtain ⟨e', he', hq⟩ := mem_image.1 (hall.symm ▸ mem_erase.2 ⟨hpq.symm,
      hVeq ▸ mem_erase.2 ⟨fun h' ↦ hbg (by simp [hgends, h']), hqB⟩⟩)
    obtain ⟨he'z, hpe'⟩ := mem_filter.1 he'
    refine (hC.even i hi).mem_of_linked (h.linked_of_arcEnds_eq hn
      ((hC.even i hi).1 he'z) hg ?_) he'z
    rw [hother e' (mem_filter.2 ⟨(hC.even i hi).1 he'z, hpe'⟩), hq, hgends]
  obtain ⟨b₀, -⟩ := card_pos.1 (show 0 < B.card by omega)
  have : Nonempty α := ⟨b₀⟩
  choose! miss hmB hmz using hmiss
  have hinj : Set.InjOn miss C := fun i hi j hj hij ↦ by
    by_contra hne
    obtain ⟨p, hp, hpb⟩ := exists_mem_ne (show 1 < B.card by omega) (miss i)
    obtain ⟨other, hbij, hother⟩ := h.arcEnds_at hn hp
    have hmem : ∀ k ∈ Γ.filter (p ∈ ·), other k ≠ miss i → k ∈ z i ∧ k ∈ z j := fun k hk hne' ↦ by
      have : miss i ∉ arcEnds Γ k := by simp [hother k hk, Ne.symm hpb, Ne.symm hne']
      exact ⟨(hmz i hi k (mem_filter.1 hk).1).2 this,
        (hmz j hj k (mem_filter.1 hk).1).2 (hij ▸ this)⟩
    obtain ⟨e, he, hei⟩ := hbij.surjOn (mem_coe.2 (mem_erase.2 ⟨hpb.symm, hmB i hi⟩))
    obtain ⟨g, g', hgg', hpair⟩ := card_eq_two.1 (show ((Γ.filter (p ∈ ·)).erase e).card = 2 by
      rw [card_erase_of_mem he, h.branch_three p hp])
    obtain ⟨hge, hg⟩ := mem_erase.1 (hpair ▸ mem_insert_self g {g'})
    obtain ⟨hg'e, hg'⟩ := mem_erase.1 (hpair ▸ mem_insert_of_mem (mem_singleton_self g'))
    have h1 := hmem g hg fun h' ↦ hge (hbij.injOn hg he (h'.trans hei.symm))
    have h2 := hmem g' hg' fun h' ↦ hg'e (hbij.injOn hg' he (h'.trans hei.symm))
    refine hne (card_le_one.1 ((hC.at_branch h hp).2.1 g (mem_filter.1 hg).1 g' (mem_filter.1 hg').1
      (mem_filter.1 hg).2 (mem_filter.1 hg').2 hgg').le i ?_ j ?_)
    · exact mem_filter.2 ⟨hi, h1.1, h2.1⟩
    · exact mem_filter.2 ⟨hj, h1.2, h2.2⟩
  refine ⟨fun b hb ↦ ?_, fun i hi ↦ ⟨miss i, hmB i hi, hmz i hi⟩⟩
  have hsurj := surjOn_of_injOn_of_card_le (s := C) (t := B) miss (fun i hi ↦ hmB i hi) hinj
    (by omega)
  obtain ⟨i, hi, rfl⟩ := hsurj (mem_coe.2 hb)
  refine ⟨i, ⟨hi, hmz i hi⟩, fun j ⟨hj, hz⟩ ↦ hinj hj hi ?_⟩
  by_contra hne
  obtain ⟨c, hc, hc'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({miss i, miss j} : Finset α).card < B.card by rw [hB, card_pair (Ne.symm hne)]; omega)
  simp only [mem_insert, mem_singleton, not_or] at hc'
  obtain ⟨g, hg, hgends⟩ := h.joined (miss j) (hmB j hj) c hc (Ne.symm hc'.2)
  exact (hmz j hj g hg).1 ((hz g hg).2 (by simp [hgends, Ne.symm hne, Ne.symm hc'.1]))
    (by simp [hgends])

end IsFacePattern

end Canon.GluingSpines
