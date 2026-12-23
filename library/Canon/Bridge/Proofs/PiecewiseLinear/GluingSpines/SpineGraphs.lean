/-
The arcs and even edge sets of circles, theta graphs and tetrahedral graphs.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Vocabulary
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.GraphEnds
import Mathlib.Algebra.Ring.Parity

/-!
# Arcs of spine links

In a subdivided theta or tetrahedral graph an arc has one edge at each of its two ends, so the
edges at a branch vertex lie on different arcs; there are three arcs, or one for each pair of
branch vertices.  An even set of edges consists of whole arcs, and every edge is in one.

## Main results

* `Canon.GluingSpines.IsSpineLink.eq_of_linked_at`: one edge of an arc at each end.
* `Canon.GluingSpines.IsSpineLink.linked_of_arcEnds_eq`: one arc for each pair, with four.
* `Canon.GluingSpines.IsSpineLink.exists_isEvenSet`: every edge is in an even set.
-/

noncomputable section

open Finset

namespace Canon.GluingSpines

open Canon.TriangleSurface

variable {α : Type*} [DecidableEq α] {Γ z : Finset (Finset α)} {n : ℕ} {e f : Finset α} {a b x : α}

/-- Edges of one arc. -/
abbrev ArcLinked (Γ : Finset (Finset α)) (e f : Finset α) : Prop :=
  Relation.ReflTransGen (ArcAdj Γ) e f

/-- Edges with evenly many at each vertex. -/
def IsEvenSet (Γ z : Finset (Finset α)) : Prop :=
  z ⊆ Γ ∧ ∀ x, Even (z.filter (x ∈ ·)).card

/-- Lying on one arc is symmetric. -/
theorem ArcLinked.symm (h : ArcLinked Γ e f) : ArcLinked Γ f e := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨h₁, h₂, x, hx₁, hx₂, hd⟩ := h
    exact .head ⟨h₂, h₁, x, hx₂, hx₁, hd⟩ ih

/-- The arc of an edge consists of edges. -/
theorem ArcLinked.mem (h : ArcLinked Γ e f) (he : e ∈ Γ) : f ∈ Γ := by
  induction h with
  | refl => exact he
  | tail _ h _ => exact h.2.1

/-- The edges of an arc have the same ends. -/
theorem ArcLinked.arcEnds_eq (h : ArcLinked Γ e f) : arcEnds Γ f = arcEnds Γ e := by
  ext x
  exact ⟨fun ⟨hb, g, hg, hx⟩ ↦ ⟨hb, g, h.trans hg, hx⟩,
    fun ⟨hb, g, hg, hx⟩ ↦ ⟨hb, g, (ArcLinked.symm h).trans hg, hx⟩⟩

/-- An even set contains the arcs of its edges. -/
theorem IsEvenSet.mem_of_linked (hz : IsEvenSet Γ z) (h : ArcLinked Γ e f) (he : e ∈ z) :
    f ∈ z := by
  induction h with
  | refl => exact he
  | @tail p q _ hpq ih =>
    obtain ⟨hp, hq, x, hxp, hxq, hd⟩ := hpq
    obtain ⟨k, hk⟩ := hz.2 x
    have hpos := card_pos.2 ⟨p, (mem_filter (p := fun g ↦ x ∈ g)).2 ⟨ih, hxp⟩⟩
    have hsub : z.filter (x ∈ ·) ⊆ Γ.filter (x ∈ ·) := filter_subset_filter _ hz.1
    have := eq_of_subset_of_card_le hsub (by rw [hd]; omega)
    exact (mem_filter.1 (this.symm ▸ mem_filter.2 ⟨hq, hxq⟩)).1

/-- A vertex of no branch has two edges. -/
theorem degree_eq_two_of_notMem_branch (he : e ∈ Γ) (hx : x ∈ e) (hxb : x ∉ branchVertices Γ) :
    (Γ.filter (x ∈ ·)).card = 2 := by
  by_contra h'
  exact hxb (mem_filter.2 ⟨mem_biUnion.2 ⟨e, he, hx⟩, h'⟩)

/-- A branch vertex is an end of the arc of each of its edges. -/
theorem mem_arcEnds_of_mem (ha : a ∈ branchVertices Γ) (hae : a ∈ e) : a ∈ arcEnds Γ e :=
  ⟨ha, e, .refl, hae⟩

namespace IsSpineLink

variable (h : IsSpineLink Γ n)
include h

/-- Without branch vertices there is one arc. -/
theorem linked_of_count_zero (hn : n = 0) (he : e ∈ Γ) (hf : f ∈ Γ) : ArcLinked Γ e f := by
  refine Relation.ReflTransGen.mono (fun p q ⟨hp, hq, x, hx⟩ ↦ ?_) _ _ (h.connected e he f hf)
  obtain ⟨hxp, hxq⟩ := mem_inter.1 hx
  refine ⟨hp, hq, x, hxp, hxq, degree_eq_two_of_notMem_branch hp hxp fun hb ↦ ?_⟩
  have := card_pos.2 ⟨x, hb⟩
  rw [h.card_branch, hn] at this
  omega

/-- An arc has one edge at each of its ends. -/
theorem eq_of_linked_at (hn : n ≠ 0) (ha : a ∈ branchVertices Γ) (he : e ∈ Γ) (hae : a ∈ e)
    (haf : a ∈ f) (hef : ArcLinked Γ e f) : e = f := by
  classical
  by_contra hne
  obtain ⟨p, q, hpq, hends⟩ := h.ends hn e he
  obtain ⟨b, hba, hbb, e₂, he₂, hbe₂⟩ :
      ∃ b, b ≠ a ∧ b ∈ branchVertices Γ ∧ ∃ e₂, ArcLinked Γ e e₂ ∧ b ∈ e₂ := by
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ arcEnds Γ e, b ≠ a := by
      rcases eq_or_ne p a with rfl | hpa
      · exact ⟨q, by simp [hends], hpq.symm⟩
      · exact ⟨p, by simp [hends], hpa⟩
    exact ⟨b, hba, hb.1, hb.2⟩
  -- cut the graph at the branch vertices
  let tag : Finset α → α → α × Option (Finset α) :=
    fun g x ↦ (x, if x ∈ branchVertices Γ then some g else none)
  set A := Γ.filter (ArcLinked Γ e)
  set Z := A.image fun g ↦ g.image (tag g)
  have hfst : ∀ g : Finset α, (g.image (tag g)).image Prod.fst = g := fun g ↦ by
    rw [image_image]
    exact image_id
  have hcard : ∀ u ∈ Z, u.card = 2 := fun u hu ↦ by
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hu
    rw [card_image_of_injective _ fun x y hxy ↦ (Prod.ext_iff.1 hxy).1]
    exact h.card_eq g (mem_filter.1 hg).1
  have hfilter : ∀ w : α × Option (Finset α), (Z.filter (w ∈ ·)) =
      (A.filter fun g ↦ w.1 ∈ g ∧ tag g w.1 = w).image fun g ↦ g.image (tag g) := fun w ↦ by
    rw [filter_image]
    refine congrArg (Finset.image _) (filter_congr fun g _ ↦ ?_)
    simp only [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, rfl⟩
    · exact fun ⟨hx, hw⟩ ↦ ⟨w.1, hx, hw⟩
  have hend : ∀ {y g}, y ∈ branchVertices Γ → y ∈ g → ArcLinked Γ e g →
      (Z.filter ((y, some g) ∈ ·)).card = 1 := fun {y g} hy hyg hg ↦ by
    rw [hfilter, card_eq_one]
    refine ⟨g.image (tag g), ?_⟩
    rw [show (A.filter fun g' ↦ y ∈ g' ∧ tag g' y = (y, some g)) = {g} from
      eq_singleton_iff_unique_mem.2 ⟨mem_filter.2
        ⟨mem_filter.2 ⟨hg.mem he, hg⟩, hyg, by simp [tag, hy]⟩,
        fun g' hg' ↦ by simpa [tag, hy] using (mem_filter.1 hg').2.2⟩, image_singleton]
  have hdeg : ∀ w, (Z.filter (w ∈ ·)).card ≤ 2 := fun w ↦ by
    rw [hfilter]
    refine card_image_le.trans ?_
    by_cases hw : w.1 ∈ branchVertices Γ
    · refine le_trans (card_le_one.2 fun g hg g' hg' ↦ ?_) one_le_two
      have h1 := (mem_filter.1 hg).2.2
      have h2 := (mem_filter.1 hg').2.2
      simpa [tag, hw] using h1.trans h2.symm
    · by_cases hex : (A.filter fun g ↦ w.1 ∈ g ∧ tag g w.1 = w).Nonempty
      · obtain ⟨g, hg⟩ := hex
        obtain ⟨hgA, hxg, -⟩ := mem_filter.1 hg
        rw [← degree_eq_two_of_notMem_branch (mem_filter.1 hgA).1 hxg hw]
        exact card_le_card fun g' hg' ↦ mem_filter.2
          ⟨(mem_filter.1 (mem_filter.1 hg').1).1, (mem_filter.1 hg').2.1⟩
      · simp [not_nonempty_iff_eq_empty.1 hex]
  have hreach : ∀ g, ArcLinked Γ e g → ∀ w ∈ g.image (tag g),
      Relation.ReflTransGen (EdgeLinked Z) (tag e a) w := by
    intro g hg
    induction hg with
    | refl =>
      exact fun w hw ↦ .single ⟨_, mem_image.2 ⟨e, mem_filter.2 ⟨he, .refl⟩, rfl⟩,
        mem_image_of_mem _ hae, hw⟩
    | @tail p q hp hpq ih =>
      intro w hw
      have hstep : ArcAdj Γ p q := hpq
      obtain ⟨-, hq, x, hxp, hxq, hd⟩ := hpq
      have hxb : x ∉ branchVertices Γ := fun hxb ↦ (mem_filter.1 hxb).2 hd
      have hsame : tag p x = tag q x := by simp [tag, hxb]
      exact (ih _ (mem_image_of_mem _ hxp)).tail
        ⟨_, mem_image.2 ⟨q, mem_filter.2 ⟨hq, hp.tail hstep⟩, rfl⟩,
          hsame ▸ mem_image_of_mem _ hxq, hw⟩
  have hstart : (Z.filter (tag e a ∈ ·)).card = 1 := by
    simpa [tag, ha] using hend ha hae .refl
  obtain ⟨w, -, huniq⟩ := existsUnique_other_end hcard hdeg hstart
  have h1 := huniq (a, some f) ⟨by simpa [tag, ha] using Ne.symm hne, hend ha haf hef,
    hreach f hef _ (mem_image.2 ⟨a, haf, by simp [tag, ha]⟩)⟩
  have h2 := huniq (b, some e₂) ⟨by simp [tag, hba], hend hbb hbe₂ he₂,
    hreach e₂ he₂ _ (mem_image.2 ⟨b, hbe₂, by simp [tag, hbb]⟩)⟩
  exact hba (congrArg Prod.fst (h2.trans h1.symm))

/-- With two branch vertices each arc passes through each of them. -/
theorem arcEnds_eq_branch (hn : n = 2) (he : e ∈ Γ) :
    arcEnds Γ e = (branchVertices Γ : Set α) := by
  obtain ⟨a, b, hab, hends⟩ := h.ends (by omega) e he
  have hsub : ({a, b} : Finset α) ⊆ branchVertices Γ := fun x hx ↦ by
    have : x ∈ arcEnds Γ e := by simpa [hends] using hx
    exact this.1
  rw [hends, ← eq_of_subset_of_card_le hsub (by rw [h.card_branch, hn, card_pair hab]), coe_pair]

/-- With two branch vertices each arc has exactly one edge at each of them. -/
theorem existsUnique_edge_at (hn : n = 2) (ha : a ∈ branchVertices Γ) (he : e ∈ Γ) :
    ∃! f, a ∈ f ∧ ArcLinked Γ e f := by
  have : a ∈ arcEnds Γ e := by
    rw [h.arcEnds_eq_branch hn he]
    exact mem_coe.2 ha
  obtain ⟨-, f, hf, haf⟩ := this
  exact ⟨f, ⟨haf, hf⟩, fun g ⟨hag, hg⟩ ↦ (h.eq_of_linked_at (by omega) ha (ArcLinked.mem hf he)
    haf hag ((ArcLinked.symm hf).trans hg)).symm⟩

/-- With four branch vertices the arcs from one of them go to the three others. -/
theorem arcEnds_at (hn : n = 4) (ha : a ∈ branchVertices Γ) :
    ∃ other : Finset α → α, Set.BijOn other (Γ.filter (a ∈ ·) : Set (Finset α))
      ((branchVertices Γ).erase a : Set α) ∧
      ∀ f ∈ Γ.filter (a ∈ ·), arcEnds Γ f = {a, other f} := by
  classical
  have hex : ∀ f ∈ Γ.filter (a ∈ ·), ∃ b, b ∈ (branchVertices Γ).erase a ∧
      arcEnds Γ f = {a, b} := fun f hf ↦ by
    obtain ⟨hf, haf⟩ := mem_filter.1 hf
    obtain ⟨p, q, hpq, hends⟩ := h.ends (by omega) f hf
    have hbr : p ∈ branchVertices Γ ∧ q ∈ branchVertices Γ :=
      ⟨(show p ∈ arcEnds Γ f by simp [hends]).1, (show q ∈ arcEnds Γ f by simp [hends]).1⟩
    have := mem_arcEnds_of_mem ha haf
    rw [hends] at this
    rcases this with rfl | rfl
    · exact ⟨q, mem_erase.2 ⟨hpq.symm, hbr.2⟩, hends⟩
    · exact ⟨p, mem_erase.2 ⟨hpq, hbr.1⟩, by rw [hends, Set.pair_comm]⟩
  have : Nonempty α := ⟨a⟩
  choose! other hmem hends using hex
  have hsurj : Set.SurjOn other (Γ.filter (a ∈ ·) : Set (Finset α))
      ((branchVertices Γ).erase a : Set α) := fun b hb ↦ by
    obtain ⟨hba, hb⟩ := mem_erase.1 (mem_coe.1 hb)
    obtain ⟨g, hg, hgends⟩ := h.joined a ha b hb (Ne.symm hba)
    obtain ⟨-, f, hgf, haf⟩ : a ∈ arcEnds Γ g := by simp [hgends]
    have hf : f ∈ Γ.filter (a ∈ ·) := mem_filter.2 ⟨ArcLinked.mem hgf hg, haf⟩
    refine ⟨f, hf, ?_⟩
    have h1 : ({a, b} : Set α) = {a, other f} := by
      rw [← hends f hf, ← hgends, ArcLinked.arcEnds_eq hgf]
    have : b ∈ ({a, other f} : Set α) := h1 ▸ by simp
    exact ((this.resolve_left hba)).symm
  refine ⟨other, ⟨fun f hf ↦ hmem f hf, ?_, hsurj⟩, hends⟩
  refine injOn_of_surjOn_of_card_le other (fun f hf ↦ hmem f hf) hsurj ?_
  rw [card_erase_of_mem ha, h.card_branch, hn, h.branch_three a ha]

/-- With four branch vertices there is one arc for each pair. -/
theorem linked_of_arcEnds_eq (hn : n = 4) (he : e ∈ Γ) (hf : f ∈ Γ)
    (hends : arcEnds Γ e = arcEnds Γ f) : ArcLinked Γ e f := by
  obtain ⟨a, b, -, hab⟩ := h.ends (by omega) e he
  obtain ⟨ha, e₁, he₁, hae₁⟩ : a ∈ arcEnds Γ e := by simp [hab]
  obtain ⟨-, f₁, hf₁, haf₁⟩ : a ∈ arcEnds Γ f := by simp [← hends, hab]
  obtain ⟨other, hbij, hother⟩ := h.arcEnds_at hn ha
  have hm₁ : e₁ ∈ Γ.filter (a ∈ ·) := mem_filter.2 ⟨ArcLinked.mem he₁ he, hae₁⟩
  have hm₂ : f₁ ∈ Γ.filter (a ∈ ·) := mem_filter.2 ⟨ArcLinked.mem hf₁ hf, haf₁⟩
  have hset : ({a, other e₁} : Set α) = {a, other f₁} := by
    rw [← hother e₁ hm₁, ← hother f₁ hm₂, ArcLinked.arcEnds_eq he₁, ArcLinked.arcEnds_eq hf₁, hends]
  have hne : ∀ g ∈ Γ.filter (a ∈ ·), other g ≠ a := fun g hg ↦
    ne_of_mem_erase (hbij.mapsTo hg)
  have heq : other e₁ = other f₁ := by
    have : other e₁ ∈ ({a, other f₁} : Set α) := hset ▸ by simp
    exact this.resolve_left (hne e₁ hm₁)
  obtain rfl := hbij.injOn hm₁ hm₂ heq
  exact he₁.trans (ArcLinked.symm hf₁)

/-- Without branch vertices all edges make an even set. -/
theorem isEvenSet_all (hn : n = 0) : IsEvenSet Γ Γ := by
  refine ⟨subset_rfl, fun x ↦ ?_⟩
  rcases (Γ.filter (x ∈ ·)).eq_empty_or_nonempty with h0 | ⟨g, hg⟩
  · simp [h0]
  · obtain ⟨hg, hxg⟩ := mem_filter.1 hg
    rw [degree_eq_two_of_notMem_branch hg hxg fun hb ↦ by
      have := card_pos.2 ⟨x, hb⟩
      rw [h.card_branch, hn] at this
      omega]
    exact even_two

open Classical in
/-- The edges off an arc, with two branch vertices. -/
theorem isEvenSet_offArc (hn : n = 2) (he : e ∈ Γ) :
    IsEvenSet Γ (Γ.filter fun g ↦ ¬ ArcLinked Γ e g) := by
  refine ⟨filter_subset _ _, fun x ↦ ?_⟩
  rw [filter_filter]
  by_cases hxb : x ∈ branchVertices Γ
  · obtain ⟨f, ⟨hxf, hf⟩, huniq⟩ := h.existsUnique_edge_at hn hxb he
    rw [show Γ.filter (fun g ↦ ¬ ArcLinked Γ e g ∧ x ∈ g) = (Γ.filter (x ∈ ·)).erase f by
      ext g
      simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨hg, hno, hxg⟩ ↦ ⟨fun h' ↦ hno (h' ▸ hf), hg, hxg⟩,
        fun ⟨hne, hg, hxg⟩ ↦ ⟨hg, fun h' ↦ hne (huniq g ⟨hxg, h'⟩), hxg⟩⟩,
      card_erase_of_mem (mem_filter.2 ⟨hf.mem he, hxf⟩), h.branch_three x hxb]
    exact even_two
  rcases (Γ.filter fun g ↦ ¬ ArcLinked Γ e g ∧ x ∈ g).eq_empty_or_nonempty with h0 | ⟨g, hg⟩
  · simp [h0]
  obtain ⟨hg, hno, hxg⟩ := mem_filter.1 hg
  have hd := degree_eq_two_of_notMem_branch hg hxg hxb
  rw [show Γ.filter (fun g ↦ ¬ ArcLinked Γ e g ∧ x ∈ g) = Γ.filter (x ∈ ·) from
    filter_congr fun g' hg' ↦ ⟨And.right, fun hxg' ↦
      ⟨fun h' ↦ hno (h'.tail ⟨hg', hg, x, hxg', hxg, hd⟩), hxg'⟩⟩, hd]
  exact even_two

open Classical in
/-- The edges whose arcs avoid a branch vertex, with four. -/
theorem isEvenSet_avoid (hn : n = 4) (hb : b ∈ branchVertices Γ) :
    IsEvenSet Γ (Γ.filter fun g ↦ b ∉ arcEnds Γ g) := by
  refine ⟨filter_subset _ _, fun x ↦ ?_⟩
  rw [filter_filter]
  by_cases hxb : x ∈ branchVertices Γ
  · rcases eq_or_ne x b with rfl | hne
    · rw [filter_eq_empty_iff.2 fun g _ h' ↦ h'.1 (mem_arcEnds_of_mem hxb h'.2)]
      simp
    · obtain ⟨other, hbij, hends⟩ := h.arcEnds_at hn hxb
      obtain ⟨f, hf, hfb⟩ := hbij.surjOn (mem_coe.2 (mem_erase.2 ⟨hne.symm, hb⟩))
      rw [show Γ.filter (fun g ↦ b ∉ arcEnds Γ g ∧ x ∈ g) = (Γ.filter (x ∈ ·)).erase f by
        ext g
        simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨hg, hno, hxg⟩
          refine ⟨fun h' ↦ hno ?_, hg, hxg⟩
          rw [h', hends f hf, hfb]
          simp
        · rintro ⟨hgf, hg, hxg⟩
          refine ⟨hg, fun h' ↦ hgf ?_, hxg⟩
          rw [hends g (mem_filter.2 ⟨hg, hxg⟩)] at h'
          exact hbij.injOn (mem_filter.2 ⟨hg, hxg⟩) hf
            ((h'.resolve_left hne.symm).symm.trans hfb.symm),
        card_erase_of_mem hf, h.branch_three x hxb]
      exact even_two
  rcases (Γ.filter fun g ↦ b ∉ arcEnds Γ g ∧ x ∈ g).eq_empty_or_nonempty with h0 | ⟨g, hg⟩
  · simp [h0]
  obtain ⟨hg, hno, hxg⟩ := mem_filter.1 hg
  have hd := degree_eq_two_of_notMem_branch hg hxg hxb
  rw [show Γ.filter (fun g ↦ b ∉ arcEnds Γ g ∧ x ∈ g) = Γ.filter (x ∈ ·) from
    filter_congr fun g' hg' ↦ ⟨And.right, fun hxg' ↦ ⟨by
      rwa [ArcLinked.arcEnds_eq (Relation.ReflTransGen.single ⟨hg, hg', x, hxg, hxg', hd⟩)],
      hxg'⟩⟩, hd]
  exact even_two

/-- Every edge is in an even set. -/
theorem exists_isEvenSet (he : e ∈ Γ) : ∃ z, IsEvenSet Γ z ∧ e ∈ z := by
  classical
  rcases h.count with hn | hn | hn
  · exact ⟨Γ, h.isEvenSet_all hn, he⟩
  · obtain ⟨a, ha⟩ := card_pos.1 (show 0 < (branchVertices Γ).card by rw [h.card_branch, hn]; simp)
    obtain ⟨f, ⟨haf, hf⟩, -⟩ := h.existsUnique_edge_at hn ha he
    obtain ⟨g, hg, hgf⟩ := exists_mem_ne
      (show 1 < (Γ.filter (a ∈ ·)).card by rw [h.branch_three a ha]; omega) f
    obtain ⟨hg, hag⟩ := mem_filter.1 hg
    refine ⟨_, h.isEvenSet_offArc hn hg, mem_filter.2 ⟨he, fun h' ↦ hgf ?_⟩⟩
    exact h.eq_of_linked_at (by omega) ha hg hag haf (h'.trans hf)
  · obtain ⟨a, b, hab, hends⟩ := h.ends (by omega) e he
    obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ branchVertices Γ, c ≠ a ∧ c ≠ b := by
      obtain ⟨c, hc, hc'⟩ := exists_mem_notMem_of_card_lt_card
        (show ({a, b} : Finset α).card < (branchVertices Γ).card by
          rw [h.card_branch, hn, card_pair hab]; omega)
      exact ⟨c, hc, by simpa using hc'⟩
    exact ⟨_, h.isEvenSet_avoid hn hc, mem_filter.2 ⟨he, by simp [hends, hca, hcb]⟩⟩

end IsSpineLink

end Canon.GluingSpines
