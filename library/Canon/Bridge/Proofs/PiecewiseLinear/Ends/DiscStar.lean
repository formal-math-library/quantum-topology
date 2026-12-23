/-
The simplices above a vertex or an edge of a disc, seen as a link.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.DerivedLink
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Peel

/-!
# Removed simplices comparable to a simplex of a disc

While a subcomplex of a disc of triangles is peeled by free pairs, the simplices outside it which
are comparable to the next simplex to go are connected by comparability and have chains cancelling
in count, so that they make a disc in a link.  At a last vertex inside the disc they make a circle.

## Main definitions and results

* `Canon.TriangleSurface.discStar`: the simplices outside the subcomplex comparable to one.
* `Canon.TriangleSurface.discStar_move`: the two steps of a free pair.
* `Canon.TriangleSurface.discStar_last`: the last vertex.
-/

namespace Canon.TriangleSurface

open Finset Canon.Ends

variable {α : Type*} [DecidableEq α] {D C : Finset (Finset α)} {s σ : Finset α}

/-- The simplices outside the subcomplex which are comparable to a simplex, other than it. -/
def discStar (D C : Finset (Finset α)) (s : Finset α) : Finset (Finset α) :=
  (simplices D).filter fun t => t ≠ s ∧ Comparable s t ∧ t ∉ C

/-- Comparable members are joined. -/
def IsComparableConnected (X : Finset (Finset α)) : Prop :=
  ∀ t ∈ X, ∀ r ∈ X,
    Relation.ReflTransGen (fun a b => a ∈ X ∧ b ∈ X ∧ Comparable a b) t r

/-- The set is nonempty, joined, and its chains count as given. -/
def HasLinkCount (X : Finset (Finset α)) (k : ℤ) : Prop :=
  X.Nonempty ∧ IsComparableConnected X ∧ chainEuler X = k

/-- Membership. -/
theorem mem_discStar {t : Finset α} :
    t ∈ discStar D C s ↔ t ∈ simplices D ∧ t ≠ s ∧ Comparable s t ∧ t ∉ C := by
  simp [discStar]

/-- With one member comparable to all, the chains cancel. -/
theorem hasLinkCount_cone {X : Finset (Finset α)} {x : Finset α} (hx : x ∈ X)
    (h : ∀ y ∈ X, Comparable x y) : HasLinkCount X 0 :=
  ⟨⟨x, hx⟩, fun t ht r hr => .trans (.single ⟨ht, hx, (h t ht).symm⟩) (.single ⟨hx, hr, h r hr⟩),
    chainEuler_eq_zero_of_forall hx h⟩

variable (hT : IsDisc D)
include hT

/-- An inner edge has one removed triangle above it beside its free one. -/
theorem discStar_edge (h : IsProperSubcomplex D C) {e : Finset α} (he : e ∈ C) (he2 : e.card = 2)
    (hb : e ∉ boundary D) (hσ : σ ∈ C) (hσ3 : σ.card = 3) (heσ : e ⊆ σ)
    (hfree : ∀ t ∈ C, e ⊆ t → t = e ∨ t = σ) : HasLinkCount (discStar D C e) 0 := by
  obtain ⟨-, q, hq, heq⟩ := mem_simplices.1 (h.subset he)
  have hee : e ∈ edges D := mem_edges.2 ⟨he2, q, hq, heq⟩
  have hd : (D.filter (e ⊆ ·)).card = 2 :=
    degree_eq_two hT.degree_le (mem_sdiff.2 ⟨hee, hb⟩)
  have hσD := h.mem_of_card_eq hT hσ hσ3
  obtain ⟨t', ht'⟩ := card_eq_one.1 (show ((D.filter (e ⊆ ·)).erase σ).card = 1 by
    rw [card_erase_of_mem (mem_filter.2 ⟨hσD, heσ⟩), hd])
  obtain ⟨ht'σ, ht'2⟩ := mem_erase.1 (ht' ▸ mem_singleton_self t')
  obtain ⟨ht'D, het'⟩ := mem_filter.1 ht'2
  have ht'C : t' ∉ C := fun hC => by
    rcases hfree t' hC het' with h' | h'
    · have h3 := hT.card_eq t' ht'D
      rw [h', he2] at h3
      omega
    · exact ht'σ h'
  refine hasLinkCount_cone (x := t') (mem_discStar.2 ⟨mem_simplices.2
    ⟨card_pos.1 (by rw [hT.card_eq t' ht'D]; norm_num), t', ht'D, subset_rfl⟩,
    fun h' => ht'C (h' ▸ he), .inl het', ht'C⟩) fun y hy => ?_
  obtain ⟨hyS, hye, hcomp, hyC⟩ := mem_discStar.1 hy
  obtain ⟨hyne, q', hq', hyq⟩ := mem_simplices.1 hyS
  rcases hcomp with hey | hye'
  · have hy3 : y.card = 3 := by
      have := card_lt_card (hey.ssubset_of_ne (Ne.symm hye))
      have := hT.card_eq q' hq' ▸ card_le_card hyq
      omega
    have hyD : y ∈ D := by rwa [eq_of_subset_of_card_le hyq (by rw [hy3, hT.card_eq q' hq'])]
    have : y ∈ (D.filter (e ⊆ ·)).erase σ :=
      mem_erase.2 ⟨fun h' => hyC (h' ▸ hσ), mem_filter.2 ⟨hyD, hey⟩⟩
    rw [ht', mem_singleton] at this
    exact .inl this.ge
  · exact absurd (h.downClosed e he y hye' hyne) hyC

omit hT in
/-- After the smaller of a free pair, the larger has a cone of removed simplices. -/
theorem discStar_second (h : IsProperSubcomplex D C) {τ : Finset α} (hτ : τ ∈ C) (hσ : σ ∈ C)
    (hτσ : τ ⊆ σ) (hne : τ ≠ σ) : HasLinkCount (discStar D (C.erase τ) σ) 0 := by
  refine hasLinkCount_cone (x := τ)
    (mem_discStar.2 ⟨h.subset hτ, hne, .inr hτσ, notMem_erase τ C⟩) fun y hy => ?_
  obtain ⟨hyS, hyσ, hcomp, hyC⟩ := mem_discStar.1 hy
  rcases hcomp with hσy | hyσ'
  · exact .inl (hτσ.trans hσy)
  · by_cases hyτ : y = τ
    · exact .inl hyτ.ge
    · exact absurd (mem_erase.2 ⟨hyτ, h.downClosed σ hσ y hyσ' (mem_simplices.1 hyS).1⟩) hyC

/-- The edges and triangles at a vertex. -/
theorem card_star_eq (a : α) :
    2 * ((edges D).filter (a ∈ ·)).card =
      2 * (D.filter (a ∈ ·)).card + ((boundary D).filter (a ∈ ·)).card ∧
      ∀ t ∈ D.filter (a ∈ ·), (((edges D).filter (a ∈ ·)).filter (· ⊆ t)).card = 2 := by
  set E := (edges D).filter (a ∈ ·)
  set T := D.filter (a ∈ ·)
  have h2 : ∀ t ∈ T, (E.filter (· ⊆ t)).card = 2 := fun t ht => by
    obtain ⟨htD, hat⟩ := mem_filter.1 ht
    rw [← card_pairs_at (hT.card_eq t htD) hat]
    congr 1
    ext e
    simp only [E, mem_filter, mem_powersetCard, mem_edges]
    exact ⟨fun ⟨⟨⟨h2, _⟩, hae⟩, het⟩ => ⟨⟨het, h2⟩, hae⟩,
      fun ⟨⟨het, h2⟩, hae⟩ => ⟨⟨⟨h2, t, htD, het⟩, hae⟩, het⟩⟩
  refine ⟨?_, h2⟩
  have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun e t : Finset α => e ⊆ t) (s := E) (t := T)
  rw [sum_congr rfl fun t ht => show (bipartiteBelow (fun e t : Finset α => e ⊆ t) E t).card = 2
    from h2 t ht, sum_const, smul_eq_mul] at hsum
  have hdeg : ∀ e ∈ E, (bipartiteAbove (fun e t : Finset α => e ⊆ t) T e).card +
      (if e ∈ boundary D then 1 else 0) = 2 := fun e he => by
    obtain ⟨heD, hae⟩ := mem_filter.1 he
    have : bipartiteAbove (fun e t : Finset α => e ⊆ t) T e = D.filter (e ⊆ ·) := by
      ext t
      simp only [bipartiteAbove, T, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 hae⟩, h.2⟩⟩
    rw [this]
    split_ifs with hb
    · rw [← degree, (mem_boundary.1 hb).2]
    · rw [← degree, degree_eq_two hT.degree_le (mem_sdiff.2 ⟨heD, hb⟩)]
  have h := sum_congr rfl hdeg
  rw [sum_add_distrib, hsum, sum_boole, sum_const, smul_eq_mul, Nat.cast_id,
    show E.filter (· ∈ boundary D) = (boundary D).filter (a ∈ ·) by
      ext e
      simp only [E, mem_filter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨boundary_subset_edges h.1, h.2⟩, h.1⟩⟩] at h
  omega

/-- The edges at a vertex, all or all but one, with the triangles there, are joined, and their
chains are counted. -/
theorem hasLinkCount_star {a : α} (ha : a ∈ vertices D) {E' : Finset (Finset α)}
    (hE' : E' = (edges D).filter (a ∈ ·) ∨
      ∃ e ∈ (edges D).filter (a ∈ ·), E' = ((edges D).filter (a ∈ ·)).erase e ∧
        (a ∈ vertices (boundary D) → e ∈ boundary D)) :
    HasLinkCount (E' ∪ D.filter (a ∈ ·))
      (if a ∈ vertices (boundary D) ∨ E' ≠ (edges D).filter (a ∈ ·) then 0 else 1) := by
  obtain ⟨hcount, hpair⟩ := card_star_eq hT a
  set E := (edges D).filter (a ∈ ·) with hE
  set T := D.filter (a ∈ ·) with hTdef
  have hsub : E' ⊆ E := by
    rcases hE' with rfl | ⟨e, -, rfl, -⟩
    exacts [subset_rfl, erase_subset _ _]
  have hEcard : ∀ e ∈ E, e.card = 2 := fun e he => (mem_edges.1 (mem_filter.1 he).1).1
  have hTcard : ∀ t ∈ T, t.card = 3 := fun t ht => hT.card_eq t (mem_filter.1 ht).1
  have hb : ((boundary D).filter (a ∈ ·)).card = if a ∈ vertices (boundary D) then 2 else 0 := by
    split_ifs with hab
    · exact (exists_coboundary_eq hT.card_eq hT.degree_le hT.connected
        (by rw [if_pos hT.boundary_nonempty]; exact hT.eulerChar_eq)).2 a hab
    · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun e he hae =>
        hab (mem_vertices.2 ⟨e, he, hae⟩))
  obtain ⟨t₀, ht₀, hat₀⟩ := mem_vertices.1 ha
  refine ⟨⟨t₀, mem_union_right _ (mem_filter.2 ⟨ht₀, hat₀⟩)⟩, ?_, ?_⟩
  -- the triangles are joined avoiding the edge left out
  · set R := fun p q => p ∈ E' ∪ T ∧ q ∈ E' ∪ T ∧ Comparable p q
    have hsymm : ∀ {p q}, Relation.ReflTransGen R p q → Relation.ReflTransGen R q p := fun h => by
      induction h with
      | refl => exact .refl
      | tail _ h' ih => exact Relation.ReflTransGen.head ⟨h'.2.1, h'.1, h'.2.2.symm⟩ ih
    have hvia : ∀ {e p q}, e ∈ E' → p ∈ T → q ∈ T → e ⊆ p → e ⊆ q →
        Relation.ReflTransGen R p q := fun {e p q} he hp hq hep heq =>
      .trans (.single ⟨mem_union_right _ hp, mem_union_left _ he, .inr hep⟩)
        (.single ⟨mem_union_left _ he, mem_union_right _ hq, .inl heq⟩)
    have hstep : ∀ p q, Adj D (a ∈ ·) p q → Relation.ReflTransGen R p q := by
      rintro p q ⟨hp, hq, e, he, hae, hep, heq⟩
      have hpT : p ∈ T := mem_filter.2 ⟨hp, hep hae⟩
      have hqT : q ∈ T := mem_filter.2 ⟨hq, heq hae⟩
      by_cases heE : e ∈ E'
      · exact hvia heE hpT hqT hep heq
      by_cases hpq : p = q
      · exact hpq ▸ .refl
      rcases hE' with rfl | ⟨σ, hσE, rfl, hσb⟩
      · exact absurd (mem_filter.2 ⟨he, hae⟩) heE
      obtain rfl : e = σ := by
        by_contra hne
        exact heE (mem_erase.2 ⟨hne, mem_filter.2 ⟨he, hae⟩⟩)
      have hpair2 : ({p, q} : Finset (Finset α)) = D.filter (e ⊆ ·) :=
        eq_of_subset_of_card_le (by simp [insert_subset_iff, hp, hq, hep, heq])
          ((hT.degree_le e he).trans (card_pair hpq).ge)
      have hab : a ∉ vertices (boundary D) := fun hab => by
        have h1 := (mem_boundary.1 (hσb hab)).2
        rw [degree, ← hpair2, card_pair hpq] at h1
        omega
      -- the number of incidences of the class of `p` is even
      classical
      by_contra hnot
      set X := T.filter fun t => Relation.ReflTransGen R p t
      have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun e t : Finset α => e ⊆ t) (s := E) (t := X)
      rw [sum_congr rfl fun t ht => show
        (bipartiteBelow (fun e t : Finset α => e ⊆ t) E t).card = 2 from
          hpair t (mem_filter.1 ht).1, sum_const, smul_eq_mul,
        ← add_sum_erase E _ hσE] at hsum
      have hone : (bipartiteAbove (fun e t : Finset α => e ⊆ t) X e).card = 1 := by
        refine card_eq_one.2 ⟨p, eq_singleton_iff_unique_mem.2
          ⟨(mem_bipartiteAbove _).2 ⟨mem_filter.2 ⟨hpT, .refl⟩, hep⟩, fun t ht => ?_⟩⟩
        obtain ⟨htX, het⟩ := (mem_bipartiteAbove _).1 ht
        obtain ⟨htT, hpt⟩ := mem_filter.1 htX
        have : t ∈ ({p, q} : Finset (Finset α)) :=
          hpair2 ▸ mem_filter.2 ⟨(mem_filter.1 htT).1, het⟩
        rw [mem_insert, mem_singleton] at this
        exact this.resolve_right fun h' => hnot (h' ▸ hpt)
      have heven : ∀ d ∈ E.erase e,
          2 ∣ (bipartiteAbove (fun e t : Finset α => e ⊆ t) X d).card := fun d hd => by
        by_cases hempty : bipartiteAbove (fun e t : Finset α => e ⊆ t) X d = ∅
        · simp [hempty]
        obtain ⟨t₁, ht₁⟩ := nonempty_of_ne_empty hempty
        obtain ⟨ht₁X, hdt₁⟩ := (mem_bipartiteAbove _).1 ht₁
        obtain ⟨hdD, had⟩ := mem_filter.1 (mem_of_mem_erase hd)
        have hall : bipartiteAbove (fun e t : Finset α => e ⊆ t) X d = D.filter (d ⊆ ·) := by
          ext t
          rw [mem_bipartiteAbove]
          refine ⟨fun h => mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 h.1).1).1, h.2⟩, fun ht => ?_⟩
          obtain ⟨htD, hdt⟩ := mem_filter.1 ht
          exact ⟨mem_filter.2 ⟨mem_filter.2 ⟨htD, hdt had⟩, (mem_filter.1 ht₁X).2.trans
            (hvia (e := d) hd (mem_filter.1 ht₁X).1 (mem_filter.2 ⟨htD, hdt had⟩) hdt₁ hdt)⟩, hdt⟩
        rw [hall, ← degree, degree_eq_two hT.degree_le
          (mem_interior_of_mem hdD had hab)]
      have := dvd_sum heven
      omega
    have htri : ∀ p ∈ T, Relation.ReflTransGen R t₀ p := fun p hp => by
      have := hT.star_connected a t₀ ht₀ hat₀ p (mem_filter.1 hp).1 (mem_filter.1 hp).2
      induction this with
      | refl => exact .refl
      | tail _ h' ih => exact (ih (mem_filter.2 ⟨h'.1, by
          obtain ⟨-, -, e, -, hae, hep, -⟩ := h'
          exact hep hae⟩)).trans (hstep _ _ h')
    have hall : ∀ p ∈ E' ∪ T, Relation.ReflTransGen R t₀ p := fun p hp => by
      rcases mem_union.1 hp with hpE | hpT
      · obtain ⟨heD, hap⟩ := mem_filter.1 (hsub hpE)
        obtain ⟨-, t, ht, hpt⟩ := mem_edges.1 heD
        exact (htri t (mem_filter.2 ⟨ht, hpt hap⟩)).tail
          ⟨mem_union_right _ (mem_filter.2 ⟨ht, hpt hap⟩), hp, .inr hpt⟩
      · exact htri p hpT
    exact fun p hp q hq => (hsymm (hall p hp)).trans (hall q hq)
  -- the count
  · have hdisj : Disjoint E' T := disjoint_left.2 fun e he he' => by
      have := hEcard e (hsub he)
      have := hTcard e he'
      omega
    have heq : ∀ (S : Finset (Finset α)) (n : ℕ), (∀ x ∈ S, x.card = n) →
        ∀ x ∈ S, ∀ y ∈ S, Comparable x y → x = y := fun S n hS x hx y hy hxy => by
      rcases hxy with h | h
      · exact eq_of_subset_of_card_le h (by rw [hS x hx, hS y hy])
      · exact (eq_of_subset_of_card_le h (by rw [hS x hx, hS y hy])).symm
    rw [chainEuler_union hdisj (heq E' 2 fun e he => hEcard e (hsub he)) (heq T 3 hTcard)]
    have hcomp : ∀ t ∈ T, E'.filter (Comparable t ·) = E'.filter (· ⊆ t) := fun t ht =>
      filter_congr fun e he => ⟨fun h => h.resolve_left fun h' => by
        have := card_le_card h'
        have := hEcard e (hsub he)
        have := hTcard t ht
        omega, Or.inr⟩
    rw [sum_congr rfl fun t ht => by rw [hcomp t ht]]
    rcases hE' with rfl | ⟨e, he, rfl, heb⟩
    · rw [sum_congr rfl fun t ht => by rw [hpair t ht], sum_const, nsmul_eq_mul]
      simp only [ne_eq, not_true_eq_false, or_false]
      rw [hb] at hcount
      split_ifs at hcount ⊢ <;> push_cast <;> omega
    · have hne : E.erase e ≠ E := fun h => notMem_erase e E (h.symm ▸ he)
      rw [if_pos (.inr hne)]
      have herase : ∀ t ∈ T, (((E.erase e).filter (· ⊆ t)).card : ℤ) =
          2 - if e ⊆ t then 1 else 0 := fun t ht => by
        rw [filter_erase]
        split_ifs with het
        · rw [card_erase_of_mem (mem_filter.2 ⟨he, het⟩), hpair t ht]
          rfl
        · rw [erase_eq_of_notMem fun h' : e ∈ E.filter (· ⊆ t) => het (mem_filter.1 h').2,
            hpair t ht]
          rfl
      obtain ⟨heD, hae⟩ := mem_filter.1 he
      have hdeg : (T.filter (e ⊆ ·)).card = degree D e := by
        refine congrArg card ?_
        ext t
        simp only [T, mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 hae⟩, h.2⟩⟩
      rw [sum_congr rfl herase, sum_sub_distrib, sum_boole, hdeg, card_erase_of_mem he, sum_const,
        nsmul_eq_mul]
      have hEpos := card_pos.2 ⟨e, he⟩
      rw [hb] at hcount
      by_cases hab : a ∈ vertices (boundary D)
      · rw [(mem_boundary.1 (heb hab)).2]
        rw [if_pos hab] at hcount
        push_cast [Nat.cast_sub hEpos]
        omega
      · rw [degree_eq_two hT.degree_le (mem_interior_of_mem heD hae hab)]
        rw [if_neg hab] at hcount
        push_cast [Nat.cast_sub hEpos]
        omega

/-- The simplices strictly above a vertex are its edges and triangles. -/
theorem mem_union_star {a : α} {t : Finset α} :
    t ∈ (edges D).filter (a ∈ ·) ∪ D.filter (a ∈ ·) ↔
      t ∈ simplices D ∧ t ≠ {a} ∧ a ∈ t := by
  simp only [mem_union, mem_filter]
  constructor
  · rintro (⟨h, ha⟩ | ⟨h, ha⟩)
    · obtain ⟨h2, q, hq, htq⟩ := mem_edges.1 h
      exact ⟨mem_simplices.2 ⟨⟨a, ha⟩, q, hq, htq⟩, fun he => by simp [he] at h2, ha⟩
    · exact ⟨mem_simplices.2 ⟨⟨a, ha⟩, t, h, subset_rfl⟩,
        fun he => by simpa [he] using hT.card_eq t h, ha⟩
  · rintro ⟨hS, hne, ha⟩
    obtain ⟨-, q, hq, htq⟩ := mem_simplices.1 hS
    have := hT.card_eq q hq ▸ card_le_card htq
    have := card_lt_card ((singleton_subset_iff.2 ha).ssubset_of_ne (Ne.symm hne))
    rw [card_singleton] at this
    by_cases h2 : t.card = 2
    · exact .inl ⟨mem_edges.2 ⟨h2, q, hq, htq⟩, ha⟩
    · exact .inr ⟨by rwa [eq_of_subset_of_card_le htq (by rw [hT.card_eq q hq]; omega)], ha⟩

/-- The two steps of a free pair. -/
theorem discStar_move (h : IsProperSubcomplex D C) {τ σ : Finset α} (hτ : τ ∈ C) (hσ : σ ∈ C)
    (hτσ : τ ⊆ σ) (hfree : ∀ t ∈ C, τ ⊆ t → t = τ ∨ t = σ)
    (hkind : (τ.card = 2 ∧ σ.card = 3 ∧ τ ∉ boundary D) ∨
      (τ.card = 1 ∧ σ.card = 2 ∧ (∀ a ∈ τ, a ∈ vertices (boundary D) → σ ∈ boundary D) ∧
        ∀ t ∈ C, t.card ≠ 3)) :
    HasLinkCount (discStar D C τ) 0 ∧ HasLinkCount (discStar D (C.erase τ) σ) 0 := by
  rcases hkind with ⟨h2, h3, hb⟩ | ⟨h1, h2, hrim, h3⟩
  · exact ⟨discStar_edge hT h hτ h2 hb hσ h3 hτσ hfree,
      discStar_second h hτ hσ hτσ (fun he => by rw [he] at h2; omega)⟩
  refine ⟨?_, discStar_second h hτ hσ hτσ (fun he => by rw [he] at h1; omega)⟩
  obtain ⟨a, rfl⟩ := card_eq_one.1 h1
  rw [singleton_subset_iff] at hτσ
  have haV : a ∈ vertices D := by
    obtain ⟨-, q, hq, haq⟩ := mem_simplices.1 (h.subset hτ)
    exact mem_vertices.2 ⟨q, hq, singleton_subset_iff.1 haq⟩
  obtain ⟨-, q, hq, hσq⟩ := mem_simplices.1 (h.subset hσ)
  have hσE : σ ∈ (edges D).filter (a ∈ ·) := mem_filter.2 ⟨mem_edges.2 ⟨h2, q, hq, hσq⟩, hτσ⟩
  have heq : discStar D C {a} =
      ((edges D).filter (a ∈ ·)).erase σ ∪ D.filter (a ∈ ·) := by
    ext t
    have key := mem_union_star hT (a := a) (t := t)
    rw [mem_discStar, mem_union, mem_erase]
    rw [mem_union] at key
    constructor
    · rintro ⟨hS, hne, hcomp, hC⟩
      have hat : a ∈ t := by
        rcases hcomp with h' | h'
        · exact singleton_subset_iff.1 h'
        · exact absurd ((subset_singleton_iff.1 h').resolve_left
            (mem_simplices.1 hS).1.ne_empty) hne
      exact (key.2 ⟨hS, hne, hat⟩).imp_left fun h' => ⟨fun he => hC (he ▸ hσ), h'⟩
    · intro ht
      obtain ⟨hS, hne, hat⟩ := key.1 (ht.imp_left And.right)
      refine ⟨hS, hne, .inl (singleton_subset_iff.2 hat), fun hC => ?_⟩
      rcases hfree t hC (singleton_subset_iff.2 hat) with h' | h'
      · exact hne h'
      · rcases ht with h'' | h''
        · exact h''.1 h'
        · exact h3 t hC (hT.card_eq t (mem_filter.1 h'').1)
  have hne : ((edges D).filter (a ∈ ·)).erase σ ≠ (edges D).filter (a ∈ ·) :=
    fun he => notMem_erase σ _ (he.symm ▸ hσE)
  have := hasLinkCount_star hT haV
    (.inr ⟨σ, hσE, rfl, hrim a (mem_singleton_self a)⟩)
  rwa [if_pos (.inr hne), ← heq] at this

/-- The last vertex. -/
theorem discStar_last {a : α} (ha : a ∈ vertices D) :
    HasLinkCount (discStar D {{a}} {a}) (if a ∈ vertices (boundary D) then 0 else 1) := by
  have heq : discStar D {{a}} {a} = (edges D).filter (a ∈ ·) ∪ D.filter (a ∈ ·) := by
    ext t
    rw [mem_discStar, mem_union_star hT, mem_singleton]
    refine ⟨fun ⟨hS, hne, hcomp, _⟩ => ⟨hS, hne, ?_⟩, fun ⟨hS, hne, hat⟩ =>
      ⟨hS, hne, .inl (singleton_subset_iff.2 hat), hne⟩⟩
    rcases hcomp with h' | h'
    · exact singleton_subset_iff.1 h'
    · exact absurd ((subset_singleton_iff.1 h').resolve_left (mem_simplices.1 hS).1.ne_empty) hne
  have := hasLinkCount_star hT ha (.inl rfl)
  simp only [ne_eq, not_true_eq_false, or_false] at this
  rwa [heq]

end Canon.TriangleSurface
