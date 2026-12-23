/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.PL.Staircase
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Carried
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarChoices
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarOrientation
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarValue

/-!
# A starring keeps a complex carried with its value

The union of the carriers of a simplex is that of the simplex from which it is cut off, so the
data of the ends pulled back to a starred complex come from those on the complex, one half of a
chosen segment being chosen.

## Main results

* `DefectTQFT.IsCarriedNet.starEdge`, `DefectTQFT.IsCarriedNet.exists_of_starEdge`: a carried
  complex with a value stays one along a starring, in both directions;
* `DefectTQFT.insert_faces_starEdge`: the faces of a starred complex as an exchange.
-/

universe u

open Finset Pachner

noncomputable section

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k] {W A B : StratifiedComplex (trivialRTLabel k) 0} {E : NetEnds k}
  {car : ℕ → Finset ℕ} {v : k} {p q w : ℕ}

/-- The segments `g'` on the starred complex agree with `g` on the complex: one half of the cut
segment stands for it. -/
def IsStarredChoice (p q w : ℕ) (g g' : Finset ℕ → Finset ℕ) : Prop :=
  ∀ ε, (∀ s : Finset ℕ, s.Nonempty → w ∉ s → s ≠ {p, q} → (g' ε = s ↔ g ε = s)) ∧
    (g' ε = {p, w} ∨ g' ε = {q, w} ↔ g ε = {p, q})

section Segments

variable (hpq : p ≠ q) (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces)
  (hcw : car w = car p ∪ car q)
include hpq hw he

include hcw

/-- The data of the ends pulled back along a starring. -/
theorem isStarred_pullback {g g' : Finset ℕ → Finset ℕ} (hg : IsStarredChoice p q w g g') :
    NetEnds.IsStarred A p q w (E.pullback A car g) (E.pullback (A.starEdge p q w) car g') where
  mem_faces s := by
    simp only [NetEnds.pullback, mem_filter, mem_faceFinset, biUnion_starParent hcw]
    exact ⟨fun h => ⟨h.1, (mem_faces_starEdge.1 h.1).2, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  point_eq _ _ := rfl
  number_eq _ s := by simp only [NetEnds.pullback, biUnion_starParent hcw]
  letter_eq σ s hs hws := by
    have hf := mem_faceFinset.1 (mem_filter.1 hs).1
    have hne : s ≠ {p, q} := fun h => (mem_faces_starEdge.1 hf).1 h.ge
    simp only [NetEnds.pullback, (hg _).1 s (nonempty_of_mem_faces hf) hws hne]
  letter_halves _ σ := by
    have hp : ({p, w} : Finset ℕ).biUnion car = ({p, q} : Finset ℕ).biUnion car := by
      simp [hcw]
    have hq : ({q, w} : Finset ℕ).biUnion car = ({p, q} : Finset ℕ).biUnion car := by
      simp [hcw, union_left_comm (car q)]
    have hne : ({p, w} : Finset ℕ) ≠ {q, w} := fun h => by
      have : p ∈ ({q, w} : Finset ℕ) := h ▸ mem_insert_self _ _
      simp [hpq, ne_new_left hw he] at this
    simp only [NetEnds.pullback, hp, hq]
    by_cases h : g (({p, q} : Finset ℕ).biUnion car) = {p, q}
    · rcases (hg _).2.2 h with h' | h'
      · exact .inl ⟨by rw [if_pos h', if_pos h],
          by rw [if_neg fun h'' => hne (h'.symm.trans h'')]⟩
      · exact .inr ⟨by rw [if_neg fun h'' => hne (h''.symm.trans h')],
          by rw [if_pos h', if_pos h]⟩
    · have h' := not_or.1 (mt (hg _).2.1 h)
      exact .inl ⟨by rw [if_neg h'.1, if_neg h], by rw [if_neg h'.2]⟩

/-- Segments on the starred complex from segments on the complex. -/
theorem exists_segments_starEdge {g : Finset ℕ → Finset ℕ} (hg : IsSegmentChoice E A car g) :
    ∃ g', IsSegmentChoice E (A.starEdge p q w) car g' ∧ IsStarredChoice p q w g g' := by
  classical
  refine ⟨fun ε => if g ε = {p, q} then {p, w}
    else if g ε = {p, w} ∨ g ε = {q, w} then ∅ else g ε, fun ε hε hc => ?_, fun ε => ?_⟩
  · obtain ⟨hf, hcard, hU⟩ := hg ε hε hc
    have hwf := notMem_of_mem_faces hw hf
    dsimp only
    by_cases h : g ε = {p, q}
    · rw [if_pos h]
      refine ⟨mem_faces_starEdge.2 ⟨fun h' => ?_, ?_⟩, card_pair (ne_new_left hw he), ?_⟩
      · have := h' (mem_insert_of_mem (mem_singleton_self q))
        simp [hpq.symm, ne_new_right hw he] at this
      · rw [show starParent p q w {p, w} = {p, q} by
          rw [starParent, if_pos (by simp)]
          ext a
          simp only [mem_union, mem_erase, mem_insert, mem_singleton]
          grind]
        exact he
      · rw [← hU, h]
        simp [hcw]
    · have h' : ¬(g ε = {p, w} ∨ g ε = {q, w}) := fun h' => hwf <| by
        rcases h' with h' | h' <;> simp [h']
      rw [if_neg h, if_neg h']
      refine ⟨mem_faces_starEdge.2 ⟨fun h'' => h ?_, (starParent_of_notMem hwf).symm ▸ hf⟩,
        hcard, hU⟩
      exact (eq_of_subset_of_card_le h'' (by rw [hcard, card_pair hpq])).symm
  · refine ⟨fun s hs hws hsne => ?_, ?_⟩
    · dsimp only
      have hp : ({p, w} : Finset ℕ) ≠ s := fun h => hws (h ▸ by simp)
      have hq : ({q, w} : Finset ℕ) ≠ s := fun h => hws (h ▸ by simp)
      split_ifs with h1 h2
      · exact iff_of_false hp (by rw [h1]; exact hsne.symm)
      · refine iff_of_false hs.ne_empty.symm ?_
        rcases h2 with h2 | h2 <;> rw [h2] <;> assumption
      · rfl
    · dsimp only
      split_ifs with h1 h2
      · exact iff_of_true (.inl rfl) h1
      · refine iff_of_false (fun h => ?_) h1
        rcases h with h | h <;> exact (insert_nonempty _ _).ne_empty h.symm
      · exact iff_of_false h2 h1

omit hw in
/-- Segments on a carried complex from segments on a starred complex. -/
theorem exists_segments_of_starEdge (hcar : W.IsCarried A car) {g' : Finset ℕ → Finset ℕ}
    (hg : IsSegmentChoice E (A.starEdge p q w) car g') :
    ∃ g, IsSegmentChoice E A car g ∧ IsStarredChoice p q w g g' := by
  classical
  refine ⟨fun ε => if g' ε = {p, w} ∨ g' ε = {q, w} then {p, q}
    else if g' ε = {p, q} then ∅ else g' ε, fun ε hε hc => ?_, fun ε => ?_⟩
  · obtain ⟨hf, hcard, hU⟩ := hg ε hε hc
    obtain ⟨hn, hfA⟩ := mem_faces_starEdge.1 hf
    have h1 := hcar.card_le_biUnion _ hfA
    rw [biUnion_starParent hcw, hU, hc] at h1
    dsimp only
    have h2 : g' ε ≠ {p, q} := fun h => hn h.ge
    by_cases h : g' ε = {p, w} ∨ g' ε = {q, w}
    · rw [if_pos h]
      refine ⟨he, card_pair hpq, ?_⟩
      rw [← hU]
      rcases h with h | h <;> rw [h] <;>
        simp [hcw, union_left_comm (car q)]
    · have hwf : w ∉ g' ε := fun hwg => by
        obtain ⟨y, hy, hye⟩ := exists_erase_eq_singleton hwg hcard
        have hy' : y ∈ ({p, q} : Finset ℕ) := by
          by_contra hy'
          rw [starParent, if_pos hwg, hye.2,
            card_union_of_disjoint (disjoint_singleton_left.2 hy'), card_singleton,
            card_pair hpq] at h1
          omega
        refine h ?_
        rw [hye.1, pair_comm w y]
        simp only [mem_insert, mem_singleton] at hy'
        rcases hy' with rfl | rfl
        exacts [.inl rfl, .inr rfl]
      rw [if_neg h, if_neg h2]
      exact ⟨starParent_of_notMem hwf ▸ hfA, hcard, hU⟩
  · refine ⟨fun s hs hws hsne => ?_, ?_⟩
    · dsimp only
      split_ifs with h1 h2
      · refine iff_of_false (fun h => hws ?_) hsne.symm
        rcases h1 with h1 | h1 <;> rw [← h, h1] <;> simp
      · exact iff_of_false (by rw [h2]; exact hsne.symm) hs.ne_empty.symm
      · rfl
    · dsimp only
      split_ifs with h1 h2
      · exact iff_of_true h1 rfl
      · exact iff_of_false h1 (insert_nonempty _ _).ne_empty.symm
      · exact iff_of_false h1 h2

omit hpq he hcw in
/-- The faces of a starred complex are those of the exchange of the edge for the new vertex. -/
theorem insert_faces_starEdge :
    insert ∅ (A.starEdge p q w).faces = exchange (insert ∅ A.faces) {p, q} {w} := by
  ext s
  rw [mem_exchange, Set.mem_insert_iff, mem_faces_starEdge]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  simp only [hs.ne_empty, false_or, Set.mem_insert_iff, sdiff_singleton_eq_erase,
    Finset.union_eq_empty, insert_ne_empty, false_and]
  refine and_congr_right fun _ => ?_
  by_cases hws : w ∈ s
  · rw [starParent, if_pos hws, Finset.union_comm]
    exact ⟨Or.inr, fun h => h.resolve_left fun h' => notMem_of_mem_faces hw h' hws⟩
  · rw [starParent_of_notMem hws, erase_eq_of_notMem hws]
    refine ⟨Or.inl, fun h => h.elim id fun h' => ?_⟩
    exact StratifiedComplex.mem_faces.2 (A.isSome_of_subset h' subset_union_right hs)

end Segments

theorem not_isTop_biUnion (hE : ∀ s ∈ E.faces, ¬ W.IsTop s) (s : Finset ℕ)
    (hs : s ∈ (E.pullback A car id).faces) : ¬ W.IsTop (s.biUnion car) :=
  hE _ (mem_filter.1 hs).2

/-- A starring keeps a complex carried with its value. -/
theorem IsCarriedNet.starEdge (hE : ∀ s ∈ E.faces, ¬ W.IsTop s) (hpq : p ≠ q)
    (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces) (hcw : car w = car p ∪ car q)
    (h : IsCarriedNet W E car v A) :
    IsCarriedNet W E car v (A.starEdge p q w) := by
  obtain ⟨g, hg⟩ := h.exists_segments
  obtain ⟨g₀, hg₀, hgg₀⟩ := exists_segments_starEdge hpq hw he hcw hg
  have hES := isStarred_pullback (E := E) hpq hw he hcw hgg₀
  obtain ⟨c, hc, hval⟩ := h.exists_value
  obtain ⟨c', hc', ha'⟩ :=
    GraphChoices.IsFitting.exists_starEdge (E := E.pullback A car g) h.hasFacets hpq hw he hES
      (show c.IsFitting (E.pullback A car g) from ⟨hc.isSymmetry, hc.anchor_mem, hc.turn_line,
        hc.turn_end, hc.turn_point⟩)
  refine ⟨h.isCarried.starEdge hcw, (isOrientedBy_starEdge_iff h.isCarried hpq hw he hcw
    h.hasFacets fun s hs => not_isTop_biUnion hE s hs).2 h.isOrientedBy,
    (hasFacets_starEdge_iff hw he hpq hES.mem_faces h.hasFacets.subset).2 h.hasFacets,
    ⟨g₀, hg₀⟩, c', ⟨hc'.isSymmetry, hc'.anchor_mem, hc'.turn_line, hc'.turn_end,
      hc'.turn_point⟩, fun a' haS g' hg' => ?_⟩
  obtain ⟨a, ha, hca⟩ := ha' a' haS
  obtain ⟨g₁, hg₁, hgg₁⟩ := exists_segments_of_starEdge hpq he hcw h.isCarried hg'
  rw [← hval a ha g₁ hg₁]
  exact GraphChoices.netValue_starEdge (E := E.pullback A car g₁) h.hasFacets hpq hw he
    (isStarred_pullback hpq hw he hcw hgg₁)
    ⟨hc.isSymmetry, ha, hc.turn_line, hc.turn_end, hc.turn_point⟩
    ⟨hc'.isSymmetry, haS, hc'.turn_line, hc'.turn_end, hc'.turn_point⟩ hca

/-- A complex whose starring is carried with a value is carried with it. -/
theorem IsCarriedNet.of_starEdge (hE : ∀ s ∈ E.faces, ¬ W.IsTop s) (hpq : p ≠ q)
    (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces) (hcw : car w = car p ∪ car q)
    (hcar : W.IsCarried A car) (h : IsCarriedNet W E car v (A.starEdge p q w)) :
    IsCarriedNet W E car v A := by
  obtain ⟨g', hg'⟩ := h.exists_segments
  obtain ⟨g₀, hg₀, hgg₀⟩ := exists_segments_of_starEdge hpq he hcw hcar hg'
  have hES := isStarred_pullback (E := E) hpq hw he hcw hgg₀
  have hfac : A.HasFacets ↑(E.pullback A car id).faces :=
    (hasFacets_starEdge_iff hw he hpq hES.mem_faces
      fun _ hs => mem_faceFinset.1 (mem_filter.1 hs).1).1 h.hasFacets
  obtain ⟨c', hc', hval⟩ := h.exists_value
  obtain ⟨c, hc, ha⟩ :=
    GraphChoices.IsFitting.exists_of_starEdge (E := E.pullback A car g₀) hfac hpq hw he hES
      (show c'.IsFitting (E.pullback (A.starEdge p q w) car g') from ⟨hc'.isSymmetry,
        hc'.anchor_mem, hc'.turn_line, hc'.turn_end, hc'.turn_point⟩)
  refine ⟨hcar, (isOrientedBy_starEdge_iff hcar hpq hw he hcw hfac
    fun s hs => not_isTop_biUnion hE s hs).1 h.isOrientedBy, hfac,
    ⟨g₀, hg₀⟩, c, ⟨hc.isSymmetry, hc.anchor_mem, hc.turn_line, hc.turn_end, hc.turn_point⟩,
    fun a haA g hg => ?_⟩
  obtain ⟨a', haS, hca⟩ := ha a haA
  obtain ⟨g₁, hg₁, hgg₁⟩ := exists_segments_starEdge hpq hw he hcw hg
  rw [← hval a' haS g₁ hg₁]
  exact (GraphChoices.netValue_starEdge (E := E.pullback A car g)
    (c := (c.1, c.2.1, a, c.2.2.2)) (c' := (c'.1, c'.2.1, a', c'.2.2.2)) hfac hpq hw he
    (isStarred_pullback hpq hw he hcw hgg₁)
    ⟨hc.isSymmetry, haA, hc.turn_line, hc.turn_end, hc.turn_point⟩
    ⟨hc'.isSymmetry, haS, hc'.turn_line, hc'.turn_end, hc'.turn_point⟩ hca).symm

/-- A carried complex that is a starred one comes from a carried complex with its value. -/
theorem IsCarriedNet.exists_of_starEdge (hE : ∀ s ∈ E.faces, ¬ W.IsTop s) {S : Set (Finset ℕ)}
    (hS : IsFiniteComplex S) (hpq : p ≠ q) (hw : ∀ t ∈ S, w ∉ t) (he : {p, q} ∈ S)
    (hcw : car w = car p ∪ car q) (hfaces : insert ∅ B.faces = exchange S {p, q} {w})
    (h : IsCarriedNet W E car v B) :
    ∃ A : StratifiedComplex (trivialRTLabel k) 0,
      insert ∅ A.faces = S ∧ IsCarriedNet W E car v A := by
  classical
  have hqw : q ≠ w := fun h' => hw _ he (h' ▸ mem_insert_of_mem (mem_singleton_self q))
  have hchild : ∀ s ∈ S, s.Nonempty →
      (W.label (s.biUnion car)).isSome ∧ s.card ≤ (s.biUnion car).card := by
    intro s hs hne
    obtain ⟨hpar, hn, hcard⟩ := starChild_spec (p := p) hqw (hw s hs)
    have hmem : starChild p q w s ∈ B.faces := by
      refine Set.mem_of_mem_insert_of_ne (a := ∅) ?_ ?_
      · rw [hfaces, mem_exchange]
        refine ⟨hn, ?_⟩
        by_cases hsub : {p, q} ⊆ s
        · refine .inr ?_
          rwa [sdiff_singleton_eq_erase, Finset.union_comm, ← show
            starParent p q w (starChild p q w s) = (starChild p q w s).erase w ∪ {p, q} by
              rw [starParent, if_pos (by rw [starChild, if_pos hsub]; exact mem_insert_self _ _)],
            hpar]
        · rw [starChild_of_not_subset hsub]
          exact .inl hs
      · exact fun h0 => hne.ne_empty (card_eq_zero.1 (hcard ▸ card_eq_zero.2 h0))
    have hU : (starChild p q w s).biUnion car = s.biUnion car := by
      rw [← biUnion_starParent hcw (starChild p q w s), hpar]
    rw [← hcard, ← hU]
    exact ⟨h.isCarried.biUnion_mem _ hmem, h.isCarried.card_le_biUnion _ hmem⟩
  let A₀ : StratifiedComplex (trivialRTLabel k) 0 :=
    { label := fun s => if s ∈ S ∧ s.Nonempty then W.label (s.biUnion car) else none
      label_empty := if_neg fun h' => Finset.not_nonempty_empty h'.2
      finite_faces := by
        obtain ⟨U, hU⟩ := hS.bounded
        refine U.powerset.finite_toSet.subset fun s hs => mem_powerset.2 ?_
        by_cases h' : s ∈ S ∧ s.Nonempty
        · exact hU s h'.1
        · simp [h'] at hs
      isSome_of_subset := fun s t hs hts ht => by
        by_cases h' : s ∈ S ∧ s.Nonempty
        · have hts' := hS.mem_of_subset h'.1 hts
          rw [if_pos ⟨hts', ht⟩]
          exact (hchild t hts' ht).1
        · simp [h'] at hs
      card_le := fun s x hx => by
        by_cases h' : s ∈ S ∧ s.Nonempty
        · rw [if_pos h'] at hx
          exact (Nat.add_le_add_right (hchild s h'.1 h'.2).2 0).trans (W.card_le hx)
        · simp [h'] at hx
      orient := fun _ => 1
      orient_eq_one := fun _ _ => rfl }
  have hA₀ : ∀ {s}, s ∈ A₀.faces ↔ s ∈ S ∧ s.Nonempty := fun {s} => by
    rw [StratifiedComplex.mem_faces]
    change (if _ then _ else none : Option _).isSome ↔ _
    refine ⟨fun h' => by_contra fun hn => by simp [hn] at h', fun h' => ?_⟩
    rw [if_pos h']
    exact (hchild s h'.1 h'.2).1
  have hins : insert ∅ A₀.faces = S := by
    ext s
    rw [Set.mem_insert_iff, hA₀]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [hS.empty_mem]
    · simp [hs, hs.ne_empty]
  have hwA : w ∉ A₀.vertices := fun h' => hw _ (hA₀.1 h').1 (mem_singleton_self w)
  have heA : {p, q} ∈ A₀.faces := hA₀.2 ⟨he, insert_nonempty _ _⟩
  have hne0 : ∀ {K : StratifiedComplex (trivialRTLabel k) 0}, ∅ ∉ K.faces := fun {K} h' =>
    Finset.not_nonempty_empty (nonempty_of_mem_faces h')
  have hfac : B.faces = (A₀.starEdge p q w).faces := by
    rw [← Set.insert_sdiff_self_of_notMem (hne0 (K := B)), hfaces, ← hins,
      ← insert_faces_starEdge hwA, Set.insert_sdiff_self_of_notMem hne0]
  have hlab : B.label = (A₀.starEdge p q w).label := funext fun s => by
    by_cases hs : s ∈ (A₀.starEdge p q w).faces
    · rw [h.isCarried.label_eq s (hfac ▸ hs), label_starEdge_eq (mem_faces_starEdge.1 hs).1]
      change _ = if _ then _ else none
      rw [if_pos (hA₀.1 (mem_faces_starEdge.1 hs).2), biUnion_starParent hcw]
    · rw [Option.not_isSome_iff_eq_none.1 (mt StratifiedComplex.mem_faces.2 hs),
        Option.not_isSome_iff_eq_none.1 (mt StratifiedComplex.mem_faces.2 (hfac ▸ hs))]
  have hES : ∀ s, s ∈ (↑(E.pullback B car id).faces : Set (Finset ℕ)) ↔
      s ∈ (A₀.starEdge p q w).faces ∧
        starParent p q w s ∈ (↑(E.pullback A₀ car id).faces : Set (Finset ℕ)) := fun s => by
    simp only [mem_coe, NetEnds.pullback, mem_filter, mem_faceFinset, hfac,
      biUnion_starParent hcw]
    exact ⟨fun h' => ⟨h'.1, (mem_faces_starEdge.1 h'.1).2, h'.2⟩, fun h' => ⟨h'.1, h'.2.2⟩⟩
  obtain ⟨A, hA, hAB⟩ :=
    StratifiedComplex.exists_starEdge_eq hwA heA hpq hES h.hasFacets hlab
  have hfA : A.faces = A₀.faces := Set.ext fun s => by
    rw [StratifiedComplex.mem_faces, hA, StratifiedComplex.mem_faces]
  have hcarA : W.IsCarried A car := by
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩ <;>
      obtain ⟨h1, h2⟩ := hA₀.1 (hfA ▸ hs)
    · exact (hchild s h1 h2).1
    · rw [hA]
      exact if_pos ⟨h1, h2⟩
    · exact (hchild s h1 h2).2
  refine ⟨A, hfA.symm ▸ hins, IsCarriedNet.of_starEdge hE hpq
    (fun h' => hwA (by simpa only [vertices, hfA] using h')) (hfA ▸ heA) hcw hcarA ?_⟩
  rw [hAB]
  exact h

end DefectTQFT
