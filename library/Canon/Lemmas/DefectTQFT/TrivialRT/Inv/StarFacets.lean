/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Facets
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Signs

/-!
# Facets along the starring of an edge

Starring an edge keeps the property of having the facets of a manifold with given ends, in both
directions, and a starred complex with this property determines coherent orientations of the
complex from which it comes.

## Main results

* `DefectTQFT.StratifiedComplex.hasFacets_starEdge_iff`;
* `DefectTQFT.StratifiedComplex.exists_starEdge_eq`.
-/

open Finset

noncomputable section

namespace DefectTQFT.StratifiedComplex

universe u

variable {n : ℕ} {L : Fin (n + 1) → Type u} {A : StratifiedComplex L 0} {p q w : ℕ}
  {E E' : Set (Finset ℕ)}

/-- The piece at the first end that is cut off from a simplex. -/
def starChild (p q w : ℕ) (s : Finset ℕ) : Finset ℕ :=
  if {p, q} ⊆ s then insert w (s.erase q) else s

theorem starChild_of_not_subset {s : Finset ℕ} (h : ¬ {p, q} ⊆ s) : starChild p q w s = s :=
  if_neg h

theorem starChild_spec (hqw : q ≠ w) {s : Finset ℕ} (hs : w ∉ s) :
    starParent p q w (starChild p q w s) = s ∧ ¬ {p, q} ⊆ starChild p q w s ∧
      (starChild p q w s).card = s.card := by
  unfold starChild
  split_ifs with h
  · rw [insert_subset_iff, singleton_subset_iff] at h
    refine ⟨?_, fun h' => ?_, ?_⟩
    · ext a
      simp only [starParent, mem_insert_self, if_true, mem_union, mem_erase, mem_insert,
        mem_singleton]
      grind
    · simpa [hqw] using h' (mem_insert_of_mem (mem_singleton_self q))
    · rw [card_insert_of_notMem fun h' => hs (mem_of_mem_erase h'), card_erase_add_one h.2]
  · exact ⟨starParent_of_notMem hs, h, rfl⟩

theorem label_starEdge_eq {s : Finset ℕ} (hs : ¬ {p, q} ⊆ s) :
    (A.starEdge p q w).label s = A.label (starParent p q w s) := by
  rw [label_starEdge, starLabel, if_neg hs]

theorem not_pair_subset_singleton (hpq : p ≠ q) (v : ℕ) : ¬ ({p, q} : Finset ℕ) ⊆ {v} :=
  fun h => hpq ((mem_singleton.1 (h (by simp))).trans (mem_singleton.1 (h (by simp))).symm)

/-- The label of an old vertex is kept. -/
theorem label_starEdge_singleton (hpq : p ≠ q) {v : ℕ} (hv : v ≠ w) :
    (A.starEdge p q w).label {v} = A.label {v} := by
  rw [label_starEdge_eq (not_pair_subset_singleton hpq v),
    starParent_of_notMem (by simpa using hv.symm)]

theorem label_starChild (hqw : q ≠ w) {s : Finset ℕ} (hs : w ∉ s) :
    (A.starEdge p q w).label (starChild p q w s) = A.label s := by
  obtain ⟨h1, h2, -⟩ := starChild_spec hqw hs
  rw [label_starEdge_eq h2, h1]

variable (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces)
include hw he

theorem ne_new_left : p ≠ w := fun h => hw (h ▸ mem_vertices_of_mem he (by simp))

theorem ne_new_right : q ≠ w := fun h => hw (h ▸ mem_vertices_of_mem he (by simp))

variable (hpq : p ≠ q)
include hpq

omit hpq in
theorem starChild_mem_faces {s : Finset ℕ} (hs : s ∈ A.faces) :
    starChild p q w s ∈ (A.starEdge p q w).faces := by
  rw [mem_faces, label_starChild (ne_new_right hw he) fun h =>
    hw (mem_vertices_of_mem hs h)]
  exact hs

omit hpq in
/-- The piece at the first end of a face lies in some piece of each simplex with that face. -/
theorem exists_children {s t : Finset ℕ} (hs : s ∈ A.faces) (hts : t ⊆ s) :
    ∃ s', starChild p q w t ⊆ s' ∧ starParent p q w s' = s ∧
      ¬ {p, q} ⊆ s' ∧ s'.card = s.card := by
  have hws : w ∉ s := fun h => hw (mem_vertices_of_mem hs h)
  have hwt : w ∉ t := fun h => hws (hts h)
  have hqw := ne_new_right hw he
  have hpw := ne_new_left hw he
  by_cases h : {p, q} ⊆ s ∧ q ∈ t ∧ p ∉ t
  · obtain ⟨hsub, hq, hp⟩ := h
    rw [insert_subset_iff, singleton_subset_iff] at hsub
    refine ⟨insert w (s.erase p), ?_, ?_, ?_, ?_⟩
    · rw [starChild_of_not_subset fun h' => hp (h' (mem_insert_self p {q}))]
      exact fun a ha => mem_insert_of_mem (mem_erase.2 ⟨fun h => hp (h ▸ ha), hts ha⟩)
    · ext a
      simp only [starParent, mem_insert_self, if_true, mem_union, mem_erase, mem_insert,
        mem_singleton]
      grind
    · intro h'
      simpa [hpw] using h' (mem_insert_self p {q})
    · rw [card_insert_of_notMem fun h' => hws (mem_of_mem_erase h'), card_erase_add_one hsub.1]
  · obtain ⟨hs1, hs2, hs3⟩ := starChild_spec hqw hws
    refine ⟨_, ?_, hs1, hs2, hs3⟩
    unfold starChild
    split_ifs with h1 h2 h2
    · exact insert_subset_insert w (erase_subset_erase q hts)
    · exact absurd (h1.trans hts) h2
    · intro a ha
      refine mem_insert_of_mem (mem_erase.2 ⟨fun haq => h ⟨h2, haq ▸ ha, fun hp => h1 ?_⟩, hts ha⟩)
      exact insert_subset hp (singleton_subset_iff.2 (haq ▸ ha))
    · exact hts

omit hpq in
theorem frontier_starEdge_iff : (A.starEdge p q w).Frontier ↔ A.Frontier := by
  refine ⟨fun h s t x y hs hts ht => ?_, fun h s t x y hs hts ht => ?_⟩
  · have hsA : s ∈ A.faces := mem_faces.2 (Option.isSome_iff_exists.2 ⟨x, hs⟩)
    obtain ⟨s', hts', hs', hn, -⟩ := exists_children hw he hsA hts
    obtain ⟨ht', -, -⟩ := starChild_spec (p := p) (ne_new_right hw he)
      fun h' => hw (mem_vertices_of_mem hsA (hts h'))
    exact h (s := s') (t := starChild p q w t) (by rw [label_starEdge_eq hn, hs', hs]) hts'
      (by rw [label_starEdge_eq fun h' => hn (h'.trans hts'), ht', ht])
  · rw [label_starEdge, starLabel] at hs ht
    split_ifs at hs ht
    exact h hs (starParent_mono hts) ht

/-- The cofaces of a simplex of the starred complex that is a piece of a simplex with as many
vertices, and their signs. -/
theorem exists_coface_map {f : Finset ℕ} (hf : f ∈ (A.starEdge p q w).faces) {x : Σ i, L i}
    (hx : A.label (starParent p q w f) = some x) (hfc : f.card = x.1)
    (hc : (starParent p q w f).card = f.card) :
    ∃ φ : ℕ → ℕ, (∀ a a', A.IsCoface (starParent p q w f) a →
        A.IsCoface (starParent p q w f) a' → φ a = φ a' → a = a') ∧
      (∀ a, A.IsCoface (starParent p q w f) a → (A.starEdge p q w).IsCoface f (φ a)) ∧
      (∀ b, (A.starEdge p q w).IsCoface f b → ∃ a, A.IsCoface (starParent p q w f) a ∧ φ a = b) ∧
      ∃ ε : ℤˣ, ∀ a, A.IsCoface (starParent p q w f) a →
        (A.starEdge p q w).cofaceSign f (φ a) = ε * A.cofaceSign (starParent p q w f) a := by
  obtain ⟨hnot, hF⟩ := mem_faces_starEdge.1 hf
  have hqw := ne_new_right hw he
  have hpw := ne_new_left hw he
  have hwF : w ∉ starParent p q w f := fun h => hw (mem_vertices_of_mem hF h)
  have hBf : (A.starEdge p q w).label f = some x := by rw [label_starEdge_eq hnot, hx]
  have htop : ∀ b, (A.starEdge p q w).IsCoface f b →
      (A.starEdge p q w).IsTop (f.sort (· ≤ ·) ++ [b]).toFinset := fun b hb => by
    rw [List.toFinset_append, sort_toFinset,
      show f ∪ [b].toFinset = insert b f by ext; simp]
    exact ⟨x, hb.2.trans hBf, by rw [card_insert_of_notMem hb.1, hfc]⟩
  have hnd : ∀ b, b ∉ f → (f.sort (· ≤ ·) ++ [b]).Nodup := fun b hb =>
    (sort_nodup f _).append (List.nodup_singleton b) (by simpa using hb)
  by_cases hwf : w ∈ f
  swap
  · rw [starParent_of_notMem hwf] at hx hc ⊢
    set φ : ℕ → ℕ := fun a => if {p, q} ⊆ insert a f then w else a with hφ
    have hone : ∀ a, a ∉ f → {p, q} ⊆ insert a f →
        (a = p ∧ q ∈ f) ∨ (a = q ∧ p ∈ f) := by
      intro a _ h
      simp only [insert_subset_iff, singleton_subset_iff, mem_insert] at h hnot
      grind
    have hwd : ∀ a, A.IsCoface f a → a ≠ w := fun a ha h => hw <| h ▸ mem_vertices_of_mem
      (s := insert a f) (mem_faces.2 (by rw [ha.2, hx]; rfl)) (mem_insert_self a f)
    have hcof : ∀ a, A.IsCoface f a → (A.starEdge p q w).IsCoface f (φ a) := by
      intro a ha
      simp only [φ]
      split_ifs with h
      · refine ⟨hwf, ?_⟩
        rw [hBf, label_starEdge_eq, ← hx, ← ha.2]
        · congr 1
          simp only [starParent, mem_insert_self, if_true, erase_insert hwf]
          rcases hone a ha.1 h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
            (ext c; simp only [mem_union, mem_insert, mem_singleton]; grind)
        · intro h'
          simp only [insert_subset_iff, singleton_subset_iff, mem_insert] at h' hnot
          grind
      · refine ⟨ha.1, ?_⟩
        rw [hBf, label_starEdge_eq h, starParent_of_notMem (by simp [hwf, (hwd a ha).symm]),
          ha.2, hx]
    refine ⟨φ, fun a a' ha ha' h => ?_, hcof, fun b hb => ?_, 1, fun a ha => ?_⟩
    · simp only [φ] at h
      split_ifs at h with h1 h2 h2
      · simp only [insert_subset_iff, singleton_subset_iff] at hnot
        rcases hone a ha.1 h1 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩ <;>
          rcases hone a' ha'.1 h2 with ⟨rfl, h4⟩ | ⟨rfl, h4⟩
        exacts [rfl, absurd ⟨h4, h3⟩ hnot, absurd ⟨h3, h4⟩ hnot, rfl]
      · exact absurd h.symm (hwd a' ha')
      · exact absurd h (hwd a ha)
      · exact h
    · obtain ⟨hbf, hbl⟩ := hb
      rw [hBf] at hbl
      have hnb : ¬ {p, q} ⊆ insert b f := fun h' => by
        rw [label_starEdge, starLabel, if_pos h'] at hbl
        exact absurd hbl (by simp)
      rw [label_starEdge_eq hnb] at hbl
      by_cases hbw : b = w
      · subst hbw
        simp only [starParent, mem_insert_self, if_true, erase_insert hwf] at hbl
        have hlt : f.card < (f ∪ {p, q}).card :=
          card_lt_card ⟨subset_union_left, fun h' => hnot (subset_union_right.trans h')⟩
        have hle := A.card_le hbl
        by_cases hp : p ∈ f
        · have hq : q ∉ f := fun h' => hnot (by simp [insert_subset_iff, hp, h'])
          refine ⟨q, ⟨hq, ?_⟩, if_pos (by simp [insert_subset_iff, hp])⟩
          rw [hx, ← hbl]
          congr 1
          ext c
          simp only [mem_union, mem_insert, mem_singleton]
          grind
        · refine ⟨p, ⟨hp, ?_⟩, if_pos ?_⟩
          · rw [hx, ← hbl]
            congr 1
            refine eq_of_subset_of_card_le (insert_subset (by simp) subset_union_left) ?_
            rw [card_insert_of_notMem hp]
            omega
          · have hq : q ∈ f := by
              by_contra hq
              have h2 : f.card + 2 ≤ (f ∪ {p, q}).card := by
                rw [card_union_of_disjoint (by simp [hp, hq]), card_pair hpq]
              omega
            simp [insert_subset_iff, hq]
      · rw [starParent_of_notMem (by simp [hwf, Ne.symm hbw])] at hbl
        exact ⟨b, ⟨hbf, by rw [hbl, hx]⟩, if_neg hnb⟩
    · rw [one_mul, cofaceSign, cofaceSign]
      have ht := htop _ (hcof a ha)
      simp only [φ] at ht ⊢
      have hfix : ∀ c : ℕ, (f.sort (· ≤ ·)).map (Function.update id w c) = f.sort (· ≤ ·) :=
        fun c => (List.map_congr_left fun y hy => Function.update_of_ne
          (fun h : y = w => hwf (h ▸ (mem_sort _).1 hy)) c id).trans (List.map_id _)
      split_ifs at ht ⊢ with h
      · rcases hone a ha.1 h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
        · rw [natSign_starEdge_right (hnd w hwf) ht (by simp) (by simp [h']) hqw, List.map_append,
            hfix]
          simp
        · rw [natSign_starEdge_left (hnd w hwf) ht (by simp) (by simp [h']) hpw, List.map_append,
            hfix]
          simp
      · exact natSign_starEdge_of_notMem ht (by simp [hwf, (hwd a ha).symm])
  · have hpar : starParent p q w f = f.erase w ∪ {p, q} := if_pos hwf
    set F := starParent p q w f with hFdef
    obtain ⟨a, b, hcase, ha, hb⟩ :
        ∃ a b, ((a = p ∧ b = q) ∨ (a = q ∧ b = p)) ∧ a ∈ f ∧ b ∉ f := by
      by_cases hp : p ∈ f
      · exact ⟨p, q, .inl ⟨rfl, rfl⟩, hp, fun hq => hnot (by simp [insert_subset_iff, hp, hq])⟩
      by_cases hq : q ∈ f
      · exact ⟨q, p, .inr ⟨rfl, rfl⟩, hq, hp⟩
      exfalso
      rw [hpar, card_union_of_disjoint (by simp [hp, hq]), card_pair hpq] at hc
      have := card_erase_add_one hwf
      omega
    have hab : ({a, b} : Finset ℕ) = {p, q} := by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, pair_comm _ _]
    have haw : a ≠ w := by rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
    have hinto : ∀ d, d ∉ F → d ≠ w → d ∉ f ∧
        starParent p q w (insert d f) = insert d F ∧ ¬ {p, q} ⊆ insert d f := by
      intro d hd hdw
      refine ⟨fun h' => hd (hpar ▸ mem_union_left _ (mem_erase.2 ⟨hdw, h'⟩)), ?_, fun h' => ?_⟩
      · simp only [starParent, mem_insert, hwf, or_true, if_true, hpar,
          erase_insert_of_ne hdw, insert_union]
      · rw [← hab] at h'
        rcases mem_insert.1 (h' (show b ∈ ({a, b} : Finset ℕ) by simp)) with rfl | h''
        exacts [hd (hpar ▸ mem_union_right _ (by simp [← hab])), hb h'']
    have hdw : ∀ d, A.IsCoface F d → d ≠ w := fun d hd h => hw <| h ▸ mem_vertices_of_mem
      (s := insert d F) (mem_faces.2 (by rw [hd.2, hx]; rfl)) (mem_insert_self d F)
    have hcof : ∀ d, A.IsCoface F d → (A.starEdge p q w).IsCoface f d := fun d hd => by
      obtain ⟨h1, h2, h3⟩ := hinto d hd.1 (hdw d hd)
      exact ⟨h1, by rw [hBf, label_starEdge_eq h3, h2, hd.2, hx]⟩
    refine ⟨id, fun d d' _ _ h => h, hcof, fun d hd => ?_,
      (-1) ^ inversions ((f.sort (· ≤ ·)).map (Function.update id w b)), fun d hd => ?_⟩
    · obtain ⟨hdf, hdl⟩ := hd
      have hnd' : ¬ {p, q} ⊆ insert d f := fun h' => by
        rw [hBf, label_starEdge, starLabel, if_pos h'] at hdl
        exact absurd hdl (by simp)
      have hdw' : d ≠ w := fun h => hdf (h ▸ hwf)
      have hdF : d ∉ F := fun h' => by
        rw [hpar, ← hab] at h'
        rcases mem_union.1 h' with h' | h'
        · exact hdf (mem_of_mem_erase h')
        rcases mem_insert.1 h' with rfl | h'
        · exact hdf ha
        · rw [mem_singleton.1 h', ← hab] at hnd'
          exact hnd' (insert_subset (mem_insert_of_mem ha) (by simp))
      refine ⟨d, ⟨hdF, ?_⟩, rfl⟩
      rw [hBf, label_starEdge_eq hnd', (hinto d hdF hdw').2.1] at hdl
      rw [hdl, hx]
    · have hd' := hcof d hd
      have hd'w := hdw d hd
      have hnl := hnd d hd'.1
      have key : natSign (A.starEdge p q w).orient (f.sort (· ≤ ·) ++ [d]) =
          natSign A.orient ((f.sort (· ≤ ·) ++ [d]).map (Function.update id w b)) := by
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact natSign_starEdge_left hnl (htop d hd') (by simp [hwf]) (by simp [ha]) haw
        · exact natSign_starEdge_right hnl (htop d hd') (by simp [hwf]) (by simp [ha]) haw
      have hm : ((f.sort (· ≤ ·)).map (Function.update id w b)).toFinset = F := by
        ext c
        rw [List.mem_toFinset, List.mem_map, hpar, ← hab]
        simp only [mem_sort, mem_union, mem_erase, mem_insert, mem_singleton, Function.update_apply,
          id_eq]
        constructor
        · rintro ⟨y, hy, rfl⟩
          split_ifs with h
          exacts [.inr (.inr rfl), .inl ⟨h, hy⟩]
        · rintro (⟨h1, h2⟩ | rfl | rfl)
          exacts [⟨c, h2, if_neg h1⟩, ⟨c, ha, if_neg haw⟩, ⟨w, hwf, if_pos rfl⟩]
      have hinj : ((f.sort (· ≤ ·)).map (Function.update id w b)).Nodup :=
        (sort_nodup f _).map_on fun y hy z hz h => by
          simp only [mem_sort, Function.update_apply, id_eq] at hy hz h
          grind
      rw [id_eq, cofaceSign, cofaceSign, key, List.map_append, List.map_singleton,
        Function.update_of_ne hd'w, id_eq, natSign_append _ hinj (List.nodup_singleton d), hm,
        show inversions [d] = 0 from rfl, pow_zero, mul_one]
      simp

/-- A new simplex across a cut one has the two pieces as cofaces, with opposite signs. -/
theorem cofaces_of_card_lt {f : Finset ℕ} (hf : f ∈ (A.starEdge p q w).faces) {x : Σ i, L i}
    (hx : A.label (starParent p q w f) = some x) (hfc : f.card = x.1)
    (hc : f.card < (starParent p q w f).card) :
    (starParent p q w f).card = x.1 + 1 ∧
      (∀ b, (A.starEdge p q w).IsCoface f b ↔ b = p ∨ b = q) ∧
      (A.starEdge p q w).cofaceSign f q = -(A.starEdge p q w).cofaceSign f p := by
  obtain ⟨hnot, -⟩ := mem_faces_starEdge.1 hf
  have hqw := ne_new_right hw he
  have hpw := ne_new_left hw he
  have hle := A.card_le hx
  have hwf : w ∈ f := by
    by_contra h
    rw [starParent_of_notMem h] at hc
    exact lt_irrefl _ hc
  have hpar : starParent p q w f = f.erase w ∪ {p, q} := if_pos hwf
  have hFc : (starParent p q w f).card = x.1 + 1 := by omega
  have hout : p ∉ f ∧ q ∉ f := by
    have hcard := card_erase_add_one hwf
    constructor <;> intro h <;>
    · have hle' : (f.erase w ∪ {p, q}).card ≤ f.card := by
        rw [← hcard]
        refine (card_le_card (t := insert (if p ∈ f then q else p) (f.erase w)) ?_).trans
          (card_insert_le _ _)
        intro c
        simp only [mem_union, mem_erase, mem_insert, mem_singleton]
        grind
      rw [← hpar] at hle'
      omega
  have hBf : (A.starEdge p q w).label f = some x := by rw [label_starEdge_eq hnot, hx]
  have hlab : ∀ a, (a = p ∨ a = q) → (A.starEdge p q w).IsCoface f a := by
    intro a ha
    refine ⟨by rcases ha with rfl | rfl <;> tauto, ?_⟩
    have hn : ¬ {p, q} ⊆ insert a f := fun h => by
      simp only [insert_subset_iff, singleton_subset_iff, mem_insert] at h
      grind
    rw [hBf, label_starEdge_eq hn, ← hx]
    congr 1
    simp only [starParent, mem_insert, hwf, or_true, if_true]
    ext c
    simp only [mem_union, mem_erase, mem_insert, mem_singleton]
    grind
  refine ⟨hFc, fun b => ⟨fun hb => ?_, hlab b⟩, ?_⟩
  · by_contra hb'
    obtain ⟨hbf, hbl⟩ := hb
    rw [hBf] at hbl
    have hnb : ¬ {p, q} ⊆ insert b f := fun h => by
      rw [label_starEdge, starLabel, if_pos h] at hbl
      exact absurd hbl (by simp)
    rw [label_starEdge_eq hnb] at hbl
    have hbw : b ≠ w := fun h => hbf (h ▸ hwf)
    have h2 : starParent p q w (insert b f) = insert b (starParent p q w f) := by
      simp only [starParent, mem_insert, hwf, or_true, if_true, erase_insert_of_ne hbw,
        insert_union]
    have h3 := A.card_le hbl
    rw [h2, card_insert_of_notMem (by
      rw [hpar, mem_union, mem_erase, mem_insert, mem_singleton]; tauto)] at h3
    omega
  · have ht : ∀ a, (a = p ∨ a = q) →
        (A.starEdge p q w).IsTop (f.sort (· ≤ ·) ++ [a]).toFinset := fun a ha => by
      rw [List.toFinset_append, sort_toFinset,
        show f ∪ [a].toFinset = insert a f by ext; simp]
      exact ⟨x, (hlab a ha).2.trans hBf, by rw [card_insert_of_notMem (hlab a ha).1, hfc]⟩
    have hnd : ∀ a, (a = p ∨ a = q) → (f.sort (· ≤ ·) ++ [a]).Nodup := fun a ha =>
      (sort_nodup f _).append (List.nodup_singleton a) (by simpa using (hlab a ha).1)
    rw [cofaceSign, cofaceSign,
      natSign_starEdge_left (hnd p (.inl rfl)) (ht p (.inl rfl)) (by simp [hwf]) (by simp) hpw,
      natSign_starEdge_right (hnd q (.inr rfl)) (ht q (.inr rfl)) (by simp [hwf]) (by simp) hqw,
      ← natSign_map_swap A.orient (a := p) (b := q) (((hnd p (.inl rfl))).map_on ?_) ?_ ?_ hpq,
      List.map_map]
    · refine congrArg _ ?_
      simp only [List.map_append, List.map_singleton, Function.comp_apply,
        Function.update_of_ne hpw, Function.update_of_ne hqw, id_eq, Equiv.swap_apply_left]
      refine congrArg (· ++ [q]) (List.map_congr_left fun c hc' => ?_)
      rw [mem_sort] at hc'
      simp only [Function.comp_apply, Function.update_apply, id_eq]
      split_ifs with h
      · rw [Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h' : c = p => hout.1 (h' ▸ hc'))
          fun h' : c = q => hout.2 (h' ▸ hc')]
    · intro y hy z hz h
      simp only [List.mem_append, mem_sort, List.mem_singleton] at hy hz
      simp only [Function.update_apply, id_eq] at h
      grind
    · exact List.mem_map.2 ⟨p, by simp, Function.update_of_ne hpw _ _⟩
    · exact List.mem_map.2 ⟨w, by simp [hwf], Function.update_self ..⟩

variable (hE : ∀ s, s ∈ E' ↔ s ∈ (A.starEdge p q w).faces ∧ starParent p q w s ∈ E)
include hE

/-- Starring an edge keeps facets in both directions. -/
theorem hasFacets_starEdge_iff (hsub : E ⊆ A.faces) :
    (A.starEdge p q w).HasFacets E' ↔ A.HasFacets E := by
  have hqw := ne_new_right hw he
  have hchild : ∀ {s}, s ∈ E → starChild p q w s ∈ E' := fun {s} hs => (hE _).2
    ⟨starChild_mem_faces hw he (hsub hs),
      by rwa [(starChild_spec hqw fun h => hw (mem_vertices_of_mem (hsub hs) h)).1]⟩
  refine ⟨fun h => ⟨(frontier_starEdge_iff hw he).1 h.frontier, hsub, ?_, ?_, ?_, ?_⟩,
    fun h => ⟨(frontier_starEdge_iff hw he).2 h.frontier, fun s hs => ((hE s).1 hs).1,
      fun s hs t hts ht => ?_, fun s hs x hx => ?_, fun f hf x hx hfc => ?_,
      fun f hf x hx hfc => ?_⟩⟩
  · intro s hs t hts ht
    obtain ⟨s', hts', hs', hn, -⟩ := exists_children hw he (hsub hs) hts
    obtain ⟨ht', -, hct⟩ := starChild_spec (p := p) hqw
      fun h' => hw (mem_vertices_of_mem (hsub hs) (hts h'))
    have hs'E : s' ∈ E' := (hE _).2 ⟨mem_faces_starEdge.2 ⟨hn, hs' ▸ hsub hs⟩, hs' ▸ hs⟩
    exact ht' ▸ ((hE _).1 (h.mono s' hs'E _ hts' (card_pos.1 (hct ▸ ht.card_pos)))).2
  · intro s hs x hx
    have hws : w ∉ s := fun h' => hw (mem_vertices_of_mem (hsub hs) h')
    rw [← (starChild_spec hqw hws).2.2]
    exact h.card_le _ (hchild hs) x ((label_starChild hqw hws).trans hx)
  · intro F hF x hx hFc
    have hwF : w ∉ F := fun h' => hw (mem_vertices_of_mem (hsub hF) h')
    obtain ⟨hpar, -, hcard⟩ := starChild_spec hqw hwF
    obtain ⟨a, ha⟩ := h.exists_one _ (hchild hF) x ((label_starChild hqw hwF).trans hx)
      (hcard.trans hFc)
    obtain ⟨φ, hinj, hto, hfrom, -⟩ := exists_coface_map hw he hpq
      (starChild_mem_faces hw he (hsub hF)) (by rw [hpar, hx]) (hcard.trans hFc)
      (by rw [hpar, hcard])
    rw [hpar] at hinj hto hfrom
    obtain ⟨a₀, ha₀, hφ⟩ := hfrom a ((ha a).2 rfl)
    exact ⟨a₀, fun b => ⟨fun hb => hinj b a₀ hb ha₀ (((ha _).1 (hto b hb)).trans hφ.symm),
      fun hb => hb ▸ ha₀⟩⟩
  · intro F hF x hx hFc
    have hFf : F ∈ A.faces := mem_faces.2 (by rw [hx]; rfl)
    have hwF : w ∉ F := fun h' => hw (mem_vertices_of_mem hFf h')
    obtain ⟨hpar, -, hcard⟩ := starChild_spec hqw hwF
    obtain ⟨a, b, hab, hall, hsgn⟩ := h.exists_two _ (fun h' => hF (hpar ▸ ((hE _).1 h').2)) x
      ((label_starChild hqw hwF).trans hx) (hcard.trans hFc)
    obtain ⟨φ, hinj, hto, hfrom, ε, hε⟩ := exists_coface_map hw he hpq
      (starChild_mem_faces hw he hFf) (by rw [hpar, hx]) (hcard.trans hFc)
      (by rw [hpar, hcard])
    rw [hpar] at hinj hto hfrom hε
    obtain ⟨a₀, ha₀, rfl⟩ := hfrom a ((hall a).2 (.inl rfl))
    obtain ⟨b₀, hb₀, rfl⟩ := hfrom b ((hall b).2 (.inr rfl))
    refine ⟨a₀, b₀, fun h' => hab (congrArg φ h'), fun d => ⟨fun hd => ?_, ?_⟩, ?_⟩
    · exact ((hall _).1 (hto d hd)).imp (hinj d a₀ hd ha₀) (hinj d b₀ hd hb₀)
    · rintro (rfl | rfl) <;> assumption
    · rw [hε a₀ ha₀, hε b₀ hb₀, ← mul_neg] at hsgn
      exact mul_left_cancel hsgn
  · obtain ⟨hsf, hsE⟩ := (hE s).1 hs
    exact (hE t).2 ⟨(A.starEdge p q w).isSome_of_subset hsf hts ht,
      h.mono _ hsE _ (starParent_mono hts) (starParent_nonempty ht)⟩
  · obtain ⟨hsf, hsE⟩ := (hE s).1 hs
    have hn := (mem_faces_starEdge.1 hsf).1
    exact (card_le_card_starParent hn).trans
      (h.card_le _ hsE x ((label_starEdge_eq hn).symm.trans hx))
  · obtain ⟨hff, hfE⟩ := (hE f).1 hf
    have hn := (mem_faces_starEdge.1 hff).1
    have hxA := (label_starEdge_eq hn).symm.trans hx
    have hc : (starParent p q w f).card = f.card :=
      le_antisymm ((h.card_le _ hfE x hxA).trans_eq hfc.symm) (card_le_card_starParent hn)
    obtain ⟨φ, hinj, hto, hfrom, -⟩ := exists_coface_map hw he hpq hff hxA hfc hc
    obtain ⟨a, ha⟩ := h.exists_one _ hfE x hxA (hc.trans hfc)
    refine ⟨φ a, fun b => ⟨fun hb => ?_, fun hb => hb ▸ hto a ((ha a).2 rfl)⟩⟩
    obtain ⟨d, hd, rfl⟩ := hfrom b hb
    rw [(ha d).1 hd]
  · have hff : f ∈ (A.starEdge p q w).faces := mem_faces.2 (by rw [hx]; rfl)
    obtain ⟨hn, hpar⟩ := mem_faces_starEdge.1 hff
    have hxA := (label_starEdge_eq hn).symm.trans hx
    rcases (card_le_card_starParent (w := w) hn).lt_or_eq with hlt | heq
    · obtain ⟨-, hall, hsgn⟩ := cofaces_of_card_lt hw he hpq hff hxA hfc hlt
      exact ⟨p, q, hpq, hall, hsgn⟩
    · obtain ⟨φ, hinj, hto, hfrom, ε, hε⟩ := exists_coface_map hw he hpq hff hxA hfc heq.symm
      obtain ⟨a, b, hab, hall, hsgn⟩ := h.exists_two _ (fun h' => hf ((hE f).2 ⟨hff, h'⟩)) x hxA
        (heq.symm.trans hfc)
      have ha := (hall a).2 (.inl rfl)
      have hb := (hall b).2 (.inr rfl)
      refine ⟨φ a, φ b, fun h' => hab (hinj a b ha hb h'), fun d => ⟨fun hd => ?_, ?_⟩, ?_⟩
      · obtain ⟨d₀, hd₀, rfl⟩ := hfrom d hd
        exact ((hall d₀).1 hd₀).imp (congrArg φ) (congrArg φ)
      · rintro (rfl | rfl)
        exacts [hto a ha, hto b hb]
      · rw [hε a ha, hε b hb, hsgn, mul_neg]

/-- Coherent orientations of a starred complex come from orientations of the complex. -/
theorem exists_starEdge_eq {B : StratifiedComplex L 0} (hB : B.HasFacets E')
    (hlab : B.label = (A.starEdge p q w).label) :
    ∃ A' : StratifiedComplex L 0, A'.label = A.label ∧ A'.starEdge p q w = B := by
  have hqw := ne_new_right hw he
  have hpw := ne_new_left hw he
  let A' : StratifiedComplex L 0 :=
    { A with
      orient := topOrient A.label 0 fun s => if {p, q} ⊆ s then
          B.orient (starChild p q w s) *
            relabelSign (starRenaming p q w (starChild p q w s)) (starChild p q w s)
        else B.orient s
      orient_eq_one := topOrient_eq_one _ _ _ }
  have hA' : ∀ s, A.IsTop s → A'.orient s = if {p, q} ⊆ s then
      B.orient (starChild p q w s) *
        relabelSign (starRenaming p q w (starChild p q w s)) (starChild p q w s)
      else B.orient s := fun s hs => if_pos hs
  refine ⟨A', rfl, ext_of_isTop (fun s => (congrFun hlab s).symm) fun s hs => ?_⟩
  have hl : (A'.starEdge p q w).label = B.label := hlab.symm
  obtain ⟨x, hx, hsc⟩ := id hs
  have hsn := (mem_faces_starEdge.1 (mem_faces.2 (show ((A.starEdge p q w).label s).isSome from
    by rw [← hlab]; rw [hl] at hx; rw [hx]; rfl))).1
  have hxA : A.label (starParent p q w s) = some x := (label_starEdge_eq hsn).symm.trans hx
  have hcard : (starParent p q w s).card = s.card :=
    le_antisymm (by have := A.card_le hxA; omega) (card_le_card_starParent hsn)
  have hTpar : A.IsTop (starParent p q w s) := ⟨x, hxA, by omega⟩
  by_cases hws : w ∈ s
  swap
  · rw [orient_starEdge_of_notMem hs hws, ← starParent_of_notMem (p := p) (q := q) hws,
      hA' _ hTpar, starParent_of_notMem hws, if_neg hsn]
  have hsub : {p, q} ⊆ starParent p q w s := by simp [starParent, hws]
  have hpar : starParent p q w s = s.erase w ∪ {p, q} := if_pos hws
  by_cases hp : p ∈ s
  · have hc : starChild p q w (starParent p q w s) = s := by
      have hq : q ∉ s := fun h => hsn (by simp [insert_subset_iff, hp, h])
      rw [starChild, if_pos hsub, hpar]
      ext c
      simp only [mem_insert, mem_erase, mem_union, mem_singleton]
      grind
    rw [orient_starEdge_of_mem hs hws, hA' _ hTpar, if_pos hsub, hc, mul_assoc,
      Int.units_mul_self, mul_one]
  -- the piece at the second end: compare at the new simplex between the two pieces
  have hq : q ∈ s := by
    by_contra hq
    rw [hpar, card_union_of_disjoint (by simp [hp, hq]), card_pair hpq] at hcard
    have := card_erase_add_one hws
    omega
  set f := s.erase q with hf
  have hfq : insert q f = s := insert_erase hq
  have hfn : ¬ {p, q} ⊆ f := fun h => hsn (h.trans (erase_subset q s))
  have hwf : w ∈ f := mem_erase.2 ⟨hqw.symm, hws⟩
  have hfpar : starParent p q w f = starParent p q w s := by
    rw [hpar, starParent, if_pos hwf]
    ext c
    simp only [hf, mem_union, mem_erase, mem_insert, mem_singleton]
    grind
  have hff : f ∈ (A'.starEdge p q w).faces := mem_faces_starEdge.2 ⟨hfn, by
    rw [hfpar, mem_faces, show A'.label = A.label from rfl, hxA]; rfl⟩
  have hfc : f.card = x.1 := by
    have := card_erase_add_one hq
    rw [← hf] at this
    omega
  obtain ⟨-, hall, hsgn⟩ := cofaces_of_card_lt (A := A') hw he hpq hff
    (by rw [hfpar]; exact hxA) hfc (by rw [hfpar, hcard]; omega)
  have hBf : B.label f = some x := by rw [← hl, label_starEdge_eq hfn, hfpar]; exact hxA
  have hfE : f ∉ E' := fun h => by
    obtain ⟨a, ha⟩ := hB.exists_one f h x hBf hfc
    have hco : ∀ d, (A'.starEdge p q w).IsCoface f d ↔ B.IsCoface f d := fun d => by
      simp only [IsCoface, hl]
    exact hpq (((ha p).1 ((hco p).1 ((hall p).2 (.inl rfl)))).trans
      ((ha q).1 ((hco q).1 ((hall q).2 (.inr rfl)))).symm)
  obtain ⟨a, b, hab, hallB, hsgnB⟩ := hB.exists_two f hfE x hBf hfc
  have hco : ∀ d, (A'.starEdge p q w).IsCoface f d ↔ B.IsCoface f d := fun d => by
    simp only [IsCoface, hl]
  have hBsgn : B.cofaceSign f q = -B.cofaceSign f p := by
    rcases (hallB p).1 ((hco p).1 ((hall p).2 (.inl rfl))) with rfl | rfl <;>
      rcases (hallB q).1 ((hco q).1 ((hall q).2 (.inr rfl))) with rfl | rfl
    exacts [absurd rfl hpq, hsgnB, by rw [hsgnB, neg_neg], absurd rfl hpq]
  have hset : ∀ d, (f.sort (· ≤ ·) ++ [d]).toFinset = insert d f := fun d => by
    ext c; simp
  have hps : (A'.starEdge p q w).orient (insert p f) = B.orient (insert p f) := by
    have hTp : (A'.starEdge p q w).IsTop (insert p f) :=
      ⟨x, (((hall p).2 (.inl rfl)).2).trans (by rw [hl, hBf]),
        by rw [card_insert_of_notMem ((hall p).2 (.inl rfl)).1, hfc]⟩
    have hwp : w ∈ insert p f := mem_insert_of_mem hwf
    have h1 : starParent p q w (insert p f) = starParent p q w s := by
      rw [hpar, starParent, if_pos hwp]
      ext c
      simp only [hf, mem_union, mem_erase, mem_insert, mem_singleton]
      grind
    have hc : starChild p q w (starParent p q w s) = insert p f := by
      rw [starChild, if_pos hsub, hpar]
      ext c
      simp only [hf, mem_insert, mem_erase, mem_union, mem_singleton]
      grind
    rw [orient_starEdge_of_mem hTp hwp, h1, hA' _ hTpar, if_pos hsub, hc, mul_assoc,
      Int.units_mul_self, mul_one]
  have heq : (A'.starEdge p q w).cofaceSign f q = B.cofaceSign f q := by
    rw [hsgn, hBsgn, cofaceSign, cofaceSign, natSign, natSign, hset, hps]
  rw [cofaceSign, cofaceSign, natSign, natSign, hset, hfq] at heq
  exact mul_right_cancel heq

end DefectTQFT.StratifiedComplex
