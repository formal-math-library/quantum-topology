/-
The handle tuple of a chord pattern is unique up to moves and invariant under slides.
-/
import Canon.Lemmas.DefectTQFT.AGS.PatternCertificates

/-!
# Invariance of the handle tuple

All tuples of a pattern with one face are similar, and a slide or a move of the cilium gives
similar tuples. Uniqueness and invariance under slides are proved together by induction on the
number of ends. Two crossing pairs are compared inside four chords with one face that contain
both; after the other ends are gathered behind them only a table of moves is needed.

## Main results

* `FreeGroup.ChordPattern.IsFace.similar`: all tuples of a pattern are similar.
* `FreeGroup.ChordPattern.IsFace.similar_slide`: a slide gives similar tuples.
* `FreeGroup.ChordPattern.IsFace.similar_rotate`: so does moving the cilium.
-/

namespace FreeGroup.ChordPattern

variable {α : Type*} [DecidableEq α] {G : Type*} [Group G] {σ w : List (α × Bool)}
  {p q p' q' : α × Bool} {f : α → G} {n : ℕ} {t t' : List (G × G)}

omit [DecidableEq α] in
theorem sublist_eq_of_length {u v : List (α × Bool)} (h : u.Sublist v) (hl : v.length ≤ u.length) :
    u = v :=
  h.eq_of_length (le_antisymm h.length_le hl)

theorem sub_sub {S P : List α} (h : ∀ x ∈ P, x ∈ S) : sub (sub σ S) P = sub σ P := by
  rw [sub, sub, sub, List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  by_cases hx : x.1 ∈ P <;> simp [hx, h]

theorem Crosses.of_sub {S : List α} (h : Crosses (sub σ S) p q) : Crosses σ p q := by
  have hp := (mem_sub.1 h.mem.1).2
  have hq := (mem_sub.1 h.mem.2).2
  rw [Crosses, sub_sub (by simp [hp, hq])] at h
  exact h

theorem Crosses.to_sub {S : List α} (h : Crosses σ p q) (hp : p.1 ∈ S) (hq : q.1 ∈ S) :
    Crosses (sub σ S) p q := by
  rw [Crosses, sub_sub (by simp [hp, hq])]
  exact h

theorem Crosses.fst_ne (hn : σ.Nodup) (h : Crosses σ p q) : p.1 ≠ q.1 := by
  intro e
  have : ([p, q, flipLetter p, flipLetter q]).Nodup := by
    rw [← h]
    exact hn.filter _
  rcases fst_eq_fst_iff.1 e with rfl | rfl <;> simp at this

theorem Crosses.eq_of_mem_iff (h : Crosses σ p q) (h' : Crosses σ p' q')
    (e : ∀ x, x ∈ [p.1, q.1] ↔ x ∈ [p'.1, q'.1]) : p = p' ∧ q = q' := by
  have := (sub_congr (σ := σ) e).symm.trans h
  rw [h'] at this
  simp only [List.cons.injEq] at this
  exact ⟨this.1.symm, this.2.1.symm⟩

theorem not_isTuple_of_crosses_nil : ¬Crosses ([] : List (α × Bool)) p q := by
  simp [Crosses, sub]

/-- Tuples of shorter patterns are similar. -/
def UniqueBelow (α : Type*) [DecidableEq α] (G : Type*) [Group G] (n : ℕ) : Prop :=
  ∀ (σ w : List (α × Bool)) (f : α → G) (t t' : List (G × G)), σ.length < n → IsFace σ w →
    IsTuple σ f t → IsTuple σ f t' → Similar t t'

/-- Slides of shorter patterns give similar tuples. -/
def SlideBelow (α : Type*) [DecidableEq α] (G : Type*) [Group G] (n : ℕ) : Prop :=
  ∀ (σ w : List (α × Bool)) (f : α → G) (l s : α × Bool) (t t' : List (G × G)), σ.length < n →
    IsFace σ w → nextEnd σ (some l) = some s → s.1 ≠ l.1 → IsTuple σ f t →
    IsTuple (slide σ l s) (slideMarking f l s) t' → Similar t t'

/-- The tuples that begin with two crossing pairs are similar. -/
def HeadsSimilar (σ : List (α × Bool)) (f : α → G) (π π' : (α × Bool) × (α × Bool)) : Prop :=
  ∀ t t', IsTupleFrom σ f π.1 π.2 t → IsTupleFrom σ f π'.1 π'.2 t' → Similar t t'

theorem HeadsSimilar.trans {π π' π'' : (α × Bool) × (α × Bool)} (h : IsFace σ w)
    (hc : Crosses σ π'.1 π'.2) (h₁ : HeadsSimilar σ f π π') (h₂ : HeadsSimilar σ f π' π'') :
    HeadsSimilar σ f π π'' := by
  intro t t'' ht ht''
  obtain ⟨t', ht', -⟩ := h.exists_isTupleFrom f hc
  exact (h₁ t t' ht ht').trans _ _ _ (h₂ t' t'' ht' ht'')

theorem HeadsSimilar.refl_of_unique (hU : UniqueBelow α G n) (h : IsFace σ w) (hn : σ.length ≤ n)
    (hc : Crosses σ p q) : HeadsSimilar σ f (p, q) (p, q) := by
  rintro t t' ⟨t₁, ht₁, rfl⟩ ⟨t₁', ht₁', rfl⟩
  exact (hU _ _ _ _ _ (by have := hc.length_compress h.nodup; omega)
    (h.compress (hc.isFace_word h.nodup)) ht₁ ht₁').cons _

/-- A slide of a free end gives similar tuples from the same crossing pair. -/
theorem similar_slide_avoiding (hU : UniqueBelow α G n) (hS : SlideBelow α G n) (h : IsFace σ w)
    (hn : σ.length ≤ n) {l s : α × Bool} (hls : nextEnd σ (some l) = some s) (hs : s.1 ≠ l.1)
    (hc : Crosses σ p q) (hl : l.1 ∉ [p.1, q.1]) :
    Crosses (slide σ l s) p q ∧ ∀ t t', IsTupleFrom σ f p q t →
      IsTupleFrom (slide σ l s) (slideMarking f l s) p q t' → Similar t t' := by
  have hc' : Crosses (slide σ l s) p q := (sub_slide h.nodup hl).trans hc
  refine ⟨hc', ?_⟩
  rintro t t' ⟨t₁, ht₁, rfl⟩ ⟨t₁', ht₁', rfl⟩
  have hlen : (compress σ [p.1, q.1]).length < n := by
    have := hc.length_compress h.nodup
    omega
  have hP := hc.isFace_word h.nodup
  rw [show letterValue (slideMarking f l s) p = letterValue f p from
      letterValue_congr (slideMarking_of_ne f fun e => hl (e ▸ List.mem_cons_self)),
    show letterValue (slideMarking f l s) q = letterValue f q from
      letterValue_congr (slideMarking_of_ne f fun e => hl (e ▸ by simp))]
  refine Similar.cons ?_ _
  by_cases hsP : s.1 ∈ [p.1, q.1]
  · obtain ⟨e₁, e₂⟩ := compress_slide_of_mem h hls hs hl hP hsP f
    rw [e₁, e₂] at ht₁'
    exact hU _ _ _ _ _ hlen (h.compress hP) ht₁ ht₁'
  · obtain ⟨e, e₁, e₂⟩ := compress_slide_of_not_mem h hls hs hl hP hsP f
    rw [e₁, e₂] at ht₁'
    exact hS _ _ _ _ _ _ _ hlen (h.compress hP) e hs ht₁ ht₁'

/-- Four ends with one face are two crossing chords. -/
theorem IsFace.exists_eq_crossing (h : IsFace σ w) (hlen : σ.length = 4) :
    ∃ p q, Crosses σ p q ∧ σ = [p, q, flipLetter p, flipLetter q] := by
  obtain ⟨v, hv⟩ : ∃ v, v ∈ σ := List.exists_mem_of_length_pos (by omega)
  obtain ⟨p, q, hc, -⟩ := h.exists_crosses hv
  exact ⟨p, q, hc, (sublist_eq_of_length (hc ▸ List.filter_sublist) (by simp [hlen])).symm⟩

/-- Chosen chords have twice as many ends. -/
theorem length_sub (h : IsFace σ w) {P : List α} (hP : P.Nodup)
    (hm : ∀ x ∈ P, (x, true) ∈ σ) : (sub σ P).length = 2 * P.length := by
  have : (sub σ P).Perm (P.map (fun x => (x, true)) ++ P.map fun x => (x, false)) := by
    refine (List.perm_ext_iff_of_nodup (h.nodup.filter _) ?_).2 fun l => ?_
    · refine List.nodup_append.2 ⟨hP.map fun a b e => (Prod.mk.inj e).1,
        hP.map fun a b e => (Prod.mk.inj e).1, fun a ha b hb e => ?_⟩
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb
      simp at e
    · rcases l with ⟨x, b⟩
      show (x, b) ∈ sub σ P ↔ _
      rw [mem_sub]
      cases b
      · simpa [flipLetter] using fun hx => h.flip_mem (x, true) (hm x hx)
      · simpa using hm x
  rw [this.length_eq]
  simp
  omega

theorem mem_true_of_mem (h : IsFace σ w) {l : α × Bool} (hl : l ∈ σ) : (l.1, true) ∈ σ := by
  rcases l with ⟨x, _ | _⟩
  · exact h.flip_mem _ hl
  · exact hl

theorem perm_word_of_map {m : ℕ} {τ : List (Fin m × Bool)} {a : Fin m → α × Bool}
    (ha : Function.Injective fun i => (a i).1) :
    (word (τ.map (relabel a))).Perm (τ.map (relabel a)) ↔ (word τ).Perm τ := by
  rw [word_map ha]
  exact List.map_perm_map_iff (relabel_injective ha)

/-- **Three chords, two of which cross, extend to four with one face.** -/
theorem exists_four (h : IsFace σ w) {P : List α} (hP : P.Nodup) (hlen : P.length = 3)
    (hm : ∀ x ∈ P, (x, true) ∈ σ) (hc : Crosses σ p q) (hp : p.1 ∈ P) (hq : q.1 ∈ P) :
    ∃ e, (sub σ (e :: P)).length = 8 ∧ IsFace (sub σ (e :: P)) (word (sub σ (e :: P))) := by
  have hTn := h.nodup.filter fun l => decide (l.1 ∈ P)
  have hTf : ∀ l ∈ sub σ P, flipLetter l ∈ sub σ P := fun l hl =>
    mem_sub.2 ⟨h.flip_mem l (mem_sub.1 hl).1, (mem_sub.1 hl).2⟩
  obtain ⟨τ, hτ, a, ha, -, eT⟩ := exists_relabel (m := 3) (σ := sub σ P) hTn hTf
    (by rw [length_sub h hP hm, hlen])
  have hnot : ∃ v ∈ sub σ P, v ∉ word (sub σ P) := by
    by_contra hne
    simp only [not_exists, not_and, not_not] at hne
    obtain ⟨k, hk, -⟩ := exists_isPath_word (σ := sub σ P) hTn
    have hperm : (word (sub σ P)).Perm (sub σ P) :=
      (List.perm_ext_iff_of_nodup (hk.nodup hTn) hTn).2 fun x => ⟨fun hx => hk.subset hx, hne x⟩
    have hc' := hc.to_sub hp hq
    rw [eT, perm_word_of_map ha] at hperm
    rw [eT] at hc'
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.1 hc'.mem.1
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hc'.mem.2
    have hτn : τ.Nodup := (eT ▸ hTn : (τ.map (relabel a)).Nodup).of_map _
    exact not_isFace_three τ hτ (List.ne_nil_of_mem
      ((mem_crossingPairs_iff hτn).2 ((crosses_map ha).1 hc'))) hperm
  obtain ⟨e, he, heP, hjoin⟩ := exists_joining h hnot
  have hm' : ∀ x ∈ e :: P, (x, true) ∈ σ := List.forall_mem_cons.2 ⟨he, hm⟩
  have hnd : (e :: P).Nodup := List.nodup_cons.2 ⟨heP, hP⟩
  have hlen' : (sub σ (e :: P)).length = 8 := by
    rw [length_sub h hnd hm', List.length_cons, hlen]
  have hT4n := h.nodup.filter fun l => decide (l.1 ∈ e :: P)
  have hT4f : ∀ l ∈ sub σ (e :: P), flipLetter l ∈ sub σ (e :: P) := fun l hl =>
    mem_sub.2 ⟨h.flip_mem l (mem_sub.1 hl).1, (mem_sub.1 hl).2⟩
  refine ⟨e, hlen', isFace_iff.2 ⟨hT4n, hT4f, ?_⟩⟩
  obtain ⟨τ, hτ, a, ha, hat, eT⟩ := exists_relabel (m := 4) (σ := sub σ (e :: P)) hT4n hT4f hlen'
  obtain ⟨l, hl, hle⟩ := List.mem_map.1
    (eT ▸ mem_sub.2 ⟨he, List.mem_cons_self⟩ : (e, true) ∈ τ.map (relabel a))
  set Q := (List.finRange 4).filter fun i => decide (i ≠ l.1)
  have hl1 : (a l.1).1 = e := by rw [← fst_relabel a l, hle]
  have hPQ : ∀ x, x ∈ P ↔ x ∈ Q.map fun i => (a i).1 := by
    intro x
    simp only [Q, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · intro hx
      obtain ⟨y, -, hy⟩ := List.mem_map.1
        (eT ▸ mem_sub.2 ⟨hm x hx, List.mem_cons_of_mem e hx⟩ : (x, true) ∈ τ.map (relabel a))
      have hy1 : (a y.1).1 = x := by rw [← fst_relabel a y, hy]
      exact ⟨y.1, fun h' => heP (by rw [← hl1, ← h', hy1]; exact hx), hy1⟩
    · rintro ⟨i, hi, rfl⟩
      exact (List.mem_cons.1 (mem_sub.1 (hat i)).2).resolve_left fun h' =>
        hi (ha (show (a i).1 = (a l.1).1 by rw [h', hl1]))
  have hsubQ : sub σ P = (sub τ Q).map (relabel a) := by
    rw [← sub_sub (σ := σ) (S := e :: P) fun x hx => List.mem_cons_of_mem e hx, eT, sub_congr hPQ,
      sub_map ha]
  have hcorner : ∀ y : Fin 4 × Bool, y.1 = l.1 →
      subCorner σ P (some (relabel a y)) = (subCorner τ Q (some y)).map (relabel a) := by
    intro y hy
    have hy1 : (relabel a y).1 = e := by rw [fst_relabel, hy, hl1]
    rw [← subCorner_filter σ (p := fun m => decide (m.1 ∈ e :: P))
      (fun m hm => by simp [hm]) (by simp [hy1]), ← sub, eT]
    have : subCorner (τ.map (relabel a)) P (some (relabel a y)) =
        subCorner (τ.map (relabel a)) (Q.map fun i => (a i).1) (some (relabel a y)) := by
      simp only [subCorner, sub_congr hPQ]
    rw [this]
    exact subCorner_map ha (some y)
  have houter : ∀ y : Fin 4 × Bool, y.1 = l.1 →
      (subCorner σ P (some (relabel a y)) ∈ outerCorners (sub σ P) ↔
        subCorner τ Q (some y) ∈ outerCorners (sub τ Q)) := by
    intro y hy
    have : outerCorners (sub σ P) = (outerCorners (sub τ Q)).map (Option.map (relabel a)) := by
      rw [hsubQ, outerCorners, outerCorners, word_map ha]
      simp [relabel_flipLetter]
    rw [hcorner y hy, this,
      List.mem_map_of_injective (Option.map_injective (relabel_injective ha))]
  rw [eT, perm_word_of_map ha]
  refine isFace_of_joined τ hτ l hl ?_ ?_
  · have hc' := hc.to_sub hp hq
    rw [hsubQ] at hc'
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.1 hc'.mem.1
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hc'.mem.2
    have hτn : τ.Nodup := (eT ▸ hT4n : (τ.map (relabel a)).Nodup).of_map _
    exact List.ne_nil_of_mem ((mem_crossingPairs_iff (hτn.filter _)).2 ((crosses_map ha).1 hc'))
  · rw [← houter l rfl, ← houter (flipLetter l) rfl, relabel_flipLetter, hle]
    exact hjoin

theorem letterValue_map {α H : Type*} [Group H] (φ : G →* H) (f : α → G) (l : α × Bool) :
    φ (letterValue f l) = letterValue (fun x => φ (f x)) l := by
  rcases l with ⟨x, _ | _⟩ <;> simp [letterValue]

theorem compressMarking_map {H : Type*} [Group H] (φ : G →* H) (σ : List (α × Bool)) (P : List α)
    (f : α → G) (x : α) :
    φ (compressMarking σ P f x) = compressMarking σ P (fun y => φ (f y)) x := by
  have hH : ∀ k, φ (potential σ P f k) = potential σ P (fun y => φ (f y)) k := fun k => by
    rw [potential, potential, _root_.map_inv]
    congr 1
    induction rest σ P k with
    | nil => exact _root_.map_one φ
    | cons v u ih => simp [ih, letterValue_map]
  rw [compressMarking, compressMarking]
  split <;> simp [hH]

/-- The tuples of two crossing pairs of four chords are similar. -/
theorem similar_pairTuple_of_isFace {T u : List (α × Bool)} (h : IsFace T u) (hlen : T.length = 8)
    (f : α → G) (hc : Crosses T p q) (hc' : Crosses T p' q') :
    Similar [(pairTuple T f (p, q)).1, (pairTuple T f (p, q)).2]
      [(pairTuple T f (p', q')).1, (pairTuple T f (p', q')).2] := by
  obtain ⟨τ, hτ, a, ha, -, rfl⟩ := exists_relabel (m := 4) h.nodup h.flip_mem hlen
  have hw : (word τ).Perm τ := (perm_word_of_map ha).1 (h.word_eq.symm ▸ h.perm)
  have hnd : τ.Nodup := h.nodup.of_map _
  obtain ⟨p₀, -, rfl⟩ := List.mem_map.1 hc.mem.1
  obtain ⟨q₀, -, rfl⟩ := List.mem_map.1 hc.mem.2
  obtain ⟨p₁, -, rfl⟩ := List.mem_map.1 hc'.mem.1
  obtain ⟨q₁, -, rfl⟩ := List.mem_map.1 hc'.mem.2
  rw [crosses_map ha] at hc hc'
  set φ := FreeGroup.lift fun i => letterValue f (a i)
  have key : ∀ {p q : Fin 4 × Bool}, Crosses τ p q →
      [(pairTuple (τ.map (relabel a)) f (relabel a p, relabel a q)).1,
        (pairTuple (τ.map (relabel a)) f (relabel a p, relabel a q)).2] =
      [(pairTuple τ FreeGroup.of (p, q)).1, (pairTuple τ FreeGroup.of (p, q)).2].map
        fun x => (φ x.1, φ x.2) := by
    intro p q hc
    have hP : [(relabel a p).1, (relabel a q).1] = [p.1, q.1].map fun i => (a i).1 := by
      simp [fst_relabel]
    have hmem : ∀ (i : ℕ) (d : Fin 4 × Bool), i < 2 →
        ((compress τ [p.1, q.1])[i]?.getD d).1 ∉ [p.1, q.1] := by
      intro i d hi
      have hlen' : (compress τ [p.1, q.1]).length = 4 := by
        have := hc.length_compress hnd
        simp at hlen
        omega
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact (mem_free.1 ((compress_perm hnd (hc.isFace_word hnd)).mem_iff.1
        (List.getElem_mem (by omega)))).2
    have hφ : ∀ l, φ (letterValue FreeGroup.of l) =
        letterValue (fun i => letterValue f (a i)) l := fun l => by
      rw [letterValue_map]
      simp [φ]
    have hφ' : ∀ l, φ (letterValue (compressMarking τ [p.1, q.1] FreeGroup.of) l) =
        letterValue (compressMarking τ [p.1, q.1] fun i => letterValue f (a i)) l := fun l => by
      rw [letterValue_map]
      simp [compressMarking_map, φ]
    have hget : ∀ (i : ℕ) (d : Fin 4 × Bool), i < 2 →
        letterValue (compressMarking (τ.map (relabel a)) ([p.1, q.1].map fun i => (a i).1) f)
            (((compress τ [p.1, q.1]).map (relabel a))[i]?.getD (relabel a d)) =
          φ (letterValue (compressMarking τ [p.1, q.1] FreeGroup.of)
            ((compress τ [p.1, q.1])[i]?.getD d)) := fun i d hi => by
      rw [List.getElem?_map, Option.getD_map, hφ',
        letterValue_compressMarking_map ha _ (hmem i d hi)]
    simp only [pairTuple]
    rw [hP, compress_map ha, hget 0 p (by omega), hget 1 q (by omega)]
    simp only [List.map_cons, List.map_nil, hφ, ← letterValue_relabel]
  rw [key hc, key hc']
  exact (similar_pairTuple hτ hw ((mem_crossingPairs_iff hnd).2 hc)
    ((mem_crossingPairs_iff hnd).2 hc')).map φ

/-- Two crossing pairs among four chords with one face. -/
theorem headsSimilar_of_four (hU : UniqueBelow α G n) (hS : SlideBelow α G n) (h : IsFace σ w)
    (hn : σ.length ≤ n) {S : List α} (hSf : IsFace (sub σ S) (word (sub σ S)))
    (hlen : (sub σ S).length = 8) (hc : Crosses σ p q) (hc' : Crosses σ p' q')
    (hp : ∀ x ∈ [p.1, q.1], x ∈ S) (hp' : ∀ x ∈ [p'.1, q'.1], x ∈ S) :
    HeadsSimilar σ f (p, q) (p', q') := by
  obtain ⟨τ, w', f', hτ, ⟨hback, hτn, hcτ, hcτ'⟩, hs, he⟩ := exists_gathered (P := S)
    (fun τ _ g => (HeadsSimilar τ g (p, q) (p', q') → HeadsSimilar σ f (p, q) (p', q')) ∧
      τ.length ≤ n ∧ Crosses τ p q ∧ Crosses τ p' q')
    (fun σ₁ w₁ g l s hσ₁ hls hl hsS hI => by
      obtain ⟨hI₁, hlen₁, hc₁, hc₁'⟩ := hI
      have hs : s.1 ≠ l.1 := fun e => hl (e ▸ hsS)
      obtain ⟨hd, hsim⟩ := similar_slide_avoiding (f := g) hU hS hσ₁ hlen₁ hls hs hc₁
        fun hx => hl (hp _ hx)
      obtain ⟨hd', hsim'⟩ := similar_slide_avoiding (f := g) hU hS hσ₁ hlen₁ hls hs hc₁'
        fun hx => hl (hp' _ hx)
      refine ⟨fun hh => hI₁ fun t t' ht ht' => ?_,
        ((slide_perm hσ₁ hls hs).length_eq).trans_le hlen₁, hd, hd'⟩
      obtain ⟨h₂, -⟩ := hσ₁.slide g hls hs
      obtain ⟨u, hu, -⟩ := h₂.exists_isTupleFrom (slideMarking g l s) hd
      obtain ⟨u', hu', -⟩ := h₂.exists_isTupleFrom (slideMarking g l s) hd'
      exact (hsim t u ht hu).trans _ _ _
        ((hh u u' hu hu').trans _ _ _ ((hsim' t' u' ht' hu').symm _ _)))
    h hSf ⟨fun hh => hh, hn, hc, hc'⟩
  refine hback ?_
  have hS' : IsFace (sub τ S) (word (sub τ S)) := hs.symm ▸ hSf
  have he' : τ = sub τ S ++ free τ S := hs.symm ▸ he
  have hF := hτ.free_of_gathered hS' he'
  obtain ⟨tF, htF⟩ := hF.exists_isTuple f'
  have key : ∀ {p q : α × Bool}, Crosses τ p q → (∀ x ∈ [p.1, q.1], x ∈ S) →
      ∀ t, IsTupleFrom τ f' p q t → Similar t
        ([(pairTuple (sub τ S) f' (p, q)).1, (pairTuple (sub τ S) f' (p, q)).2] ++ tF) := by
    rintro p q hc hp t ⟨t₁, ht₁, rfl⟩
    have hT : Crosses (sub τ S) p q := hc.to_sub (hp _ (by simp)) (hp _ (by simp))
    have hP := hc.isFace_word hτ.nodup
    obtain ⟨e₁, e₂, e₃⟩ := compress_of_gathered hτ hS' he' hP hp f'
    have hLT := hS'.compress (hT.isFace_word hS'.nodup)
    obtain ⟨r, s, hrs, eLT⟩ := hLT.exists_eq_crossing (by
      have := hT.length_compress hS'.nodup
      rw [show (sub τ S).length = 8 by rw [hs, hlen]] at this
      omega)
    have hLTS : ∀ x ∈ compress (sub τ S) [p.1, q.1], x.1 ∈ S := fun x hx => (mem_sub.1
      (mem_free.1 ((compress_perm hS'.nodup (hT.isFace_word hS'.nodup)).mem_iff.1 hx)).1).2
    have hrS : ∀ x ∈ [r.1, s.1], x ∈ S := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hLTS r (by rw [eLT]; simp), hLTS s (by rw [eLT]; simp)⟩
    have hL := hτ.compress hP
    set L := compress τ [p.1, q.1] with hLdef
    set g := compressMarking τ [p.1, q.1] f' with hg
    have hfr : sub (free τ S) [r.1, s.1] = [] := List.filter_eq_nil_iff.2 fun x hx => by
      simp only [decide_eq_true_eq]
      exact fun hx' => (mem_free.1 hx).2 (hrS _ hx')
    have hsubL : sub L [r.1, s.1] = [r, s, flipLetter r, flipLetter s] := by
      rw [e₁, sub_append, hfr, List.append_nil, hrs]
    have hfreeL : free L [r.1, s.1] = free τ S := by
      have hT4 : free (compress (sub τ S) [p.1, q.1]) [r.1, s.1] = [] := by
        rw [eLT]
        simp [free, flipLetter]
      rw [e₁, free, List.filter_append, ← free, ← free, hT4, List.nil_append, free,
        List.filter_eq_self]
      exact fun x hx => decide_eq_true fun hx' => (mem_free.1 hx).2 (hrS _ hx')
    have hcL : Crosses L r s := hsubL
    have heL : L = sub L [r.1, s.1] ++ free L [r.1, s.1] := by
      rw [hsubL, hfreeL, ← eLT]
      exact e₁
    obtain ⟨f₁, f₂, f₃⟩ := compress_of_gathered hL (hcL.isFace_word hL.nodup) heL
      (hcL.isFace_word hL.nodup) (fun x hx => hx) g
    have hempty : compress (sub L [r.1, s.1]) [r.1, s.1] = [] := by
      have hP' : IsFace (sub (sub L [r.1, s.1]) [r.1, s.1])
          (word (sub (sub L [r.1, s.1]) [r.1, s.1])) := by
        rw [sub_sub fun x hx => hx]
        exact hcL.isFace_word hL.nodup
      refine List.Perm.eq_nil ((compress_perm (hL.nodup.filter _) hP').trans (List.Perm.of_eq ?_))
      refine List.filter_eq_nil_iff.2 fun x hx => ?_
      simp only [decide_eq_true_eq, not_not]
      exact (mem_sub.1 hx).2
    rw [hempty, List.nil_append, hfreeL] at f₁
    have htail : IsTuple (compress L [r.1, s.1]) (compressMarking L [r.1, s.1] g) tF := by
      rw [f₁]
      refine htF.congr hF.nodup fun l hl => ?_
      have hx : (l.1, true) ∈ free τ S := mem_true_of_mem hF hl
      rw [f₃ l.1 (hfreeL ▸ hx), e₃ l.1 hx]
    have hlt : L.length < n := by
      have := hc.length_compress hτ.nodup
      rw [← hLdef] at this
      omega
    refine ((hU _ _ _ _ _ hlt hL ht₁ (.cons r s hcL htail)).cons _).trans _ _ _ ?_
    have hr : ((compress (sub τ S) [p.1, q.1])[0]?).getD p = r := by rw [eLT]; rfl
    have hs : ((compress (sub τ S) [p.1, q.1])[1]?).getD q = s := by rw [eLT]; rfl
    rw [pairTuple, hr, hs, letterValue_congr (e₂ r.1 (hrS _ (by simp))),
      letterValue_congr (e₂ s.1 (hrS _ (by simp)))]
    exact .refl _
  intro t t' ht ht'
  refine (key hcτ hp t ht).trans _ _ _ (.trans _ _ _ ?_ ((key hcτ' hp' t' ht').symm _ _))
  simpa using (similar_pairTuple_of_isFace hS' (by rw [hs, hlen]) f'
    (hcτ.to_sub (hp _ (by simp)) (hp _ (by simp)))
    (hcτ'.to_sub (hp' _ (by simp)) (hp' _ (by simp)))).append [] tF

/-- Two crossing pairs that share a chord. -/
theorem headsSimilar_of_shared (hU : UniqueBelow α G n) (hS : SlideBelow α G n) (h : IsFace σ w)
    (hn : σ.length ≤ n) (hc : Crosses σ p q) (hc' : Crosses σ p' q') {x : α}
    (hx : x ∈ [p.1, q.1]) (hx' : x ∈ [p'.1, q'.1]) : HeadsSimilar σ f (p, q) (p', q') := by
  obtain ⟨b, hb, hbset⟩ : ∃ b, b ≠ x ∧ ∀ z, z ∈ [p.1, q.1] ↔ z ∈ [x, b] := by
    have := hc.fst_ne h.nodup
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨q.1, this.symm, fun z => Iff.rfl⟩
    · exact ⟨p.1, this, fun z => by simp [or_comm]⟩
  obtain ⟨c, hcx, hcset⟩ : ∃ c, c ≠ x ∧ ∀ z, z ∈ [p'.1, q'.1] ↔ z ∈ [x, c] := by
    have := hc'.fst_ne h.nodup
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl
    · exact ⟨q'.1, this.symm, fun z => Iff.rfl⟩
    · exact ⟨p'.1, this, fun z => by simp [or_comm]⟩
  by_cases hbc : b = c
  · subst hbc
    obtain ⟨rfl, rfl⟩ := hc.eq_of_mem_iff hc' fun z => (hbset z).trans (hcset z).symm
    exact HeadsSimilar.refl_of_unique hU h hn hc
  · have hmem : ∀ z ∈ [x, b, c], (z, true) ∈ σ := by
      intro z hz
      have : z ∈ [p.1, q.1] ∨ z ∈ [p'.1, q'.1] := by
        rw [hbset, hcset]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
        tauto
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with (rfl | rfl) | (rfl | rfl)
      exacts [mem_true_of_mem h hc.mem.1, mem_true_of_mem h hc.mem.2, mem_true_of_mem h hc'.mem.1,
        mem_true_of_mem h hc'.mem.2]
    have hsub : ∀ z ∈ [p.1, q.1], z ∈ [x, b, c] := fun z hz => by
      rw [hbset] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      tauto
    obtain ⟨e, hlen, hf⟩ := exists_four h (P := [x, b, c])
      (by simp [hb.symm, hcx.symm, hbc]) rfl hmem hc (hsub _ (by simp)) (hsub _ (by simp))
    refine headsSimilar_of_four hU hS h hn hf hlen hc hc'
      (fun z hz => List.mem_cons_of_mem e (hsub z hz)) fun z hz => ?_
    rw [hcset] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    tauto

/-- Any two crossing pairs. -/
theorem headsSimilar (hU : UniqueBelow α G n) (hS : SlideBelow α G n) (h : IsFace σ w)
    (hn : σ.length ≤ n) (hc : Crosses σ p q) (hc' : Crosses σ p' q') :
    HeadsSimilar σ f (p, q) (p', q') := by
  by_cases hshare : ∃ x, x ∈ [p.1, q.1] ∧ x ∈ [p'.1, q'.1]
  · obtain ⟨x, hx, hx'⟩ := hshare
    exact headsSimilar_of_shared hU hS h hn hc hc' hx hx'
  by_cases hlink : ∃ r s, Crosses σ r s ∧ ((r.1 ∈ [p.1, q.1] ∧ s.1 ∈ [p'.1, q'.1]) ∨
      (s.1 ∈ [p.1, q.1] ∧ r.1 ∈ [p'.1, q'.1]))
  · obtain ⟨r, s, hrs, hcase⟩ := hlink
    refine HeadsSimilar.trans (π' := (r, s)) h hrs ?_ ?_ <;> rcases hcase with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact headsSimilar_of_shared hU hS h hn hc hrs h₁ (by simp)
    · exact headsSimilar_of_shared hU hS h hn hc hrs h₁ (by simp)
    · exact headsSimilar_of_shared hU hS h hn hrs hc' (x := s.1) (by simp) h₂
    · exact headsSimilar_of_shared hU hS h hn hrs hc' (x := r.1) (by simp) h₂
  have hnd : [p.1, q.1, p'.1, q'.1].Nodup :=
    (List.nodup_append (l₁ := [p.1, q.1]) (l₂ := [p'.1, q'.1])).2
      ⟨by simpa using hc.fst_ne h.nodup, by simpa using hc'.fst_ne h.nodup,
        fun a ha b hb e => hshare ⟨a, ha, e ▸ hb⟩⟩
  have hmem : ∀ z ∈ [p.1, q.1, p'.1, q'.1], (z, true) ∈ σ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨mem_true_of_mem h hc.mem.1, mem_true_of_mem h hc.mem.2, mem_true_of_mem h hc'.mem.1,
      mem_true_of_mem h hc'.mem.2⟩
  set S := [p.1, q.1, p'.1, q'.1] with hSdef
  have hlen : (sub σ S).length = 8 := by rw [length_sub h hnd hmem]; rfl
  have hTn := h.nodup.filter fun l => decide (l.1 ∈ S)
  have hTf : ∀ l ∈ sub σ S, flipLetter l ∈ sub σ S := fun l hl =>
    mem_sub.2 ⟨h.flip_mem l (mem_sub.1 hl).1, (mem_sub.1 hl).2⟩
  refine headsSimilar_of_four hU hS h hn (S := S) (isFace_iff.2 ⟨hTn, hTf, ?_⟩) hlen hc hc'
    (fun z hz => by simp [S] at hz ⊢; tauto) fun z hz => by simp [S] at hz ⊢; tauto
  obtain ⟨τ, hτ, a, ha, -, eT⟩ := exists_relabel (m := 4) (σ := sub σ S) hTn hTf hlen
  have d := hc.to_sub (S := S) (by simp [S]) (by simp [S])
  have d' := hc'.to_sub (S := S) (by simp [S]) (by simp [S])
  rw [eT] at d d' ⊢
  obtain ⟨p₀, -, hp₀⟩ := List.mem_map.1 d.mem.1
  obtain ⟨q₀, -, hq₀⟩ := List.mem_map.1 d.mem.2
  obtain ⟨p₁, -, hp₁⟩ := List.mem_map.1 d'.mem.1
  obtain ⟨q₁, -, hq₁⟩ := List.mem_map.1 d'.mem.2
  subst hp₀ hq₀ hp₁ hq₁
  rw [perm_word_of_map ha]
  rw [crosses_map ha] at d d'
  have hτn : τ.Nodup := (eT ▸ hTn : (τ.map (relabel a)).Nodup).of_map _
  refine isFace_of_disjoint τ hτ (p₀, q₀) ((mem_crossingPairs_iff hτn).2 d) (p₁, q₁)
    ((mem_crossingPairs_iff hτn).2 d')
    (List.Nodup.of_map (fun i => (a i).1) (by simpa [fst_relabel, S] using hnd)) fun η hη => ?_
  have hrs : Crosses σ (relabel a η.1) (relabel a η.2) := by
    refine Crosses.of_sub (S := S) ?_
    rw [eT, crosses_map ha]
    exact (mem_crossingPairs_iff hτn).1 hη
  intro hcase
  refine hlink ⟨_, _, hrs, ?_⟩
  simpa [fst_relabel, ha.eq_iff] using hcase

theorem IsTuple.exists_head (h : IsTuple σ f t) :
    (σ = [] ∧ t = []) ∨ ∃ p q, Crosses σ p q ∧ IsTupleFrom σ f p q t := by
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons p q hc ht => exact .inr ⟨p, q, hc, _, ht, rfl⟩

theorem unique_step (hU : UniqueBelow α G n) (hS : SlideBelow α G n) :
    UniqueBelow α G (n + 1) := by
  intro σ w f t t' hn h ht ht'
  rcases ht.exists_head with ⟨rfl, rfl⟩ | ⟨p, q, hc, hfrom⟩
  · rcases ht'.exists_head with ⟨-, rfl⟩ | ⟨p, q, hc, -⟩
    · exact .refl _
    · exact absurd hc not_isTuple_of_crosses_nil
  · rcases ht'.exists_head with ⟨rfl, -⟩ | ⟨p', q', hc', hfrom'⟩
    · exact absurd hc not_isTuple_of_crosses_nil
    · exact headsSimilar hU hS h (by omega) hc hc' t t' hfrom hfrom'

theorem IsTuple.eq_of_length_four (h : IsFace σ w) (hσ : σ = [p, q, flipLetter p, flipLetter q])
    (ht : IsTuple σ f t) : t = [(letterValue f p, letterValue f q)] := by
  rcases ht.exists_head with ⟨e, -⟩ | ⟨p', q', hc, t₁, ht₁, rfl⟩
  · simp [hσ] at e
  · have := sublist_eq_of_length (u := [p', q', flipLetter p', flipLetter q']) (v := σ)
      (by rw [← hc]; exact List.filter_sublist) (by simp [hσ])
    rw [hσ] at this
    simp only [List.cons.injEq] at this
    obtain ⟨rfl, rfl, -⟩ := this
    have hlen := hc.length_compress h.nodup
    rw [show σ.length = 4 by simp [hσ]] at hlen
    rcases ht₁.exists_head with ⟨-, rfl⟩ | ⟨r, s, hc', -⟩
    · rfl
    · rw [List.length_eq_zero_iff.1 (show (compress σ [p'.1, q'.1]).length = 0 by omega)] at hc'
      exact absurd hc' not_isTuple_of_crosses_nil

theorem similar_slide_four (h : IsFace σ w) (hlen : σ.length = 4) {l s : α × Bool}
    (hls : nextEnd σ (some l) = some s) (hs : s.1 ≠ l.1) (ht : IsTuple σ f t)
    (ht' : IsTuple (slide σ l s) (slideMarking f l s) t') : Similar t t' := by
  obtain ⟨p, q, hc, hσ⟩ := h.exists_eq_crossing hlen
  obtain ⟨h', -⟩ := h.slide f hls hs
  rw [IsTuple.eq_of_length_four h hσ ht]
  have hpq := hc.fst_ne h.nodup
  subst hσ
  have hn := h.nodup
  obtain ⟨A, B, e⟩ := (nextEnd_eq_some_iff hn).1 hls
  rcases A with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, A⟩⟩⟩
  · simp only [List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    have hσ' : slide [p, q, flipLetter p, flipLetter q] p q =
        [q, flipLetter p, flipLetter q, flipLetter (flipLetter p)] := by
      rw [slide_eq hn (A := [q, flipLetter p]) (B := []) (by simp)]
      simp
    rw [IsTuple.eq_of_length_four h' hσ' ht']
    simp only [slideMarking, letterValue_flipLetter, letterValue_setValue_self,
      letterValue_setValue_of_ne _ hs]
    refine Relation.EqvGen.trans _
      [(letterValue f p, (letterValue f p)⁻¹ * letterValue f q)] _ ?_ ?_
    · exact .symm _ _ (.rel _ _ (by
        simpa using Move.twistA [] [] (letterValue f p) ((letterValue f p)⁻¹ * letterValue f q)))
    · exact .symm _ _ (.rel _ _ (by
        simpa [mul_assoc] using
          Move.twistB [] [] (letterValue f q) ((letterValue f p)⁻¹ * letterValue f q)))
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    obtain ⟨-, rfl, rfl, -⟩ := e
    have hσ' : slide [p, q, flipLetter p, flipLetter q] q (flipLetter p) =
        [p, q, flipLetter p, flipLetter q] := by
      rw [slide_eq hn (A := []) (B := [flipLetter p, flipLetter q])
        (by simp [List.erase_cons_tail, (ne_of_apply_ne Prod.fst hpq : p ≠ q)])]
      simp
    rw [IsTuple.eq_of_length_four h' hσ' ht']
    simp only [slideMarking, letterValue_flipLetter, letterValue_setValue_self,
      letterValue_setValue_of_ne _ hpq, inv_inv]
    exact .rel _ _ (by simpa using Move.twistA [] [] (letterValue f p) (letterValue f q))
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    obtain ⟨-, -, rfl, rfl, -⟩ := e
    have hne₁ : flipLetter q ≠ flipLetter p := fun e =>
      hpq (congrArg Prod.fst (flipLetter_injective e)).symm
    have hσ' : slide [p, q, flipLetter p, flipLetter q] (flipLetter p) (flipLetter q) =
        [p, q, flipLetter p, flipLetter q] := by
      rw [slide_eq hn (A := [p]) (B := [flipLetter q]) (by
        simp [List.erase_cons_tail, ne_flipLetter,
          (ne_of_apply_ne Prod.fst hpq.symm : q ≠ flipLetter p)])]
      simp
    rw [IsTuple.eq_of_length_four h' hσ' ht']
    have hp' : letterValue (slideMarking f (flipLetter p) (flipLetter q)) p =
        letterValue f p * (letterValue f q)⁻¹ := by
      rw [← inv_inj, ← letterValue_flipLetter, slideMarking, letterValue_setValue_self]
      simp
    rw [hp', slideMarking, letterValue_setValue_of_ne _ (show q.1 ≠ (flipLetter p).1 from hpq.symm)]
    exact .rel _ _ (by simpa using Move.twistB [] [] (letterValue f p) (letterValue f q))
  · have := congrArg List.length e
    simp at this
    omega

theorem slide_step (hU : UniqueBelow α G n) (hS : SlideBelow α G n) :
    SlideBelow α G (n + 1) := by
  intro σ w f l s t t' hn h hls hs ht ht'
  have hlσ : l ∈ σ := mem_of_nextEnd_left hls
  obtain ⟨p, q, hc, hlpq⟩ := h.exists_crosses hlσ
  have hlen := hc.length_compress h.nodup
  by_cases hlen4 : σ.length = 4
  · exact similar_slide_four h hlen4 hls hs ht ht'
  -- a crossing pair that avoids the moving chord
  obtain ⟨p', q', hc', hl⟩ : ∃ p' q', Crosses σ p' q' ∧ l.1 ∉ [p'.1, q'.1] := by
    obtain ⟨r, hr⟩ : ∃ r, r ∈ compress σ [p.1, q.1] := List.exists_mem_of_length_pos (by omega)
    obtain ⟨hrσ, hrP⟩ := mem_free.1 ((compress_perm h.nodup (hc.isFace_word h.nodup)).mem_iff.1 hr)
    have hm : ∀ z ∈ [p.1, q.1, r.1], (z, true) ∈ σ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨mem_true_of_mem h hc.mem.1, mem_true_of_mem h hc.mem.2, mem_true_of_mem h hrσ⟩
    have hnd : [p.1, q.1, r.1].Nodup := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrP
      simp [hc.fst_ne h.nodup, Ne.symm hrP.1, Ne.symm hrP.2]
    obtain ⟨e, hlen', hf⟩ := exists_four h hnd rfl hm hc (by simp) (by simp)
    obtain ⟨τ, hτ, a, ha, -, eT⟩ :=
      exists_relabel (m := 4) hf.nodup hf.flip_mem hlen'
    have hlS : l ∈ sub σ (e :: [p.1, q.1, r.1]) :=
      mem_sub.2 ⟨hlσ, by simp at hlpq ⊢; tauto⟩
    rw [eT] at hlS hf
    obtain ⟨l₀, -, rfl⟩ := List.mem_map.1 hlS
    obtain ⟨π, hπ, hπl⟩ := exists_crosses_avoiding τ hτ ((perm_word_of_map ha).1 hf.perm) l₀.1
    refine ⟨relabel a π.1, relabel a π.2, Crosses.of_sub (S := e :: [p.1, q.1, r.1]) ?_, ?_⟩
    · rw [eT, crosses_map ha]
      exact (mem_crossingPairs_iff (hf.nodup.of_map _)).1 hπ
    · simpa [fst_relabel, ha.eq_iff] using hπl
  obtain ⟨hd, hsim⟩ := similar_slide_avoiding (f := f) hU hS h (by omega) hls hs hc' hl
  obtain ⟨h', -⟩ := h.slide f hls hs
  obtain ⟨u, hu, hu'⟩ := h.exists_isTupleFrom f hc'
  obtain ⟨v, hv, hv'⟩ := h'.exists_isTupleFrom (slideMarking f l s) hd
  exact (unique_step hU hS σ w f t u hn h ht hu').trans _ _ _ ((hsim u v hu hv).trans _ _ _
    (unique_step hU hS _ _ _ v t' (by rw [(slide_perm h hls hs).length_eq]; exact hn) h' hv' ht'))

theorem uniqueBelow_and_slideBelow (n : ℕ) : UniqueBelow α G n ∧ SlideBelow α G n := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih => exact ⟨unique_step ih.1 ih.2, slide_step ih.1 ih.2⟩

/-- A tuple of a pattern gives one of each relabelling. -/
theorem IsTuple.relabel {β : Type*} [DecidableEq β] {σ : List (β × Bool)} {g : β → G}
    (ht : IsTuple σ g t) (hn : σ.Nodup) {a : β → α × Bool}
    (ha : Function.Injective fun i => (a i).1) (f : α → G)
    (hf : (fun i => letterValue f (a i)) = g) :
    IsTuple (σ.map (ChordPattern.relabel a)) f t := by
  induction ht generalizing f with
  | nil => exact .nil _
  | @cons σ g t p q hc ht ih =>
    subst hf
    have hP : [(ChordPattern.relabel a p).1, (ChordPattern.relabel a q).1] =
        [p.1, q.1].map fun i => (a i).1 := by simp [fst_relabel]
    have hL := compress_perm hn (hc.isFace_word hn)
    have hLn := hL.nodup_iff.2 (hn.filter _)
    rw [← letterValue_relabel, ← letterValue_relabel]
    refine .cons _ _ ((crosses_map ha).2 hc) ?_
    rw [hP, compress_map ha]
    -- on the letters of the compression the two markings agree
    let f₀ : α → G := compressMarking (σ.map (ChordPattern.relabel a))
      ([p.1, q.1].map fun i => (a i).1) f
    refine ((ih hLn (fun x => f₀ x) ?_)).congr (hLn.map (relabel_injective ha)) fun l _ => rfl
    funext i
    by_cases hi : i ∈ [p.1, q.1]
    · simp only [f₀, compressMarking, hi, if_true]
      exact letterValue_congr (if_pos (List.mem_map_of_mem hi))
    · exact letterValue_compressMarking_map ha f (l := (i, true)) hi

/-- **All tuples of a pattern with one face are similar.** -/
theorem IsFace.similar (h : IsFace σ w) (ht : IsTuple σ f t) (ht' : IsTuple σ f t') :
    Similar t t' :=
  (uniqueBelow_and_slideBelow (σ.length + 1)).1 σ w f t t' (Nat.lt_succ_self _) h ht ht'

/-- **A slide gives similar tuples.** -/
theorem IsFace.similar_slide (h : IsFace σ w) {l s : α × Bool}
    (hls : nextEnd σ (some l) = some s) (hs : s.1 ≠ l.1) (ht : IsTuple σ f t)
    (ht' : IsTuple (ChordPattern.slide σ l s) (slideMarking f l s) t') : Similar t t' :=
  (uniqueBelow_and_slideBelow (σ.length + 1)).2 σ w f l s t t' (Nat.lt_succ_self _) h hls hs ht ht'

/-- **Moving the cilium gives similar tuples.** -/
theorem IsFace.similar_rotate {v : α × Bool} {A B u : List (α × Bool)}
    (h : IsFace (v :: A ++ flipLetter v :: B) (v :: u))
    (ht : IsTuple (v :: A ++ flipLetter v :: B) f t)
    (ht' : IsTuple (B ++ v :: A ++ [flipLetter v]) (conjMarking f (letterValue f v)) t') :
    Similar t t' := by
  have hn := h.nodup
  obtain ⟨p, q, hc, hv⟩ := h.exists_crosses (v := v) (by simp)
  obtain ⟨e₁, e₂⟩ := sub_rotate (A := A) (B := B) [p.1, q.1] hv
  have he := e₁.symm.trans hc
  rw [List.cons_append, List.cons.injEq] at he
  obtain ⟨rfl, he⟩ := he
  have hfvA : flipLetter v ∉ sub A [v.1, q.1] := fun hh =>
    (nodup_split hn).1 (List.mem_cons_of_mem v (mem_sub.1 hh).1)
  obtain ⟨hsA, hsB⟩ : sub A [v.1, q.1] = [q] ∧ sub B [v.1, q.1] = [flipLetter q] := by
    rcases hA : sub A [v.1, q.1] with _ | ⟨x, _ | ⟨y, R⟩⟩
    · rw [hA] at he
      simp only [List.nil_append, List.cons.injEq] at he
      exact absurd (he.1 ▸ rfl : q.1 = v.1) (hc.fst_ne hn).symm
    · rw [hA] at he
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      exact ⟨by rw [he.1], he.2.2⟩
    · rw [hA] at he
      simp only [List.cons_append, List.cons.injEq] at he
      exact absurd (by rw [hA, he.2.1]; simp) hfvA
  have hd : Crosses (B ++ v :: A ++ [flipLetter v]) (flipLetter q) v := by
    rw [Crosses, sub_congr (P' := [v.1, q.1]) (fun x => by simp [flipLetter, or_comm]), e₂, hsA,
      hsB]
    simp
  obtain ⟨t₁, ht₁, ht₁'⟩ := h.exists_isTupleFrom f hc
  refine (h.similar ht ht₁').trans _ _ _ ?_
  obtain ⟨t₂, ht₂, rfl⟩ := ht₁
  obtain ⟨k₁, k₂⟩ := compress_rotate h (P := [v.1, q.1]) hv
    (u := [flipLetter q, flipLetter v, q]) (hc.isFace hn) f
  have hsame : ∀ x, x ∈ [(flipLetter q).1, v.1] ↔ x ∈ [v.1, q.1] := fun x => by
    simp [flipLetter, or_comm]
  have htail : IsTuple (ChordPattern.compress (B ++ v :: A ++ [flipLetter v]) [v.1, q.1])
      (compressMarking (B ++ v :: A ++ [flipLetter v]) [v.1, q.1]
        (conjMarking f (letterValue f v))) t₂ := by
    rw [k₁]
    have hL := h.compress (hc.isFace_word hn)
    refine ht₂.congr hL.nodup fun l hl => (k₂ l.1 ?_).symm
    exact (compress_perm hn (hc.isFace_word hn)).mem_iff.1 (mem_true_of_mem hL hl)
  have hcomp : ChordPattern.compress (B ++ v :: A ++ [flipLetter v]) [(flipLetter q).1, v.1] =
        ChordPattern.compress (B ++ v :: A ++ [flipLetter v]) [v.1, q.1] ∧
      compressMarking (B ++ v :: A ++ [flipLetter v]) [(flipLetter q).1, v.1]
          (conjMarking f (letterValue f v)) =
        compressMarking (B ++ v :: A ++ [flipLetter v]) [v.1, q.1]
          (conjMarking f (letterValue f v)) := by
    have hs : ∀ σ : List (α × Bool), sub σ [(flipLetter q).1, v.1] = sub σ [v.1, q.1] :=
      fun σ => sub_congr hsame
    have hsc : ∀ k, subCorner (B ++ v :: A ++ [flipLetter v]) [(flipLetter q).1, v.1] k =
        subCorner (B ++ v :: A ++ [flipLetter v]) [v.1, q.1] k := fun k => by
      rw [subCorner, subCorner, hs]
    have hr : ∀ k, rest (B ++ v :: A ++ [flipLetter v]) [(flipLetter q).1, v.1] k =
        rest (B ++ v :: A ++ [flipLetter v]) [v.1, q.1] k := fun k => by
      cases k <;> simp only [rest, hs]
    have hg : ∀ k, gap (B ++ v :: A ++ [flipLetter v]) [(flipLetter q).1, v.1] k =
        gap (B ++ v :: A ++ [flipLetter v]) [v.1, q.1] k := fun k => by
      simp only [gap, hsame]
    refine ⟨by simp only [ChordPattern.compress, remainder, hsc, hr, hg], funext fun x => ?_⟩
    simp only [compressMarking, potential, hsc, hr, hsame]
  rw [← hcomp.1, ← hcomp.2] at htail
  refine .trans _ _ _ ?_ (h.rotate.similar (.cons _ _ hd htail) ht')
  have hval : letterValue (conjMarking f (letterValue f v)) (flipLetter q) =
      letterValue f v * (letterValue f q)⁻¹ * (letterValue f v)⁻¹ ∧
      letterValue (conjMarking f (letterValue f v)) v = letterValue f v := by
    have := fun l => wordValue_conjMarking f (letterValue f v) [l]
    simp only [wordValue_cons, wordValue_nil, mul_one] at this
    simp [this]
  rw [hval.1, hval.2]
  refine .trans _ ((letterValue f v, letterValue f v * letterValue f q) :: t₂) _
    (.rel _ _ (by simpa using Move.twistA [] t₂ (letterValue f v) (letterValue f q))) ?_
  have hB := Move.twistB [] t₂ (letterValue f v) (letterValue f v * letterValue f q)
  have hA := Move.twistA [] t₂ (letterValue f v * (letterValue f q)⁻¹ * (letterValue f v)⁻¹)
    (letterValue f v * letterValue f q)
  refine .trans _ ((letterValue f v * (letterValue f q)⁻¹ * (letterValue f v)⁻¹,
      letterValue f v * letterValue f q) :: t₂) _
    (.rel _ _ (by simpa [mul_assoc] using hB)) ?_
  exact .rel _ _ (by simpa [mul_assoc] using hA)

end FreeGroup.ChordPattern
