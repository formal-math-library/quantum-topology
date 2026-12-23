/-
Sketches of diagrams.
-/
import Canon.Lemmas.Diagram.Holes
import Canon.Lemmas.Diagram.Ring

/-!
# Sketches

A sketch says what is known of a diagram: some pieces, each a set of crossings, some arcs between
their ends, and the holes that are left, each with the ends round it in their order.  The end with
the number `i` of the piece with the number `v` has the code `16 * v + i`.

A sketch gets larger in three ways.  An end leads to a new crossing; or it leads to another end
round the same hole; or all that lies in a hole becomes a piece.  At every moment the arcs known so
far say how many arcs lead out of a union of pieces at most.

## Main definitions

* `RefinedNotions.Sketch`: what is known of a diagram.
* `RefinedNotions.Sketch.IsDrawn`: a diagram of which a sketch is known.

## Main results

* `RefinedNotions.Sketch.IsDrawn.numOut_le`: a bound for the arcs that lead out of a union of pieces.
* `RefinedNotions.Sketch.IsDrawn.grow`: an end leads to a new crossing.
* `RefinedNotions.Sketch.IsDrawn.close`: an end leads to another end round the same hole.
* `RefinedNotions.Sketch.IsDrawn.fill`: all that lies in a hole becomes a piece.
-/

open Diagram

namespace RefinedNotions

/-- A known piece of a diagram. -/
structure Piece where
  /-- The number of its ends. -/
  ends : ℕ
  /-- The number of its crossings. -/
  size : ℕ
  /-- Whether it is a single crossing and its ends are numbered counterclockwise. -/
  isSingle : Bool

/-- What is known of a diagram. -/
structure Sketch where
  /-- The known pieces. -/
  pieces : List Piece
  /-- The known arcs between the pieces, each with its two ends. -/
  arcs : List (ℕ × ℕ)
  /-- The open ends round the holes, counterclockwise. -/
  holes : List (List ℕ)

/-- The sum of some numbers for the pieces that belong to the bits of `U`. -/
def Piece.total (f : Piece → ℕ) : List Piece → ℕ → ℕ
  | [], _ => 0
  | p :: l, U => (if U % 2 = 1 then f p else 0) + Piece.total f l (U / 2)

/-- The union of the pieces that belong to the bits of `U`. -/
def unionOf {D : PD} (k : ℕ) (V : ℕ → Set D.Crossing) (U : ℕ) : Set D.Crossing :=
  {c | ∃ v < k, U.testBit v = true ∧ c ∈ V v}

namespace Sketch

/-- The ends of a sketch: those of its arcs and the open ones. -/
def codes (s : Sketch) : List ℕ := s.arcs.map Prod.fst ++ s.arcs.map Prod.snd ++ s.holes.flatten

/-- The number of known arcs between the pieces that belong to the bits of `U`. -/
def inner (s : Sketch) (U : ℕ) : ℕ :=
  s.arcs.countP fun e => U.testBit (e.1 / 16) && U.testBit (e.2 / 16)

/-- The code of an end of a piece. -/
def IsCode (s : Sketch) (q : ℕ) : Prop := ∃ p, s.pieces[q / 16]? = some p ∧ q % 16 < p.ends

/-- The sketch `s` is part of the diagram `D`: its pieces are the sets `V 0`, `V 1`, …, and `φ`
gives the places of their ends. -/
structure IsDrawn (s : Sketch) (D : PD) (V : ℕ → Set D.Crossing) (φ : ℕ → D.Dart) : Prop where
  /-- Different pieces have no crossing in common. -/
  eq_of_mem : ∀ v < s.pieces.length, ∀ w < s.pieces.length, ∀ c ∈ V v, c ∈ V w → v = w
  /-- The numbers of crossings. -/
  ncard_eq : ∀ v p, s.pieces[v]? = some p → (V v).ncard = p.size
  /-- The ends of single crossings. -/
  turn : ∀ v p, s.pieces[v]? = some p → p.isSingle = true → ∀ i < 4,
    φ (16 * v + i) = ((φ (16 * v)).1, (φ (16 * v)).2 + i)
  /-- Every end is named once. -/
  nodup : s.codes.Nodup
  /-- The ends that are named exist. -/
  isCode : ∀ q ∈ s.codes, s.IsCode q
  /-- The open ends belong to crossings of their pieces. -/
  fst_mem : ∀ q ∈ s.holes.flatten, (φ q).1 ∈ V (q / 16)
  /-- The known arcs. -/
  edge_eq : ∀ e ∈ s.arcs, D.edge (φ e.1) = φ e.2
  /-- Every arc that leads out of a union of pieces leaves it at an end whose known arc does not
  lead back to it. -/
  exists_code : ∀ U, ∀ d : D.Dart, d.1 ∈ unionOf s.pieces.length V U →
    (D.edge d).1 ∉ unionOf s.pieces.length V U → ∃ q, s.IsCode q ∧ U.testBit (q / 16) = true ∧
      φ q = d ∧ ∀ e ∈ s.arcs, U.testBit (e.1 / 16) = true → U.testBit (e.2 / 16) = true →
        e.1 ≠ q ∧ e.2 ≠ q
  /-- The holes. -/
  hasHoles : HasHoles D {c | ∃ v < s.pieces.length, c ∈ V v} (s.holes.map (List.map φ))

variable {D : PD} {s : Sketch} {V : ℕ → Set D.Crossing} {φ : ℕ → D.Dart} {U x : ℕ} {t l : List ℕ}
  {L : List (List ℕ)}

/-- The codes of the ends of some pieces. -/
def endCodes : List Piece → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | p :: l, U, k => (if U % 2 = 1 then List.range' (16 * k) p.ends else []) ++
      endCodes l (U / 2) (k + 1)

theorem length_endCodes (l : List Piece) (U k : ℕ) :
    (endCodes l U k).length = Piece.total Piece.ends l U := by
  induction l generalizing U k with
  | nil => rfl
  | cons p l ih =>
    rw [endCodes, Piece.total, List.length_append, ih]
    split_ifs <;> simp

theorem mem_endCodes {l : List Piece} {U k q : ℕ} {p : Piece} (hk : k ≤ q / 16)
    (hp : l[q / 16 - k]? = some p) (hq : q % 16 < p.ends) (hU : U.testBit (q / 16 - k) = true) :
    q ∈ endCodes l U k := by
  induction l generalizing U k with
  | nil => simp at hp
  | cons a l ih =>
    rw [endCodes, List.mem_append]
    rcases hk.eq_or_lt with h | h
    · subst h
      rw [Nat.sub_self, List.getElem?_cons_zero, Option.some_inj] at hp
      rw [Nat.sub_self, Nat.testBit_zero, decide_eq_true_eq] at hU
      subst hp
      left
      rw [if_pos hU, List.mem_range'_1]
      omega
    · right
      have h1 : q / 16 - k = q / 16 - (k + 1) + 1 := by lia
      rw [h1, List.getElem?_cons_succ] at hp
      rw [h1, Nat.testBit_succ] at hU
      exact ih h hp hU

/-- **The number of arcs that lead out of a union of pieces.** -/
theorem IsDrawn.numOut_le (h : s.IsDrawn D V φ) (U : ℕ) :
    D.numOut (unionOf s.pieces.length V U) + 2 * s.inner U ≤ Piece.total Piece.ends s.pieces U := by
  classical
  set A := s.arcs.filter fun e => U.testBit (e.1 / 16) && U.testBit (e.2 / 16) with hA
  set E := A.map Prod.fst ++ A.map Prod.snd with hE
  have hmem : ∀ e ∈ A, e ∈ s.arcs ∧ U.testBit (e.1 / 16) = true ∧ U.testBit (e.2 / 16) = true :=
    fun e he => by simpa [hA] using he
  have hEn : E.Nodup := by
    refine ((List.nodup_append'.1 h.nodup).1).sublist ?_
    exact (List.filter_sublist.map _).append (List.filter_sublist.map _)
  have hEQ : E.toFinset ⊆ (endCodes s.pieces U 0).toFinset := by
    intro q hq
    rw [List.mem_toFinset] at hq ⊢
    obtain ⟨⟨p, hp, hq'⟩, hU⟩ : s.IsCode q ∧ U.testBit (q / 16) = true := by
      rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq <;>
        obtain ⟨h1, h2, h3⟩ := hmem e he
      · exact ⟨h.isCode _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem h1))), h2⟩
      · exact ⟨h.isCode _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem h1))), h3⟩
    exact mem_endCodes (Nat.zero_le _) hp hq' hU
  have hsub : {d : D.Dart | d.1 ∈ unionOf s.pieces.length V U ∧
      (D.edge d).1 ∉ unionOf s.pieces.length V U} ⊆
        φ '' ((endCodes s.pieces U 0).toFinset \ E.toFinset : Finset ℕ) := by
    rintro d ⟨hd, hd'⟩
    obtain ⟨q, ⟨p, hp, hq⟩, hU, rfl, hq'⟩ := h.exists_code U d hd hd'
    refine ⟨q, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset]
    refine ⟨mem_endCodes (Nat.zero_le _) hp hq hU, fun h1 => ?_⟩
    rcases List.mem_append.1 h1 with h1 | h1 <;> obtain ⟨e, he, h2⟩ := List.mem_map.1 h1 <;>
      obtain ⟨h3, h4, h5⟩ := hmem e he
    · exact (hq' e h3 h4 h5).1 h2
    · exact (hq' e h3 h4 h5).2 h2
  have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  have h2 : s.inner U = A.length := List.countP_eq_length_filter
  have h3 := List.toFinset_card_le (endCodes s.pieces U 0)
  have h4 : E.toFinset.card = A.length + A.length := by
    rw [List.toFinset_card_of_nodup hEn, hE, List.length_append, List.length_map, List.length_map]
  have h5 := Finset.card_le_card hEQ
  rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset hEQ] at h1
  rw [length_endCodes] at h3
  rw [PD.numOut, h2]
  omega

theorem ncard_eq_total {l : List Piece} {k U : ℕ} {V : ℕ → Set D.Crossing}
    (h1 : ∀ v < l.length, ∀ w < l.length, ∀ c ∈ V (k + v), c ∈ V (k + w) → v = w)
    (h2 : ∀ v p, l[v]? = some p → (V (k + v)).ncard = p.size) :
    {c | ∃ v < l.length, U.testBit v = true ∧ c ∈ V (k + v)}.ncard =
      Piece.total Piece.size l U := by
  induction l generalizing k U with
  | nil => simp [Piece.total]
  | cons p l ih =>
    have h3 := ih (k := k + 1) (U := U / 2)
      (fun v hv w hw c hc hc' => Nat.succ.inj (h1 (v + 1) (by simpa using hv) (w + 1)
        (by simpa using hw) c (by rwa [← add_assoc, add_right_comm])
          (by rwa [← add_assoc, add_right_comm])))
      fun v p hp => by rw [add_right_comm, add_assoc]; exact h2 (v + 1) p hp
    have h4 : {c | ∃ v < (p :: l).length, U.testBit v = true ∧ c ∈ V (k + v)} =
        {c | U % 2 = 1 ∧ c ∈ V k} ∪
          {c | ∃ v < l.length, (U / 2).testBit v = true ∧ c ∈ V (k + 1 + v)} := by
      ext c
      constructor
      · rintro ⟨v, hv, hU, hc⟩
        cases v with
        | zero => exact Or.inl ⟨by simpa [Nat.testBit_zero] using hU, hc⟩
        | succ v => exact Or.inr ⟨v, by simpa using hv, by rwa [← Nat.testBit_succ], by
            rwa [add_right_comm, add_assoc]⟩
      · rintro (⟨hU, hc⟩ | ⟨v, hv, hU, hc⟩)
        · exact ⟨0, by simp, by simpa [Nat.testBit_zero] using hU, hc⟩
        · exact ⟨v + 1, by simpa using hv, by rwa [Nat.testBit_succ], by
            rwa [← add_assoc, add_right_comm]⟩
    rw [h4, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), h3, Piece.total]
    · congr 1
      split_ifs with hU
      · simp only [hU, true_and, Set.ofPred_mem_eq]
        exact h2 0 p rfl
      · simp [hU]
    · rw [Set.disjoint_left]
      rintro c ⟨-, hc⟩ ⟨v, hv, -, hc'⟩
      have h5 := h1 0 (by simp) (v + 1) (by simpa using hv) c hc (by
        rwa [← add_assoc, add_right_comm])
      lia

/-- **The number of crossings of a union of pieces.** -/
theorem IsDrawn.ncard_unionOf (h : s.IsDrawn D V φ) (U : ℕ) :
    (unionOf s.pieces.length V U).ncard = Piece.total Piece.size s.pieces U := by
  have h1 := ncard_eq_total (k := 0) (U := U) (V := V) (l := s.pieces)
    (fun v hv w hw c hc hc' => h.eq_of_mem v hv w hw c (by simpa using hc) (by simpa using hc'))
    fun v p hp => by simpa using h.ncard_eq v p hp
  simpa [unionOf] using h1

/-- The holes of a sketch may be given in another way. -/
theorem IsDrawn.of_perm (h : s.IsDrawn D V φ) {H : List (List ℕ)}
    (hH : H.flatten.Perm s.holes.flatten)
    (hH' : HasHoles D {c | ∃ v < s.pieces.length, c ∈ V v} (H.map (List.map φ))) :
    ({ s with holes := H }).IsDrawn D V φ where
  eq_of_mem := h.eq_of_mem
  ncard_eq := h.ncard_eq
  turn := h.turn
  nodup := ((List.Perm.append_left _ hH).nodup_iff).2 h.nodup
  isCode q hq := h.isCode q ((List.Perm.append_left _ hH).mem_iff.1 hq)
  fst_mem q hq := h.fst_mem q (hH.mem_iff.1 hq)
  edge_eq := h.edge_eq
  exists_code := h.exists_code
  hasHoles := hH'

/-- **The choice of an open end.**  The holes may be taken in any order, and the ends round a hole
may be read from any of them. -/
theorem IsDrawn.choose (h : s.IsDrawn D V φ) {l' : List ℕ} (hs : s.holes.Perm (l :: L))
    (hl : l ~r l') : ({ s with holes := l' :: L }).IsDrawn D V φ := by
  refine h.of_perm ?_ ?_
  · refine List.Perm.trans ?_ hs.flatten.symm
    exact hl.perm.symm.append_right _
  · have h1 := h.hasHoles.perm (hs.map _)
    rw [List.map_cons] at h1 ⊢
    exact h1.of_isRotated (hl.map φ)

/-- Holes without open ends may be left out. -/
theorem IsDrawn.of_nil_cons (h : s.IsDrawn D V φ) (hs : s.holes = [] :: L) :
    ({ s with holes := L }).IsDrawn D V φ := by
  refine h.of_perm (by rw [hs]; rfl) ?_
  have h1 := h.hasHoles
  rw [hs] at h1
  exact h1.of_nil_cons

/-- The sketch with a new crossing, to which the end `x` leads. -/
def grow (s : Sketch) (x : ℕ) (t : List ℕ) (L : List (List ℕ)) : Sketch where
  pieces := s.pieces ++ [⟨4, 1, true⟩]
  arcs := (x, 16 * s.pieces.length) :: s.arcs
  holes := ((16 * s.pieces.length + 1) :: (16 * s.pieces.length + 2) ::
    (16 * s.pieces.length + 3) :: t) :: L

/-- The sketch with a new arc from the end `x` to the end `y`. -/
def close (s : Sketch) (x y : ℕ) (A B : List ℕ) (L : List (List ℕ)) : Sketch where
  pieces := s.pieces
  arcs := (x, y) :: s.arcs
  holes := A :: B :: L

/-- The sketch with a new piece: it has `w` crossings and holds all that lies in the hole with the
ends `l`. -/
def fill (s : Sketch) (l : List ℕ) (w : ℕ) (L : List (List ℕ)) : Sketch where
  pieces := s.pieces ++ [⟨l.length, w, false⟩]
  arcs := l.zip (List.range' (16 * s.pieces.length) l.length) ++ s.arcs
  holes := L

/-- The pieces of ends that are named. -/
theorem IsDrawn.div_lt (h : s.IsDrawn D V φ) {q : ℕ} (hq : q ∈ s.codes) :
    q / 16 < s.pieces.length := by
  obtain ⟨p, hp, -⟩ := h.isCode q hq
  exact (List.getElem?_eq_some_iff.1 hp).1

/-- A crossing is added. -/
protected theorem IsDrawn.grow (h : s.IsDrawn D V φ) (hs : s.holes = (x :: t) :: L)
    (hx : ∀ v < s.pieces.length, (D.edge (φ x)).1 ∉ V v) :
    ∃ V' φ', (s.grow x t L).IsDrawn D V' φ' ∧ (∀ v < s.pieces.length, V' v = V v) ∧
      ∀ q < 16 * s.pieces.length, φ' q = φ q := by
  obtain ⟨c, i, hci⟩ : ∃ c i, D.edge (φ x) = (c, i) := ⟨_, _, rfl⟩
  rw [hci] at hx
  set k := s.pieces.length with hk
  set V' : ℕ → Set D.Crossing := Function.update V k {c} with hV'
  set φ' : ℕ → D.Dart := fun q => if q / 16 = k then (c, i + ((q % 16 : ℕ) : ZMod 4)) else φ q
    with hφ'
  have hVk : V' k = {c} := Function.update_self _ _ _
  have hV : ∀ v < k, V' v = V v := fun v hv => Function.update_of_ne hv.ne _ _
  have hφ : ∀ q, q / 16 < k → φ' q = φ q := fun q hq => if_neg hq.ne
  have hφk : ∀ j < 16, φ' (16 * k + j) = (c, i + (j : ZMod 4)) := fun j hj => by
    rw [hφ']
    dsimp only
    rw [if_pos (by omega), show (16 * k + j) % 16 = j by omega]
  have hlen : (s.grow x t L).pieces.length = k + 1 := by simp [Sketch.grow, hk]
  have hget : ∀ v p, (s.grow x t L).pieces[v]? = some p →
      v < k ∧ s.pieces[v]? = some p ∨ v = k ∧ p = ⟨4, 1, true⟩ := by
    intro v p hp
    change (s.pieces ++ [⟨4, 1, true⟩])[v]? = some p at hp
    rcases lt_or_ge v k with hv | hv
    · exact Or.inl ⟨hv, by rwa [List.getElem?_append_left hv] at hp⟩
    · rw [List.getElem?_append_right hv, List.getElem?_singleton] at hp
      split_ifs at hp with h0
      exact Or.inr ⟨by lia, (Option.some.inj hp).symm⟩
  have hcodes : (s.grow x t L).codes.Perm
      ((16 * k) :: (16 * k + 1) :: (16 * k + 2) :: (16 * k + 3) :: s.codes) := by
    refine List.perm_iff_count.2 fun a => ?_
    simp only [codes, Sketch.grow, hs, List.map_cons, List.flatten_cons, List.cons_append,
      List.count_cons, List.count_append, ← hk]
    omega
  have hlt : ∀ q ∈ s.codes, q / 16 < k := fun q hq => h.div_lt hq
  have hxs : x ∈ s.codes := by simp [codes, hs]
  have hxV : (φ x).1 ∈ V (x / 16) := h.fst_mem x (by simp [hs])
  have hcode : ∀ q, s.IsCode q → (s.grow x t L).IsCode q := by
    rintro q ⟨p, hp, hq⟩
    refine ⟨p, ?_, hq⟩
    change (s.pieces ++ [⟨4, 1, true⟩])[q / 16]? = some p
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hp).1]
  have hcodek : ∀ j < 4, (s.grow x t L).IsCode (16 * k + j) := by
    intro j hj
    refine ⟨⟨4, 1, true⟩, ?_, by dsimp only; omega⟩
    change (s.pieces ++ [⟨4, 1, true⟩])[(16 * k + j) / 16]? = _
    rw [show (16 * k + j) / 16 = k by omega, List.getElem?_append_right le_rfl]
    simp
  have hX : {c | ∃ v < (s.grow x t L).pieces.length, c ∈ V' v} =
      insert c {c | ∃ v < k, c ∈ V v} := by
    ext c'
    rw [hlen]
    constructor
    · rintro ⟨v, hv, hc'⟩
      rcases (Nat.lt_succ_iff_lt_or_eq.1 hv) with hv | rfl
      · exact Or.inr ⟨v, hv, hV v hv ▸ hc'⟩
      · rw [hVk] at hc'
        exact Or.inl hc'
    · rintro (rfl | ⟨v, hv, hc'⟩)
      · exact ⟨k, Nat.lt_succ_self k, by rw [hVk]; rfl⟩
      · exact ⟨v, hv.trans (Nat.lt_succ_self k), by rwa [hV v hv]⟩
  have hI : HasHoles D (insert c {c | ∃ v < k, c ∈ V v})
      (((c, i + 1) :: (c, i + 2) :: (c, i + 3) :: t.map φ) :: L.map (List.map φ)) := by
    have h1 := h.hasHoles
    rw [hs, List.map_cons, List.map_cons] at h1
    exact h1.insert hci fun ⟨v, hv, hc⟩ => hx v hv hc
  refine ⟨V', φ', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hV, fun q hq => hφ q (by lia)⟩
  · rw [hlen]
    intro v hv w hw c' hc hc'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw | hw
    · rw [hV v hv] at hc
      rw [hV w hw] at hc'
      exact h.eq_of_mem v hv w hw c' hc hc'
    · rw [hV v hv] at hc
      rw [hw, hVk] at hc'
      exact absurd (hc' ▸ hc) (hx v hv)
    · rw [hVk] at hc
      rw [hV w hw] at hc'
      exact absurd (hc ▸ hc') (hx w hw)
    · exact hw.symm
  · intro v p hp
    rcases hget v p hp with ⟨hv, hp⟩ | ⟨rfl, rfl⟩
    · rw [hV v hv]
      exact h.ncard_eq v p hp
    · rw [hVk]
      exact Set.ncard_singleton c
  · intro v p hp hp' j hj
    rcases hget v p hp with ⟨hv, hp⟩ | ⟨rfl, rfl⟩
    · rw [hφ _ (by lia), hφ _ (by lia)]
      exact h.turn v p hp hp' j hj
    · rw [hφk j (by omega), show φ' (16 * k) = (c, i + ((0 : ℕ) : ZMod 4)) from hφk 0 (by lia)]
      simp
  · rw [hcodes.nodup_iff]
    have h1 : ∀ j < 16, 16 * k + j ∉ s.codes := fun j hj h1 => by
      have := hlt _ h1
      lia
    have h2 : 16 * k ∉ s.codes := h1 0 (by lia)
    simp [h1, h2, h.nodup]
  · intro q hq
    have h1 := hcodes.mem_iff.1 hq
    simp only [List.mem_cons] at h1
    rcases h1 with rfl | rfl | rfl | rfl | h1
    exacts [hcodek 0 (by lia), hcodek 1 (by lia), hcodek 2 (by lia), hcodek 3 (by lia),
      hcode q (h.isCode q h1)]
  · intro q hq
    have h1 : (∃ j < 16, q = 16 * k + j) ∨ q ∈ s.holes.flatten := by
      simp only [Sketch.grow, List.flatten_cons, List.cons_append, List.mem_cons, ← hk] at hq
      rcases hq with rfl | rfl | rfl | hq
      exacts [Or.inl ⟨1, by lia, rfl⟩, Or.inl ⟨2, by lia, rfl⟩, Or.inl ⟨3, by lia, rfl⟩,
        Or.inr (by rw [hs]; exact List.mem_cons_of_mem _ hq)]
    rcases h1 with ⟨j, hj, rfl⟩ | h1
    · rw [hφk j hj, show (16 * k + j) / 16 = k by omega, hVk]
      rfl
    · have h2 := hlt q (List.mem_append_right _ h1)
      rw [hφ q h2, hV _ h2]
      exact h.fst_mem q h1
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · rw [hφ x (hlt x hxs), hci, show φ' (16 * k) = (c, i + ((0 : ℕ) : ZMod 4)) from
        hφk 0 (by lia)]
      simp
    · rw [hφ _ (hlt _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he)))),
        hφ _ (hlt _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he))))]
      exact h.edge_eq e he
  · intro U d hd hd'
    rw [hlen] at hd hd'
    have hsub : ∀ c' ∈ unionOf k V U, c' ∈ unionOf (k + 1) V' U := fun c' ⟨v, hv, hU, hc'⟩ =>
      ⟨v, hv.trans (Nat.lt_succ_self k), hU, by rwa [hV v hv]⟩
    have hold : ∀ e ∈ s.arcs, e.1 / 16 < k ∧ e.2 / 16 < k := fun e he =>
      ⟨hlt _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))),
        hlt _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he)))⟩
    obtain ⟨v, hv, hU, hdv⟩ := hd
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · rw [hV v hv] at hdv
      obtain ⟨q, hq, hqU, rfl, hqa⟩ := h.exists_code U d ⟨v, hv, hU, hdv⟩ fun h1 => hd' (hsub _ h1)
      have hqk : q / 16 < k := by
        obtain ⟨p, hp, -⟩ := hq
        exact (List.getElem?_eq_some_iff.1 hp).1
      refine ⟨q, hcode q hq, hqU, hφ q hqk, fun e he h1 h2 => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · refine ⟨fun h3 => hd' ⟨k, Nat.lt_succ_self k, ?_, ?_⟩, fun h3 => ?_⟩
        · change U.testBit (16 * k / 16) = true at h2
          rwa [show 16 * k / 16 = k by omega] at h2
        · change x = q at h3
          rw [← h3, hci, hVk]
          rfl
        · change 16 * k = q at h3
          lia
      · exact hqa e he h1 h2
    · rw [hVk] at hdv
      obtain ⟨c', j⟩ := d
      obtain rfl : c' = c := hdv
      obtain ⟨m, hm, rfl⟩ : ∃ m < 4, j = i + (m : ℕ) := by
        have h1 : ∀ i j : ZMod 4, ∃ m < 4, j = i + (m : ℕ) := by decide
        exact h1 i j
      refine ⟨16 * k + m, hcodek m hm, by rwa [show (16 * k + m) / 16 = k by omega],
        hφk m (by omega), fun e he h1 h2 => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · refine ⟨fun h3 => ?_, fun h3 => hd' ?_⟩
        · change x = _ at h3
          have := hlt x hxs
          lia
        · change 16 * k = _ at h3
          obtain rfl : m = 0 := by lia
          have h4 : D.edge (c', i + ((0 : ℕ) : ZMod 4)) = φ x := by
            rw [Nat.cast_zero, add_zero, ← hci, D.edge_edge]
          rw [h4]
          exact hsub _ ⟨x / 16, hlt x hxs, h1, hxV⟩
      · have := hold e he
        lia
  · rw [hX]
    have h1 : ∀ l : List ℕ, (∀ q ∈ l, q ∈ s.holes.flatten) → l.map φ' = l.map φ := fun l hl =>
      List.map_congr_left fun q hq => hφ q (hlt q (List.mem_append_right _ (hl q hq)))
    have h2 : L.map (List.map φ') = L.map (List.map φ) := List.map_congr_left fun l hl =>
      h1 l fun q hq => by
        rw [hs]
        exact List.mem_flatten_of_mem (List.mem_cons_of_mem _ hl) hq
    have h3 : (s.grow x t L).holes.map (List.map φ') =
        (((c, i + 1) :: (c, i + 2) :: (c, i + 3) :: t.map φ) :: L.map (List.map φ)) := by
      simp only [Sketch.grow, List.map_cons, ← hk]
      rw [hφk 1 (by lia), hφk 2 (by lia), hφk 3 (by lia), h1 t fun q hq => by simp [hs, hq],
        h2]
      simp
    rw [h3]
    exact hI

/-- An arc is added. -/
protected theorem IsDrawn.close (h : s.IsDrawn D V φ) (hs : s.holes = (x :: t) :: L)
    (hx : ∃ v < s.pieces.length, (D.edge (φ x)).1 ∈ V v) :
    ∃ A y B, t = A ++ y :: B ∧ Even A.length ∧ (s.close x y A B L).IsDrawn D V φ := by
  have h1 := h.hasHoles
  rw [hs, List.map_cons, List.map_cons] at h1
  obtain ⟨A', B', ht, hH⟩ := h1.exists_split hx
  obtain ⟨A, t', rfl, rfl, ht'⟩ := List.map_eq_append_iff.1 ht
  obtain ⟨y, B, rfl, hy, rfl⟩ := List.map_eq_cons_iff.1 ht'
  refine ⟨A, y, B, rfl, by simpa using hH.even_length, ?_⟩
  have hcodes : (s.close x y A B L).codes.Perm s.codes := by
    refine List.perm_iff_count.2 fun a => ?_
    simp only [codes, Sketch.close, hs, List.map_cons, List.flatten_cons, List.cons_append,
      List.count_cons, List.count_append]
    lia
  have hyc : y ∈ s.holes.flatten := by simp [hs]
  refine ⟨h.eq_of_mem, h.ncard_eq, h.turn, hcodes.nodup_iff.2 h.nodup,
    fun q hq => h.isCode q (hcodes.mem_iff.1 hq), fun q hq => h.fst_mem q ?_, fun e he => ?_,
    fun U d hd hd' => ?_, hH⟩
  · simp only [Sketch.close, List.flatten_cons, List.mem_append] at hq
    simp only [hs, List.flatten_cons, List.cons_append, List.mem_cons, List.mem_append]
    tauto
  · rcases List.mem_cons.1 he with rfl | he
    · exact hy.symm
    · exact h.edge_eq e he
  · obtain ⟨q, hq, hU, rfl, hq'⟩ := h.exists_code U d hd hd'
    refine ⟨q, hq, hU, rfl, fun e he h2 h3 => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · refine ⟨fun h4 => hd' ?_, fun h4 => hd' ?_⟩
      · change x = q at h4
        rw [← h4, ← hy]
        exact ⟨y / 16, h.div_lt (List.mem_append_right _ hyc), h3, h.fst_mem y hyc⟩
      · change y = q at h4
        rw [← h4, hy, D.edge_edge]
        exact ⟨x / 16, h.div_lt (by simp [codes, hs]), h2, h.fst_mem x (by simp [hs])⟩
    · exact hq' e he h2 h3

/-- **All that lies in a hole becomes a piece.** -/
protected theorem IsDrawn.fill (h : s.IsDrawn D V φ) (hs : s.holes = l :: L) (hl : l.length ≤ 16)
    (hD : D.numPieces ≤ 1) (hl' : l ≠ []) :
    ∃ w V' φ', (s.fill l w L).IsDrawn D V' φ' ∧ (∀ v < s.pieces.length, V' v = V v) ∧
      ∀ q < 16 * s.pieces.length, φ' q = φ q := by
  set k := s.pieces.length with hk
  have hlt : ∀ q ∈ s.codes, q / 16 < k := fun q hq => h.div_lt hq
  have hlh : ∀ q ∈ l, q ∈ s.holes.flatten := fun q hq => by simp [hs, hq]
  have hls : ∀ q ∈ l, q / 16 < k ∧ (φ q).1 ∈ V (q / 16) := fun q hq =>
    ⟨hlt q (List.mem_append_right _ (hlh q hq)), h.fst_mem q (hlh q hq)⟩
  obtain ⟨C, hXC, hH, hC1, hC2⟩ : ∃ C : Set D.Crossing, Disjoint {c | ∃ v < k, c ∈ V v} C ∧
      HasHoles D ({c | ∃ v < k, c ∈ V v} ∪ C) (L.map (List.map φ)) ∧
      (∀ d : D.Dart, d.1 ∈ C → (D.edge d).1 ∉ C → ∃ q ∈ l, φ q = D.edge d) ∧
      ∀ q ∈ l, (D.edge (φ q)).1 ∉ C → ∃ q' ∈ l, φ q' = D.edge (φ q) := by
    have h1 := h.hasHoles
    rw [hs, List.map_cons] at h1
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil l hl'
    obtain ⟨C, h2, h3, h4, h5⟩ := h1.fill hD ⟨(φ q).1, q / 16, hls q hq⟩
    exact ⟨C, h2, h3, fun d hd hd' => List.mem_map.1 (h4 d hd hd'), fun q hq hq' =>
      List.mem_map.1 (h5 _ (List.mem_map_of_mem hq) hq')⟩
  rw [Set.disjoint_left] at hXC
  set V' : ℕ → Set D.Crossing := Function.update V k C with hV'
  set φ' : ℕ → D.Dart := fun q => if q / 16 = k then D.edge (φ (l.getD (q % 16) 0)) else φ q
    with hφ'
  have hVk : V' k = C := Function.update_self _ _ _
  have hV : ∀ v < k, V' v = V v := fun v hv => Function.update_of_ne hv.ne _ _
  have hφ : ∀ q, q / 16 < k → φ' q = φ q := fun q hq => if_neg hq.ne
  have hφk : ∀ j (hj : j < l.length), φ' (16 * k + j) = D.edge (φ l[j]) := fun j hj => by
    rw [hφ']
    dsimp only
    rw [if_pos (by omega), show (16 * k + j) % 16 = j by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some]
  have hlen : (s.fill l C.ncard L).pieces.length = k + 1 := by simp [Sketch.fill, hk]
  have hget : ∀ v p, (s.fill l C.ncard L).pieces[v]? = some p →
      v < k ∧ s.pieces[v]? = some p ∨ v = k ∧ p = ⟨l.length, C.ncard, false⟩ := by
    intro v p hp
    change (s.pieces ++ [⟨l.length, C.ncard, false⟩])[v]? = some p at hp
    rcases lt_or_ge v k with hv | hv
    · exact Or.inl ⟨hv, by rwa [List.getElem?_append_left hv] at hp⟩
    · rw [List.getElem?_append_right hv, List.getElem?_singleton] at hp
      split_ifs at hp with h0
      exact Or.inr ⟨by lia, (Option.some.inj hp).symm⟩
  have hzip : ∀ e ∈ l.zip (List.range' (16 * k) l.length), ∃ j, ∃ hj : j < l.length,
      e = (l[j], 16 * k + j) := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he
    rw [List.length_zip] at hj
    exact ⟨j, by lia, by simp⟩
  have hcodes : (s.fill l C.ncard L).codes.Perm (List.range' (16 * k) l.length ++ s.codes) := by
    refine List.perm_iff_count.2 fun a => ?_
    simp only [codes, Sketch.fill, hs, List.map_append, List.flatten_cons, List.count_append, ← hk]
    rw [List.map_fst_zip (by simp), List.map_snd_zip (by simp)]
    omega
  have hcode : ∀ q, s.IsCode q → (s.fill l C.ncard L).IsCode q := by
    rintro q ⟨p, hp, hq⟩
    refine ⟨p, ?_, hq⟩
    change (s.pieces ++ [⟨l.length, C.ncard, false⟩])[q / 16]? = some p
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hp).1]
  have hcodek : ∀ j < l.length, (s.fill l C.ncard L).IsCode (16 * k + j) := by
    intro j hj
    refine ⟨⟨l.length, C.ncard, false⟩, ?_, by dsimp only; omega⟩
    change (s.pieces ++ [⟨l.length, C.ncard, false⟩])[(16 * k + j) / 16]? = _
    rw [show (16 * k + j) / 16 = k by omega, List.getElem?_append_right le_rfl]
    simp
  have hold : ∀ e ∈ s.arcs, e.1 / 16 < k ∧ e.2 / 16 < k := fun e he =>
    ⟨hlt _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))),
      hlt _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he)))⟩
  refine ⟨C.ncard, V', φ', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hV, fun q hq => hφ q (by lia)⟩
  · rw [hlen]
    intro v hv w hw c' hc hc'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw | hw
    · rw [hV v hv] at hc
      rw [hV w hw] at hc'
      exact h.eq_of_mem v hv w hw c' hc hc'
    · rw [hV v hv] at hc
      rw [hw, hVk] at hc'
      exact absurd hc' (hXC ⟨v, hv, hc⟩)
    · rw [hVk] at hc
      rw [hV w hw] at hc'
      exact absurd hc (hXC ⟨w, hw, hc'⟩)
    · exact hw.symm
  · intro v p hp
    rcases hget v p hp with ⟨hv, hp⟩ | ⟨rfl, rfl⟩
    · rw [hV v hv]
      exact h.ncard_eq v p hp
    · rw [hVk]
  · intro v p hp hp' j hj
    rcases hget v p hp with ⟨hv, hp⟩ | ⟨rfl, rfl⟩
    · rw [hφ _ (by lia), hφ _ (by lia)]
      exact h.turn v p hp hp' j hj
    · exact absurd hp' (by simp)
  · rw [hcodes.nodup_iff, List.nodup_append']
    refine ⟨List.nodup_range', h.nodup, fun q hq hq' => ?_⟩
    have h1 := hlt q hq'
    rw [List.mem_range'_1] at hq
    lia
  · intro q hq
    rcases List.mem_append.1 (hcodes.mem_iff.1 hq) with h1 | h1
    · rw [List.mem_range'_1] at h1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1.1
      exact hcodek j (by omega)
    · exact hcode q (h.isCode q h1)
  · intro q hq
    have h1 : q ∈ s.holes.flatten := by
      rw [hs]
      exact List.mem_append_right _ hq
    have h2 := hlt q (List.mem_append_right _ h1)
    rw [hφ q h2, hV _ h2]
    exact h.fst_mem q h1
  · intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨j, hj, rfl⟩ := hzip e he
      rw [hφk j hj, hφ _ (hls _ (List.getElem_mem hj)).1]
    · rw [hφ _ (hold e he).1, hφ _ (hold e he).2]
      exact h.edge_eq e he
  · intro U d hd hd'
    rw [hlen] at hd hd'
    have hsub : ∀ c' ∈ unionOf k V U, c' ∈ unionOf (k + 1) V' U := fun c' ⟨v, hv, hU, hc'⟩ =>
      ⟨v, hv.trans (Nat.lt_succ_self k), hU, by rwa [hV v hv]⟩
    -- an end of the new piece
    have key : U.testBit k = true → (∃ q ∈ l, φ q = D.edge d) →
        ∃ q, (s.fill l C.ncard L).IsCode q ∧ U.testBit (q / 16) = true ∧ φ' q = d ∧
          ∀ e ∈ (s.fill l C.ncard L).arcs, U.testBit (e.1 / 16) = true →
            U.testBit (e.2 / 16) = true → e.1 ≠ q ∧ e.2 ≠ q := by
      rintro hU ⟨q, hq, hqd⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq
      refine ⟨16 * k + j, hcodek j hj, by rwa [show (16 * k + j) / 16 = k by omega], by
        rw [hφk j hj, hqd, D.edge_edge], fun e he h1 h2 => ?_⟩
      rcases List.mem_append.1 he with he | he
      · obtain ⟨i, hi, rfl⟩ := hzip e he
        refine ⟨fun h3 => ?_, fun h3 => hd' ?_⟩
        · have h4 := (hls _ (List.getElem_mem hi)).1
          change l[i] = _ at h3
          lia
        · change 16 * k + i = _ at h3
          obtain rfl : i = j := by lia
          rw [← hqd]
          exact hsub _ ⟨_, (hls _ hq).1, h1, (hls _ hq).2⟩
      · have h3 := hold e he
        lia
    obtain ⟨v, hv, hU, hdv⟩ := hd
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · rw [hV v hv] at hdv
      obtain ⟨q, hq, hqU, rfl, hqa⟩ := h.exists_code U d ⟨v, hv, hU, hdv⟩ fun h1 => hd' (hsub _ h1)
      have hqk : q / 16 < k := by
        obtain ⟨p, hp, -⟩ := hq
        exact (List.getElem?_eq_some_iff.1 hp).1
      by_cases hqU' : U.testBit k = true ∧ q ∈ l
      · refine key hqU'.1 (hC2 q hqU'.2 fun h1 => hd' ⟨k, Nat.lt_succ_self k, hqU'.1, ?_⟩)
        rwa [hVk]
      refine ⟨q, hcode q hq, hqU, hφ q hqk, fun e he h1 h2 => ?_⟩
      rcases List.mem_append.1 he with he | he
      · obtain ⟨i, hi, rfl⟩ := hzip e he
        refine ⟨fun h3 => hqU' ⟨?_, ?_⟩, fun h3 => ?_⟩
        · change U.testBit ((16 * k + i) / 16) = true at h2
          rwa [show (16 * k + i) / 16 = k by omega] at h2
        · rw [← h3]
          exact List.getElem_mem hi
        · change 16 * k + i = q at h3
          lia
      · exact hqa e he h1 h2
    · rw [hVk] at hdv
      exact key hU (hC1 d hdv fun h1 => hd' ⟨k, Nat.lt_succ_self k, hU, by rwa [hVk]⟩)
  · have h1 : L.map (List.map φ') = L.map (List.map φ) := List.map_congr_left fun m hm =>
      List.map_congr_left fun q hq => hφ q (hlt q (List.mem_append_right _ (by
        rw [hs]
        exact List.mem_append_right _ (List.mem_flatten_of_mem hm hq))))
    have h2 : {c | ∃ v < (s.fill l C.ncard L).pieces.length, c ∈ V' v} =
        {c | ∃ v < k, c ∈ V v} ∪ C := by
      ext c'
      rw [hlen]
      constructor
      · rintro ⟨v, hv, hc'⟩
        rcases (Nat.lt_succ_iff_lt_or_eq.1 hv) with hv | rfl
        · exact Or.inl ⟨v, hv, hV v hv ▸ hc'⟩
        · rw [hVk] at hc'
          exact Or.inr hc'
      · rintro (⟨v, hv, hc'⟩ | hc')
        · exact ⟨v, hv.trans (Nat.lt_succ_self k), by rwa [hV v hv]⟩
        · exact ⟨k, Nat.lt_succ_self k, by rwa [hVk]⟩
    rw [h2]
    change HasHoles D _ (L.map (List.map φ'))
    rw [h1]
    exact hH

end Sketch

end RefinedNotions
