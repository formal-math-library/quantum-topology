/-
Linked words of slabs stay linked along steps.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Topology.Colourings
import Canon.Lemmas.BorderedKnot.Invariance.Topology.Linked
import Canon.Lemmas.BorderedKnot.Invariance.Topology.PieceClass

/-!
# Linked words

A set of points that respects a closed word of slabs is the same thing as a colouring of its
pieces.  So a word is linked exactly when it has no more than two colourings, and this survives
every step between words.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.isLinked_iff_card_colourEnds`: linked words have two colourings.
* `BorderedKnot.IsLinked.of_wordSteps`: steps keep linked words linked.
-/

open Autonomous.WordCat TangleB

namespace BorderedKnot

open Classical in
/-- The colours of `n` points of the line `k`, from the point `o` on, given by a set of points. -/
noncomputable def setColours (Z : ℕ → ℕ → Prop) (k o n : ℕ) : List Bool :=
  (List.range' o n).map fun i => decide (Z k i)

/-- The colours of the lines below the pieces of a word, given by a set of points. -/
noncomputable def setTrace : (ℕ → ℕ → Prop) → List (Slab RibbonCat.sig) → List (List Bool)
  | _, [] => []
  | Z, s :: W => setTrace (fun k => Z (k + 1)) W ++ [setColours Z 0 0 s.src.length]

/-- The number of colours. -/
@[simp] theorem length_setColours (Z : ℕ → ℕ → Prop) (k o n : ℕ) :
    (setColours Z k o n).length = n := by
  simp [setColours]

/-- The colours of two stretches of a line. -/
theorem setColours_add (Z : ℕ → ℕ → Prop) (k o a b : ℕ) :
    setColours Z k o (a + b) = setColours Z k o a ++ setColours Z k (o + a) b := by
  rw [setColours, setColours, setColours, ← List.map_append, List.range'_append_1]

/-- Two stretches have equal colours when the sets agree on them. -/
theorem setColours_eq_iff {Z Z' : ℕ → ℕ → Prop} {k k' o o' n : ℕ} :
    setColours Z k o n = setColours Z' k' o' n ↔ ∀ i < n, (Z k (o + i) ↔ Z' k' (o' + i)) := by
  constructor
  · intro h i hi
    have := congrArg (fun l => l[i]?) h
    simpa [setColours, List.getElem?_range', hi] using this
  · intro h
    refine List.ext_getElem (by simp) fun i h1 _ => ?_
    simp only [length_setColours] at h1
    simpa [setColours] using h i h1

/-- The condition at the turn of a slab, as colours. -/
private theorem respectsSlab_iff_turn (Z : ℕ → ℕ → Prop) (l r : List Bool)
    (g : Gen RibbonCat.sig) :
    RespectsSlab Z 0 ⟨l, g, r⟩ ↔
      (∀ i < l.length, Z 0 i ↔ Z 1 i) ∧
        (∀ i < r.length, Z 0 (l.length + g.dom.length + i) ↔
          Z 1 (l.length + g.cod.length + i)) ∧
        setColours Z 0 l.length g.dom.length ∈
          pieceColours (slabPiece ⟨[], g, []⟩) (setColours Z 1 l.length g.cod.length) := by
  cases g with
  | box b =>
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    obtain ⟨p, s, t⟩ := b
    cases p <;>
    simp [Gen.dom, Gen.cod, setColours, List.range', pieceColours, slabPiece, Piece.crossing,
      and_comm]
  | cup a =>
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    by_cases h0 : Z 1 l.length <;> by_cases h1 : Z 1 (l.length + 1) <;>
    simp [Gen.dom, Gen.cod, setColours, List.range', pieceColours, slabPiece, h0, h1]
  | cap a =>
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    by_cases h0 : Z 0 l.length <;> by_cases h1 : Z 0 (l.length + 1) <;>
    simp [Gen.dom, Gen.cod, setColours, List.range', pieceColours, slabPiece, h0, h1]

/-- A set respects a slab when its colours below are colours below the piece of the slab. -/
theorem respectsSlab_iff_mem_pieceColours (Z : ℕ → ℕ → Prop) (s : Slab RibbonCat.sig) :
    RespectsSlab Z 0 s ↔
      setColours Z 0 0 s.src.length ∈
        pieceColours (slabPiece s) (setColours Z 1 0 s.tgt.length) := by
  obtain ⟨l, g, r⟩ := s
  obtain ⟨e, u, he, hdom, hcod, hp⟩ := exists_slabPiece_eq g
  simp only [Slab.src, Slab.tgt, List.length_append, setColours_add, Nat.zero_add, hp]
  have key := pieceColours_split he u (setColours Z 1 0 l.length)
    (setColours Z 1 l.length g.cod.length) (setColours Z 1 (l.length + g.cod.length) r.length)
    ((length_setColours ..).trans hcod.symm)
  rw [length_setColours] at key
  rw [key, Multiset.mem_map, respectsSlab_iff_turn, hp [] [], List.length_nil]
  constructor
  · rintro ⟨hl, hr, hg⟩
    refine ⟨_, hg, ?_⟩
    rw [setColours_eq_iff.2 (fun i hi => (by simpa using hl i hi :
        Z 0 (0 + i) ↔ Z 1 (0 + i))), setColours_eq_iff.2 hr]
  · rintro ⟨q, hq, h⟩
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    have hlen := length_of_mem_pieceColours_base he
      ((length_setColours ..).trans hcod.symm) hq
    obtain ⟨rfl, h3⟩ := List.append_inj h2 (by simp [hlen, hdom])
    exact ⟨fun i hi => by simpa using (setColours_eq_iff.1 h1 i hi).symm,
      fun i hi => (setColours_eq_iff.1 h3 i hi).symm, hq⟩

/-- The last colours of a trace are those of the bottom line. -/
theorem getLastD_setTrace (Z : ℕ → ℕ → Prop) {v w : List Bool}
    {W : List (Slab RibbonCat.sig)} (h : IsPath v W w) :
    (setTrace Z W).getLastD (setColours Z W.length 0 w.length) =
      setColours Z 0 0 v.length := by
  cases W with
  | nil => obtain rfl : v = w := h; rfl
  | cons s W =>
    obtain rfl : v = s.src := h.1
    simp [setTrace]

/-- A respecting set gives a colouring. -/
theorem setTrace_mem_colourTraces {v w : List Bool} {W : List (Slab RibbonCat.sig)}
    (h : IsPath v W w) {Z : ℕ → ℕ → Prop}
    (hZ : ∀ k s, W[k]? = some s → RespectsSlab Z k s) :
    setTrace Z W ∈ colourTraces (piecesOf W) (setColours Z W.length 0 w.length) := by
  induction W generalizing v Z with
  | nil => simp [setTrace, colourTraces]
  | cons s W ih =>
    obtain ⟨-, h2⟩ := h
    rw [piecesOf_cons, mem_colourTraces_append]
    refine ⟨_, ih h2 (Z := fun k => Z (k + 1)) (fun k t hk => hZ (k + 1) t (by simpa using hk)),
      [setColours Z 0 0 s.src.length], ?_, rfl⟩
    rw [show setColours Z (s :: W).length 0 w.length =
      setColours (fun k => Z (k + 1)) W.length 0 w.length from rfl, getLastD_setTrace _ h2]
    simp only [colourTraces, Multiset.map_singleton, Multiset.mem_bind, Multiset.mem_singleton]
    exact ⟨_, (respectsSlab_iff_mem_pieceColours Z s).1 (hZ 0 s rfl), rfl⟩

/-- Every colouring comes from a respecting set. -/
theorem exists_setTrace_eq {v w : List Bool} {W : List (Slab RibbonCat.sig)}
    (h : IsPath v W w) {c : List Bool} (hc : c.length = w.length) {t : List (List Bool)}
    (ht : t ∈ colourTraces (piecesOf W) c) :
    ∃ Z : ℕ → ℕ → Prop, (∀ k s, W[k]? = some s → RespectsSlab Z k s) ∧
      setTrace Z W = t ∧ setColours Z W.length 0 w.length = c := by
  induction W generalizing v t with
  | nil =>
    simp [colourTraces] at ht
    subst ht
    refine ⟨fun _ i => c.getD i false = true, by simp, rfl, ?_⟩
    refine List.ext_getElem (by simp [hc]) fun i h1 h2 => ?_
    simp [setColours, List.getElem?_eq_getElem h2]
  | cons s W ih =>
    obtain ⟨-, hW⟩ := h
    rw [piecesOf_cons, mem_colourTraces_append] at ht
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
    obtain ⟨Z, hZ, rfl, rfl⟩ := ih hW ht₁
    rw [getLastD_setTrace Z hW] at ht₂
    simp only [colourTraces, Multiset.map_singleton, Multiset.mem_bind,
      Multiset.mem_singleton] at ht₂
    obtain ⟨d, hd, rfl⟩ := ht₂
    have hlen : d.length = s.src.length := by
      have := (pieceColours_shift (nextLine_slabPiece s) (c := setColours Z 0 0 s.tgt.length)
        (by simp [lineOf]) [] []).2 d hd
      simpa [lineOf] using this
    let Z' : ℕ → ℕ → Prop := fun k i =>
      match k with
      | 0 => d.getD i false = true
      | k + 1 => Z k i
    have hd' : setColours Z' 0 0 s.src.length = d := by
      refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
      simp [Z', setColours, List.getElem?_eq_getElem h2]
    refine ⟨Z', fun k t hk => ?_, ?_, rfl⟩
    · cases k with
      | zero =>
        obtain rfl : s = t := by simpa using hk
        rw [respectsSlab_iff_mem_pieceColours, hd']
        exact hd
      | succ k => exact hZ k t (by simpa using hk)
    · simp only [setTrace, hd']
      rfl

/-- Two sets give one trace when they agree at the points below the pieces. -/
theorem setTrace_eq_iff {Z Z' : ℕ → ℕ → Prop} {v w : List Bool}
    {W : List (Slab RibbonCat.sig)} (h : IsPath v W w) :
    setTrace Z W = setTrace Z' W ↔
      ∀ k < W.length, ∀ l, IsPath v (W.take k) l → ∀ i < l.length, (Z k i ↔ Z' k i) := by
  induction W generalizing v Z Z' with
  | nil => simp [setTrace]
  | cons s W ih =>
    obtain ⟨rfl, h2⟩ := h
    simp only [setTrace, List.append_singleton_inj, setColours_eq_iff, ih h2, Nat.zero_add]
    constructor
    · rintro ⟨h', h0⟩ k hk l hl i hi
      cases k with
      | zero => exact h0 i (by simpa [show s.src = l from hl] using hi)
      | succ k => exact h' k (by simpa using hk) l hl.2 i hi
    · intro h'
      exact ⟨fun k hk l hl => h' (k + 1) (by simpa using hk) l ⟨rfl, hl⟩,
        fun i hi => h' 0 (by simp) s.src rfl i hi⟩

/-- **A closed word is linked exactly when it has at most two colourings.** -/
theorem isLinked_iff_card_colourEnds {W : List (Slab RibbonCat.sig)} (hW : IsPath [] W []) :
    IsLinked W ↔ (colourEnds (piecesOf W) []).card ≤ 2 := by
  rw [← card_colourTraces, ← Multiset.toFinset_card_of_nodup (nodup_colourTraces _ _)]
  have hconst : ∀ b : Prop, ∀ k s, W[k]? = some s → RespectsSlab (fun _ _ => b) k s := by
    intro b k s _
    obtain ⟨l, g, r⟩ := s
    cases g <;> simp [RespectsSlab]
  have hmem : ∀ Z : ℕ → ℕ → Prop, (∀ k s, W[k]? = some s → RespectsSlab Z k s) →
      setTrace Z W ∈ (colourTraces (piecesOf W) []).toFinset := fun Z hZ => by
    have := setTrace_mem_colourTraces hW hZ
    simpa [setColours] using this
  have hlt : ∀ {k i}, IsPoint W k i → k < W.length := by
    rintro k i ⟨l, hk, hl, hi⟩
    refine lt_of_le_of_ne hk fun e => ?_
    subst e
    rw [List.take_length] at hl
    rw [RibbonCat.isPath_tgt_unique hl hW] at hi
    simp at hi
  constructor
  · intro hlink
    refine le_trans (Finset.card_le_card (t := {setTrace (fun _ _ => True) W,
      setTrace (fun _ _ => False) W}) fun t ht => ?_) Finset.card_le_two
    obtain ⟨Z, hZ, rfl, -⟩ := exists_setTrace_eq hW (c := []) rfl (by simpa using ht)
    rw [Finset.mem_insert, Finset.mem_singleton, setTrace_eq_iff hW, setTrace_eq_iff hW]
    by_cases h : ∃ k i, IsPoint W k i ∧ Z k i
    · obtain ⟨k₀, i₀, hp, hz⟩ := h
      exact .inl fun k hk l hl i hi =>
        iff_true_intro ((hlink Z hZ k i k₀ i₀ ⟨l, hk.le, hl, hi⟩ hp).2 hz)
    · exact .inr fun k hk l hl i hi => iff_false_intro fun hz =>
        h ⟨k, i, ⟨l, hk.le, hl, hi⟩, hz⟩
  · intro hcard Z hZ k i k' i' hp hp'
    by_contra hne
    have h3 : ({setTrace (fun _ _ => True) W, setTrace (fun _ _ => False) W, setTrace Z W} :
        Finset _).card = 3 := by
      obtain ⟨l, -, hl, hi⟩ := id hp
      obtain ⟨l', -, hl', hi'⟩ := id hp'
      refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
      all_goals rw [Ne, setTrace_eq_iff hW]
      · exact fun h => (h k (hlt hp) l hl i hi).1 trivial
      · exact fun h => hne (iff_of_true ((h k (hlt hp) l hl i hi).1 trivial)
          ((h k' (hlt hp') l' hl' i' hi').1 trivial))
      · exact fun h => hne (iff_of_false (h k (hlt hp) l hl i hi).2
          (h k' (hlt hp') l' hl' i' hi').2)
    have hsub := Finset.card_le_card
      (show ({setTrace (fun _ _ => True) W, setTrace (fun _ _ => False) W, setTrace Z W} :
        Finset _) ⊆ (colourTraces (piecesOf W) []).toFinset by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hmem _ (hconst True), hmem _ (hconst False), hmem Z hZ⟩)
    omega

/-- **Steps keep linked words linked.** -/
theorem IsLinked.of_wordSteps {W W' : List (Slab RibbonCat.sig)}
    (h : WordSteps [] [] W W') (hW : IsPath [] W []) (hW' : IsPath [] W' [])
    (hl : IsLinked W) : IsLinked W' := by
  rw [isLinked_iff_card_colourEnds hW']
  rw [isLinked_iff_card_colourEnds hW] at hl
  rwa [← colourEnds_eq_of_windowEquiv (windowEquiv_of_wordSteps h) (c := []) rfl]

end BorderedKnot
