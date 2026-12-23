import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Coherence.Exchange
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Stacks

/-!
# Coherence: brackets do not matter

All diagrams of one word of slabs between the same bracketed words have the same value, for an
associator. With `exists_slabWord_eq`, every word of slabs between bracketed words
has one value.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.sameValue_of_moves`: runs of moves.
* `FiniteTypeFoundations.QTangleDecomposition.sameValue_conjugated`: one level between two runs.
* `FiniteTypeFoundations.wordsAgree_self`: brackets do not matter.
-/

noncomputable section

namespace FiniteTypeFoundations

open Kontsevich StrandChord StrandChord.CompletedChordAlgebra
open Autonomous.WordCat (Slab IsPath)
open TangleB (RibbonCat)

/-- A list has moves only, or a first level that is none. -/
theorem forall_isMove_or_exists_first :
    ∀ ls : List Level, (∀ l ∈ ls, IsMove l) ∨
      ∃ M L rest, ls = M ++ L :: rest ∧ (∀ l ∈ M, IsMove l) ∧ ¬ IsMove L
  | [] => Or.inl (by simp)
  | l :: ls => by
    by_cases h : IsMove l
    · rcases forall_isMove_or_exists_first ls with hm | ⟨M, L, rest, e, hM, hL⟩
      · exact Or.inl (by simpa [h] using hm)
      · exact Or.inr ⟨l :: M, L, rest, by simp [e], by simpa [h] using hM, hL⟩
    · exact Or.inr ⟨[], l, ls, rfl, by simp, h⟩

/-- A map with the indices that ignores them. -/
theorem mapIdx_eq_map_of_forall {α β : Type*} {f : ℕ → α → β} {g : α → β} (l : List α)
    (h : ∀ i < l.length, ∀ a, f i a = g a) : l.mapIdx f = l.map g :=
  List.ext_getElem (by simp) fun i h1 _ => by
    rw [List.length_mapIdx] at h1
    simp [h i h1]

/-- All signs along a run of moves are those of its top word. -/
theorem signList_of_mem_moves : ∀ {ls : List Level} {t b : NonAssocWord Bool},
    IsChainOf ls t b → (∀ l ∈ ls, IsMove l) → ∀ l ∈ ls,
      Level.signList l.top = Level.signList t ∧ Level.signList l.bottom = Level.signList t := by
  intro ls
  induction ls with
  | nil => simp
  | cons a ls ih =>
    intro t b hc hm l hl
    obtain ⟨rfl, hc'⟩ := isChainOf_cons.1 hc
    have ha := (hm a (List.mem_cons_self ..)).signList_eq
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨rfl, ha.symm⟩
    · rw [ha]
      exact ih hc' (fun l' h' => hm l' (List.mem_cons_of_mem _ h')) l hl

/-- Moves have no minimum. -/
theorem cupPoints_moves {ls : List Level} (h : ∀ l ∈ ls, IsMove l) : cupPoints ls = [] := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    obtain ⟨rev, t, i, A, B, C, hi, e⟩ := h a (List.mem_cons_self ..)
    simp [cupPoints, e, ih fun l hl => h l (List.mem_cons_of_mem _ hl)]

/-- A move is drawn with vertical strands. -/
theorem IsMove.row_eq {l : Level} (h : IsMove l) :
    l.shape.row = List.replicate l.shape.width .id := by
  obtain ⟨rev, t, i, A, B, C, hi, e⟩ := h
  rw [e]
  rfl

/-- The signs at the ends of the slab of a level. -/
theorem boundarySigns_of_levelSlab {L : Level} {s : Slab RibbonCat.sig}
    (h : levelSlab L = some s) :
    boundarySigns L.bottom = s.src ∧ boundarySigns L.top = s.tgt := by
  have hp := isPath_levelSlab L
  rw [h] at hp
  obtain ⟨h1, h2⟩ := hp
  exact ⟨h1, h2.symm⟩

/-- Levels with one slab have the same signs and the same piece at the same place. -/
theorem levelSlab_data {L L' : Level} {s : Slab RibbonCat.sig} (h : levelSlab L = some s)
    (h' : levelSlab L' = some s) :
    Level.signList L.top = Level.signList L'.top ∧
      Level.signList L.bottom = Level.signList L'.bottom ∧
      ∃ (t t' : FreeMagma Unit) (i : ℕ) (hi : i < t.length) (hi' : i < t'.length),
        t.length = t'.length ∧
        ((∃ pos, L.shape = .crossing pos t i (hi := hi) ∧
            L'.shape = .crossing pos t' i (hi := hi')) ∨
          (L.shape = .cap t i (hi := hi) ∧ L'.shape = .cap t' i (hi := hi')) ∨
          (L.shape = .cup t i (hi := hi) ∧ L'.shape = .cup t' i (hi := hi'))) := by
  obtain ⟨b1, t1⟩ := boundarySigns_of_levelSlab h
  obtain ⟨b2, t2⟩ := boundarySigns_of_levelSlab h'
  have inj := List.map_injective_iff.2 (fun _ _ => Bool.not_inj : Function.Injective not)
  have et : Level.signList L.top = Level.signList L'.top := inj (t1.trans t2.symm)
  have eb : Level.signList L.bottom = Level.signList L'.bottom := inj (b1.trans b2.symm)
  refine ⟨et, eb, ?_⟩
  have wl : (Level.signList L.top).length = L.shape.above.length ∧
      (Level.signList L.bottom).length = L.shape.below.length :=
    ⟨(Level.Shape.dirs_of_orientedRow L.oriented).1,
      (Level.Shape.dirs_of_orientedRow L.oriented).2.1⟩
  have wl' : (Level.signList L'.top).length = L'.shape.above.length ∧
      (Level.signList L'.bottom).length = L'.shape.below.length :=
    ⟨(Level.Shape.dirs_of_orientedRow L'.oriented).1,
      (Level.Shape.dirs_of_orientedRow L'.oriented).2.1⟩
  rw [← et, ← eb] at wl'
  have e := h.trans h'.symm
  obtain ⟨sh, T, B, _, _, _⟩ := L
  obtain ⟨sh', T', B', _, _, _⟩ := L'
  dsimp only at et eb wl wl' e
  cases sh with
  | @move rev t i A B C hp => simp [levelSlab] at h
  | @crossing pos t i hp =>
    cases sh' with
    | @move rev t i A B C hp => simp [levelSlab] at h'
    | @crossing pos' t' i' hp' =>
      obtain ⟨w1, w2⟩ := Level.Shape.width_crossing pos t i hp
      obtain ⟨w1', w2'⟩ := Level.Shape.width_crossing pos' t' i' hp'
      have : i < t.length := hp
      have : i' < t'.length := hp'
      simp only [levelSlab, Option.some.injEq, Slab.mk.injEq, Autonomous.WordCat.Gen.box.injEq,
        Prod.mk.injEq, et] at e
      obtain ⟨el, ⟨rfl, -⟩, -⟩ := e
      have el' := congrArg List.length el
      simp only [List.length_take, List.length_map, ← et] at el'
      obtain rfl : i = i' := by omega
      exact ⟨t, t', i, hp, hp', by omega, Or.inl ⟨pos, rfl, rfl⟩⟩
    | @cap t' i' hp' => simp [levelSlab] at e
    | @cup t' i' hp' => simp [levelSlab] at e
  | @cap t i hp =>
    cases sh' with
    | @move rev t i A B C hp => simp [levelSlab] at h'
    | @crossing pos' t' i' hp' => simp [levelSlab] at e
    | @cap t' i' hp' =>
      obtain ⟨w1, w2⟩ := Level.Shape.width_cap t i hp
      obtain ⟨w1', w2'⟩ := Level.Shape.width_cap t' i' hp'
      have : i < t.length := hp
      have : i' < t'.length := hp'
      simp only [levelSlab, Option.some.injEq, Slab.mk.injEq, et] at e
      obtain ⟨el, -, -⟩ := e
      have el' := congrArg List.length el
      simp only [List.length_take, List.length_map, ← et] at el'
      obtain rfl : i = i' := by omega
      exact ⟨t, t', i, hp, hp', by omega, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    | @cup t' i' hp' => simp [levelSlab] at e
  | @cup t i hp =>
    cases sh' with
    | @move rev t i A B C hp => simp [levelSlab] at h'
    | @crossing pos' t' i' hp' => simp [levelSlab] at e
    | @cap t' i' hp' => simp [levelSlab] at e
    | @cup t' i' hp' =>
      obtain ⟨w1, w2⟩ := Level.Shape.width_cup t i hp
      obtain ⟨w1', w2'⟩ := Level.Shape.width_cup t' i' hp'
      have : i < t.length := hp
      have : i' < t'.length := hp'
      simp only [levelSlab, Option.some.injEq, Slab.mk.injEq, eb] at e
      obtain ⟨el, -, -⟩ := e
      have el' := congrArg List.length el
      simp only [List.length_take, List.length_map, ← eb] at el'
      obtain rfl : i = i' := by omega
      exact ⟨t, t', i, hp, hp', by omega, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- Levels with one slab have the same row and the same minima. -/
theorem row_eq_of_levelSlab {L L' : Level} {s : Slab RibbonCat.sig} (h : levelSlab L = some s)
    (h' : levelSlab L' = some s) :
    L.shape.row = L'.shape.row ∧ cupPoints [L] = cupPoints [L'] := by
  obtain ⟨-, -, t, t', i, hi, hi', et, ⟨pos, e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩⟩ := levelSlab_data h h' <;>
    simp [cupPoints, e, e', Level.Shape.row, et]

namespace QTangleDecomposition

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {R : Type*}
  [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)} {D : QTangleDecomposition X}
  {D' : QTangleDecomposition Y}

omit [Fintype X] [DecidableEq X] in
/-- Moves expand the diagram without levels. -/
theorem isExpansion_moves {n : ℕ} {E₀ : QTangleDecomposition (Fin n)} (hm : ∀ l ∈ D.levels, IsMove l)
    (h0 : E₀.levels = []) (ht : Level.signList E₀.top = Level.signList D.top) :
    D.IsExpansion E₀ (fun _ => 0) := by
  have hc : IsChainOf D.levels D.top D.bottom := D.joins
  have hd : ∀ j ≤ D.levels.length,
      (QTangle.dirs D.top D.levels).getD j [] = Level.signList D.top := by
    rintro (_ | j) hj
    · simp [QTangle.dirs]
    · rw [QTangle.getD_dirs_bottom (t := D.top) hj]
      exact (signList_of_mem_moves hc hm _ (List.getElem_mem _)).2
  refine ⟨rfl, by rw [h0]; rfl, fun j hj => ?_, fun j hj => Or.inl ⟨rfl, ?_⟩⟩
  · rw [hd j hj, ← ht]
    simp [QTangle.dirs, h0]
  · rw [QTangle.getD_rows hj, (hm _ (List.getElem_mem hj)).row_eq, hd j hj.le]
    congr 1
    rw [← hd j hj.le]
    exact (D.width_eq_length_dirs ⟨j, hj⟩).symm

omit [Fintype X] in
/-- The levels of a run of moves on `N` strands. -/
theorem value_moves {n : ℕ} {E₀ : QTangleDecomposition (Fin n)} (hm : ∀ l ∈ D.levels, IsMove l)
    (h : D.IsExpansion E₀ fun _ => 0) (hΦ : IsAssociator R Φ) :
    glue R h.column (fun _ => false) (List.ofFn (D.levelValue Φ)).prod =
      pull R (cutStrands E₀ (Level.signList D.top).length 0)
        ((wordComb hΦ (Level.signList D.top).length D.top *
          (wordComb hΦ (Level.signList D.top).length D.bottom)⁻¹ :
            (CompletedChordAlgebra R (Fin (Level.signList D.top).length))ˣ) :
          CompletedChordAlgebra R (Fin (Level.signList D.top).length)) := by
  have hc : IsChainOf D.levels D.top D.bottom := D.joins
  have hN : ∀ l ∈ D.levels, l.shape.width ≤ (Level.signList D.top).length := fun l hl => by
    rw [← (signList_of_mem_moves hc hm l hl).1, length_signList, l.unsigned_top]
    rfl
  rw [h.glue_column_prod Φ hN, ← prod_placedValue_moves hΦ _ hc hm le_rfl, map_list_prod,
    List.map_map]
  exact congrArg List.prod (mapIdx_eq_map_of_forall _ fun _ _ _ => rfl)

/-- **Runs of moves between the same words have the same value.** -/
theorem sameValue_of_moves (hΦ : IsAssociator R Φ) (hm : ∀ l ∈ D.levels, IsMove l)
    (hm' : ∀ l ∈ D'.levels, IsMove l) (ht : D.top = D'.top) (hb : D.bottom = D'.bottom) :
    SameValue Φ D D' := by
  obtain ⟨n, E₀, h0, ht0, -⟩ := exists_of_levels D.top D.top [] (by simp)
  have h := isExpansion_moves hm h0 (by rw [ht0])
  have h' := isExpansion_moves hm' h0 (by rw [ht0, ht])
  refine h.sameValue h' (fun y => closed_eq_false_of_length_le_one (by simp [h0]) y) ht hb
    (by simp [cupPoints_moves hm, h0, cupPoints]) (by simp [cupPoints_moves hm', h0, cupPoints]) ?_
  rw [value_moves hm h hΦ, value_moves hm' h' hΦ, ← ht, ← hb]

omit [Fintype X] [DecidableEq X] in
/-- A level between two runs of moves expands a diagram of one level with the same signs and
row. -/
theorem isExpansion_conjugated {n : ℕ} {E₀ : QTangleDecomposition (Fin n)} {M N : List Level}
    {L L₀ : Level} (hl : D.levels = M ++ L :: N) (hM : ∀ l ∈ M, IsMove l) (hN : ∀ l ∈ N, IsMove l)
    (h0 : E₀.levels = [L₀]) (ht : Level.signList L.top = Level.signList L₀.top)
    (hb : Level.signList L.bottom = Level.signList L₀.bottom)
    (hr : L.shape.row = L₀.shape.row) :
    D.IsExpansion E₀ (fun j => if j ≤ M.length then 0 else 1) := by
  have hc : IsChainOf D.levels D.top D.bottom := D.joins
  rw [hl, isChainOf_append] at hc
  obtain ⟨m, hcM, hc⟩ := hc
  obtain ⟨rfl, hcN⟩ := isChainOf_cons.1 hc
  have hlen : D.levels.length = M.length + (N.length + 1) := by simp [hl]
  have hj0 : 0 < E₀.levels.length := by simp [h0]
  have h00 : (QTangle.dirs E₀.top E₀.levels).getD 0 [] = Level.signList L₀.top := by
    rw [QTangle.getD_dirs_top E₀.joins hj0]
    simp [h0]
  have h01 : (QTangle.dirs E₀.top E₀.levels).getD 1 [] = Level.signList L₀.bottom := by
    rw [QTangle.getD_dirs_bottom (t := E₀.top) hj0]
    simp [h0]
  have hd : ∀ j ≤ D.levels.length, (QTangle.dirs D.top D.levels).getD j [] =
      if j ≤ M.length then Level.signList L₀.top else Level.signList L₀.bottom := by
    intro j hj
    by_cases hjm : j ≤ M.length
    · rw [if_pos hjm, QTangle.getD_dirs_top D.joins (by omega), ← ht]
      simp only [hl]
      rcases Nat.lt_or_eq_of_le hjm with hlt | rfl
      · rw [List.getElem_append_left hlt,
          (signList_of_mem_moves hcM hM _ (List.getElem_mem hlt)).1]
        exact signList_eq_of_moves hcM hM
      · simp
    · obtain ⟨k, rfl⟩ : ∃ k, j = M.length + k + 1 := ⟨j - M.length - 1, by omega⟩
      rw [if_neg hjm, QTangle.getD_dirs_bottom (t := D.top) (by omega), ← hb]
      simp only [hl]
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rcases k with _ | k
      · simp
      · simp only [List.getElem_cons_succ]
        exact (signList_of_mem_moves hcN hN _ (List.getElem_mem _)).2
  refine ⟨by simp, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [if_neg (by omega), h0]
    rfl
  · rw [hd j hj]
    split_ifs
    exacts [h00.symm, h01.symm]
  · rw [QTangle.getD_rows hj]
    by_cases hjm : j = M.length
    · subst hjm
      refine Or.inr ⟨by simp, ?_⟩
      rw [if_pos le_rfl, QTangle.getD_rows hj0]
      simp only [hl, h0, List.getElem_cons_zero]
      rw [List.getElem_append_right le_rfl]
      simp [hr]
    · refine Or.inl ⟨by split_ifs <;> omega, ?_⟩
      have hmove : IsMove D.levels[j] := by
        simp only [hl]
        rcases Nat.lt_or_ge j M.length with hlt | hge
        · rw [List.getElem_append_left hlt]
          exact hM _ (List.getElem_mem _)
        · obtain ⟨k, rfl⟩ : ∃ k, j = M.length + (k + 1) := ⟨j - M.length - 1, by omega⟩
          rw [List.getElem_append_right (by omega)]
          simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ]
          exact hN _ (List.getElem_mem _)
      rw [hmove.row_eq]
      congr 1
      exact (D.width_eq_length_dirs ⟨j, hj⟩).symm

omit [Fintype X] in
/-- The levels of a level between two runs of moves glue to a bridge. -/
theorem value_conjugated {n : ℕ} {E₀ : QTangleDecomposition (Fin n)} {M N : List Level}
    {L : Level} (hl : D.levels = M ++ L :: N) (hM : ∀ l ∈ M, IsMove l) (hN : ∀ l ∈ N, IsMove l)
    (h : D.IsExpansion E₀ fun j => if j ≤ M.length then 0 else 1) (hΦ : IsAssociator R Φ)
    {W : ℕ} (hT : (Level.signList L.top).length ≤ W) (hB : (Level.signList L.bottom).length ≤ W) :
    glue R h.column (fun _ => false) (List.ofFn (D.levelValue Φ)).prod =
      bridge E₀ hΦ W (wordComb hΦ W D.top) (wordComb hΦ W D.bottom) L := by
  have hc : IsChainOf D.levels D.top D.bottom := D.joins
  rw [hl, isChainOf_append] at hc
  obtain ⟨m, hcM, hc⟩ := hc
  obtain ⟨rfl, hcN⟩ := isChainOf_cons.1 hc
  have eM := signList_eq_of_moves hcM hM
  have hwl : ∀ l : Level, l.shape.width = (Level.signList l.top).length := fun l => by
    rw [length_signList, l.unsigned_top]
    rfl
  have hwidth : ∀ l ∈ D.levels, l.shape.width ≤ W := by
    intro l hlm
    rw [hl, List.mem_append, List.mem_cons] at hlm
    rw [hwl]
    rcases hlm with hlm | rfl | hlm
    · rw [(signList_of_mem_moves hcM hM l hlm).1, eM]
      exact hT
    · exact hT
    · rw [(signList_of_mem_moves hcN hN l hlm).1]
      exact hB
  rw [h.glue_column_prod Φ hwidth, hl, List.mapIdx_append, List.mapIdx_cons, List.prod_append,
    List.prod_cons]
  simp only [Nat.zero_add, le_refl, if_true, bridge]
  rw [← mul_assoc, map_mul, ← prod_placedValue_moves hΦ W hcM hM (by rw [eM]; exact hT),
    ← prod_placedValue_moves hΦ W hcN hN hB, map_list_prod, map_list_prod, List.map_map,
    List.map_map]
  congr 1
  · congr 2
    exact mapIdx_eq_map_of_forall _ fun j hj _ => by rw [if_pos hj.le]; rfl
  · congr 1
    exact mapIdx_eq_map_of_forall _ fun j _ _ => by rw [if_neg (by omega)]; rfl

omit [Fintype X] [DecidableEq X] in
/-- The minima of a level between two runs of moves. -/
theorem cupPoints_conjugated {M N : List Level} {L : Level} (hl : D.levels = M ++ L :: N)
    (hM : ∀ l ∈ M, IsMove l) (hN : ∀ l ∈ N, IsMove l) :
    (cupPoints D.levels).map (shade fun j => if j ≤ M.length then 0 else 1) = cupPoints [L] := by
  rw [hl, cupPoints_append, cupPoints_moves hM, List.nil_append,
    show L :: N = [L] ++ N from rfl, cupPoints_append, cupPoints_moves hN]
  simp only [List.map_nil, List.append_nil, List.map_map]
  conv_rhs => rw [← List.map_id (cupPoints [L])]
  refine List.map_congr_left fun s hs => ?_
  have := fst_lt_of_mem_cupPoints hs
  simp only [List.length_singleton, Nat.lt_one_iff] at this
  simp [shade, this, Prod.ext_iff]

/-- **A level between two runs of moves: only its slab and the outer words matter.** -/
theorem sameValue_conjugated (hΦ : IsAssociator R Φ) {M N M' N' : List Level} {L L' : Level}
    {s : Slab RibbonCat.sig} (hs : levelSlab L = some s) (hs' : levelSlab L' = some s)
    (hl : D.levels = M ++ L :: N) (hl' : D'.levels = M' ++ L' :: N')
    (hM : ∀ l ∈ M, IsMove l) (hN : ∀ l ∈ N, IsMove l) (hM' : ∀ l ∈ M', IsMove l)
    (hN' : ∀ l ∈ N', IsMove l) (ht : D.top = D'.top) (hb : D.bottom = D'.bottom) :
    SameValue Φ D D' := by
  obtain ⟨n, E₀, h0, -, -⟩ := exists_of_levels L.top L.bottom [L] (by simp)
  obtain ⟨er, ec⟩ := row_eq_of_levelSlab hs hs'
  obtain ⟨et, eb, t, t', i, hi, hi', etl, hk⟩ := levelSlab_data hs hs'
  have h := isExpansion_conjugated hl hM hN h0 rfl rfl rfl
  have h' := isExpansion_conjugated hl' hM' hN' h0 et.symm eb.symm er.symm
  have w := (Level.Shape.dirs_of_orientedRow L.oriented)
  refine h.sameValue h' (fun y => closed_eq_false_of_length_le_one (by simp [h0]) y) ht hb
    (by rw [cupPoints_conjugated hl hM hN, h0])
    (by rw [cupPoints_conjugated hl' hM' hN', h0, ec]) ?_
  have w1 := w.1
  have w2 := w.2.1
  rcases hk with ⟨pos, e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] at w1 w2
  · obtain ⟨x1, x2⟩ := Level.Shape.width_crossing pos t i hi
    rw [value_conjugated hl hM hN h hΦ (W := t.length + 1) (by omega) (by omega),
      value_conjugated hl' hM' hN' h' hΦ (W := t.length + 1) (by rw [← et]; omega)
        (by rw [← eb]; omega), ← ht, ← hb]
    exact glue_bridge_crossing hΦ h0 e e e' rfl rfl (by omega) _ _
  · obtain ⟨x1, x2⟩ := Level.Shape.width_cap t i hi
    rw [value_conjugated hl hM hN h hΦ (W := t.length + 1) (by omega) (by omega),
      value_conjugated hl' hM' hN' h' hΦ (W := t.length + 1) (by rw [← et]; omega)
        (by rw [← eb]; omega), ← ht, ← hb]
    exact glue_bridge_cap hΦ h0 e e e' rfl rfl (by omega) _ _
  · obtain ⟨x1, x2⟩ := Level.Shape.width_cup t i hi
    rw [value_conjugated hl hM hN h hΦ (W := t.length + 1) (by omega) (by omega),
      value_conjugated hl' hM' hN' h' hΦ (W := t.length + 1) (by rw [← et]; omega)
        (by rw [← eb]; omega), ← ht, ← hb]
    exact glue_bridge_cup hΦ h0 e e e' rfl rfl (by omega) _ _

/-- **Diagrams of one word of slabs between the same words have the same value.** -/
theorem sameValue_of_slabWord_eq (hΦ : IsAssociator R Φ) :
    ∀ (k : ℕ) (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      (D : QTangleDecomposition X) (D' : QTangleDecomposition Y), D.slabWord.length = k →
      D.slabWord = D'.slabWord → D.top = D'.top → D.bottom = D'.bottom → SameValue Φ D D' := by
  intro k
  induction k with
  | zero =>
    intro X Y _ _ _ _ D D' hk hw ht hb
    have hmoves : ∀ {Z : Type} (E : QTangleDecomposition Z), E.slabWord = [] →
        ∀ l ∈ E.levels, IsMove l := by
      intro Z E hE l hl
      by_contra hno
      obtain ⟨s, hs⟩ := exists_levelSlab_eq_some hno
      rw [slabWord, List.flatten_eq_nil_iff] at hE
      have := hE (levelSlab l).toList (List.mem_reverse.2 (List.mem_map.2 ⟨l, hl, rfl⟩))
      simp [hs] at this
    have h0 := List.length_eq_zero_iff.1 hk
    exact sameValue_of_moves hΦ (hmoves D h0) (hmoves D' (hw ▸ h0)) ht hb
  | succ k ih =>
    intro X Y _ _ _ _ D D' hk hw ht hb
    have split : ∀ {Z : Type} (E : QTangleDecomposition Z), E.slabWord.length = k + 1 →
        ∃ M L rest s, E.levels = M ++ L :: rest ∧ (∀ l ∈ M, IsMove l) ∧ levelSlab L = some s ∧
          E.slabWord = (rest.map fun l => (levelSlab l).toList).reverse.flatten ++ [s] := by
      intro Z E hE
      rcases forall_isMove_or_exists_first E.levels with hm | ⟨M, L, rest, e, hM, hL⟩
      · rw [slabWord, flatten_slabs_moves hm] at hE
        simp at hE
      · obtain ⟨s, hs⟩ := exists_levelSlab_eq_some hL
        refine ⟨M, L, rest, s, e, hM, hs, ?_⟩
        rw [slabWord, e, ← List.singleton_append (l := rest), flatten_slabs_append,
          flatten_slabs_append, flatten_slabs_moves hM]
        simp [hs]
    obtain ⟨M, L, rest, s, hl, hM, hs, hwD⟩ := split D hk
    obtain ⟨M', L', rest', s', hl', hM', hs', hwD'⟩ := split D' (hw ▸ hk)
    obtain ⟨hrest, hss⟩ : _ ∧ s = s' := by
      have := hwD.symm.trans (hw.trans hwD')
      exact List.append_singleton_inj.1 this
    subst hss
    obtain ⟨-, eb, -⟩ := levelSlab_data hs hs'
    obtain ⟨N, hN, hNm⟩ := exists_moves eb.symm
    have hc : IsChainOf D.levels D.top D.bottom := D.joins
    have hc' : IsChainOf D'.levels D'.top D'.bottom := D'.joins
    rw [hl, isChainOf_append] at hc
    rw [hl', isChainOf_append] at hc'
    obtain ⟨m, hcM, hc⟩ := hc
    obtain ⟨m', hcM', hc'⟩ := hc'
    obtain ⟨rfl, hcR⟩ := isChainOf_cons.1 hc
    obtain ⟨rfl, hcR'⟩ := isChainOf_cons.1 hc'
    have cA : IsChainOf (M ++ [L]) D.top L.bottom :=
      isChainOf_append.2 ⟨_, hcM, isChainOf_cons.2 ⟨rfl, isChainOf_nil.2 rfl⟩⟩
    have cA' : IsChainOf (M' ++ L' :: N) D'.top L.bottom :=
      isChainOf_append.2 ⟨_, hcM', isChainOf_cons.2 ⟨rfl, hN⟩⟩
    have cA'' : IsChainOf (M' ++ [L']) D'.top L'.bottom :=
      isChainOf_append.2 ⟨_, hcM', isChainOf_cons.2 ⟨rfl, isChainOf_nil.2 rfl⟩⟩
    have cB' : IsChainOf (N ++ rest) L'.bottom D.bottom := isChainOf_append.2 ⟨_, hN, hcR⟩
    have cF : IsChainOf (M' ++ L' :: N ++ rest) D'.top D.bottom :=
      isChainOf_append.2 ⟨_, cA', hcR⟩
    obtain ⟨a, A, la, ta, ba⟩ := exists_of_levels _ _ _ cA
    obtain ⟨a', A', la', ta', ba'⟩ := exists_of_levels _ _ _ cA'
    obtain ⟨a'', A'', la'', ta'', ba''⟩ := exists_of_levels _ _ _ cA''
    obtain ⟨r, B, lb, tb, bb⟩ := exists_of_levels _ _ _ hcR
    obtain ⟨r', B', lb', tb', bb'⟩ := exists_of_levels _ _ _ hcR'
    obtain ⟨r'', B'', lb'', tb'', bb''⟩ := exists_of_levels _ _ _ cB'
    obtain ⟨f, F, lf, tf, bf⟩ := exists_of_levels _ _ _ cF
    obtain ⟨c, hS⟩ := exists_isLinkedStack (D := D) (A := A) (B := B) (by simp [hl, la, lb]) ta.symm
      (ba.trans tb.symm) bb.symm
    obtain ⟨c', hS'⟩ := exists_isLinkedStack (D := F) (A := A') (B := B)
      (by simp [lf, la', lb]) (tf.trans ta'.symm)
      (ba'.trans tb.symm) (bf.trans bb.symm)
    obtain ⟨d, hT⟩ := exists_isLinkedStack (D := F) (A := A'') (B := B'') (by simp [lf, la'', lb''])
      (tf.trans ta''.symm) (ba''.trans tb''.symm) (bf.trans bb''.symm)
    obtain ⟨d', hT'⟩ := exists_isLinkedStack (D := D') (A := A'') (B := B')
      (by simp [hl', la'', lb']) ta''.symm
      (ba''.trans tb'.symm) bb'.symm
    have h1 : SameValue Φ A A' := sameValue_conjugated hΦ hs hs' (N := []) la la' hM (by simp)
      hM' hNm (ta.trans (ht.trans ta'.symm)) (ba.trans ba'.symm)
    have h2 : SameValue Φ B'' B' := by
      refine ih _ _ B'' B' ?_ ?_ (tb''.trans tb'.symm) (bb''.trans (hb.trans bb'.symm))
      · rw [slabWord, lb'', flatten_slabs_append, flatten_slabs_moves hNm, List.append_nil]
        rw [hwD, List.length_append, List.length_singleton] at hk
        omega
      · rw [slabWord, slabWord, lb'', lb', flatten_slabs_append, flatten_slabs_moves hNm,
          List.append_nil]
        exact hrest
    exact (SameValue.stack hS hS' h1 (SameValue.refl B)).trans
      (SameValue.stack hT hT' (SameValue.refl A'') h2)

end QTangleDecomposition

/-- **Brackets do not matter.** -/
theorem wordsAgree_self {R : Type*} [CommRing R] [Algebra ℚ R]
    {Φ : CompletedChordAlgebra R (Fin 3)} (hΦ : IsAssociator R Φ) (_hG : IsGroupLike Φ) (W : List (Slab RibbonCat.sig)) : WordsAgree Φ W W :=
  fun X Y _ _ _ _ D D' hD hD' ht hb =>
    QTangleDecomposition.sameValue_of_slabWord_eq hΦ _ X Y D D' rfl (hD.trans hD'.symm) ht hb

end FiniteTypeFoundations

end
