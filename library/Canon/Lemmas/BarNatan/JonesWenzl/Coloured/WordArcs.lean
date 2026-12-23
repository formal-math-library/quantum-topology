/-
The arc diagram of a word of crossings among vertical strands.
-/
import Canon.Khovanov.ColouredHomology.CrossingComplex
import Canon.Khovanov.JonesWenzlProjector.TwistComplex
import Canon.Lemmas.BarNatan.JonesWenzl.AboveCompose
import Canon.Lemmas.BarNatan.JonesWenzl.FarCommutation
import Canon.Lemmas.BarNatan.JonesWenzl.QuantumShift
import Canon.Lemmas.BarNatan.JonesWenzl.SignedCrossing

/-!
# The diagram of a braid word

The complex of a word of crossings is the operation of one planar arc diagram, with a hole for
every letter, on copies of the bracket of a crossing moved down by one in both degrees.  The arcs
of this diagram join, along each column, a letter to the next one touching the column.

## Main definitions

* `BarNatan.wordArcs`: the diagram; the first letter is the top hole.

## Main results

* `BarNatan.wordArcs_pair_between`, `BarNatan.wordArcs_pair_top`, `BarNatan.wordArcs_pair_bottom`:
  its arcs.
* `BarNatan.nonempty_braidWordComplex_wordArcs`: the complex of the word.
-/

open CategoryTheory

namespace BarNatan

/-! ### One letter on top of a diagram -/

section Arcs

variable {N : ℕ}

/-- The holes of a letter on top of a word of `L` letters, in the order of the word. -/
def letterSlots (L : ℕ) : (Σ s : Fin 2, Fin (![1, L] s)) ≃ Fin (L + 1) where
  toFun
    | ⟨⟨0, _⟩, _⟩ => 0
    | ⟨⟨1, _⟩, p⟩ => Fin.succ (n := L) p
  invFun := Fin.cases ⟨0, (0 : Fin 1)⟩ fun p => ⟨1, p⟩
  left_inv := by
    rintro ⟨⟨s, hs⟩, p⟩
    match s, hs, p with
    | 0, _, p =>
      obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
    | 1, _, p => exact Fin.cases_succ (n := L) p
  right_inv := Fin.cases rfl fun p => rfl

/-- A crossing and a diagram below it, as the contents of the two holes of a stack. -/
def letterParts (i : Fin (N - 1)) {L : ℕ} (W : ArcDiagram (Fin L) (fun _ => 4) (N + N)) :
    ∀ s : Fin 2, ArcDiagram (Fin (![1, L] s)) (fun _ => 4) (stackSizes N N N s)
  | ⟨0, _⟩ => crossingArcs i (by omega)
  | ⟨1, _⟩ => W

/-- The arcs of a crossingless tangle, without holes. -/
def flatArcs {a b : ℕ} (D : TemperleyLiebB.Diagram a b) :
    ArcDiagram (Fin 0) (fun _ => 4) (a + b) where
  pair := Sum.elim (fun q => Sum.inl ((Smoothing.ofDiagram D).pair q)) fun y => y.1.elim0
  pair_pair := by
    rintro (q | ⟨i, p⟩)
    · exact congrArg Sum.inl ((Smoothing.ofDiagram _).pair_pair q)
    · exact i.elim0
  pair_ne := by
    rintro (q | ⟨i, p⟩)
    · exact fun h => (Smoothing.ofDiagram _).pair_ne q (Sum.inl_injective h)
    · exact i.elim0
  loops := 0

/-- The diagram of a word: its letters stacked, the first on top. -/
def wordArcs : ∀ w : List (Fin (N - 1)), ArcDiagram (Fin w.length) (fun _ => 4) (N + N)
  | [] => flatArcs (TemperleyLiebB.Diagram.id N)
  | i :: w => ((stackArcs N N N).subst (letterParts i (wordArcs w))).reindex (letterSlots w.length)

/-- A crossingless tangle can be drawn. -/
theorem isDrawable_flatArcs {a b : ℕ} (D : TemperleyLiebB.Diagram a b) :
    (flatArcs D).IsDrawable := by
  refine (ArcDiagram.isDrawable_congr (D := (Smoothing.ofDiagram D).toArcDiagram)
    (D' := flatArcs D) ((Equiv.refl (Fin (a + b))).sumCongr (Equiv.equivOfIsEmpty _ _)) ?_ ?_).1
    (Smoothing.toArcDiagram_isDrawable _)
  · rintro (q | ⟨i, p⟩)
    · rfl
    · exact i.elim0
  · rintro (q | ⟨i, p⟩)
    · rfl
    · exact i.elim0

/-- The contents of the two holes can be drawn. -/
theorem isDrawable_letterParts (i : Fin (N - 1)) {L : ℕ}
    {W : ArcDiagram (Fin L) (fun _ => 4) (N + N)} (hW : W.IsDrawable) :
    ∀ s, (letterParts i W s).IsDrawable
  | ⟨0, _⟩ => isDrawable_crossingArcs _ _
  | ⟨1, _⟩ => hW

/-- The diagram of a word can be drawn. -/
theorem isDrawable_wordArcs : ∀ w : List (Fin (N - 1)), (wordArcs w).IsDrawable
  | [] => isDrawable_flatArcs _
  | i :: w => ((isDrawable_stackArcs N N N).subst
      (isDrawable_letterParts i (isDrawable_wordArcs w))).reindex _

variable (i : Fin (N - 1)) (w : List (Fin (N - 1)))

/-- A marked point of the stack of a letter on a word, as one of the longer word. -/
def letterEnd : ArcEnd (Σ s : Fin 2, Fin (![1, w.length] s)) (fun _ => 4) (N + N) →
    ArcEnd (Fin (i :: w).length) (fun _ => 4) (N + N) :=
  Sum.map id fun y => ⟨letterSlots w.length y.1, y.2⟩

/-- An arc of the stack is one of the longer word. -/
theorem wordArcs_cons_pair {x y : ArcEnd (Σ s : Fin 2, Fin (![1, w.length] s)) (fun _ => 4) (N + N)}
    (h : ((stackArcs N N N).subst (letterParts i (wordArcs w))).pair x = y) :
    (wordArcs (i :: w)).pair (letterEnd i w x) = letterEnd i w y := by
  have hj : ∀ z, (letterEnd i w z : ArcEnd (Fin (w.length + 1)) (fun _ => 4) (N + N)) =
      ArcDiagram.reindexEnd (letterSlots w.length) z := fun _ => rfl
  rw [← h]
  refine Eq.trans ?_ (hj _).symm
  change ArcDiagram.reindexEnd (letterSlots w.length)
    (((stackArcs N N N).subst (letterParts i (wordArcs w))).pair
      (ArcDiagram.reindexEndSymm (letterSlots w.length)
        (ArcDiagram.reindexEnd (letterSlots w.length) x))) = _
  rw [ArcDiagram.reindexEndSymm_reindexEnd]

/-- One step along a curve through the seams. -/
theorem iterate_step {α : Type*} {f : α → α} {z z' : α} (h : f z = z') (m : ℕ) {y : α}
    (h' : f^[m] z' = y) : f^[m + 1] z = y := by
  rw [Function.iterate_succ_apply, h, h']

/-- A letter touches the column of its left strand and the next one. -/
def Touches (i : Fin (N - 1)) (c : ℕ) : Prop := c = i.val ∨ c = i.val + 1

/-- The corner of a letter at the column `c` below it. -/
def lowerCorner (i : Fin (N - 1)) (c : ℕ) : Fin 4 := if c = i.val then 0 else 1

/-- The corner of a letter at the column `c` above it. -/
def upperCorner (i : Fin (N - 1)) (c : ℕ) : Fin 4 := if c = i.val then 3 else 2

/-- The crossing of a letter at a touched column, from below. -/
theorem crossPos_lowerCorner {i : Fin (N - 1)} {c : Fin N} (h : Touches i c) :
    crossPos (n := N) i.val (by omega) (lowerCorner i c) = Sum.inl c := by
  rcases h with h | h <;> simp [lowerCorner, crossPos, h, Fin.ext_iff]

/-- The crossing of a letter at a touched column, from above. -/
theorem crossPos_upperCorner {i : Fin (N - 1)} {c : Fin N} (h : Touches i c) :
    crossPos (n := N) i.val (by omega) (upperCorner i c) = Sum.inr c := by
  rcases h with h | h <;> simp [upperCorner, crossPos, h, Fin.ext_iff]

variable {i}

/-- A touched column runs from below into the lower corner. -/
theorem letterParts_pair_bottom {L : ℕ} (W : ArcDiagram (Fin L) (fun _ => 4) (N + N)) {c : Fin N}
    (h : Touches i c) :
    (letterParts i W 0).pair (Sum.inl (boundaryEquiv N N (Sum.inl c))) =
      Sum.inr ⟨(0 : Fin 1), lowerCorner i c⟩ := by
  rw [← crossPos_lowerCorner h]
  exact crossingArcs_pair_pos _ _ _

/-- A touched column runs from above into the upper corner. -/
theorem letterParts_pair_top {L : ℕ} (W : ArcDiagram (Fin L) (fun _ => 4) (N + N)) {c : Fin N}
    (h : Touches i c) :
    (letterParts i W 0).pair (Sum.inl (boundaryEquiv N N (Sum.inr c))) =
      Sum.inr ⟨(0 : Fin 1), upperCorner i c⟩ := by
  rw [← crossPos_upperCorner h]
  exact crossingArcs_pair_pos _ _ _

/-- An untouched column runs straight through a letter. -/
theorem letterParts_pair_straight {L : ℕ} (W : ArcDiagram (Fin L) (fun _ => 4) (N + N)) {c : Fin N}
    (h : ¬ Touches i c) :
    (letterParts i W 0).pair (Sum.inl (boundaryEquiv N N (Sum.inl c))) =
        Sum.inl (boundaryEquiv N N (Sum.inr c)) ∧
      (letterParts i W 0).pair (Sum.inl (boundaryEquiv N N (Sum.inr c))) =
        Sum.inl (boundaryEquiv N N (Sum.inl c)) :=
  crossingArcs_pair_straight _ _ c (fun e => h (Or.inl e)) fun e => h (Or.inr e)

/-- A marked point inside one of the two holes of the stack, as a point of the substitution. -/
abbrev insideEnd {L : ℕ} (s : Fin 2)
    (z : ArcEnd (Fin (![1, L] s)) (fun _ => 4) (stackSizes N N N s)) :
    ArcDiagram.SubstEnd (Fin 2) (stackSizes N N N) (N + N) (fun s => Fin (![1, L] s))
      (fun _ _ => 4) :=
  Sum.inr ⟨s, z⟩

variable (i)

/-- **A column touched by no letter runs straight through**, and one touched by some runs from
each edge into a letter. -/
theorem wordArcs_pair_outer : ∀ (w : List (Fin (N - 1))) (c : Fin N),
    ((∀ p : Fin w.length, ¬ Touches (w.get p) c) →
      (wordArcs w).pair (Sum.inl (boundaryEquiv N N (Sum.inr c))) =
          Sum.inl (boundaryEquiv N N (Sum.inl c)) ∧
        (wordArcs w).pair (Sum.inl (boundaryEquiv N N (Sum.inl c))) =
          Sum.inl (boundaryEquiv N N (Sum.inr c))) ∧
    (∀ p : Fin w.length, Touches (w.get p) c → (∀ r, r < p → ¬ Touches (w.get r) c) →
      (wordArcs w).pair (Sum.inl (boundaryEquiv N N (Sum.inr c))) =
        Sum.inr ⟨p, upperCorner (w.get p) c⟩) ∧
    (∀ p : Fin w.length, Touches (w.get p) c → (∀ r, p < r → ¬ Touches (w.get r) c) →
      (wordArcs w).pair (Sum.inl (boundaryEquiv N N (Sum.inl c))) =
        Sum.inr ⟨p, lowerCorner (w.get p) c⟩)
  | [], c => by
    refine ⟨fun _ => ?_, fun p => p.elim0, fun p => p.elim0⟩
    constructor <;>
      simp [wordArcs, flatArcs, Smoothing.ofDiagram, TemperleyLiebB.Diagram.id,
        TemperleyLiebB.idPartner]
  | i :: w, c => by
    obtain ⟨hno, htop, hbot⟩ := wordArcs_pair_outer w c
    refine ⟨fun h => ?_, fun p hp hlt => ?_, fun p hp hgt => ?_⟩
    · obtain ⟨e1, e2⟩ := hno fun p => h p.succ
      obtain ⟨s1, s2⟩ := letterParts_pair_straight (wordArcs w) (h 0)
      have hT : ((stackArcs N N N).subst (letterParts i (wordArcs w))).pair
          (Sum.inl (boundaryEquiv N N (Sum.inr c))) =
            Sum.inl (boundaryEquiv N N (Sum.inl c)) := by
        refine ArcDiagram.subst_pair_eq_of_iterate _ _ _ _ 4 ?_
        refine (congrArg _ (congrArg Sum.inl (stackArcs_pair_outer_top N N N c))).trans ?_
        refine iterate_step ((ArcDiagram.substStep_hole _ _ _ _).trans
          (congrArg (insideEnd 0) s2)) 3 ?_
        refine iterate_step ((ArcDiagram.substStep_rim _ _ _ _).trans
          (congrArg Sum.inl (stackArcs_pair_upper_bottom N N N c))) 2 ?_
        refine iterate_step ((ArcDiagram.substStep_hole _ _ _ _).trans
          (congrArg (insideEnd 1) e1)) 1 ?_
        exact iterate_step ((ArcDiagram.substStep_rim _ _ _ _).trans
          (congrArg Sum.inl (stackArcs_pair_lower_bottom N N N c))) 0 rfl
      refine ⟨wordArcs_cons_pair i w (x := Sum.inl _) (y := Sum.inl _) hT,
        wordArcs_cons_pair i w (x := Sum.inl _) (y := Sum.inl _) ?_⟩
      rw [← hT, ArcDiagram.pair_pair]
    · cases p using Fin.cases with
      | zero =>
        exact wordArcs_cons_pair i w (x := Sum.inl _) (ArcDiagram.subst_pair_outer_inner
          (stackArcs_pair_outer_top N N N c) (letterParts_pair_top (wordArcs w) hp))
      | succ q =>
        obtain ⟨s1, s2⟩ := letterParts_pair_straight (wordArcs w) (hlt 0 (Fin.succ_pos q))
        refine wordArcs_cons_pair i w (x := Sum.inl _)
          (y := Sum.inr ⟨⟨1, q⟩, upperCorner (w.get q) c⟩) ?_
        refine ArcDiagram.subst_pair_eq_of_iterate _ _ _ _ 3 ?_
        refine (congrArg _ (congrArg Sum.inl (stackArcs_pair_outer_top N N N c))).trans ?_
        refine iterate_step ((ArcDiagram.substStep_hole _ _ _ _).trans
          (congrArg (insideEnd 0) s2)) 2 ?_
        refine iterate_step ((ArcDiagram.substStep_rim _ _ _ _).trans
          (congrArg Sum.inl (stackArcs_pair_upper_bottom N N N c))) 1 ?_
        exact iterate_step ((ArcDiagram.substStep_hole _ _ _ _).trans
          (congrArg (insideEnd 1)
            (htop q hp fun r hr => hlt r.succ (Fin.succ_lt_succ_iff.2 hr)))) 0 rfl
    · cases p using Fin.cases with
      | zero =>
        obtain ⟨e1, e2⟩ := hno fun r => hgt r.succ (Fin.succ_pos r)
        refine wordArcs_cons_pair i w (x := Sum.inl _)
          (y := Sum.inr ⟨⟨0, (0 : Fin 1)⟩, lowerCorner i c⟩) ?_
        refine ArcDiagram.subst_pair_eq_of_iterate _ _ _ _ 3 ?_
        refine (congrArg _ (congrArg Sum.inl (stackArcs_pair_outer_bottom N N N c))).trans ?_
        refine iterate_step ((ArcDiagram.substStep_hole _ _ _ _).trans
          (congrArg (insideEnd 1) e2)) 2 ?_
        refine iterate_step ((ArcDiagram.substStep_rim _ _ _ _).trans
          (congrArg Sum.inl (stackArcs_pair_lower_top N N N c))) 1 ?_
        exact iterate_step ((ArcDiagram.substStep_hole _ _ _ _).trans
          (congrArg (insideEnd 0)
            (letterParts_pair_bottom (wordArcs w) hp))) 0 rfl
      | succ q =>
        exact wordArcs_cons_pair i w (x := Sum.inl _) (ArcDiagram.subst_pair_outer_inner
          (stackArcs_pair_outer_bottom N N N c)
          (hbot q hp fun r hr => hgt r.succ (Fin.succ_lt_succ_iff.2 hr)))

/-- **The highest letter on a column** is joined to the top edge. -/
theorem wordArcs_pair_top {w : List (Fin (N - 1))} {c : Fin N} {p : Fin w.length}
    (hp : Touches (w.get p) c) (h : ∀ r, r < p → ¬ Touches (w.get r) c) :
    (wordArcs w).pair (Sum.inl (boundaryEquiv N N (Sum.inr c))) =
      Sum.inr ⟨p, upperCorner (w.get p) c⟩ :=
  (wordArcs_pair_outer w c).2.1 p hp h

/-- **The lowest letter on a column** is joined to the bottom edge. -/
theorem wordArcs_pair_bottom {w : List (Fin (N - 1))} {c : Fin N} {p : Fin w.length}
    (hp : Touches (w.get p) c) (h : ∀ r, p < r → ¬ Touches (w.get r) c) :
    (wordArcs w).pair (Sum.inl (boundaryEquiv N N (Sum.inl c))) =
      Sum.inr ⟨p, lowerCorner (w.get p) c⟩ :=
  (wordArcs_pair_outer w c).2.2 p hp h

/-- **Two letters next to each other on a column** are joined. -/
theorem wordArcs_pair_between : ∀ {w : List (Fin (N - 1))} {c : Fin N} {p q : Fin w.length},
    p < q → Touches (w.get p) c → Touches (w.get q) c →
    (∀ r, p < r → r < q → ¬ Touches (w.get r) c) →
    (wordArcs w).pair (Sum.inr ⟨p, lowerCorner (w.get p) c⟩) =
      Sum.inr ⟨q, upperCorner (w.get q) c⟩
  | [], _, p, _ => p.elim0
  | i :: w, c, p, q => by
    intro hpq hp hq hbtw
    cases q using Fin.cases with
    | zero => exact absurd hpq (Fin.not_lt_zero _)
    | succ q =>
      cases p using Fin.cases with
      | zero =>
        refine wordArcs_cons_pair i w (x := Sum.inr ⟨⟨0, (0 : Fin 1)⟩, lowerCorner i c⟩)
          (y := Sum.inr ⟨⟨1, q⟩, upperCorner (w.get q) c⟩) (ArcDiagram.subst_pair_inner_inner
            (E := letterParts i (wordArcs w)) (i := (0 : Fin 2)) (i' := (1 : Fin 2))
            (j := (0 : Fin 1)) (p := lowerCorner i c) (y := ⟨q, upperCorner (w.get q) c⟩)
            (r := boundaryEquiv N N (Sum.inl c)) ?_ (stackArcs_pair_upper_bottom N N N c) ?_)
        · exact (congrArg _ (letterParts_pair_bottom (wordArcs w) hp).symm).trans
            ((letterParts i (wordArcs w) 0).pair_pair _)
        · exact wordArcs_pair_top hq fun r hr =>
            hbtw r.succ (Fin.succ_pos r) (Fin.succ_lt_succ_iff.2 hr)
      | succ p =>
        exact wordArcs_cons_pair i w (x := Sum.inr ⟨⟨1, p⟩, lowerCorner (w.get p) c⟩)
          (ArcDiagram.subst_pair_inner_self (i := (1 : Fin 2))
            (wordArcs_pair_between (Fin.succ_lt_succ_iff.1 hpq) hp hq fun r hr hr' =>
              hbtw r.succ (Fin.succ_lt_succ_iff.2 hr) (Fin.succ_lt_succ_iff.2 hr')))

/-- From either edge an arc runs into a letter or across to the other edge. -/
theorem wordArcs_pair_outer_cases (w : List (Fin (N - 1))) (c : Fin N) :
    ((∃ y, (wordArcs w).pair (Sum.inl (boundaryEquiv N N (Sum.inr c))) = Sum.inr y) ∨
      (wordArcs w).pair (Sum.inl (boundaryEquiv N N (Sum.inr c))) =
        Sum.inl (boundaryEquiv N N (Sum.inl c))) ∧
    ((∃ y, (wordArcs w).pair (Sum.inl (boundaryEquiv N N (Sum.inl c))) = Sum.inr y) ∨
      (wordArcs w).pair (Sum.inl (boundaryEquiv N N (Sum.inl c))) =
        Sum.inl (boundaryEquiv N N (Sum.inr c))) := by
  classical
  obtain ⟨hno, htop, hbot⟩ := wordArcs_pair_outer w c
  by_cases h : ∀ p : Fin w.length, ¬ Touches (w.get p) c
  · exact ⟨Or.inr (hno h).1, Or.inr (hno h).2⟩
  push Not at h
  let S := Finset.univ.filter fun p : Fin w.length => Touches (w.get p) c
  have hS : S.Nonempty := h.imp fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩
  exact ⟨Or.inl ⟨_, htop _ (Finset.mem_filter.1 (S.min'_mem hS)).2 fun r hr hr' =>
      absurd (S.min'_le r (Finset.mem_filter.2 ⟨Finset.mem_univ r, hr'⟩)) (not_le.2 hr)⟩,
    Or.inl ⟨_, hbot _ (Finset.mem_filter.1 (S.max'_mem hS)).2 fun r hr hr' =>
      absurd (S.le_max' r (Finset.mem_filter.2 ⟨Finset.mem_univ r, hr'⟩)) (not_le.2 hr)⟩⟩

/-- **The diagram of a word has no closed arc.** -/
theorem loops_wordArcs : ∀ w : List (Fin (N - 1)), (wordArcs w).loops = 0
  | [] => rfl
  | i :: w => by
    classical
    change ((stackArcs N N N).subst (letterParts i (wordArcs w))).loops = 0
    rw [ArcDiagram.subst_loops_of_iterate]
    · exact (zero_add _).trans (Finset.sum_eq_zero fun s _ => match s with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => loops_wordArcs w)
    · let step := throughStep (ArcDiagram.substArc (stackArcs N N N) (letterParts i (wordArcs w)))
        ArcDiagram.substSeam
      let Free : ArcDiagram.SubstEnd (Fin 2) (stackSizes N N N) (N + N)
          (fun s => Fin (![1, w.length] s)) (fun _ _ => 4) → Prop :=
        fun z => ∃ n : ℕ, ArcDiagram.substSeam (step^[n] z) = step^[n] z
      have next : ∀ z, Free (step z) → Free z := fun z ⟨n, hn⟩ =>
        ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩
      have hout : ∀ q, Free (Sum.inl (Sum.inl q)) := fun q => ⟨0, rfl⟩
      have hin : ∀ s y, Free (Sum.inr ⟨s, Sum.inr y⟩) := fun s y => ⟨0, rfl⟩
      have hrim : ∀ s r, Free (Sum.inl ((stackArcs N N N).pair (Sum.inr ⟨s, r⟩))) →
          Free (Sum.inr ⟨s, Sum.inl r⟩) := fun s r h => next _ (by
        rwa [show step (Sum.inr ⟨s, Sum.inl r⟩) = _ from ArcDiagram.substStep_rim _ _ _ _])
      have hhole : ∀ s r, Free (Sum.inr ⟨s, (letterParts i (wordArcs w) s).pair (Sum.inl r)⟩) →
          Free (Sum.inl (Sum.inr ⟨s, r⟩)) := fun s r h => next _ (by
        rwa [show step (Sum.inl (Sum.inr ⟨s, r⟩)) = _ from ArcDiagram.substStep_hole _ _ _ _])
      have sub : ∀ (s : Fin 2) {a b : ArcEnd (Fin (![1, w.length] s)) (fun _ => 4)
          (stackSizes N N N s)}, a = b → Free (Sum.inr ⟨s, b⟩) → Free (Sum.inr ⟨s, a⟩) :=
        fun s a b h hb => h ▸ hb
      have subD : ∀ {a b : ArcEnd (Fin 2) (stackSizes N N N) (N + N)}, a = b →
          Free (Sum.inl b) → Free (Sum.inl a) := fun h hb => h ▸ hb
      -- the lower hole, from below, and the upper hole, from above
      have up₀ : ∀ c, Free (Sum.inl (Sum.inr ⟨0, boundaryEquiv N N (Sum.inl c)⟩)) := fun c => by
        refine hhole _ _ ?_
        by_cases h : Touches i c
        · exact sub 0 (letterParts_pair_bottom _ h) (hin _ _)
        · refine sub 0 (letterParts_pair_straight _ h).1 (hrim _ _ ?_)
          exact subD (stackArcs_pair_upper_top N N N c) (hout _)
      have down₁ : ∀ c, Free (Sum.inl (Sum.inr ⟨1, boundaryEquiv N N (Sum.inr c)⟩)) := fun c => by
        refine hhole _ _ ?_
        rcases (wordArcs_pair_outer_cases w c).1 with ⟨y, hy⟩ | hy
        · exact sub 1 hy (hin _ _)
        · refine sub 1 hy (hrim _ _ ?_)
          exact subD (stackArcs_pair_lower_bottom N N N c) (hout _)
      have down₀ : ∀ c, Free (Sum.inl (Sum.inr ⟨0, boundaryEquiv N N (Sum.inr c)⟩)) := fun c => by
        refine hhole _ _ ?_
        by_cases h : Touches i c
        · exact sub 0 (letterParts_pair_top _ h) (hin _ _)
        · refine sub 0 (letterParts_pair_straight _ h).2 (hrim _ _ ?_)
          exact subD (stackArcs_pair_upper_bottom N N N c) (down₁ c)
      have up₁ : ∀ c, Free (Sum.inl (Sum.inr ⟨1, boundaryEquiv N N (Sum.inl c)⟩)) := fun c => by
        refine hhole _ _ ?_
        rcases (wordArcs_pair_outer_cases w c).2 with ⟨y, hy⟩ | hy
        · exact sub 1 hy (hin _ _)
        · refine sub 1 hy (hrim _ _ ?_)
          exact subD (stackArcs_pair_lower_top N N N c) (up₀ c)
      have hall : ∀ (s : Fin 2) (r : Fin (stackSizes N N N s)),
          Free (Sum.inl (Sum.inr ⟨s, r⟩)) := by
        intro ⟨s, hs⟩ r
        match s, hs, r with
        | 0, _, r =>
          obtain ⟨c | c, rfl⟩ := (boundaryEquiv N N).surjective r
          exacts [up₀ c, down₀ c]
        | 1, _, r =>
          obtain ⟨c | c, rfl⟩ := (boundaryEquiv N N).surjective r
          exacts [up₁ c, down₁ c]
      rintro ((q | ⟨s, r⟩) | ⟨s, (r | y)⟩)
      · exact hout q
      · exact hall s r
      · refine hrim s r ?_
        rcases (stackArcs N N N).pair (Sum.inr ⟨s, r⟩) with q | ⟨s', r'⟩
        · exact hout q
        · exact hall s' r'
      · exact hin s y

end Arcs

/-! ### The complex of a word -/

noncomputable section

variable (R : Type) [CommRing R]

/-- The complex placed into each hole of a word: the bracket of a crossing moved down by one in
both degrees. -/
def holeComplex : CochainComplex (Mat_ (ShiftedDotted R 4)) ℤ :=
  shiftedComplex (ShiftedDotted.shiftBy R 4 (-1)) (-1) (Or.inl rfl) (crossingBracket R true)

/-- It is bounded above. -/
theorem boundedAbove_holeComplex : boundedAbove (holeComplex R) :=
  boundedAbove_shiftedComplex _ _ _ (boundedAbove_crossingBracket R true)

variable {R}

/-- Two commutative squares, one under a functor, side by side. -/
theorem square_of_parts {C D : Type*} [Category C] [Category D] (F : D ⥤ C) {u v : C}
    {X₀ X₁ Z₀ Z₁ : D} {f : u ⟶ v} (a : u ≅ F.obj X₀) (a' : v ≅ F.obj X₁) {s : X₀ ⟶ X₁}
    (b₀ : Z₀ ≅ X₀) (b₁ : Z₁ ≅ X₁) {d : Z₀ ⟶ Z₁} (h : a.hom ≫ F.map s = f ≫ a'.hom)
    (h' : b₀.inv ≫ d = s ≫ b₁.inv) :
    (a ≪≫ (F.mapIso b₀).symm).hom ≫ F.map d = f ≫ (a' ≪≫ (F.mapIso b₁).symm).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
  rw [Category.assoc, ← F.map_comp, h', F.map_comp, reassoc_of% h]

/-- The two-term complex of a hole is the moved bracket. -/
theorem nonempty_twoTerm_holeEdge_iso (hpq : (ComplexShape.up ℤ).Rel (-1) 0) :
    Nonempty (twoTermOf (holeEdge R true (-1) 0) hpq ≅ holeComplex R) := by
  have := additive_mapMat (ShiftedDotted.shiftBy R 4 (-1))
  have hc01 : (ComplexShape.up ℤ).Rel 0 1 := by simp
  let F := (ShiftedDotted.shiftBy R 4 (-1)).mapMat_
  let e₀ : (Mat_.embedding (ShiftedDotted R 4)).obj
        (ShiftedDotted.of R (crossingSmoothing true false) (-1)) ≅
      F.obj ((Mat_.embedding (ShiftedDotted R 4)).obj
        (ShiftedDotted.of R (crossingSmoothing true false) 0)) :=
    (Mat_.embedding (ShiftedDotted R 4)).mapIso
      (eqToIso (ShiftedDotted.eq_of_obj_eq rfl (show (-1 : ℤ) = 0 + -1 by ring)))
  let e₁ : (Mat_.embedding (ShiftedDotted R 4)).obj
        (ShiftedDotted.of R (crossingSmoothing true true) (-1 + 1)) ≅
      F.obj ((Mat_.embedding (ShiftedDotted R 4)).obj
        (ShiftedDotted.of R (crossingSmoothing true true) 1)) :=
    (Mat_.embedding (ShiftedDotted R 4)).mapIso
      (eqToIso (ShiftedDotted.eq_of_obj_eq rfl (show (-1 : ℤ) + 1 = 1 + -1 by ring)))
  let b₀ := (crossingBracket R true).XIsoOfEq (show (-1 : ℤ) - -1 = 0 by ring) ≪≫
    HomologicalComplex.doubleXIso₀ _ hc01
  let b₁ := (crossingBracket R true).XIsoOfEq (show (0 : ℤ) - -1 = 1 by ring) ≪≫
    HomologicalComplex.doubleXIso₁ _ hc01 (by simp)
  let a₀ : (twoTermOf (holeEdge R true (-1) 0) hpq).X (-1) ≅ (holeComplex R).X (-1) :=
    HomologicalComplex.doubleXIso₀ _ hpq ≪≫ (e₀ ≪≫ (F.mapIso b₀).symm)
  let a₁ : (twoTermOf (holeEdge R true (-1) 0) hpq).X 0 ≅ (holeComplex R).X 0 :=
    HomologicalComplex.doubleXIso₁ _ hpq (by simp) ≪≫ (e₁ ≪≫ (F.mapIso b₁).symm)
  have hz : ∀ j : ℤ, j ≠ -1 → j ≠ 0 → Limits.IsZero ((holeComplex R).X j) := fun j h₀ h₁ =>
    (ShiftedDotted.shiftBy R 4 (-1)).mapMat_.map_isZero
      (HomologicalComplex.isZero_double_X _ _ _ (by omega) (by omega))
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun j =>
    if h₀ : j = -1 then (twoTermOf (holeEdge R true (-1) 0) hpq).XIsoOfEq h₀ ≪≫ a₀ ≪≫
      ((holeComplex R).XIsoOfEq h₀).symm
    else if h₁ : j = 0 then (twoTermOf (holeEdge R true (-1) 0) hpq).XIsoOfEq h₁ ≪≫ a₁ ≪≫
      ((holeComplex R).XIsoOfEq h₁).symm
    else (HomologicalComplex.isZero_double_X _ _ j h₀ h₁).iso (hz j h₀ h₁)) fun i j hij => ?_⟩
  by_cases h : i = -1
  · subst h
    obtain rfl : j = 0 := by simpa using hij.symm
    have hsq : e₀.hom ≫ F.map ((Mat_.embedding _).map (bracketSaddle R true)) =
        (Mat_.embedding _).map (holeEdge R true (-1) 0) ≫ e₁.hom := by
      refine ((Mat_.embedding _).map_comp _
        ((ShiftedDotted.shiftBy R 4 (-1)).map (bracketSaddle R true))).symm.trans
          (Eq.trans (congrArg (Mat_.embedding _).map ?_) ((Mat_.embedding _).map_comp _ _))
      exact (ShiftedDotted.eqToHom_square
        (X := ShiftedDotted.of R (crossingSmoothing true false) (-1))
        (X' := (ShiftedDotted.shiftBy R 4 (-1)).obj
          (ShiftedDotted.of R (crossingSmoothing true false) 0))
        (Y := ShiftedDotted.of R (crossingSmoothing true true) (-1 + 1))
        (Y' := (ShiftedDotted.shiftBy R 4 (-1)).obj
          (ShiftedDotted.of R (crossingSmoothing true true) 1))
        (ShiftedDotted.eq_of_obj_eq rfl (show (-1 : ℤ) = 0 + -1 by ring))
        (ShiftedDotted.eq_of_obj_eq rfl (show (-1 : ℤ) + 1 = 1 + -1 by ring))
        (holeEdge R true (-1) 0)
        ((ShiftedDotted.shiftBy R 4 (-1)).map (bracketSaddle R true)) HEq.rfl).symm
    have hd : ∀ {i' j' : ℤ} (hi : i' = 0) (hj : j' = 1),
        ((crossingBracket R true).XIsoOfEq hi ≪≫ HomologicalComplex.doubleXIso₀ _ hc01).inv ≫
            (crossingBracket R true).d i' j' =
          (Mat_.embedding (ShiftedDotted R 4)).map (bracketSaddle R true) ≫
            ((crossingBracket R true).XIsoOfEq hj ≪≫
              HomologicalComplex.doubleXIso₁ _ hc01 (by simp)).inv := by
      rintro i' j' rfl rfl
      simp [crossingBracket, HomologicalComplex.double_d _ _ (by simp : (0 : ℤ) ≠ 1)]
    have hcore := square_of_parts F e₀ e₁ b₀ b₁ hsq
      (hd (show (-1 : ℤ) - -1 = 0 by ring) (show (0 : ℤ) - -1 = 1 by ring))
    have hd₂ : (twoTermOf (holeEdge R true (-1) 0) hpq).d (-1) 0 =
        (HomologicalComplex.doubleXIso₀ _ hpq).hom ≫ (Mat_.embedding _).map
          (holeEdge R true (-1) 0) ≫ (HomologicalComplex.doubleXIso₁ _ hpq (by simp)).inv :=
      HomologicalComplex.double_d _ hpq (by simp)
    simp only [dif_pos, dif_neg (show (0 : ℤ) ≠ -1 by decide), HomologicalComplex.XIsoOfEq_rfl,
      Iso.refl_trans, Iso.refl_symm, Iso.trans_refl, hd₂]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) hcore).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _).symm)
  · simp only [twoTermOf, holeComplex, shiftedComplex, crossingBracket]
    rw [HomologicalComplex.double_d_eq_zero₀ _ _ _ _ h,
      HomologicalComplex.double_d_eq_zero₀ _ _ _ _ (show i - -1 ≠ 0 by omega), Functor.map_zero]
    exact Limits.comp_zero.trans Limits.zero_comp.symm

/-- The arcs of a crossingless tangle make up this tangle. -/
def flatArcsObjIso {a b : ℕ} (D : TemperleyLiebB.Diagram a b)
    (F : ∀ _ : Fin 0, ShiftedDotted R 4) :
    ((flatArcs D).shiftedDotOp (R := R) (isDrawable_flatArcs D)).obj F ≅
      ShiftedDotted.of R (Smoothing.ofDiagram D) 0 :=
  ShiftedDotted.isoOfIso R (O' := Smoothing.ofDiagram D)
    { pair_eq := fun q => by
        rw [ArcDiagram.IsDrawable.smoothing_pair (isDrawable_flatArcs D)]
        have h : ((flatArcs D).subst fun i =>
            (Cob3Dotl.smoothing R (F i).obj.obj).toArcDiagram).pair (Sum.inl q) =
              Sum.inl ((Smoothing.ofDiagram D).pair q) :=
          ArcDiagram.subst_pair_eq_of_iterate _ _ _ _ 0 rfl
        have : IsEmpty (Σ _ : Fin 0, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
        exact Sum.inl_injective ((ArcDiagram.inl_outerPair _ q).trans h)
      loop :=
        have : IsEmpty ((flatArcs D).SubstLoop fun i =>
            (Cob3Dotl.smoothing R (F i).obj.obj).toArcDiagram) :=
          isEmpty_closedCurve_of_forall_iterate (ArcDiagram.substArc_involutive _ _)
            ArcDiagram.substSeam_involutive (by
              rintro ((q | ⟨i, p⟩) | ⟨i, w⟩)
              · exact ⟨0, rfl⟩
              · exact i.elim0
              · exact i.elim0)
        (Equiv.sumEmpty _ _).trans (Fintype.equivFin (Smoothing.ofDiagram _).Loop).symm }
    (Finset.sum_eq_zero fun i _ => i.elim0)

variable (R)

/-- **The complex of a word of crossings** is the operation of its diagram on the moved
brackets. -/
theorem nonempty_braidWordComplex_wordArcs {N : ℕ} : ∀ w : List (Fin (N - 1)),
    Nonempty (braidWordComplex R (n := N) w ≅
      boundedAboveOperation ((wordArcs w).shiftedDotOp (isDrawable_wordArcs w))
        (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_wordArcs w)) (Or.inl rfl)
        (fun _ => holeComplex R) fun _ => boundedAbove_holeComplex R)
  | [] => by
    obtain ⟨e⟩ := nonempty_boundedAboveOperation_isEmpty (c := ComplexShape.up ℤ)
      (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_flatArcs _)) (Or.inl rfl)
      (fun _ : Fin 0 => holeComplex R) fun _ => boundedAbove_holeComplex R
    exact ⟨diagramIsoOneSummand _ ≪≫ oneSummandMapIso 0 (flatArcsObjIso _ _).symm ≪≫ e.symm⟩
  | i :: w => by
    obtain ⟨eW⟩ := nonempty_braidWordComplex_wordArcs w
    have hi : (i : ℕ) + 1 < N := by omega
    have := additive_mapMat (oneHoleOp (R := R) (crossingArcs (n := N) i hi)
      (isDrawable_crossingArcs i hi))
    obtain ⟨eH⟩ := nonempty_twoTerm_holeEdge_iso (R := R)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
    obtain ⟨eC⟩ := nonempty_mapped_holeEdge_iso (R := R) (Or.inl rfl) (i : ℕ) hi true (-1)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
    have : (Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDotted R 4)) ⋙
        (crossingArcs (n := N) i hi).shiftedDotOp (isDrawable_crossingArcs i hi)).Additive :=
      oneHoleOp_additive (R := R) _ (isDrawable_crossingArcs i hi)
    obtain ⟨eU⟩ := nonempty_boundedAboveOperation_unique
      (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_crossingArcs (n := N) i hi))
      (Or.inl rfl) (holeComplex R) (boundedAbove_holeComplex R)
    let ec : crossingComplex R (i : ℕ) hi ≅
        boundedAboveOperation ((crossingArcs (n := N) i hi).shiftedDotOp
            (isDrawable_crossingArcs i hi))
          (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_crossingArcs i hi)) (Or.inl rfl)
          (fun _ => holeComplex R) (fun _ => boundedAbove_holeComplex R) :=
      eqToIso (crossingComplex_eq_signedCrossing R (i : ℕ) hi) ≪≫ eC.symm ≪≫
        ((oneHoleOp (crossingArcs (n := N) i hi)
          (isDrawable_crossingArcs i hi)).mapMat_.mapHomologicalComplex _).mapIso eH ≪≫ eU.symm
    obtain ⟨eT⟩ := ArcDiagram.nonempty_boundedAboveOperation_compose (R := R)
      (sh := ComplexShape.up ℤ) (stackArcs N N N) (isDrawable_stackArcs N N N)
      (letterParts i (wordArcs w)) (isDrawable_letterParts i (isDrawable_wordArcs w))
      (letterSlots w.length) (fun _ => rfl) (wordArcs (i :: w)) (isDrawable_wordArcs (i :: w))
      (fun x => wordArcs_cons_pair i w rfl) rfl (Or.inl rfl) (fun _ _ => holeComplex R)
      (fun _ _ => boundedAbove_holeComplex R) (fun _ => holeComplex R)
      (fun _ => boundedAbove_holeComplex R) fun _ => HEq.rfl
    refine ⟨boundedAboveMapIso (hF := isSlotAdditive_stackOp) (hc := Or.inl rfl) _ _ ?_ ≪≫
      eT.symm⟩
    intro ⟨s, hs⟩
    match s, hs with
    | 0, _ => exact ec
    | 1, _ => exact eW

end

end BarNatan
