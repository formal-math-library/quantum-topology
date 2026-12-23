import Canon.Kontsevich.Combinatorial.Integral
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Basic
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Coherence.Rebracket
import Canon.Lemmas.Kontsevich.Combinatorial.BracketEvents

/-!
# A run of moves of brackets

On strands that run straight down, a run of moves of brackets has the element that re-brackets its
upper word times the inverse of that of its lower word, whatever the moves are.

## Main results

* `FiniteTypeFoundations.prod_placedValue_moves`
-/

noncomputable section

namespace FiniteTypeFoundations

open Kontsevich StrandChord StrandChord.MonomialCoherence
open StrandChord.CompletedChordAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The value of a level on the first of `N` strands, one at each point of the cut above it. -/
def placedValue (Φ : CompletedChordAlgebra R (Fin 3)) (N : ℕ) (l : Level.Shape) :
    CompletedChordAlgebra R (Fin N) :=
  pull R (fun c : Fin N => if h : c.val < l.width then some ⟨c.val, h⟩ else none)
    (Level.Shape.value Φ l)

/-- A crossing on the first of `N` strands. -/
theorem placedValue_crossing (pos : Bool) (t : FreeMagma Unit) (i : ℕ) {hi : i < t.length}
    {N : ℕ} (hN : t.length < N) :
    placedValue Φ N (.crossing pos t i (hi := hi)) =
      ((if pos then SlicedPlat.rPair N i else (SlicedPlat.rPair N i)⁻¹ :
        (CompletedChordAlgebra R (Fin N))ˣ) : CompletedChordAlgebra R (Fin N)) := by
  have hw : (Level.Shape.crossing pos t i (hi := hi)).width = t.length + 1 := by
    have := NonAssocWord.length_substAt Level.Shape.pair t i hi
    have e : Level.Shape.pair.length = 2 := rfl
    show (NonAssocWord.substAt Level.Shape.pair t i).length = _
    omega
  have h : i + 1 < (Level.Shape.crossing pos t i (hi := hi)).width := by rw [hw]; omega
  have key : pullU R (fun c : Fin N =>
        if hc : c.val < (Level.Shape.crossing pos t i (hi := hi)).width then some ⟨c.val, hc⟩
        else none) (rMatrix R (⟨i, by omega⟩ : Fin _) ⟨i + 1, h⟩) =
      SlicedPlat.rPair N i := by
    unfold SlicedPlat.rPair
    have := pullU_rMatrix_of_filter R (fun c : Fin N =>
        if hc : c.val < (Level.Shape.crossing pos t i (hi := hi)).width then some ⟨c.val, hc⟩
        else none) (i := (⟨i, by omega⟩ : Fin (Level.Shape.crossing pos t i (hi := hi)).width))
      (j := ⟨i + 1, h⟩) (a := ⟨i, by omega⟩) (b := ⟨i + 1, by omega⟩)
      (by simp [Fin.ext_iff])
      (by ext c; simp [Fin.ext_iff]; omega) (by ext c; simp [Fin.ext_iff]; omega)
    rw [this]
    refine (pullU_rMatrix_of_filter R (BraidRep.pair N i) (i := (0 : Fin 2)) (j := 1)
      (a := ⟨i, by omega⟩) (b := ⟨i + 1, by omega⟩) (by decide) ?_ ?_).symm
    · ext c
      simp [BraidRep.pair, Fin.ext_iff]
    · ext c
      rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
      simp only [BraidRep.pair, Finset.mem_univ, true_and]
      split_ifs <;> simp <;> omega
  show pull R _ (Level.Shape.value Φ (.crossing pos t i (hi := hi))) = _
  simp only [Level.Shape.value, dif_pos h]
  cases pos
  · simp only [Bool.false_eq_true, if_false, ← key, ← map_inv, val_pullU]
  · simp only [if_true, ← key, val_pullU]

/-- A move on the first of `N` strands is a cabled associator or its inverse. -/
theorem placedValue_move (hΦ : IsAssociator R Φ) (rev : Bool) (t : FreeMagma Unit) (i : ℕ)
    (A B C : FreeMagma Unit) {hi : i < t.length} {N : ℕ} :
    placedValue Φ N (.move rev t i A B C (hi := hi)) =
      ((if rev then (assocAt hΦ N i A.length B.length C.length)⁻¹
        else assocAt hΦ N i A.length B.length C.length :
        (CompletedChordAlgebra R (Fin N))ˣ) : CompletedChordAlgebra R (Fin N)) := by
  have hw : i + A.length + B.length + C.length ≤
      (Level.Shape.move rev t i A B C (hi := hi)).width := by
    show _ ≤ (Level.Shape.move rev t i A B C (hi := hi)).above.length
    have := fun v => NonAssocWord.length_substAt v t i hi
    cases rev
    · have h1 : (Level.Shape.rightWord A B C).length = A.length + (B.length + C.length) := rfl
      have := this (Level.Shape.rightWord A B C)
      simp only [Level.Shape.above, Bool.false_eq_true, if_false]
      omega
    · have h1 : (Level.Shape.leftWord A B C).length = A.length + B.length + C.length := rfl
      have := this (Level.Shape.leftWord A B C)
      simp only [Level.Shape.above, if_true]
      omega
  have hf : (fun c : Fin N => (if h : c.val < (Level.Shape.move rev t i A B C (hi := hi)).width
      then some (⟨c.val, h⟩ : Fin _) else none).bind
      (Level.Shape.cabling i A.length B.length C.length)) =
      cable N i (i + A.length) (i + A.length + B.length)
        (i + A.length + B.length + C.length) := by
    funext c
    by_cases h : c.val < (Level.Shape.move rev t i A B C (hi := hi)).width
    · rw [dif_pos h]; rfl
    · rw [dif_neg h]
      unfold cable
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rfl
  simp only [placedValue, Level.Shape.value, pull_pull, hf]
  cases rev
  · simp only [Bool.false_eq_true, if_false, assocAt, val_pullU, IsAssociator.val_unit]
  · simp only [if_true, assocAt, ← map_inv, val_pullU]
    exact congrArg (pull R _) (Ring.inverse_unit hΦ.unit)

/-- The signs along a move do not change. -/
theorem IsMove.signList_eq {l : Level} (h : IsMove l) :
    Level.signList l.top = Level.signList l.bottom := by
  obtain ⟨rev, t, i, A, B, C, hi, e⟩ := h
  have ho := l.oriented
  rw [e] at ho
  exact Diagram.Sliced.eq_of_orientedRow_replicate ho

/-- The signs along a run of moves do not change. -/
theorem signList_eq_of_moves {ls : List Level} : ∀ {t b : NonAssocWord Bool},
    IsChainOf ls t b → (∀ l ∈ ls, IsMove l) → Level.signList t = Level.signList b := by
  induction ls with
  | nil => rintro t b hc -; rw [isChainOf_nil.1 hc]
  | cons l ls ih =>
    rintro t b hc hm
    obtain ⟨rfl, hc'⟩ := isChainOf_cons.1 hc
    rw [(hm l (List.mem_cons_self ..)).signList_eq,
      ih hc' fun l' hl' => hm l' (List.mem_cons_of_mem _ hl')]

/-- The re-bracketing element of a bracketed word of signs on `N` strands. -/
def wordComb (hΦ : IsAssociator R Φ) (N : ℕ) (w : NonAssocWord Bool) :
    (CompletedChordAlgebra R (Fin N))ˣ :=
  combWord hΦ N 0 (Level.unsigned w) 0

/-- **A run of moves re-brackets its upper word into its lower word.** -/
theorem prod_placedValue_moves (hΦ : IsAssociator R Φ) (N : ℕ) {ls : List Level} :
    ∀ {t b : NonAssocWord Bool}, IsChainOf ls t b → (∀ l ∈ ls, IsMove l) →
      (Level.signList t).length ≤ N →
      (ls.map fun l => placedValue Φ N l.shape).prod =
        ((wordComb hΦ N t * (wordComb hΦ N b)⁻¹ : (CompletedChordAlgebra R (Fin N))ˣ) :
          CompletedChordAlgebra R (Fin N)) := by
  induction ls with
  | nil => rintro t b hc - -; simp [isChainOf_nil.1 hc]
  | cons l ls ih =>
    rintro t b hc hm hN
    obtain ⟨rfl, hc'⟩ := isChainOf_cons.1 hc
    have hl := hm l (List.mem_cons_self ..)
    rw [List.map_cons, List.prod_cons, ih hc' (fun l' hl' => hm l' (List.mem_cons_of_mem _ hl'))
      (hl.signList_eq ▸ hN)]
    obtain ⟨rev, t₀, i, A, B, C, hi, e⟩ := hl
    have hlen : (Level.signList l.top).length = l.shape.above.length := by
      rw [← l.unsigned_top, QTangleDecomposition.length_signList]
    have hfit : 0 + t₀.length + (A.length + B.length + C.length) ≤ N + 1 := by
      have := fun v => NonAssocWord.length_substAt v t₀ i hi
      rw [hlen, e] at hN
      cases rev
      · have h1 : (Level.Shape.rightWord A B C).length = A.length + (B.length + C.length) := rfl
        have := this (Level.Shape.rightWord A B C)
        simp only [Level.Shape.above, Bool.false_eq_true, if_false] at hN
        omega
      · have h1 : (Level.Shape.leftWord A B C).length = A.length + B.length + C.length := rfl
        have := this (Level.Shape.leftWord A B C)
        simp only [Level.Shape.above, if_true] at hN
        omega
    have hcm := combWord_substAt_move hΦ (N := N) 0 t₀ i A B C hi hfit
    rw [Nat.zero_add] at hcm
    rw [e, placedValue_move hΦ, ← Units.val_mul, ← mul_assoc]
    simp only [wordComb, l.unsigned_top, l.unsigned_bottom, e, Level.Shape.above,
      Level.Shape.below, Level.Shape.rightWord, Level.Shape.leftWord]
    cases rev
    · simp only [Bool.false_eq_true, if_false, hcm]
    · simp only [if_true, hcm, inv_mul_cancel_left]

end FiniteTypeFoundations

end
