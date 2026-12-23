/-
Doubles of diagrams side by side.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Doubling.Words
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Interchange
import Canon.Lemmas.StrandChord.FibreSlide

/-!
# Doubles side by side

The double of one diagram beside the double of another is a double of the two diagrams side by
side.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.IsDouble.beside`
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Kontsevich

namespace QTangleDecomposition

variable {X Y X' Y' : Type}

/-- The place at which an arc enters is one of the places of its line. -/
theorem entryPlace_snd_lt (D : QTangleDecomposition X) {x : X} (h : D.closed x = false) :
    (D.entryPlace x).2 <
      (Level.signList (if (D.entryPlace x).1 then D.top else D.bottom)).length := by
  have hp := (D.walk_nodup x).2 _ (D.walk_head_mem x)
  rw [D.head_eq_of_entryPlace h] at hp
  exact (D.boundary_mem_points_iff _ _).mp hp

/-- The place at which an arc leaves is one of the places of its line. -/
theorem exitPlace_snd_lt (D : QTangleDecomposition X) {x : X} (h : D.closed x = false) :
    (D.exitPlace x).2 <
      (Level.signList (if (D.exitPlace x).1 then D.top else D.bottom)).length := by
  have hp := (D.walk_nodup x).2 _ (D.walk_last_mem x)
  rw [D.last_eq_of_exitPlace h] at hp
  exact (D.boundary_mem_points_iff _ _).mp hp

variable {D : QTangleDecomposition (X ⊕ Y)} {A : QTangleDecomposition X}
  {B : QTangleDecomposition Y} {D' : QTangleDecomposition (X' ⊕ Y')} {A' : QTangleDecomposition X'}
  {B' : QTangleDecomposition Y'} {R : Type*} [CommRing R] [Algebra ℚ R] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']
  {Φ : CompletedChordAlgebra R (Fin 3)} {χ : (CompletedChordAlgebra R (Fin 2))ˣ}
  {t b t' b' : NonAssocWord (Bool × Bool)}

/-- The number of letters of a doubled word. -/
theorem length_signList_doubleWord (w : NonAssocWord (Bool × Bool)) :
    (Level.signList (doubleWord w)).length = ((markedSigns w).flatMap copies).length := by
  rw [← boundarySigns_doubleWord, boundarySigns, List.length_map]

theorem length_signList_plainWord (w : NonAssocWord (Bool × Bool)) :
    (Level.signList (plainWord w)).length = (markedSigns w).length := by
  rw [← List.length_map (f := Prod.fst), ← boundarySigns_plainWord, boundarySigns, List.length_map]

/-- **Doubles side by side.** -/
theorem IsDouble.beside (hχ : pullU R ![some 1, some 0] χ = χ) (h : D.IsBeside A B)
    (h' : D'.IsBeside A' B') (hA : A.IsDouble Φ χ t b A') (hB : B.IsDouble Φ χ t' b' B') :
    D.IsDouble Φ χ (t * t') (b * b') D' := by
  obtain ⟨fA, eA, xA, vA⟩ := hA.exists_over
  obtain ⟨fB, eB, xB, vB⟩ := hB.exists_over
  have hl : ∀ e : Bool × ℕ, e.2 < (Level.signList (if e.1 then A'.top else A'.bottom)).length →
      sourcePlace (t * t') (b * b') e = sourcePlace t b e := by
    rintro ⟨side, i⟩ hi
    cases side <;> simp only [Bool.false_eq_true, if_true, if_false, hA.top', hA.bottom',
      length_signList_doubleWord] at hi <;>
      simp [sourcePlace, markedSigns_mul, source_append_left hi]
  have hr : ∀ e : Bool × ℕ, sourcePlace (t * t') (b * b') (shiftPlace A' e) =
      shiftPlace A (sourcePlace t' b' e) := by
    rintro ⟨side, i⟩
    cases side <;> simp [sourcePlace, shiftPlace, markedSigns_mul, hA.top, hA.bottom, hA.top',
      hA.bottom', length_signList_doubleWord, length_signList_plainWord, source_append_right,
      -List.length_flatMap]
  refine ⟨by rw [h.top, hA.top, hB.top, map_mul], by rw [h.bottom, hA.bottom, hB.bottom, map_mul],
    by rw [h'.top, hA.top', hB.top', map_mul], by rw [h'.bottom, hA.bottom', hB.bottom', map_mul],
    ?_, ?_, Sum.map fA fB, ?_, ?_, ?_⟩
  · rintro (x | y)
    · rw [h.closed]; exact hA.arc x
    · rw [h.closed]; exact hB.arc y
  · rintro (x | y)
    · rw [h'.closed]; exact hA.arc' x
    · rw [h'.closed]; exact hB.arc' y
  · rintro (x | y)
    · rw [Sum.map_inl, h.entryPlace_left (hA.arc _), h'.entryPlace_left (hA.arc' _), eA,
        hl _ (entryPlace_snd_lt _ (hA.arc' x))]
    · rw [Sum.map_inr, h.entryPlace_right (hB.arc _), h'.entryPlace_right (hB.arc' _), eB, hr]
  · rintro (x | y)
    · rw [Sum.map_inl, h.exitPlace_left (hA.arc _), h'.exitPlace_left (hA.arc' _), xA,
        hl _ (exitPlace_snd_lt _ (hA.arc' x))]
    · rw [Sum.map_inr, h.exitPlace_right (hB.arc _), h'.exitPlace_right (hB.arc' _), xB, hr]
  · have hturn : D.halfTurns = Sum.elim A.halfTurns B.halfTurns := by
      funext v
      rcases v with x | y
      · simp only [halfTurns, h.entryPlace_left (hA.arc x), h.exitPlace_left (hA.arc x),
          Sum.elim_inl]
      · simp only [halfTurns, h.entryPlace_right (hB.arc y), h.exitPlace_right (hB.arc y),
          Sum.elim_inr, shiftPlace]
    have hget : ∀ {U V : Type}, (Sum.getLeft? : U ⊕ V → Option U) = Sum.elim some fun _ => none :=
      fun {U V} => by funext v; rcases v <;> rfl
    have hget' : ∀ {U V : Type},
        (Sum.getRight? : U ⊕ V → Option V) = Sum.elim (fun _ => none) some :=
      fun {U V} => by funext v; rcases v <;> rfl
    rw [h'.numMinima_eq, h'.withNu_eq, h.numMinima_eq, h.withNu_eq, vA, vB, hget, hget', hget,
      hget', CompletedChordAlgebra.fibreTwist_sum_mul_pull hχ, hturn]

end QTangleDecomposition

end FiniteTypeFoundations

end
