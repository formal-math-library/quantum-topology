import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.GridWord
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.PadCrossings
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ShiftedClasses

/-!
# Grids of crossings among straight strands

A grid of crossings of two cables among straight strands is, moved in both degrees, the word of
the crossing of these cables, so in the monoid of stacks its class is the moved class of that
crossing.

## Main definitions

* `BarNatan.placedGrid`: the grid among straight strands.

## Main results

* `BarNatan.nonempty_padArcs_cableLetters`: the word of a crossing of cables among strands.
* `BarNatan.LetterMoves.mk_placedGrid`: the class of a grid in its place.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open ShiftedDotted
open TemperleyLiebB (Diagram)

attribute [local instance] additive_mapMat

variable (R : Type) [CommRing R]

section Word

variable {n l N : ℕ} (σ : Fin n ⊕ Fin l ≃ Fin N) (hσ : (padArcs σ σ).IsDrawable)

/-- **The complex of a word in crossings of both kinds with added strands** is the complex of the
renumbered word. -/
theorem nonempty_padArcs_signedWord (f : Fin (n - 1) → Fin (N - 1))
    (h₀ : ∀ i : Fin (n - 1), σ (Sum.inl ⟨i, by omega⟩) = ⟨f i, by omega⟩)
    (h₁ : ∀ i : Fin (n - 1), σ (Sum.inl ⟨i + 1, by omega⟩) = ⟨f i + 1, by omega⟩) :
    ∀ w, Nonempty
      (((oneHoleOp (R := R) (padArcs σ σ) hσ).mapMat_.mapHomologicalComplex _).obj
        (signedWord R w).1 ≅ (signedWord R (w.map (Prod.map f _root_.id))).1)
  | [] => by
    obtain ⟨e⟩ := nonempty_padArcs_id (R := R) σ hσ 0
    exact ⟨((oneHoleOp (R := R) (padArcs σ σ) hσ).mapMat_.mapHomologicalComplex _).mapIso
      (diagramIsoOneSummand _) ≪≫ mapOneSummandIso _ _ _ ≪≫ oneSummandMapIso 0 e ≪≫
        (diagramIsoOneSummand _).symm⟩
  | (i, o) :: w => by
    obtain ⟨e⟩ := nonempty_padArcs_signedWord f h₀ h₁ w
    obtain ⟨e₁⟩ : Nonempty (((oneHoleOp (R := R) (padArcs σ σ) hσ).mapMat_.mapHomologicalComplex
        _).obj (signedLetter R (i, o)).1 ≅ (signedLetter R (f i, o)).1) := by
      cases o
      · exact nonempty_padArcs_signedCrossing (R := R) σ hσ (Or.inl rfl) (h := by omega)
          (h' := by omega) (h₀ i) (h₁ i) false 0 (show (ComplexShape.up ℤ).Rel 0 1 by simp)
      · exact nonempty_padArcs_signedCrossing (R := R) σ hσ (Or.inl rfl) (h := by omega)
          (h' := by omega) (h₀ i) (h₁ i) true (-1)
          (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
    obtain ⟨e₂⟩ := nonempty_stackComplex_padArcs (R := R) hσ hσ hσ (Or.inl rfl)
      (signedLetter R (i, o)).2 (signedWord R w).2
      (boundedAbove_mapMat _ (signedLetter R (i, o)).2) (boundedAbove_mapMat _ (signedWord R w).2)
    exact ⟨e₂.symm ≪≫ stackComplexMapIso (Or.inl rfl)
      (boundedAbove_mapMat _ (signedLetter R (i, o)).2) (boundedAbove_mapMat _ (signedWord R w).2)
      (signedLetter R (f i, o)).2 (signedWord R (w.map (Prod.map f _root_.id))).2 e₁ e⟩

end Word

/-- The word of a crossing of cables is that of the first two, renumbered. -/
theorem cableLetters_eq_map {N m k : ℕ} (f : Fin (m + m - 1) → Fin (N - 1))
    (hf : ∀ i, (f i : ℕ) = m * k + i) (o : Bool) :
    cableLetters N m k o = (cableLetters (m + m) m 0 o).map (Prod.map f _root_.id) := by
  have hw : Braid.cableWord m k = (Braid.cableWord m 0).map (m * k + ·) := by
    simp [Braid.cableWord, List.map_flatMap, Function.comp_def, Nat.add_assoc]
  rw [cableLetters, hw, List.filterMap_map, cableLetters, List.map_filterMap]
  refine List.filterMap_congr fun x hx => ?_
  have hx' : x < m + m - 1 := by
    have := Braid.le_of_mem_cableWord hx
    omega
  have hlt : m * k + x < N - 1 := (hf ⟨x, hx'⟩).symm.trans_lt (f _).isLt
  simp only [Function.comp_apply, dif_pos hlt, dif_pos hx', Option.map_some, Prod.map_apply]
  exact congrArg some (Prod.ext (Fin.ext (hf ⟨x, hx'⟩).symm) rfl)

section Places

variable {m l N : ℕ} (σ : Fin (m + m) ⊕ Fin l ≃ Fin N) (hσ : (padArcs σ σ).IsDrawable)

/-- The grid of a crossing of two cables among straight strands. -/
def placedGrid (o : Bool) : BddTangleComplex R N :=
  ⟨((oneHoleOp (R := R) (padArcs σ σ) hσ).mapMat_.mapHomologicalComplex _).obj
      (gridBrackets R m o),
    boundedAbove_mapMat _ (boundedAbove_boundedAboveOperation _ _ _ _ _)⟩

variable {σ} {k : ℕ}

/-- The word of a crossing of cables, with strands added. -/
theorem nonempty_padArcs_cableLetters (hk : ∀ i, (σ (Sum.inl i) : ℕ) = m * k + i) (o : Bool) :
    Nonempty (((oneHoleOp (R := R) (padArcs σ σ) hσ).mapMat_.mapHomologicalComplex _).obj
        (signedWord R (cableLetters (m + m) m 0 o)).1 ≅
      (signedWord R (cableLetters N m k o)).1) := by
  let f : Fin (m + m - 1) → Fin (N - 1) := fun i => ⟨m * k + i, by
    have h := hk ⟨i + 1, by omega⟩
    have := (σ (Sum.inl ⟨i + 1, by omega⟩)).isLt
    dsimp at h
    omega⟩
  rw [cableLetters_eq_map f (fun _ => rfl) o]
  exact nonempty_padArcs_signedWord R σ hσ f (fun i => Fin.ext (hk ⟨i, by omega⟩))
    (fun i => Fin.ext ((hk ⟨i + 1, by omega⟩).trans (Nat.add_assoc _ _ _).symm)) _

/-- **The word of a crossing of cables is the moved grid in its place.** -/
theorem mk_signedWord_cableLetters_eq_placedGrid
    (hk : ∀ i, (σ (Sum.inl i) : ℕ) = m * k + i) (o : Bool) :
    StackClass.mk (signedWord R (cableLetters N m k o)) =
      shiftClass R N ((m * m : ℤ) * signedShift o) * StackClass.mk (placedGrid R σ hσ o) := by
  obtain ⟨e₁⟩ := nonempty_padArcs_cableLetters R hσ hk o
  obtain ⟨e₂⟩ := nonempty_signedWord_gridArcs R m o
  rw [← mk_shift]
  exact StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso (e₁.symm ≪≫
    ((oneHoleOp (R := R) (padArcs σ σ) hσ).mapMat_.mapHomologicalComplex _).mapIso e₂ ≪≫
      shiftedSquareIso (oneHoleShiftIso (padArcs σ σ) hσ _) _ _ _)⟩

end Places

variable {R}

namespace LetterMoves

variable {m N l k : ℕ} (hL : LetterMoves R N)

include hL

/-- The class of a grid in its place. -/
theorem mk_placedGrid {σ : Fin (m + m) ⊕ Fin l ≃ Fin N} (hσ : (padArcs σ σ).IsDrawable)
    (hk : ∀ i, (σ (Sum.inl i) : ℕ) = m * k + i) (o : Bool) :
    StackClass.mk (placedGrid R σ hσ o) =
      shiftClass R N (-((m * m : ℤ) * signedShift o)) * hL.cableUnit m k o := by
  have hN : m * (k + 2) ≤ N := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have h := hk ⟨m + m - 1, by omega⟩
      have := (σ (Sum.inl ⟨m + m - 1, by omega⟩)).isLt
      dsimp at h
      rw [Nat.mul_add]
      omega
  rw [← hL.mk_signedWord_cableLetters hN, mk_signedWord_cableLetters_eq_placedGrid R hσ hk,
    ← mul_assoc, ← shiftClass_add, neg_add_cancel, shiftClass_zero, one_mul]

end LetterMoves

end BarNatan

end
