import Canon.FiniteTypeFoundations.LMOFunctor.BCH
import Canon.Lemmas.Aarhus.GaussianPerturbation
import Canon.Lemmas.Jacobi.RemoveChord
import Canon.Lemmas.Jacobi.StackLaws

/-!
# The series `λ(x, y; r)` is Gaussian

Removing a chord is a derivation of stacking and commutes with symmetrisation. On the product of
the two exponentials of chords it multiplies by the number of the chords `x–r`, `y–r` removed, so
`λ(x, y; r)` has no strut components besides those of these two chords.

## Main results

* `FiniteTypeFoundations.isGaussian_bchSeries`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi TangleSpace TangleDiagram

/-- No site of `lineKinds` is a circled asterisk. -/
theorem lineKinds_ne (s : Colour 3) : lineKinds s ≠ SiteKind.circledAsterisk := by
  rcases lineKinds_free s with h | h <;> simp [h]

/-- The number of chords from `c` to `r` removed by removing a chord from `a` to `b`. -/
def chordHits (a b c : Colour 3) : ℚ :=
  if chordFeet c 2 = chordFeet a b then 1 else 0

/-- Removing a chord from a chord to `r`. -/
theorem removeChord_lineChord (a b c : Colour 3) :
    removeChord lineKinds_ne a b (of ℚ lineKinds (SmallDiagram.strandChord c 2)) =
      chordHits a b c • of ℚ lineKinds (TangleDiagram.empty _) := by
  have h0 : (TangleDiagram.empty (Colour 3)).numLegs ≠ chordFeet a b := fun e => by
    have h := congrArg (fun n : Colour 3 → ℕ => ∑ s, n s) e
    simp [sum_chordFeet, TangleDiagram.numLegs, TangleDiagram.empty] at h
  rw [removeChord_of, TangleDiagram.splitSum_of_connected _ _
      (TangleSpace.connected_strandChord c 2),
    LinearMap.comp_apply, LinearMap.lsmul_apply, LinearMap.comp_apply, LinearMap.lsmul_apply,
    chordCount_of, chordCount_of (D := TangleDiagram.empty (Colour 3)),
    if_neg (c := _ ∧ (TangleDiagram.empty (Colour 3)).numLegs = _) (fun h => h0 h.2), zero_smul,
    add_zero, colouredOpenAlgebra.numLegs_strandChord_eq, chordHits]
  refine congrArg (· • _) (if_congr ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩ rfl rfl)

/-- Removing a chord from a power of chords. -/
theorem removeChord_chordPower (a b c : Colour 3) :
    ∀ n, removeChord lineKinds_ne a b (chordPower c n) =
      ((n : ℚ) * chordHits a b c) • chordPower c (n - 1)
  | 0 => by
    simp [chordPower, removeChord_of_empty]
  | n + 1 => by
    rw [chordPower, Function.iterate_succ_apply', ← chordPower,
      removeChord_stack lineKinds_free, removeChord_lineChord, removeChord_chordPower a b c n,
      map_smul, LinearMap.smul_apply, stack_empty_left, map_smul, Nat.add_sub_cancel]
    cases n with
    | zero => simp [chordPower]
    | succ n =>
      rw [Nat.add_sub_cancel, show TangleSpace.stack ℚ lineKinds lineKinds_free
          (of ℚ lineKinds (SmallDiagram.strandChord c 2)) (chordPower c n) = chordPower c (n + 1)
        from (Function.iterate_succ_apply' _ _ _).symm, ← add_smul]
      refine congrArg (· • _) ?_
      push_cast
      ring

/-- Removing a chord from the product of the exponentials. -/
theorem removeChord_lineExponential (a b : Colour 3) (d : ℕ) :
    removeChord lineKinds_ne a b (lineExponential (d + 1)) =
      (chordHits a b 0 + chordHits a b 1) • lineExponential d := by
  set f : ℕ → ℕ → TangleSpace ℚ lineKinds := fun i j => ((i.factorial * j.factorial : ℕ) : ℚ)⁻¹ •
    TangleSpace.stack ℚ lineKinds lineKinds_free (chordPower 0 i) (chordPower 1 j) with hf
  have hd : ∀ n, lineExponential n = ∑ p ∈ Finset.antidiagonal n, f p.1 p.2 := fun n => by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ f, lineExponential]
  have hsucc : ∀ n : ℕ, ((n + 1 : ℕ) : ℚ) ≠ 0 := fun n => Nat.cast_ne_zero.mpr n.succ_ne_zero
  rw [hd, hd, map_sum, add_smul, Finset.smul_sum, Finset.smul_sum]
  simp only [hf, map_smul, removeChord_stack lineKinds_free, removeChord_chordPower,
    LinearMap.smul_apply, smul_add, smul_smul]
  rw [Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_smul, zero_add, Nat.add_sub_cancel]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => congrArg (· • _) ?_)
    (Finset.sum_congr rfl fun p _ => congrArg (· • _) ?_)
  all_goals
    rw [Nat.factorial_succ]
    push_cast
    have h1 := hsucc p.1
    have h2 := hsucc p.2
    push_cast at h1 h2
    have h3 := Nat.cast_ne_zero (R := ℚ).mpr (Nat.factorial_ne_zero p.1)
    have h4 := Nat.cast_ne_zero (R := ℚ).mpr (Nat.factorial_ne_zero p.2)
    field_simp

/-- The matrix of `λ(x, y; r)`: the struts `x–r` and `y–r`. -/
def bchMatrix : Matrix (Colour 3) (Colour 3) ℚ :=
  !![0, 0, 1; 0, 0, 1; 1, 1, 0]

/-- Its scalars are the numbers of chords removed. -/
theorem strutScalar_bchMatrix (a b : Colour 3) :
    Aarhus.strutScalar bchMatrix a b = chordHits a b 0 + chordHits a b 1 := by
  have h : ∀ c x y : Fin 3, chordFeet c 2 = chordFeet x y ↔
      (x = c ∧ y = 2) ∨ (x = 2 ∧ y = c) := by
    decide
  fin_cases a <;> fin_cases b <;>
    simp [Aarhus.strutScalar, bchMatrix, chordHits, h]

/-- **The series `λ(x, y; r)` is Gaussian with the struts `x–r` and `y–r`.** -/
theorem isGaussian_bchSeries : IsGaussian bchMatrix bchSeries := by
  refine Aarhus.isGaussian_of_removeChord
    (Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl) fun a b d =>
      lineEquiv.injective ?_
  rw [map_smul, bchSeries, GradedCompletion.component_mk, GradedCompletion.component_mk,
    LinearEquiv.apply_symm_apply, strutScalar_bchMatrix, ← removeChord_lineExponential]
  conv_rhs => rw [← lineEquiv.apply_symm_apply (lineExponential (d + 1))]
  have hl : lineEquiv.toLinearMap = symmetrizationAlong ℚ [2] (colourKinds 3) lineKinds
      (List.nodup_singleton _)
      (fun s hs => by
        obtain rfl := List.mem_singleton.1 hs
        exact ⟨rfl, Function.update_self _ _ _⟩)
      (fun t ht => Function.update_of_ne (fun e => ht (by simp [e])) _ _) :=
    symmetrization_eq_symmetrizationAlong _ _ _
  simp only [← LinearEquiv.coe_toLinearMap, hl]
  exact (removeChord_symmetrizationAlong [2] _ _ _ _ lineKinds_ne a b _).symm

end FiniteTypeFoundations

end
