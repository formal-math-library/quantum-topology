/-
The squares along the line of a periodic reduced word in the tree of the free group.
-/
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Words
import Canon.Lemmas.BorderedFloer.PuncturedTorus.WordCurve

/-!
# Vertices of a periodic word

The translates of the square that the lift of the curve of a word passes through are numbered by
the integers: the vertex after `n` steps is the product of the first `n` letters, read periodically.
Between two vertices the letters in between form the reduced word.

## Main statements

* `BorderedFloer.CurvePairing.vertex_add_period`: one period is the product of the letters.
* `BorderedFloer.CurvePairing.inv_vertex_mul_vertex`: the segment between two vertices.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open PuncturedTorus

variable {k : ℕ} (w : Fin (k + 1) → ZMod 4)

/-- The product of the letters of one period. -/
def periodWord : FreeGroup (Fin 2) :=
  FreeGroup.mk (wordLetters w)

/-- An integer as a letter of the word. -/
def stepIdx (k : ℕ) (n : ℤ) : Fin (k + 1) :=
  ⟨(n % (k + 1 : ℤ)).toNat, by
    have h₁ := Int.emod_nonneg n (show ((k : ℤ) + 1) ≠ 0 by omega)
    have h₂ := Int.emod_lt_of_pos n (show (0 : ℤ) < k + 1 by omega)
    omega⟩

/-- The vertex after `n` steps. -/
def vertex (n : ℤ) : FreeGroup (Fin 2) :=
  periodWord w ^ (n / (k + 1 : ℤ)) * FreeGroup.mk ((wordLetters w).take (n % (k + 1 : ℤ)).toNat)

variable {w}

/-- The index of a letter of the period. -/
theorem stepIdx_val (i : Fin (k + 1)) : stepIdx k (i : ℕ) = i := by
  refine Fin.ext ?_
  show ((i : ℕ) % (k + 1 : ℤ) : ℤ).toNat = i
  rw [Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)]
  rfl

/-- The next integer is the next letter. -/
theorem stepIdx_add_one (n : ℤ) : stepIdx k (n + 1) = stepIdx k n + 1 := by
  refine Fin.ext ?_
  rw [Fin.val_add_one]
  have h₁ := Int.emod_nonneg n (show ((k : ℤ) + 1) ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos n (show (0 : ℤ) < k + 1 by omega)
  have h := Int.mul_ediv_add_emod n (k + 1)
  show ((n + 1) % (k + 1 : ℤ)).toNat = _
  split_ifs with hl
  · have hl' := congrArg Fin.val hl
    simp only [stepIdx, Fin.val_last] at hl'
    rw [show n + 1 = (k + 1 : ℤ) * (n / (k + 1) + 1) by rw [mul_add, mul_one]; omega,
      Int.mul_emod_right]
    rfl
  · have hl' : (n % (k + 1 : ℤ)).toNat ≠ k := fun e => hl (Fin.ext e)
    show _ = (n % (k + 1 : ℤ)).toNat + 1
    have e : (n + 1) % (k + 1 : ℤ) = n % (k + 1) + 1 := by
      conv_lhs => rw [← h, add_assoc, Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    omega

/-- The index only depends on the residue. -/
theorem stepIdx_add_period (n : ℤ) : stepIdx k (n + (k + 1)) = stepIdx k n := by
  refine Fin.ext ?_
  show ((n + (k + 1)) % (k + 1 : ℤ)).toNat = (n % (k + 1 : ℤ)).toNat
  rw [Int.add_emod_right]

/-- Periods multiply by powers of the product of the letters. -/
theorem vertex_add_mul_period (n q : ℤ) :
    vertex w (n + q * (k + 1)) = periodWord w ^ q * vertex w n := by
  rw [vertex, vertex, Int.add_mul_emod_self_right,
    Int.add_mul_ediv_right _ _ (show ((k : ℤ) + 1) ≠ 0 by omega), add_comm, zpow_add, mul_assoc]

/-- A period multiplies by the product of the letters. -/
theorem vertex_add_period (n : ℤ) : vertex w (n + (k + 1)) = periodWord w * vertex w n := by
  simpa using vertex_add_mul_period (w := w) n 1

/-- One step multiplies by its letter. -/
theorem vertex_add_one (n : ℤ) :
    vertex w (n + 1) = vertex w n * FreeGroup.mk [dirLetter (w (stepIdx k n))] := by
  have hp : ((k : ℤ) + 1) ≠ 0 := by omega
  have h₁ := Int.emod_nonneg n hp
  have h₂ := Int.emod_lt_of_pos n (show (0 : ℤ) < k + 1 by omega)
  have hlen : (wordLetters w).length = k + 1 := by simp [wordLetters]
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h₁
  have hn := Int.mul_ediv_add_emod n (k + 1)
  have hget : (wordLetters w).take (r + 1) =
      (wordLetters w).take r ++ [dirLetter (w (stepIdx k n))] := by
    rw [List.take_succ_eq_append_getElem (by omega)]
    congr 2
    simp only [wordLetters, List.getElem_ofFn]
    congr 2
    exact Fin.ext (by simp [stepIdx, hr])
  rw [vertex, vertex, mul_assoc, FreeGroup.mul_mk, hr, Int.toNat_natCast, ← hget]
  by_cases hl : r = k
  · rw [show n + 1 = 0 + (n / (k + 1) + 1) * (k + 1 : ℤ) by rw [add_mul]; linarith [hn, hr, hl],
      Int.add_mul_ediv_right _ _ hp, Int.add_mul_emod_self_right, Int.zero_ediv, Int.zero_emod,
      zero_add, zpow_add_one,
      show (wordLetters w).take (r + 1) = wordLetters w from List.take_of_length_le (by omega)]
    simp [periodWord, FreeGroup.one_eq_mk]
  · rw [show n + 1 = ((r + 1 : ℕ) : ℤ) + n / (k + 1) * (k + 1 : ℤ) by push_cast; linarith [hn, hr],
      Int.add_mul_ediv_right _ _ hp, Int.add_mul_emod_self_right,
      Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega),
      zero_add, Int.toNat_natCast]

variable (w) in
/-- The letters of the segment of `m` steps from `n`. -/
def segment (n : ℤ) (m : ℕ) : List (Fin 2 × Bool) :=
  List.ofFn fun t : Fin m => dirLetter (w (stepIdx k (n + t.val)))

/-- The segment leads from one vertex to the other. -/
theorem inv_vertex_mul_vertex (n : ℤ) (m : ℕ) :
    (vertex w n)⁻¹ * vertex w (n + m) = FreeGroup.mk (segment w n m) := by
  induction m with
  | zero => simp [segment, ← FreeGroup.one_eq_mk]
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, vertex_add_one, ← mul_assoc, ih, FreeGroup.mul_mk]
    congr 1
    rw [segment, segment, List.ofFn_succ', List.concat_eq_append]
    simp [Fin.val_castSucc]

/-- The segments of a reduced word are reduced. -/
theorem isReduced_segment (hw : IsReducedWord w) (n : ℤ) (m : ℕ) :
    FreeGroup.IsReduced (segment w n m) := by
  have key : ∀ a b : ZMod 4, b ≠ a + 2 →
      ((dirLetter a).1 = (dirLetter b).1 → (dirLetter a).2 = (dirLetter b).2) := by decide
  rw [FreeGroup.IsReduced, List.isChain_iff_getElem]
  intro i hi
  simp only [segment, List.getElem_ofFn]
  refine key _ _ ?_
  rw [Nat.cast_succ, ← add_assoc, stepIdx_add_one]
  exact hw _

/-- The reduced word between two vertices. -/
theorem toWord_inv_vertex_mul_vertex (hw : IsReducedWord w) (n : ℤ) (m : ℕ) :
    ((vertex w n)⁻¹ * vertex w (n + m)).toWord = segment w n m := by
  rw [inv_vertex_mul_vertex, FreeGroup.toWord_mk, (isReduced_segment hw n m).reduce_eq]

/-- Vertices are different at different times. -/
theorem vertex_injective (hw : IsReducedWord w) : Function.Injective (vertex w) := by
  suffices h : ∀ n (m : ℕ), vertex w n = vertex w (n + m) → m = 0 by
    intro a b e
    rcases le_total a b with hab | hab <;> obtain ⟨m, rfl⟩ := Int.le.dest hab
    · simp [h a m e]
    · simp [h b m e.symm]
  intro n m e
  have h := toWord_inv_vertex_mul_vertex hw n m
  rw [← e, inv_mul_cancel, FreeGroup.toWord_one] at h
  simpa [segment] using (congrArg List.length h).symm

end BorderedFloer.CurvePairing
