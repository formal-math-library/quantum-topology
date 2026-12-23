/-
The reduced word of the curve of a train track.
-/
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Words
import Canon.Lemmas.BorderedFloer.PuncturedTorus.CrossingWord
import Canon.Lemmas.BorderedFloer.TrainTrack.Basic

/-!
# The word of a train track of parallel curves

The curve of such a train track crosses the axes as rarely as possible, so the steps from square to
square form a reduced word, and the sides on which its arcs start and end are those of the word.

## Main results

* `BorderedFloer.ParallelTrack.exists_isReducedWord`: the reduced word of the crossings.
-/

open Set

noncomputable section

namespace BorderedFloer

open CurveClassification CurveUniqueness PuncturedTorus

/-- The side on which a step leaves a square. -/
theorem squareSide_eq_outSide {p q : ℤ × ℤ} {m x : ℝ × ℝ} {d : ZMod 4}
    (hm : m ∈ (Chart.square p).domain) (hx : ∀ q, x ≠ latticePoint q)
    (hp : x ∈ closure (Chart.square p).domain) (hq : x ∈ closure (Chart.square q).domain)
    (hd : centre q = centre p + stepVector d) : squareSide m x = outSide d := by
  obtain ⟨h1, h2, h3, h4⟩ := hm
  have e1 : ⌊m.1⌋ = p.1 := Int.floor_eq_iff.2 ⟨h1.le, h2⟩
  have e2 : ⌊m.2⌋ = p.2 := Int.floor_eq_iff.2 ⟨h3.le, h4⟩
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem_Icc_of_mem_closure hp
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := mem_Icc_of_mem_closure hq
  have hlat : ∀ m n : ℤ, x.1 = m → x.2 = n → False := fun m n h1 h2 => hx (m, n) (Prod.ext h1 h2)
  have d1 := congrArg Prod.fst hd
  have d2 := congrArg Prod.snd hd
  have hc : ∀ d : ZMod 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
  rw [squareSide, e1, e2]
  rcases hc d with rfl | rfl | rfl | rfl <;> simp +decide [centre, stepVector] at d1 d2
  · have hx2 : x.2 = p.2 := by linarith
    rw [if_neg fun h => hlat (p.1 + 1) p.2 (by push_cast; exact h) hx2, if_pos hx2]
    rfl
  · have hx1 : x.1 = p.1 := by linarith
    rw [if_neg (by rw [hx1]; linarith), if_neg fun h => hlat _ _ hx1 h, if_pos hx1]
    rfl
  · have hx2 : x.2 = ((p.2 + 1 : ℤ) : ℝ) := by push_cast; linarith
    rw [if_neg fun h => hlat (p.1 + 1) _ (by push_cast; exact h) hx2,
      if_neg (by rw [hx2]; push_cast; linarith), if_neg fun h => hlat _ _ h hx2]
    rfl
  · rw [if_pos (by linarith)]
    rfl

/-- The side on which a step arrives in a square. -/
theorem squareSide_eq_inSide {p q : ℤ × ℤ} {m x : ℝ × ℝ} {d : ZMod 4}
    (hm : m ∈ (Chart.square q).domain) (hx : ∀ q, x ≠ latticePoint q)
    (hp : x ∈ closure (Chart.square p).domain) (hq : x ∈ closure (Chart.square q).domain)
    (hd : centre q = centre p + stepVector d) : squareSide m x = inSide d := by
  have h1 : ∀ d : ZMod 4, outSide (d + 2) = inSide d := by decide
  have h2 : stepVector (d + 2) = -stepVector d := by
    have hc : ∀ d : ZMod 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
    rcases hc d with rfl | rfl | rfl | rfl <;> simp +decide [stepVector]
  rw [← h1, squareSide_eq_outSide hm hx hq hp (by rw [hd, h2]; abel)]

namespace ParallelTrack

/-- **The reduced word of the crossings** of the curve of a train track: its steps lead from square
to square, the curve is freely homotopic to the curve of the word, and the arc that follows a
crossing starts on the side by which the step arrives and ends on the side by which the next one
leaves. -/
theorem exists_isReducedWord {n : ℕ} (T : ParallelTrack n) :
    ∃ w : Fin (T.last + 1) → ZMod 4, IsReducedWord w ∧ IsFreelyHomotopic T.curve (wordCurve w) ∧
      ∀ i : Fin (T.last + 1), T.startSide i = inSide (w i) ∧ T.endSide i = outSide (w (i + 1)) := by
  have hγ := T.isImmersed.1
  obtain ⟨w, p, hw, hγw, hp, hstep⟩ := exists_isReducedWord_of_encard_le hγ T.isMinimal
    T.strictMono_crossing T.crossing_add fun t => by rw [T.range_crossing]; rfl
  refine ⟨w, hw, hγw, fun i => ?_⟩
  have hmid : ∀ j, T.middle j ∈ (Chart.square (p (j + 1))).domain := fun j => by
    have h := T.strictMono_crossing (show j < j + 1 by omega)
    refine hp (j + 1) _ ⟨?_, by linarith⟩
    rw [add_sub_cancel_right]
    linarith
  have hcl : ∀ j, T.curve (T.crossing j) ∈ closure (Chart.square (p j)).domain ∧
      T.curve (T.crossing j) ∈ closure (Chart.square (p (j + 1))).domain := by
    intro j
    have l1 := T.strictMono_crossing (show j - 1 < j by omega)
    have l2 := T.strictMono_crossing (show j < j + 1 by omega)
    refine ⟨map_mem_closure hγ.1 ?_ (hp j), map_mem_closure hγ.1 ?_ (hp (j + 1))⟩
    · rw [closure_Ioo l1.ne]
      exact right_mem_Icc.2 l1.le
    · rw [add_sub_cancel_right, closure_Ioo l2.ne]
      exact left_mem_Icc.2 l2.le
  have hcast : ∀ j : ℕ, wordStep w j = stepVector (w (Fin.ofNat (T.last + 1) j)) := fun j => by
    rw [wordStep]
    congr 2
    have h : (j : ℤ) % (T.last + 1 : ℤ) = ((j % (T.last + 1) : ℕ) : ℤ) := by push_cast; rfl
    refine Fin.ext ?_
    show ((j : ℤ) % (T.last + 1 : ℤ)).toNat % (T.last + 1) = j % (T.last + 1)
    rw [h, Int.toNat_natCast, Nat.mod_mod]
  have hi : wordStep w (i : ℕ) = stepVector (w i) := by
    rw [hcast]
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt i.2)
  have hi1 : wordStep w ((i : ℕ) + 1 : ℤ) = stepVector (w (i + 1)) := by
    have h := hcast (i + 1)
    push_cast at h
    rw [h]
    congr 2
    exact Fin.ext (by simp [Fin.val_add, Fin.ofNat])
  exact ⟨squareSide_eq_inSide (hmid _) (hγ.2.2 _) (hcl _).1 (hcl _).2 (by rw [hstep, hi]),
    squareSide_eq_outSide (hmid _) (hγ.2.2 _) (hcl _).1 (hcl _).2 (by rw [hstep, hi1])⟩

end ParallelTrack

end BorderedFloer
