/-
The algorithm that makes a map with fixed lines nice.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Band

/-!
# Unmarked faces become bigons and squares by moves off fixed lines

Let a class of maps with fixed alpha and beta lines be closed under fingers and slides of free
beta edges and under exchanging alpha and beta.  Assume the fixed lines reach marked faces, every
face is reached from a marked one off the fixed lines, and also across alpha edges alone.  Then
some map of the class has only bigons and squares as unmarked faces.  This is the combinatorial
part of Theorem 6.4 of Juhász's paper on surface decompositions.

## Main results

* `Sutured.Nice.IsMoveClosed.exists_half_le_two`.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

namespace Sutured.Nice

/-- A class of maps with fixed lines, closed under the moves off the lines and under exchanging
alpha and beta, with the properties that the algorithm needs. -/
structure IsMoveClosed (P : LineMap → Prop) : Prop where
  /-- A fixed alpha line is fixed on both sides. -/
  fA_fixedA : ∀ {L}, P L → ∀ x, L.fixedA (L.toMap.fA x) ↔ L.fixedA x
  /-- A fixed beta line is fixed on both sides. -/
  fB_fixedB : ∀ {L}, P L → ∀ x, L.fixedB (L.toMap.fB x) ↔ L.fixedB x
  /-- An edge of a fixed beta line is fixed at both ends. -/
  sB_fixedB : ∀ {L}, P L → ∀ x, L.fixedB (L.toMap.sB x) ↔ L.fixedB x
  /-- Every face is reached from a marked one off the fixed lines. -/
  isCoveredAcross : ∀ {L}, P L → L.IsCoveredAcross
  /-- Every face is reached from a marked one across alpha edges alone. -/
  isCovered_swap : ∀ {L}, P L → (swapMap L.toMap).IsCovered
  /-- Each side of a fixed beta line meets a marked face. -/
  marked_side : ∀ {L}, P L → ∀ x, L.fixedB x → ∃ y ∈ L.toMap.side x, L.toMap.marked y
  /-- A free edge may be pushed by a finger. -/
  finger : ∀ {L L'}, BetaFinger L L' → P L → P L'
  /-- A free circle may slide over a free one. -/
  slide : ∀ {L L'}, BetaSlide L L' → P L → P L'
  /-- Alpha and beta may be exchanged. -/
  swap : ∀ {L}, P L → P L.swap

variable {P : LineMap → Prop}

/-- Fingers stay in the class. -/
theorem IsMoveClosed.fingers (hP : IsMoveClosed P) {L L' : LineMap}
    (h : Relation.ReflTransGen BetaFinger L L') (hL : P L) : P L' := by
  induction h with
  | refl => exact hL
  | tail _ s ih => exact hP.finger s ih

variable {L : LineMap} {t : L.toMap.Dart}

/-- A chain from the last edge seen from the other end of the edge of `t`. -/
theorem EndsOutside.sB (h : EndsOutside L t (L.toMap.half t - 1)) :
    EndsOutside L (L.toMap.sB t) 0 := by
  obtain ⟨N, hs, hout⟩ := h
  have hd : L.distAcross (L.toMap.sB t) = L.distAcross t :=
    (LineMap.distAcross_congr (sameFace_sB t)).symm
  refine ⟨N, ?_, fun hx => ?_⟩
  · rw [hd, corner_sB t (half_pos t), Nat.sub_zero]
    exact hs.sA
  · rw [corner_sB t (half_pos t), Nat.sub_zero, hs.across_sA le_rfl] at hx
    exact hout (sameFace_sA_right.1 ((sameFace_sB t).trans hx))

/-- At a worst face with a free beta edge to a nearer face some moves lower the complexity. -/
theorem IsMoveClosed.exists_lt_of_isWorst (hP : IsMoveClosed P) (hL : P L) (ht : IsWorst L t) :
    ∃ L', P L' ∧ L'.complexity < L.complexity := by
  have hlt : ∀ {u} (I : Improvement L u), IsWorst L u → I.result.complexity < L.complexity :=
    fun I hu => I.complexity_lt hu (hP.isCoveredAcross hL) (hP.fA_fixedA hL) (hP.fB_fixedB hL)
      (hP.sB_fixedB hL)
  have hfinger : ∀ {u}, IsWorst L u → HasFinger L u →
      ∃ L', P L' ∧ L'.complexity < L.complexity := fun hu ⟨I, hI⟩ =>
    ⟨_, hP.fingers hI hL, hlt I hu⟩
  have hend : ∀ {u}, IsWorst L u → EndsOutside L u 0 →
      ∃ L', P L' ∧ L'.complexity < L.complexity := fun {u} hu h₀ => by
    rcases exists_finger_or_band hu h₀ with h | ⟨h3, hret⟩
    · exact hfinger hu h
    · obtain ⟨I, hI⟩ := exists_slide hu (hP.marked_side hL) h3 hret
      exact ⟨_, hP.slide hI hL, hlt I hu⟩
  obtain ⟨j, hj, h⟩ := exists_outside ht (hP.isCovered_swap hL)
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact hend ht h
  by_cases hjn : j + 1 < L.toMap.half t
  · exact hfinger ht (hasFinger_of_middle ht hj0 hjn h)
  · obtain rfl : j = L.toMap.half t - 1 := by omega
    exact hend (ht.sB (hP.sB_fixedB hL)) h.sB

/-- With a bad face some moves lower the complexity. -/
theorem IsMoveClosed.exists_lt (hP : IsMoveClosed P) (hL : P L) (hbad : ∃ x, L.toMap.IsBad x) :
    ∃ L', P L' ∧ L'.complexity < L.complexity := by
  classical
  obtain ⟨x, hx, hmax⟩ :=
    Set.exists_max_image {x | L.toMap.IsBad x} L.distAcross (Set.toFinite _) hbad
  obtain ⟨y, ⟨hy, hyd⟩, hmin⟩ :=
    Set.exists_min_image {y | L.toMap.IsBad y ∧ L.distAcross y = L.distAcross x}
      L.toMap.badness (Set.toFinite _) ⟨x, hx, rfl⟩
  obtain ⟨u, hu, hc⟩ :=
    LineMap.exists_cross (hP.isCoveredAcross hL) (hP.fA_fixedA hL) (hP.fB_fixedB hL) hy.1
  have hud : L.distAcross u = L.distAcross y := (LineMap.distAcross_congr hu).symm
  have hle : ∀ z, L.toMap.IsBad z → L.distAcross z ≤ L.distAcross u := fun z hz => by
    rw [hud, hyd]
    exact hmax z hz
  have hbd : ∀ z, L.toMap.IsBad z → L.distAcross z = L.distAcross u →
      L.toMap.badness u ≤ L.toMap.badness z := fun z hz hzd => by
    rw [hu.badness_eq]
    exact hmin z ⟨hz, by rw [hzd, hud, hyd]⟩
  rcases hc with ⟨hf, hd⟩ | ⟨hf, hd⟩
  · have hbad' : ∀ z, L.swap.toMap.IsBad z ↔ L.toMap.IsBad z := fun z => by
      show ¬ L.toMap.marked z ∧ 2 < (swapMap L.toMap).half z ↔ _
      rw [half_swapMap]
      rfl
    have hw : IsWorst L.swap u :=
      { isBad := (hbad' u).2 (hu.isBad_iff.1 hy)
        dist_le := fun z hz => by
          rw [LineMap.distAcross_swap, LineMap.distAcross_swap]
          exact hle z ((hbad' z).1 hz)
        badness_le := fun z hz hzd => by
          rw [LineMap.distAcross_swap, LineMap.distAcross_swap] at hzd
          show (swapMap L.toMap).half u - 2 ≤ (swapMap L.toMap).half z - 2
          rw [half_swapMap, half_swapMap]
          exact hbd z ((hbad' z).1 hz) hzd
        free := hf
        dist_fB := by
          show L.swap.distAcross (L.toMap.fA u) + 1 = _
          rw [LineMap.distAcross_swap, LineMap.distAcross_swap, hd, hud] }
    obtain ⟨L', hL', hlt⟩ := hP.exists_lt_of_isWorst (hP.swap hL) hw
    exact ⟨L', hL', hlt.trans_eq (LineMap.complexity_swap L)⟩
  · exact hP.exists_lt_of_isWorst hL
      { isBad := hu.isBad_iff.1 hy
        dist_le := hle
        badness_le := hbd
        free := hf
        dist_fB := hd.trans hud.symm }

/-- Some map of the class has only bigons and squares off the marked faces. -/
theorem IsMoveClosed.exists_half_le_two (hP : IsMoveClosed P) (hL : P L) :
    ∃ L', P L' ∧ ∀ x, ¬ L'.toMap.marked x → L'.toMap.half x ≤ 2 := by
  suffices key : ∀ c, ∀ L, P L → L.complexity = c →
      ∃ L', P L' ∧ ∀ x, ¬ L'.toMap.marked x → L'.toMap.half x ≤ 2 from key _ L hL rfl
  intro c
  induction c using WellFoundedLT.induction with
  | _ c ih =>
    intro L hL hc
    by_cases hbad : ∃ x, L.toMap.IsBad x
    · obtain ⟨L', hL', hlt⟩ := hP.exists_lt hL hbad
      exact ih _ (hc ▸ hlt) L' hL' rfl
    · push Not at hbad
      exact ⟨L, hL, fun x hx => not_lt.1 fun h => hbad x ⟨hx, h⟩⟩

end Sutured.Nice
