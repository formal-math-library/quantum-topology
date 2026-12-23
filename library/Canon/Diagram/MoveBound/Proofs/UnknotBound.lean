/-
The polynomial bound for the unknot from its pieces.
-/
import Canon.Diagram.MoveBound.Proofs.Round

/-!
# The unknot bound from a first state, windows, batches and the end game

The constants: windows of radius `20000 n²`, batches and single end steps of at most `40 n³` moves,
first weights at most `2 ^ (600 n²)`.

## Main results

* `LowDimensionalTopology.exists_steps_isTrivial_of_pieces`: the sequence of Lackenby's theorem.
-/

open Diagram Diagram.PlaneDiagram

namespace LowDimensionalTopology

open Matching

/-- The radius of windows that tight sheets do not have. -/
def windowRadius (n : ℕ) : ℕ := 20000 * n ^ 2

/-- The weight below which the end game starts; as many lowerings of the weight halve it. -/
def endThreshold (n : ℕ) : ℕ := 279 * (2 * windowRadius n + 1) ^ 2 * n ^ 2

/-- The first factor of the halving rounds. -/
theorem two_mul_windowRadius_add_one_sq_le {n : ℕ} (hn : 1 ≤ n) :
    (2 * windowRadius n + 1) ^ 2 ≤ 40001 ^ 2 * n ^ 4 := by
  have h : 2 * windowRadius n + 1 ≤ 40001 * n ^ 2 := by
    have := Nat.one_le_pow 2 n hn
    unfold windowRadius; omega
  calc (2 * windowRadius n + 1) ^ 2 ≤ (40001 * n ^ 2) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 40001 ^ 2 * n ^ 4 := by ring

/-- **The sequence from the pieces.**  A diagram without crossings needs no move.  For a diagram
with `c ≥ 1` crossings a first state of grid number `n ≤ 8 c` leads through rounds and the end game
to a trivial diagram within `(236 c) ^ 11` moves and `(7 c) ^ 2` crossings. -/
theorem exists_steps_isTrivial_of_pieces
    {Pictured : ∀ {n : ℕ}, Grid.Diagram n → PlaneDiagram 1 → Prop} {c : ℕ} {D : PlaneDiagram 1}
    (hc : D.crossingNumber = c)
    (hfirst : 1 ≤ c → ∃ n B, 1 ≤ n ∧ n ≤ 8 * c ∧ B ≤ (7 * c) ^ 2 ∧
      (∃ s₀ : GridState Pictured n, SimplifiesWithin (10 ^ 20 * c ^ 11) B D s₀.picture ∧
        s₀.sheet.weight ≤ 2 ^ (600 * n ^ 2)) ∧
      (∀ s : GridState Pictured n, s.rim.IsKnot) ∧
      (∀ s : GridState Pictured n, s.picture.crossingNumber ≤ B) ∧
      (∀ [NeZero n] (s : GridState Pictured n), s.sheet.IsTight →
        ∀ x, ¬ IsWindow s.sheet.pointTurn s.sheet.polyTurn s.sheet.IsGood (windowRadius n) x) ∧
      (∀ [NeZero n] (s : GridState Pictured n), s.sheet.IsTight →
        ∀ (m : ℕ) (a : ℕ → Fin n × ℤ), 2 ≤ m →
          (∀ i < m, a i ∈ s.sheet.pts ∧ s.sheet.valence (a i) < 4 ∧
            ∀ k, s.sheet.IsBigon k (.inl (a i)) ↔ s.sheet.IsBigon k (.inl (a 0))) →
          (∀ i, i + 1 < m → s.sheet.IsTwin (a i) (a (i + 1))) →
          ∃ s' : GridState Pictured n, SimplifiesWithin (40 * n ^ 3) B s.picture s'.picture ∧
            s'.sheet.weight ≤ s.sheet.weight ∧ m ≤ s.sheet.weight - s'.sheet.weight) ∧
      (∀ s : GridState Pictured n, s.sheet.weight ≤ endThreshold n → ∃ D' : PlaneDiagram 1,
        SimplifiesWithin (40 * n ^ 3 * (3 * (endThreshold n + n))) B s.picture D' ∧ D'.IsTrivial)) :
    ∃ m ≤ (236 * c) ^ 11, ∃ G : Fin (m + 1) → PlaneDiagram 1, G 0 = D ∧
      (∀ j : Fin m, (G j.castSucc).ReidemeisterStep (G j.succ)) ∧ (G (Fin.last m)).IsTrivial ∧
      ∀ j, (G j).crossingNumber ≤ (7 * c) ^ 2 := by
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · exact ⟨0, Nat.zero_le _, fun _ => D, rfl, fun j => j.elim0,
      (Set.ncard_eq_zero (finite_crossings _)).1 hc, fun _ => hc.le.trans (Nat.zero_le _)⟩
  obtain ⟨n, B, hn, hn', hB, ⟨s₀, hs₀, hw₀⟩, hknot, hpicture, hwindow, hbatch, hend⟩ :=
    hfirst hcpos
  have : NeZero n := ⟨by omega⟩
  have hR := two_mul_windowRadius_add_one_sq_le hn
  have hQpos : 1 ≤ endThreshold n :=
    Nat.one_le_iff_ne_zero.2 (by unfold endThreshold; positivity)
  refine exists_steps_isTrivial_of_state hn hn' hB s₀ hs₀ hw₀ hpicture
    (C := 40 * n ^ 3) (q := endThreshold n - 1) (T := endThreshold n)
    (E := 3 * (endThreshold n + n)) (a := 40) (b := 279 * 40001 ^ 2) (K := 600)
    (e := 3 * (279 * 40001 ^ 2 + 1)) (i := 10 ^ 20) (fun s _ => ?_) hend le_rfl ?_ le_rfl ?_ le_rfl
    (by norm_num)
  · exact exists_round (r := windowRadius n) (d := 1) hknot hwindow
      (fun s hs m a hm ha hr => by simpa using hbatch s hs m a hm ha hr)
      (by rw [Nat.sub_add_cancel hQpos, endThreshold, mul_one]) hpicture s
  · rw [Nat.sub_add_cancel hQpos, endThreshold]
    calc 279 * (2 * windowRadius n + 1) ^ 2 * n ^ 2
        ≤ 279 * (40001 ^ 2 * n ^ 4) * n ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hR)
      _ = 279 * 40001 ^ 2 * n ^ 6 := by ring
  · have h8 : n ≤ n ^ 8 := Nat.le_self_pow (by norm_num) n
    have h68 : n ^ 6 ≤ n ^ 8 := Nat.pow_le_pow_right hn (by norm_num)
    refine le_trans (Nat.mul_le_mul_left 3 ?_) (le_of_eq (mul_assoc 3 _ _).symm)
    calc endThreshold n + n ≤ 279 * (40001 ^ 2 * n ^ 4) * n ^ 2 + n ^ 8 := by
          unfold endThreshold
          exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hR)) h8
      _ = 279 * 40001 ^ 2 * n ^ 6 + n ^ 8 := by ring
      _ ≤ (279 * 40001 ^ 2 + 1) * n ^ 8 := by
          rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h68) _

end LowDimensionalTopology
