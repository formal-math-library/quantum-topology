/-
One round of the descent in Lackenby's bound for the unknot.
-/
import Canon.Diagram.MoveBound.Proofs.Assembly
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Runs
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Tight

/-!
# A round

A state is first made tight.  A tight sheet has no good window of the radius given, so when it is
heavy a long run of twins of low valence exists, and a batch of moves at that run lowers the weight
by the fraction of the run.

## Main results

* `LowDimensionalTopology.exists_round`: the round hypothesis of the assembly from a window bound and a batch.
-/

open Diagram Diagram.PlaneDiagram

namespace LowDimensionalTopology

open Matching

variable {Pictured : ∀ {n : ℕ}, Grid.Diagram n → PlaneDiagram 1 → Prop} {n C B r d : ℕ}

/-- **A round.**  If tight sheets have no good window of radius `r` and a run of `m` twins of low
valence gives, within `C` steps, a state lighter by at least one `d`-th of `m ≥ 2`, then a state
leads within `C` steps to one lighter by the factor `1 - 1 / Q` or to one
of weight at most `279 (2 r + 1)² n²`, where `Q = 279 (2 r + 1)² n² d`. -/
theorem exists_round [NeZero n]
    (hknot : ∀ s : GridState Pictured n, s.rim.IsKnot)
    (hwindow : ∀ s : GridState Pictured n, s.sheet.IsTight →
      ∀ x, ¬ IsWindow s.sheet.pointTurn s.sheet.polyTurn s.sheet.IsGood r x)
    (hbatch : ∀ s : GridState Pictured n, s.sheet.IsTight → ∀ (m : ℕ) (a : ℕ → Fin n × ℤ), 2 ≤ m →
      (∀ i < m, a i ∈ s.sheet.pts ∧ s.sheet.valence (a i) < 4 ∧
        ∀ k, s.sheet.IsBigon k (.inl (a i)) ↔ s.sheet.IsBigon k (.inl (a 0))) →
      (∀ i, i + 1 < m → s.sheet.IsTwin (a i) (a (i + 1))) →
      ∃ s' : GridState Pictured n, SimplifiesWithin C B s.picture s'.picture ∧
        s'.sheet.weight ≤ s.sheet.weight ∧ m ≤ d * (s.sheet.weight - s'.sheet.weight))
    {q : ℕ} (hq : 279 * (2 * r + 1) ^ 2 * n ^ 2 * d ≤ q + 1)
    (hpicture : ∀ s : GridState Pictured n, s.picture.crossingNumber ≤ B)
    (s : GridState Pictured n) :
    ∃ s' : GridState Pictured n, SimplifiesWithin C B s.picture s'.picture ∧
      ((q + 1) * s'.sheet.weight ≤ q * s.sheet.weight ∨
        s'.sheet.weight ≤ 279 * (2 * r + 1) ^ 2 * n ^ 2) := by
  obtain ⟨S, hS, hle⟩ := Sheet.exists_isTight (hknot s) s.isSpherical
  let t : GridState Pictured n := ⟨s.grid, s.picture, s.rim, S, s.pictured, s.isRimOf,
    hS.isMinimal.1, hS.isConnected⟩
  obtain ⟨m, a, ha, hrun, hw⟩ := S.exists_run_of_forall_not_isWindow hS.noGapChord
    s.isRimOf.hi_lt hS.eulerChar_eq_one (hwindow t hS)
  set A := (2 * r + 1) ^ 2 with hA
  have hTS : 279 * A * n ^ 2 < S.weight ∨ S.weight ≤ 279 * A * n ^ 2 := lt_or_ge _ _
  rcases hTS with hTS | hTS
  · have hn : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
    have hm : 2 ≤ m := by
      by_contra! hlt
      have h1 : 31 * A * (8 * n ^ 2 * m + n) ≤ 31 * A * (9 * n ^ 2) :=
        Nat.mul_le_mul_left _ (by
          have : 8 * n ^ 2 * m ≤ 8 * n ^ 2 * 1 := Nat.mul_le_mul_left _ (by omega)
          omega)
      have h2 : 31 * A * (9 * n ^ 2) = 279 * A * n ^ 2 := by ring
      omega
    obtain ⟨s', hs', hw', hmd⟩ := hbatch t hS m a hm ha hrun
    refine ⟨s', hs', Or.inl ?_⟩
    obtain ⟨f, hf⟩ : ∃ f, S.weight = s'.sheet.weight + f := Nat.exists_eq_add_of_le hw'
    have hfd : m ≤ d * f := by simpa [t, hf] using hmd
    have hSQ : S.weight ≤ (q + 1) * f := by
      have h1 : S.weight ≤ 279 * A * n ^ 2 * m := by
        have : n ≤ n ^ 2 * m := hn.trans (Nat.le_mul_of_pos_right _ (by omega))
        calc S.weight ≤ 31 * A * (8 * n ^ 2 * m + n) := hw
          _ ≤ 31 * A * (9 * (n ^ 2 * m)) := Nat.mul_le_mul_left _ (by rw [mul_assoc]; omega)
          _ = 279 * A * n ^ 2 * m := by ring
      calc S.weight ≤ 279 * A * n ^ 2 * m := h1
        _ ≤ 279 * A * n ^ 2 * (d * f) := Nat.mul_le_mul_left _ hfd
        _ = 279 * A * n ^ 2 * d * f := by ring
        _ ≤ (q + 1) * f := Nat.mul_le_mul_right f hq
    have h3 : (q + 1) * s'.sheet.weight ≤ q * S.weight := by
      rw [hf] at hSQ ⊢
      nlinarith
    exact h3.trans (Nat.mul_le_mul_left q hle)
  · exact ⟨t, SimplifiesWithin.of_planeIsotopic (PlaneIsotopic.refl _) (hpicture s), Or.inr hTS⟩

end LowDimensionalTopology
