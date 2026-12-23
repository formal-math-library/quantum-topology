/-
Runs of short steps round the puncture in an arc system.
-/
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Matrix.Basic
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.EdgeMatrix
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Exchange

/-!
# Strands

An arc that goes up to the neighbouring side, cyclically, is a step round the puncture.  The next
step starts at the opposite end of the crossing that is reached, one side lower.  If no sequence
of steps closes up, the number of passes of the top side before an end is a depth, which the steps
raise exactly at the top side.

## Main definitions

* `BorderedFloer.CurvePairing.ArcSystem.strandStep`: the step.
* `BorderedFloer.CurvePairing.ArcSystem.IsAcyclic`: no steps close up.
* `BorderedFloer.CurvePairing.ArcSystem.depth`: the depth.

## Main statements

* `BorderedFloer.CurvePairing.ArcSystem.strandMatrix_mul_weightMatrix`: weights move along steps.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open CurveClassification

namespace ArcSystem

variable {n : ℕ} (B : ArcSystem n)

/-- The end of a crossing opposite to an end. -/
def oppEnd (e : B.Arc × Bool) : B.Arc × Bool :=
  B.endpoint.symm ((B.endpoint e).1, !(B.endpoint e).2)

/-- The opposite of the opposite end. -/
theorem oppEnd_oppEnd (e : B.Arc × Bool) : B.oppEnd (B.oppEnd e) = e := by
  simp [oppEnd]

/-- The opposite end is two sides away. -/
theorem endSideAt_oppEnd (e : B.Arc × Bool) : B.endSideAt (B.oppEnd e) = B.endSideAt e + 2 := by
  simp [oppEnd, endSideAt, B.side_not]

/-- The next end of a run. -/
def strandStep (e : B.Arc × Bool) : Edge (B.Arc × Bool) n :=
  if B.endSideAt (e.1, !e.2) = B.endSideAt e + 1 then
    some (B.oppEnd (e.1, !e.2), B.transport e)
  else none

/-- A step lowers the side by one. -/
theorem strandStep_eq_some {e e' : B.Arc × Bool} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h : B.strandStep e = some (e', M)) :
    B.endSideAt (e.1, !e.2) = B.endSideAt e + 1 ∧ e' = B.oppEnd (e.1, !e.2) ∧
      B.endSideAt e' = B.endSideAt e - 1 := by
  rw [strandStep] at h
  split_ifs at h with hs
  cases h
  refine ⟨hs, rfl, ?_⟩
  rw [endSideAt_oppEnd, hs]
  generalize B.endSideAt e = s
  revert s; decide

/-- The end reached by a step, forgetting the matrix. -/
def nextEnd (e : B.Arc × Bool) : Option (B.Arc × Bool) :=
  (B.strandStep e).map Prod.fst

/-- A step determines where it starts. -/
theorem nextEnd_injective {e e' f : B.Arc × Bool} (h : B.nextEnd e = some f)
    (h' : B.nextEnd e' = some f) : e = e' := by
  have key : ∀ e, B.nextEnd e = some f → B.oppEnd f = (e.1, !e.2) := fun e he => by
    simp only [nextEnd, Option.map_eq_some_iff] at he
    obtain ⟨⟨g, M⟩, hg, rfl⟩ := he
    rw [(B.strandStep_eq_some hg).2.1, oppEnd_oppEnd]
  have := (key e h).symm.trans (key e' h')
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 this
  exact Prod.ext h₁ (Bool.not_inj h₂)

/-- Several steps. -/
def stepsEnd : ℕ → B.Arc × Bool → Option (B.Arc × Bool)
  | 0, e => some e
  | k + 1, e => (stepsEnd k e).bind B.nextEnd

/-- No sequence of steps closes up. -/
def IsAcyclic : Prop :=
  ∀ e k, B.stepsEnd (k + 1) e ≠ some e

/-- The end comes after the other one. -/
def Reaches (e f : B.Arc × Bool) : Prop :=
  ∃ k, B.stepsEnd (k + 1) e = some f

open Classical in
/-- The number of passes of the top side before an end. -/
def depth (f : B.Arc × Bool) : ℕ :=
  (Finset.univ.filter fun e => B.endSideAt e = 3 ∧ B.Reaches e f).card

/-- A step counts the passes. -/
theorem depth_nextEnd (hB : B.IsAcyclic) {e f : B.Arc × Bool} (h : B.nextEnd e = some f) :
    B.depth f = B.depth e + if B.endSideAt e = 3 then 1 else 0 := by
  classical
  have hr : ∀ g, B.Reaches g f ↔ g = e ∨ B.Reaches g e := fun g => by
    constructor
    · rintro ⟨k, hk⟩
      change (B.stepsEnd k g).bind B.nextEnd = some f at hk
      rw [Option.bind_eq_some_iff] at hk
      obtain ⟨u, hu, hu'⟩ := hk
      obtain rfl := B.nextEnd_injective hu' h
      rcases k with - | k
      · exact Or.inl (Option.some.inj hu)
      · exact Or.inr ⟨k, hu⟩
    · rintro (rfl | ⟨k, hk⟩)
      · exact ⟨0, by simp [stepsEnd, h]⟩
      · exact ⟨k + 1, by
          show (B.stepsEnd (k + 1) g).bind B.nextEnd = some f
          rw [hk]
          exact h⟩
  have hne : ¬ B.Reaches e e := fun ⟨k, hk⟩ => hB e k hk
  rw [depth, depth]
  split_ifs with hs
  · rw [show (Finset.univ.filter fun g => B.endSideAt g = 3 ∧ B.Reaches g f) =
      insert e (Finset.univ.filter fun g => B.endSideAt g = 3 ∧ B.Reaches g e) from
      Finset.ext fun g => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hr]
        constructor
        · rintro ⟨h₁, h₂ | h₂⟩
          exacts [Or.inl h₂, Or.inr ⟨h₁, h₂⟩]
        · rintro (rfl | ⟨h₁, h₂⟩)
          exacts [⟨hs, Or.inl rfl⟩, ⟨h₁, Or.inr h₂⟩]]
    rw [Finset.card_insert_of_notMem (by simp [hne])]
  · rw [add_zero]
    refine congrArg Finset.card (Finset.ext fun g => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr]
    constructor
    · rintro ⟨h₁, rfl | h₂⟩
      exacts [absurd h₁ hs, ⟨h₁, h₂⟩]
    · exact fun ⟨h₁, h₂⟩ => ⟨h₁, Or.inr h₂⟩

/-- An end that no step reaches has depth zero. -/
theorem depth_eq_zero {f : B.Arc × Bool} (h : ∀ e, B.nextEnd e ≠ some f) : B.depth f = 0 := by
  classical
  rw [depth, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro g - ⟨-, k, hk⟩
  change (B.stepsEnd k g).bind B.nextEnd = some f at hk
  rw [Option.bind_eq_some_iff] at hk
  obtain ⟨u, -, hu⟩ := hk
  exact h u hu

/-- Runs are shorter than the number of ends. -/
theorem stepsEnd_eq_none (hB : B.IsAcyclic) (e : B.Arc × Bool) {k : ℕ}
    (hk : Fintype.card (B.Arc × Bool) ≤ k) : B.stepsEnd k e = none := by
  by_contra hne
  have hall : ∀ i, i ≤ k → B.stepsEnd i e ≠ none := fun i hi => by
    intro h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    refine hne ?_
    clear hne hk hi
    induction j with
    | zero => exact h
    | succ j ih =>
      show (B.stepsEnd (i + j) e).bind B.nextEnd = none
      rw [ih]
      rfl
  choose g hg using fun i : Fin (k + 1) =>
    Option.ne_none_iff_exists'.1 (hall i.1 (Nat.lt_succ_iff.1 i.2))
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simpa using Nat.lt_succ_of_le hk)
  have cyc : ∀ a b : ℕ, a < b → ∀ u, B.stepsEnd a e = some u → B.stepsEnd b e ≠ some u := by
    intro a b hab u ha hb
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    refine hB u c ?_
    rw [← hb]
    clear hb hab
    induction c with
    | zero => show (some u).bind B.nextEnd = _; rw [← ha]; rfl
    | succ c ih =>
      show (B.stepsEnd (c + 1) u).bind B.nextEnd = _
      rw [ih]
      rfl
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hlt
  · exact cyc _ _ hlt _ (hg i) (by rw [hg j, heq])
  · exact cyc _ _ hlt _ (hg j) (by rw [hg i, heq])

/-- The matrix of a step. -/
abbrev strandMatrix : Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2) :=
  edgeMatrix B.strandStep

/-- The diagonal matrix of a function of the depth and the side. -/
def weightMatrix (φ : ℕ → Fin 4 → ZMod 2) :
    Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2) :=
  Matrix.diagonal fun x => φ (B.depth x.1) (B.endSideAt x.1)

/-- Products of weights. -/
theorem weightMatrix_mul (φ ψ : ℕ → Fin 4 → ZMod 2) :
    B.weightMatrix φ * B.weightMatrix ψ = B.weightMatrix fun d s => φ d s * ψ d s :=
  Matrix.diagonal_mul_diagonal _ _

/-- Weights move along steps. -/
theorem strandMatrix_mul_weightMatrix (hB : B.IsAcyclic) (φ : ℕ → Fin 4 → ZMod 2) :
    B.strandMatrix * B.weightMatrix φ =
      B.weightMatrix (fun d s => φ (d + if s = 3 then 1 else 0) (s - 1)) * B.strandMatrix := by
  ext x y
  rw [weightMatrix, weightMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : B.strandMatrix x y = 0
  · simp [h]
  · obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero h
    rw [B.depth_nextEnd hB (e := x.1) (f := y.1) (by simp [nextEnd, hM]),
      (B.strandStep_eq_some hM).2.2, mul_comm]

/-- Long runs vanish. -/
theorem strandMatrix_pow_eq_zero (hB : B.IsAcyclic) {k : ℕ}
    (hk : Fintype.card (B.Arc × Bool) ≤ k) : B.strandMatrix ^ k = 0 := by
  have key : ∀ i x y, (B.strandMatrix ^ i) x y ≠ 0 → B.stepsEnd i x.1 = some y.1 := by
    intro i
    induction i with
    | zero =>
      intro x y h
      rw [pow_zero] at h
      by_cases hxy : x = y
      · simp [stepsEnd, hxy]
      · exact absurd (Matrix.one_apply_ne hxy) h
    | succ i ih =>
      intro x y h
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero (right_ne_zero_of_mul hz)
      show (B.stepsEnd i x.1).bind B.nextEnd = _
      rw [ih x z (left_ne_zero_of_mul hz)]
      simp [nextEnd, hM]
  ext x y
  by_contra h
  exact absurd (key k x y h) (by rw [B.stepsEnd_eq_none hB x.1 hk]; simp)

end ArcSystem

end BorderedFloer.CurvePairing
