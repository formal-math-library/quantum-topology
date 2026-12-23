/-
Symmetric integral matrices up to removing diagonal entries `±1`.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.StableDiagonal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Logic.Relation

/-!
# Pivot moves on linking matrices

A framed tangle with arcs indexed by `ι` and `k` circles has a symmetric integral matrix on
`ι ⊕ Fin k`. A pivot removes a circle with diagonal entry `±1` and other entries at most `1` in
absolute value and replaces the matrix by its Schur complement, as blowing down a circle round
single strands does. Adding a multiple of one circle to the other components is a composite of
pivots, so is the Schur complement at any diagonal entry `±1`, and a matrix whose circles form a
unimodular block is brought to the matrix of the arcs alone: that block is stably diagonal.

## Main definitions

* `FiniteTypeFoundations.PivotMove`: the moves.

## Main results

* `FiniteTypeFoundations.pivotCongr_addCircle`: adding multiples of a circle.
* `FiniteTypeFoundations.eqvGen_pivotMove_empty`: down to the arcs.
-/

open Matrix Relation

noncomputable section

namespace FiniteTypeFoundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The Schur complement of the diagonal entry of the circle `j`, supposed `±1`. -/
def pivotElim (Q : Matrix (ι ⊕ Fin (k + 1)) (ι ⊕ Fin (k + 1)) ℤ) (j : Fin (k + 1)) :
    Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ :=
  Matrix.of fun x y => Q (x.map id j.succAbove) (y.map id j.succAbove) -
    Q (.inr j) (.inr j) * Q (x.map id j.succAbove) (.inr j) * Q (y.map id j.succAbove) (.inr j)

variable (ι) in
/-- The moves on symmetric matrices: removal of a circle with diagonal entry `±1` and other
entries in `{-1, 0, 1}`. -/
inductive PivotMove : (Σ k, Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ) →
    (Σ k, Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ) → Prop
  | pivot {k : ℕ} (Q : Matrix (ι ⊕ Fin (k + 1)) (ι ⊕ Fin (k + 1)) ℤ) (j : Fin (k + 1))
      (hQ : Q.IsSymm) (hj : IsUnit (Q (.inr j) (.inr j)))
      (hrow : ∀ x, (Q x (.inr j)).natAbs ≤ 1) :
      PivotMove ⟨k + 1, Q⟩ ⟨k, pivotElim Q j⟩

/-- A congruence by `P` is a composite of pivots. -/
def PivotCongr (P : Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ) : Prop :=
  ∀ Q : Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ, Q.IsSymm →
    EqvGen (PivotMove ι) ⟨k, Q⟩ ⟨k, P * Q * Pᵀ⟩

theorem PivotCongr.one : PivotCongr (1 : Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ) := fun Q _ => by
  rw [one_mul, transpose_one, mul_one]
  exact EqvGen.refl _

omit [DecidableEq ι] in
theorem PivotCongr.mul {P P' : Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ} (h : PivotCongr P)
    (h' : PivotCongr P') : PivotCongr (P * P') := fun Q hQ => by
  refine EqvGen.trans _ _ _ (h' Q hQ) ?_
  have := h (P' * Q * P'ᵀ) (by simp [IsSymm, hQ.eq, mul_assoc])
  simpa [mul_assoc] using this

omit [DecidableEq ι] in
theorem isSymm_congr {Q : Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ} (hQ : Q.IsSymm)
    (P : Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ) : (P * Q * Pᵀ).IsSymm := by
  simp [IsSymm, hQ.eq, mul_assoc]

/-- The base change which adds `m x` times the circle `j` to the component `x`. -/
def addCircle (m : ι ⊕ Fin k → ℤ) (j : Fin k) : Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ :=
  1 + vecMulVec m (Pi.single (Sum.inr j) 1)

/-- The congruence which adds `m x` times the circle `j` to the component `x`. -/
theorem congr_addCircle_apply {Q : Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ} (hQ : Q.IsSymm)
    (m : ι ⊕ Fin k → ℤ) (j : Fin k) (a b : ι ⊕ Fin k) :
    (addCircle m j * Q * (addCircle m j)ᵀ) a b =
      Q a b + m a * Q b (.inr j) + m b * Q a (.inr j) + m a * m b * Q (.inr j) (.inr j) := by
  rw [addCircle, transpose_add, transpose_one, transpose_vecMulVec]
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.add_apply, vecMulVec_mul, mul_vecMulVec,
    vecMulVec_apply, single_one_vecMul, mulVec_single_one]
  simp [Matrix.row, Matrix.col, vecMulVec_apply, hQ.apply b (.inr j)]
  ring

/-- Splitting off the last circle. -/
def splitLast : ι ⊕ Fin (k + 1) → Option (ι ⊕ Fin k)
  | .inl x => some (.inl x)
  | .inr i => Fin.lastCases none (fun i => some (.inr i)) i

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem splitLast_last : splitLast (ι := ι) (.inr (Fin.last k)) = none := by
  simp [splitLast]

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem splitLast_castSucc (x : ι ⊕ Fin k) :
    splitLast (x.map id Fin.castSucc) = some x := by
  cases x <;> simp [splitLast]

/-- A new circle with the diagonal entry `ε` and the row `ε • c`. -/
def pivotAdd (Q : Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ) (c : ι ⊕ Fin k → ℤ) (ε : ℤ) :
    Matrix (ι ⊕ Fin (k + 1)) (ι ⊕ Fin (k + 1)) ℤ :=
  Matrix.of fun x y => match splitLast x, splitLast y with
    | some a, some b => Q a b + ε * c a * c b
    | some a, none => ε * c a
    | none, some b => ε * c b
    | none, none => ε

omit [Fintype ι] [DecidableEq ι] in
theorem pivotAdd_isSymm {Q : Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ} (hQ : Q.IsSymm)
    (c : ι ⊕ Fin k → ℤ) (ε : ℤ) : (pivotAdd Q c ε).IsSymm := IsSymm.ext fun x y => by
  simp only [pivotAdd, of_apply]
  cases splitLast x <;> cases splitLast y <;> simp [hQ.apply]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem pivotElim_pivotAdd (Q : Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ) (c : ι ⊕ Fin k → ℤ) {ε : ℤ}
    (hε : IsUnit ε) : pivotElim (pivotAdd Q c ε) (Fin.last k) = Q := by
  ext x y
  simp only [pivotElim, pivotAdd, of_apply, Fin.succAbove_last, splitLast_castSucc, splitLast_last]
  rcases Int.isUnit_iff.1 hε with rfl | rfl <;> ring

omit [Fintype ι] [DecidableEq ι] in
/-- Adding a circle round single strands is the inverse of a pivot. -/
theorem eqvGen_pivotAdd {Q : Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ} (hQ : Q.IsSymm)
    {c : ι ⊕ Fin k → ℤ} (hc : ∀ a, (c a).natAbs ≤ 1) {ε : ℤ} (hε : IsUnit ε) :
    EqvGen (PivotMove ι) ⟨k, Q⟩ ⟨k + 1, pivotAdd Q c ε⟩ := by
  refine EqvGen.symm _ _ ?_
  have h := PivotMove.pivot (ι := ι) _ (Fin.last k) (pivotAdd_isSymm hQ c ε)
    (by simpa [pivotAdd] using hε) fun y => by
      simp only [pivotAdd, of_apply, splitLast_last]
      rcases Int.isUnit_iff.1 hε with rfl | rfl <;> cases splitLast y with
      | none => simp
      | some a => simpa using hc a
  rw [pivotElim_pivotAdd Q c hε] at h
  exact EqvGen.rel _ _ h

/-- The sums of the excesses of the entries at the circle `j` over those of a pivot along which
the component `x` is slid. -/
def slideExcess (Q : Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ) (x : ι ⊕ Fin k) (j : Fin k) : ℕ :=
  ∑ a, if a = .inr j then 0 else
    if a = x then (Q a (.inr j)).natAbs else (Q a (.inr j)).natAbs - 1

/-- An auxiliary circle changes the entries at `j` by its coefficients. -/
theorem slideExcess_pivotAdd {Q : Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ} {c : ι ⊕ Fin k → ℤ}
    {ε : ℤ} (hε : IsUnit ε) (x : ι ⊕ Fin k) (j : Fin k) (hj : c (.inr j) = 1) :
    slideExcess (pivotAdd Q c ε) (x.map id Fin.castSucc) j.castSucc =
      ∑ a, if a = .inr j then 0 else if a = x then (Q a (.inr j) + ε * c a).natAbs
        else (Q a (.inr j) + ε * c a).natAbs - 1 := by
  have hinj : Function.Injective (Sum.map id Fin.castSucc : ι ⊕ Fin k → ι ⊕ Fin (k + 1)) :=
    Function.Injective.sumMap (fun _ _ h => h) (Fin.castSucc_injective k)
  have hj' : (Sum.inr j.castSucc : ι ⊕ Fin (k + 1)) = (Sum.inr j).map id Fin.castSucc := rfl
  have hsum : ∀ F : ι ⊕ Fin (k + 1) → ℕ,
      ∑ y, F y = (∑ a : ι ⊕ Fin k, F (a.map id Fin.castSucc)) + F (.inr (Fin.last k)) := fun F => by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_castSucc, add_assoc]
    rfl
  have hlast : ∀ a : ι ⊕ Fin k, (Sum.inr (Fin.last k) : ι ⊕ Fin (k + 1)) ≠
      a.map id Fin.castSucc := by
    rintro (a | a) <;> simp [eq_comm (a := Fin.last k), Fin.castSucc_ne_last]
  rw [slideExcess, hsum, hj', if_neg (hlast _), if_neg (hlast _)]
  have e : ∀ a, pivotAdd Q c ε (a.map id Fin.castSucc) ((Sum.inr j).map id Fin.castSucc) =
      Q a (.inr j) + ε * c a := fun a => by
    simp only [pivotAdd, of_apply, splitLast_castSucc, hj, mul_one]
  have e' : pivotAdd Q c ε (.inr (Fin.last k)) ((Sum.inr j).map id Fin.castSucc) = ε := by
    simp only [pivotAdd, of_apply, splitLast_castSucc, splitLast_last, hj, mul_one]
  rw [e', Int.natAbs_of_isUnit hε, Nat.sub_self, add_zero]
  exact Finset.sum_congr rfl fun a _ => by simp only [e, hinj.eq_iff]

/-- Sliding one component once over a circle is a composite of pivots. -/
theorem pivotCongr_slide (x : ι ⊕ Fin k) (j : Fin k) (hx : x ≠ .inr j) :
    PivotCongr (addCircle (Pi.single x 1) j) := by
  suffices key : ∀ d : ℕ, ∀ (k : ℕ) (Q : Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ) (x : ι ⊕ Fin k)
      (j : Fin k), Q.IsSymm → x ≠ .inr j →
      2 * slideExcess Q x j + (Q (.inr j) (.inr j) - 1).natAbs = d →
      EqvGen (PivotMove ι) ⟨k, Q⟩
        ⟨k, addCircle (Pi.single x 1) j * Q * (addCircle (Pi.single x 1) j)ᵀ⟩ from
    fun Q hQ => key _ k Q x j hQ hx rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k Q x j hQ hx hd
    set m : ι ⊕ Fin k → ℤ := Pi.single x 1 with hmdef
    have hmj : m (.inr j) = 0 := Pi.single_eq_of_ne hx.symm _
    have hmx : m x = 1 := Pi.single_eq_same _ _
    set Q' := addCircle m j * Q * (addCircle m j)ᵀ with hQ'
    by_cases h0 : slideExcess Q x j = 0 ∧ Q (.inr j) (.inr j) = 1
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := j.pos; omega⟩
      obtain ⟨hex, hjj⟩ := h0
      have hrow : ∀ a, a ≠ .inr j → (if a = x then (Q a (.inr j)).natAbs
          else (Q a (.inr j)).natAbs - 1) = 0 := fun a ha => by
        have := (Finset.sum_eq_zero_iff.1 hex) a (Finset.mem_univ _)
        rwa [if_neg ha] at this
      have hrowQ : ∀ a, (Q a (.inr j)).natAbs ≤ 1 := fun a => by
        rcases eq_or_ne a (.inr j) with rfl | ha
        · simp [hjj]
        · have := hrow a ha
          split_ifs at this <;> omega
      have hentry : ∀ a, Q' a (.inr j) = Q a (.inr j) + m a := fun a => by
        rw [hQ', congr_addCircle_apply hQ, hmj, hjj]; ring
      have hrowQ' : ∀ a, (Q' a (.inr j)).natAbs ≤ 1 := fun a => by
        rw [hentry]
        rcases eq_or_ne a x with rfl | ha
        · have := hrow a hx
          rw [if_pos rfl, Int.natAbs_eq_zero] at this
          simp [this, hmx]
        · simpa [m, ha] using hrowQ a
      have e : pivotElim Q' j = pivotElim Q j := by
        ext a b
        simp only [pivotElim, of_apply, hQ', congr_addCircle_apply hQ, hmj, hQ.apply, hjj]
        ring
      refine EqvGen.trans _ _ _ (EqvGen.rel _ _ (PivotMove.pivot Q j hQ (by simp [hjj]) hrowQ))
        (EqvGen.symm _ _ ?_)
      have h := PivotMove.pivot Q' j (isSymm_congr hQ _)
        (by simp [hentry, hjj, hmj]) hrowQ'
      rw [e] at h
      exact EqvGen.rel _ _ h
    · obtain ⟨c, ε, hε, hcj, hc, hcx, hlt⟩ : ∃ (c : ι ⊕ Fin k → ℤ) (ε : ℤ), IsUnit ε ∧
          c (.inr j) = 1 ∧ (∀ a, (c a).natAbs ≤ 1) ∧ (c x + 1).natAbs ≤ 1 ∧
          2 * slideExcess (pivotAdd Q c ε) (x.map id Fin.castSucc) j.castSucc +
            (Q (.inr j) (.inr j) + ε - 1).natAbs < d := by
        by_cases hex : slideExcess Q x j = 0
        · have hne : Q (.inr j) (.inr j) ≠ 1 := fun h => h0 ⟨hex, h⟩
          obtain ⟨ε, hε, hlt⟩ : ∃ ε : ℤ, IsUnit ε ∧
              (Q (.inr j) (.inr j) + ε - 1).natAbs < d := by
            rcases lt_or_gt_of_ne hne with h | h
            · exact ⟨1, isUnit_one, by omega⟩
            · exact ⟨-1, isUnit_one.neg, by omega⟩
          refine ⟨Pi.single (.inr j) 1, ε, hε, Pi.single_eq_same _ _, fun a => ?_,
            by simp [hx], ?_⟩
          · rcases eq_or_ne a (.inr j) with rfl | ha <;> simp [*]
          · rw [slideExcess_pivotAdd hε x j (Pi.single_eq_same _ _), Finset.sum_congr rfl fun a _ =>
              show _ = if a = .inr j then 0 else if a = x then (Q a (.inr j)).natAbs
                else (Q a (.inr j)).natAbs - 1 by split_ifs with h <;> simp [h]]
            change 2 * slideExcess Q x j + _ < d
            omega
        · obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hex
          have haj : a ≠ .inr j := fun h => ha (if_pos h)
          rw [if_neg haj] at ha
          obtain ⟨s, ε, hε, hs, hsx, hdec⟩ : ∃ s ε : ℤ, IsUnit ε ∧ s.natAbs ≤ 1 ∧
              (a = x → s = -1) ∧
              (if a = x then (Q a (.inr j) + ε * s).natAbs
                else (Q a (.inr j) + ε * s).natAbs - 1) <
              (if a = x then (Q a (.inr j)).natAbs else (Q a (.inr j)).natAbs - 1) := by
            rcases le_or_gt (Q a (.inr j)) 0 with h | h
            · exact ⟨-1, -1, isUnit_one.neg, le_rfl, fun _ => rfl,
                by split_ifs at ha ⊢ <;> omega⟩
            · exact ⟨-1, 1, isUnit_one, le_rfl, fun _ => rfl,
                by split_ifs at ha ⊢ <;> omega⟩
          have hcj : (Pi.single (Sum.inr j) 1 + Pi.single a s : ι ⊕ Fin k → ℤ) (.inr j) = 1 := by
            simp [haj.symm]
          refine ⟨Pi.single (.inr j) 1 + Pi.single a s, ε, hε, hcj, fun b => ?_, ?_, ?_⟩
          · rcases eq_or_ne b a with rfl | hb
            · simpa [haj] using hs
            · rcases eq_or_ne b (.inr j) with rfl | hb' <;> simp [*]
          · rcases eq_or_ne a x with rfl | hax
            · simp [haj, hsx rfl]
            · simp [hx, hax.symm]
          · rw [slideExcess_pivotAdd hε x j hcj]
            have hsum : ∑ b, (if b = .inr j then 0 else if b = x
                then (Q b (.inr j) + ε * (Pi.single (Sum.inr j) 1 + Pi.single a s :
                  ι ⊕ Fin k → ℤ) b).natAbs
                else (Q b (.inr j) + ε * (Pi.single (Sum.inr j) 1 + Pi.single a s :
                  ι ⊕ Fin k → ℤ) b).natAbs - 1) < slideExcess Q x j := by
              refine Finset.sum_lt_sum (fun b _ => ?_) ⟨a, Finset.mem_univ _, ?_⟩
              · rcases eq_or_ne b (.inr j) with rfl | hb
                · simp
                · rcases eq_or_ne b a with rfl | hb'
                  · simpa [hb] using hdec.le
                  · simp [hb, hb']
              · simpa [haj] using hdec
            have := Int.isUnit_iff.1 hε
            omega
      set m' : ι ⊕ Fin (k + 1) → ℤ := Pi.single (x.map id Fin.castSucc) 1 with hm'def
      have hm' : ∀ y, m' y = (splitLast y).elim 0 m := fun y => by
        rcases x with x | x <;> rcases y with y | y <;>
          (try induction y using Fin.lastCases) <;>
          simp [m', m, splitLast, Pi.single_apply, eq_comm (a := Fin.last k)]
      have hQp := pivotAdd_isSymm hQ c ε
      have hne : x.map id Fin.castSucc ≠ .inr j.castSucc := by
        rcases x with x | x <;> simp at hx ⊢
        exact hx
      have hstep := ih _ hlt (k + 1) (pivotAdd Q c ε) (x.map id Fin.castSucc) j.castSucc hQp hne
        (by simp [pivotAdd, splitLast, hcj])
      refine EqvGen.trans _ _ _ (eqvGen_pivotAdd hQ hc hε) (EqvGen.trans _ _ _ hstep ?_)
      set R := addCircle m' j.castSucc * pivotAdd Q c ε * (addCircle m' j.castSucc)ᵀ with hR
      have hsj : splitLast (ι := ι) (.inr j.castSucc) = some (.inr j) := by simp [splitLast]
      have hlast : R (.inr (Fin.last k)) (.inr (Fin.last k)) = ε := by
        rw [hR, congr_addCircle_apply hQp]; simp [hm', pivotAdd]
      have e : pivotElim R (Fin.last k) = Q' := by
        ext a b
        simp only [pivotElim, of_apply, Fin.succAbove_last, hQ', hR,
          congr_addCircle_apply hQ, congr_addCircle_apply hQp]
        simp only [hm', pivotAdd, of_apply, splitLast_castSucc, splitLast_last, Option.elim, hsj,
          hcj]
        rcases Int.isUnit_iff.1 hε with rfl | rfl <;> ring
      have h := PivotMove.pivot R (Fin.last k) (isSymm_congr hQp _) (hlast ▸ hε) fun y => by
        rw [hR, congr_addCircle_apply hQp]
        simp only [hm', pivotAdd, of_apply, splitLast_last, hsj, hcj, Option.elim]
        rcases splitLast y with _ | a
        · rcases Int.isUnit_iff.1 hε with rfl | rfl <;> simp
        · have h1 := hc a
          rcases eq_or_ne a x with rfl | ha
          · rcases Int.isUnit_iff.1 hε with rfl | rfl <;> simp [hmx] <;> omega
          · rcases Int.isUnit_iff.1 hε with rfl | rfl <;> simp [m, ha] <;> omega
      rw [e] at h
      exact EqvGen.rel _ _ h

/-- A congruence composite of pivots has such an inverse. -/
theorem PivotCongr.of_mul_eq_one {P P' : Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ} (h : PivotCongr P)
    (e : P * P' = 1) : PivotCongr P' := fun Q hQ => by
  have := h (P' * Q * P'ᵀ) (isSymm_congr hQ _)
  have e' : P * (P' * Q * P'ᵀ) * Pᵀ = Q := by
    calc P * (P' * Q * P'ᵀ) * Pᵀ = P * P' * Q * (P * P')ᵀ := by
          simp [transpose_mul, mul_assoc]
      _ = Q := by simp [e]
  rw [e'] at this
  exact EqvGen.symm _ _ this

/-- Two slides along one circle compose to their sum. -/
theorem addCircle_mul_addCircle (m : ι ⊕ Fin k → ℤ) {m' : ι ⊕ Fin k → ℤ} (j : Fin k)
    (h : m' (.inr j) = 0) : addCircle m j * addCircle m' j = addCircle (m + m') j := by
  simp only [addCircle, add_mul, mul_add, one_mul, mul_one, vecMulVec_mul_vecMulVec,
    single_one_dotProduct, h, zero_smul, vecMulVec_zero, add_zero, add_vecMulVec]
  abel

/-- **Adding multiples of one circle to the other components is a composite of pivots.** -/
theorem pivotCongr_addCircle (m : ι ⊕ Fin k → ℤ) (j : Fin k) (hm : m (.inr j) = 0) :
    PivotCongr (addCircle m j) := by
  have h0 : PivotCongr (addCircle (0 : ι ⊕ Fin k → ℤ) j) := by
    rw [addCircle, zero_vecMulVec, add_zero]
    exact PivotCongr.one
  have hsingle : ∀ (x : ι ⊕ Fin k) (n : ℤ), x ≠ .inr j →
      PivotCongr (addCircle (Pi.single x n) j) := fun x n hx => by
    have hz : ∀ n : ℤ, (Pi.single x n : ι ⊕ Fin k → ℤ) (.inr j) = 0 := fun n =>
      Pi.single_eq_of_ne hx.symm _
    have h1 := pivotCongr_slide x j hx
    have h2 : PivotCongr (addCircle (Pi.single x (-1)) j) := h1.of_mul_eq_one (by
      rw [addCircle_mul_addCircle _ _ (hz _), ← Pi.single_add]
      simp [addCircle])
    induction n using Int.induction_on with
    | zero => simpa using h0
    | succ i ih =>
      rw [Pi.single_add, ← addCircle_mul_addCircle _ _ (hz _)]
      exact ih.mul h1
    | pred i ih =>
      rw [sub_eq_add_neg, Pi.single_add, ← addCircle_mul_addCircle _ _ (hz _)]
      exact ih.mul h2
  have hsum : ∀ s : Finset (ι ⊕ Fin k), PivotCongr (addCircle (∑ x ∈ s, Pi.single x (m x)) j) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using h0
    | insert x s hxs ih =>
      rw [Finset.sum_insert hxs]
      rcases eq_or_ne x (.inr j) with rfl | hx
      · simpa [hm] using ih
      · rw [← addCircle_mul_addCircle]
        · exact (hsingle x _ hx).mul ih
        · simp [Finset.sum_apply, Pi.single_apply, hm]
  simpa [Finset.univ_sum_single] using hsum Finset.univ

/-- **The Schur complement at a diagonal entry `±1` is a composite of pivots.** -/
theorem eqvGen_pivotElim {Q : Matrix (ι ⊕ Fin (k + 1)) (ι ⊕ Fin (k + 1)) ℤ} (hQ : Q.IsSymm)
    {j : Fin (k + 1)} (hj : IsUnit (Q (.inr j) (.inr j))) :
    EqvGen (PivotMove ι) ⟨k + 1, Q⟩ ⟨k, pivotElim Q j⟩ := by
  set m : ι ⊕ Fin (k + 1) → ℤ := fun a =>
    if a = .inr j then 0 else -(Q (.inr j) (.inr j) * Q a (.inr j)) with hm
  have hmj : m (.inr j) = 0 := if_pos rfl
  set Q' := addCircle m j * Q * (addCircle m j)ᵀ with hQ'
  have e : pivotElim Q' j = pivotElim Q j := by
    ext x y
    simp only [pivotElim, of_apply, hQ', congr_addCircle_apply hQ, hmj, hQ.apply]
    rcases Int.isUnit_iff.1 hj with e | e <;> simp only [e] <;> ring
  have hrow : ∀ a, (Q' a (.inr j)).natAbs ≤ 1 := fun a => by
    rw [hQ', congr_addCircle_apply hQ, hmj]
    rcases eq_or_ne a (.inr j) with rfl | ha
    · rw [hmj]
      rcases Int.isUnit_iff.1 hj with e | e <;> simp [e]
    · rcases Int.isUnit_iff.1 hj with e | e <;> simp [hm, ha, e]
  refine EqvGen.trans _ _ _ (pivotCongr_addCircle m j hmj Q hQ) ?_
  have hjj : Q' (.inr j) (.inr j) = Q (.inr j) (.inr j) := by
    rw [hQ', congr_addCircle_apply hQ]; simp [hmj]
  have h := PivotMove.pivot Q' j (isSymm_congr hQ _) (hjj ▸ hj) hrow
  rw [e] at h
  exact EqvGen.rel _ _ h

/-- Adding multiples of the circles to the arcs is a composite of pivots. -/
theorem pivotCongr_fromBlocks (X : Matrix ι (Fin k) ℤ) :
    PivotCongr (fromBlocks (1 : Matrix ι ι ℤ) X 0 (1 : Matrix (Fin k) (Fin k) ℤ)) := by
  let col : Fin k → Matrix ι (Fin k) ℤ := fun j =>
    vecMulVec (fun x => X x j) (Pi.single j 1)
  have hone : ∀ j, PivotCongr
      (fromBlocks (1 : Matrix ι ι ℤ) (col j) 0 (1 : Matrix (Fin k) (Fin k) ℤ)) := fun j => by
    have e : fromBlocks (1 : Matrix ι ι ℤ) (col j) 0 (1 : Matrix (Fin k) (Fin k) ℤ) =
        1 + vecMulVec (Sum.elim (fun x => X x j) 0) (Pi.single (Sum.inr j) 1) := by
      ext (a | a) (b | b) <;> simp [col, vecMulVec_apply, Matrix.one_apply, Pi.single_apply]
    rw [e]
    exact pivotCongr_addCircle (Sum.elim (fun x => X x j) 0) j rfl
  have hsum : ∀ s : Finset (Fin k),
      PivotCongr (fromBlocks (1 : Matrix ι ι ℤ) (∑ j ∈ s, col j) 0
        (1 : Matrix (Fin k) (Fin k) ℤ)) := fun s => by
    induction s using Finset.induction with
    | empty => rw [Finset.sum_empty, fromBlocks_one]; exact PivotCongr.one
    | insert j s hj ih =>
      have h := (hone j).mul ih
      rw [fromBlocks_multiply] at h
      simpa [Finset.sum_insert hj, add_comm] using h
  have e : X = ∑ j, col j := by
    ext a b
    simp [col, Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]
  exact e ▸ hsum Finset.univ

/-- Adding a multiple of one circle to another is a composite of pivots. -/
theorem pivotCongr_transvection {i j : Fin k} (h : i ≠ j) (a : ℤ) :
    PivotCongr (fromBlocks (1 : Matrix ι ι ℤ) 0 0 (transvection i j a)) := by
  have e : fromBlocks (1 : Matrix ι ι ℤ) 0 0 (transvection i j a) =
      addCircle (Pi.single (Sum.inr i) a) j := by
    ext (x | x) (y | y) <;>
      simp [addCircle, transvection, Matrix.single_apply, vecMulVec_apply, Matrix.one_apply,
        Pi.single_apply]
    grind
  rw [e]
  exact pivotCongr_addCircle _ _ (Pi.single_eq_of_ne (by simpa using Ne.symm h) _)

/-- **A block of circles which is congruent to a diagonal matrix of signs pivots away.** -/
theorem eqvGen_pivotMove_of_diagonal {L : Matrix ι ι ℤ} (hL : L.IsSymm) :
    ∀ {k : ℕ} {N P : Matrix (Fin k) (Fin k) ℤ} {t : Fin k → ℤˣ}, N.IsSymm → IsUnit P.det →
      Pᵀ * N * P = diagonal (fun i => (t i : ℤ)) →
      EqvGen (PivotMove ι) ⟨k, fromBlocks L 0 0 N⟩ ⟨0, fromBlocks L 0 0 0⟩ := by
  intro k
  induction k with
  | zero =>
    intro N P t _ _ _
    rw [Subsingleton.elim N 0]
    exact EqvGen.refl _
  | succ k ih =>
    intro N P t
    generalize hd : ∑ i, (P i 0).natAbs = d
    induction d using Nat.strong_induction_on generalizing N P with
    | _ d ihd =>
      intro hN hP hdiag
      by_cases hij : ∃ i j, i ≠ j ∧ P j 0 ≠ 0 ∧ (P j 0).natAbs ≤ (P i 0).natAbs
      · obtain ⟨i, j, hne, hj, hle⟩ := hij
        obtain ⟨c, hc⟩ : ∃ c : ℤ, (P i 0 + c * P j 0).natAbs < (P i 0).natAbs := by
          rcases lt_or_gt_of_ne hj with h | h <;> rcases le_or_gt (P i 0) 0 with h' | h'
          · exact ⟨-1, by omega⟩
          · exact ⟨1, by omega⟩
          · exact ⟨1, by omega⟩
          · exact ⟨-1, by omega⟩
        set T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := transvection i j c
        set S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := transvection i j (-c)
        have hST : S * T = 1 := by simp [S, T, transvection_mul_transvection_same _ _ hne]
        have hlt : ∑ l, ((T * P) l 0).natAbs < d := by
          rw [← hd]
          refine Finset.sum_lt_sum (fun l _ => ?_) ⟨i, Finset.mem_univ _, by simpa [T] using hc⟩
          rcases eq_or_ne l i with rfl | hl
          · simpa [T] using hc.le
          · simp [T, hl]
        have hstep := ihd _ hlt (N := Sᵀ * N * S) (P := T * P) rfl
          (by simp [IsSymm, hN.eq, mul_assoc])
          (by simpa [T, det_transvection_of_ne _ _ hne] using hP) (by
            rw [← hdiag, transpose_mul]
            calc Pᵀ * Tᵀ * (Sᵀ * N * S) * (T * P) =
                Pᵀ * (S * T)ᵀ * N * (S * T) * P := by simp [transpose_mul, mul_assoc]
              _ = Pᵀ * N * P := by simp [hST])
        refine EqvGen.trans _ _ _ ?_ hstep
        have h := pivotCongr_transvection (ι := ι) hne.symm (-c) (fromBlocks L 0 0 N)
          (IsSymm.fromBlocks hL (transpose_zero ..) hN)
        simpa [fromBlocks_multiply, fromBlocks_transpose, S, transvection, transpose_single] using h
      · push Not at hij
        obtain ⟨j, hj⟩ : ∃ j, P j 0 ≠ 0 := by
          by_contra! h
          simp [det_eq_zero_of_column_eq_zero 0 h] at hP
        have hother : ∀ l, l ≠ j → P l 0 = 0 := fun l hl => by
          by_contra hl0
          have := hij l j hl hj
          have := hij j l (Ne.symm hl) hl0
          omega
        have hdet : P.det = (-1) ^ (j : ℕ) * P j 0 *
            (P.submatrix j.succAbove Fin.succ).det := by
          rw [det_succ_column_zero, Finset.sum_eq_single j (fun l _ hl => by simp [hother l hl])
            (by simp)]
        rw [hdet, IsUnit.mul_iff, IsUnit.mul_iff] at hP
        obtain ⟨⟨-, hPj⟩, hP'⟩ := hP
        have hcol : ∀ b, (N * P) j b = P j 0 * (Pᵀ * N * P) 0 b := fun b => by
          rw [mul_assoc, mul_apply (M := Pᵀ),
            Finset.sum_eq_single j (fun x _ hx => by simp [hother x hx]) (by simp),
            transpose_apply, ← mul_assoc, Int.isUnit_mul_self hPj, one_mul]
        have hjj : IsUnit (N j j) := by
          have h := hcol 0
          rw [mul_apply, Finset.sum_eq_single j (fun y _ hy => by simp [hother y hy]) (by simp),
            hdiag, diagonal_apply_eq, mul_comm] at h
          rw [mul_left_cancel₀ hj h]
          exact (t 0).isUnit
        refine EqvGen.trans _ _ _ (eqvGen_pivotElim
          (IsSymm.fromBlocks hL (transpose_zero ..) hN) hjj) ?_
        set N' : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun a b =>
          N (j.succAbove a) (j.succAbove b) - N j j * N (j.succAbove a) j * N (j.succAbove b) j
          with hN'
        have e : pivotElim (fromBlocks L 0 0 N) j = fromBlocks L 0 0 N' := by
          ext (a | a) (b | b) <;> simp [pivotElim, N']
        rw [e]
        refine ih (t := t ∘ Fin.succ) (P := P.submatrix j.succAbove Fin.succ) (IsSymm.ext fun a b =>
          by simp [N', hN.apply, mul_right_comm]) hP' ?_
        ext a b
        have key : ∀ b : Fin k, P j b.succ =
            -(N j j * ∑ y, N j (j.succAbove y) * P (j.succAbove y) b.succ) := fun b => by
          have h := hcol b.succ
          rw [hdiag, diagonal_apply_ne _ (Fin.succ_ne_zero b).symm, mul_zero, mul_apply,
            Fin.sum_univ_succAbove _ j] at h
          linear_combination N j j * h - P j b.succ * Int.isUnit_mul_self hjj
        have hinner : ∀ x, ∑ y, N' x y * P (j.succAbove y) b.succ =
            ∑ y, N (j.succAbove x) y * P y b.succ := fun x => by
          simp only [Fin.sum_univ_succAbove _ j, key b, Finset.mul_sum, mul_neg,
            ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [N', of_apply, hN.apply j]
          ring
        have hzero : (N * P) j b.succ = 0 := by
          rw [hcol, hdiag, diagonal_apply_ne _ (Fin.succ_ne_zero b).symm, mul_zero]
        have hab : ((P.submatrix j.succAbove Fin.succ)ᵀ * (N' * P.submatrix j.succAbove Fin.succ))
            a b = (Pᵀ * (N * P)) a.succ b.succ := by
          rw [mul_apply, mul_apply, Fin.sum_univ_succAbove _ j, hzero, mul_zero, zero_add]
          simp only [mul_apply, transpose_apply, submatrix_apply, hinner]
        rw [mul_assoc, hab, ← mul_assoc, hdiag]
        simp [diagonal_apply]

/-- Circles with diagonal entries `±1` which meet nothing may be added. -/
theorem eqvGen_fromBlocks_signs {L : Matrix ι ι ℤ} (hL : L.IsSymm)
    {N : Matrix (Fin k) (Fin k) ℤ} (hN : N.IsSymm) :
    ∀ {m : ℕ} (s : Fin m → ℤˣ), EqvGen (PivotMove ι) ⟨k, fromBlocks L 0 0 N⟩ ⟨k + m,
      fromBlocks L 0 0 ((fromBlocks N 0 0 (diagonal fun i => (s i : ℤ))).reindex
        finSumFinEquiv finSumFinEquiv)⟩ := by
  intro m
  induction m with
  | zero =>
    intro s
    refine (congrArg (fun M => EqvGen (PivotMove ι) ⟨k, fromBlocks L 0 0 N⟩
      ⟨k, fromBlocks L 0 0 M⟩) ?_).mpr (EqvGen.refl _)
    ext a b
    have hc : ∀ a : Fin k, (finSumFinEquiv (m := k) (n := 0)).symm a = Sum.inl a :=
      finSumFinEquiv_symm_apply_castAdd
    simp only [reindex_apply, submatrix_apply, hc, fromBlocks_apply₁₁]
  | succ m ih =>
    intro s
    refine EqvGen.trans _ _ _ (ih (s ∘ Fin.castSucc)) (EqvGen.symm _ _ ?_)
    set M : Matrix (Fin (k + m + 1)) (Fin (k + m + 1)) ℤ :=
      (fromBlocks N 0 0 (diagonal fun i => (s i : ℤ))).reindex finSumFinEquiv finSumFinEquiv
      with hM
    have hl : (finSumFinEquiv (m := k) (n := m + 1)).symm (Fin.last (k + m)) =
        Sum.inr (Fin.last m) :=
      finSumFinEquiv_symm_apply_natAdd (Fin.last m)
    have hc : ∀ a : Fin (k + m), (finSumFinEquiv (m := k) (n := m + 1)).symm a.castSucc =
        (finSumFinEquiv.symm a).map id Fin.castSucc := fun a => by
      induction a using Fin.addCases with
      | left a => rw [finSumFinEquiv_symm_apply_castAdd]; exact
          finSumFinEquiv_symm_apply_castAdd (n := m + 1) a
      | right a => rw [finSumFinEquiv_symm_apply_natAdd]; exact
          finSumFinEquiv_symm_apply_natAdd a.castSucc
    have hlast : M (Fin.last (k + m)) (Fin.last (k + m)) = s (Fin.last m) := by
      simp only [hM, reindex_apply, submatrix_apply, hl, fromBlocks_apply₂₂, diagonal_apply_eq]
    have h := eqvGen_pivotElim (Q := fromBlocks L 0 0 M) (j := Fin.last (k + m))
      (IsSymm.fromBlocks hL (transpose_zero ..) ((IsSymm.fromBlocks hN (transpose_zero ..)
        (isSymm_diagonal _)).submatrix _)) (by simp [hlast])
    have e : pivotElim (fromBlocks L 0 0 M) (Fin.last (k + m)) = fromBlocks L 0 0
        ((fromBlocks N 0 0 (diagonal fun i => (s i.castSucc : ℤ))).reindex finSumFinEquiv
          finSumFinEquiv) := by
      ext (a | a) (b | b) <;>
        simp only [pivotElim, of_apply, Sum.map_inl, Sum.map_inr, id, fromBlocks_apply₁₁,
          fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, hM, reindex_apply,
          submatrix_apply, Fin.succAbove_last, hl, hc, Matrix.zero_apply, mul_zero, zero_mul,
          sub_zero]
      rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b <;>
        simp [diagonal_apply, Fin.castSucc_ne_last]
    rw [e] at h
    exact h

/-- **A matrix with a unimodular block of circles pivots to the Schur complement.** -/
theorem eqvGen_pivotMove_empty {U : Matrix ι ι ℤ} (hU : U.IsSymm) (C : Matrix ι (Fin k) ℤ)
    {N : Matrix (Fin k) (Fin k) ℤ} (hN : N.IsSymm) (hdet : IsUnit N.det) :
    EqvGen (PivotMove ι) ⟨k, fromBlocks U C Cᵀ N⟩ ⟨0, fromBlocks (U - C * N⁻¹ * Cᵀ) 0 0 0⟩ := by
  have hinv : (N⁻¹)ᵀ = N⁻¹ := by rw [transpose_nonsing_inv, hN.eq]
  have hL : (U - C * N⁻¹ * Cᵀ).IsSymm := by simp [IsSymm, hU.eq, hinv, Matrix.mul_assoc]
  have h := pivotCongr_fromBlocks (-(C * N⁻¹)) (fromBlocks U C Cᵀ N)
    (IsSymm.fromBlocks hU rfl hN)
  have e : fromBlocks (1 : Matrix ι ι ℤ) (-(C * N⁻¹)) 0 1 * fromBlocks U C Cᵀ N *
      (fromBlocks (1 : Matrix ι ι ℤ) (-(C * N⁻¹)) 0 1)ᵀ =
      fromBlocks (U - C * N⁻¹ * Cᵀ) 0 0 N := by
    simp only [fromBlocks_transpose, fromBlocks_multiply]
    simp [hinv, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, sub_eq_add_neg,
      Matrix.mul_nonsing_inv_cancel_left _ _ hdet]
  rw [e] at h
  refine EqvGen.trans _ _ _ h ?_
  obtain ⟨m, s, P, t, hP, hdiag⟩ := exists_stabilization_eq_diagonal N hN hdet
  refine EqvGen.trans _ _ _ (eqvGen_fromBlocks_signs hL hN s) ?_
  refine eqvGen_pivotMove_of_diagonal hL (P := P.reindex finSumFinEquiv finSumFinEquiv)
    (t := t ∘ finSumFinEquiv.symm)
    ((IsSymm.fromBlocks hN (transpose_zero ..) (isSymm_diagonal _)).submatrix _)
    (by rwa [det_reindex_self]) ?_
  rw [transpose_reindex, reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv,
    submatrix_mul_equiv, hdiag, submatrix_diagonal_equiv]
  rfl

end FiniteTypeFoundations

end
