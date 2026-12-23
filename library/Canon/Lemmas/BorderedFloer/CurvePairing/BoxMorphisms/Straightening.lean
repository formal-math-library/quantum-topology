/-
The composites of three short arcs can be removed when no runs close up.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.EndMatrices

/-!
# Straightening

Without closed runs the structure of an arc system and the one with the composites of three short
arcs added are isomorphic: the weighted runs of whole turns conjugate one into the other up to
terms that the arcs remove.

## Main statements

* `BorderedFloer.CurvePairing.ArcSystem.isHomotopyEquivalent_shortcut`: the result.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open CurveClassification Matrix

/-- A matrix that raises a rank is nilpotent. -/
theorem pow_eq_zero_of_rank_lt {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] (ρ : ι → ℕ)
    {A : Matrix ι ι R} (hA : ∀ x y, A x y ≠ 0 → ρ x < ρ y) {K : ℕ} (hK : ∀ x, ρ x < K) :
    A ^ K = 0 := by
  have key : ∀ k x y, (A ^ k) x y ≠ 0 → ρ x + k ≤ ρ y := by
    intro k
    induction k with
    | zero =>
      intro x y h
      rw [pow_zero] at h
      obtain rfl : x = y := by_contra fun hne => h (Matrix.one_apply_ne hne)
      simp
    | succ k ih =>
      intro x y h
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have := ih x z (left_ne_zero_of_mul hz)
      have := hA z y (right_ne_zero_of_mul hz)
      omega
  ext x y
  by_contra h
  have := key K x y h
  have := hK y
  omega

namespace ArcSystem

variable {n : ℕ} (B : ArcSystem n)

/-- An entry between opposite ends. -/
theorem oppMatrix_mul_mul_oppMatrix
    (A : Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2))
    (x y : (B.Arc × Bool) × Fin n) :
    (B.oppMatrix * A * B.oppMatrix) x y = A (B.oppEnd x.1, x.2) (B.oppEnd y.1, y.2) := by
  have h : ∀ u v : (B.Arc × Bool) × Fin n,
      B.oppMatrix u v = if v = (B.oppEnd u.1, u.2) then 1 else 0 := fun u v => by
    show Edge.row (some (B.oppEnd u.1, (1 : Matrix (Fin n) (Fin n) (ZMod 2)))) u.2 v = _
    rw [Edge.row_some]
    by_cases hv : v.1 = B.oppEnd u.1
    · by_cases hc : v.2 = u.2
      · simp [Prod.ext_iff, hv, hc, Matrix.one_apply]
      · simp [Prod.ext_iff, hv, hc, Ne.symm hc]
    · simp [Prod.ext_iff, hv]
  rw [Matrix.mul_apply, Finset.sum_eq_single (B.oppEnd y.1, y.2) ?_ (by simp)]
  · rw [h, if_pos (by simp [oppEnd_oppEnd]), mul_one, Matrix.mul_apply,
      Finset.sum_eq_single (B.oppEnd x.1, x.2) (fun z _ hz => by rw [h, if_neg hz, zero_mul])
        (by simp), h, if_pos rfl, one_mul]
  · intro z _ hz
    rw [h, if_neg, mul_zero]
    intro he
    exact hz (by rw [he]; simp [oppEnd_oppEnd])

/-- The runs of whole turns keep the side, begin with a step and raise the depth. -/
theorem turnSum_ne_zero (hB : B.IsAcyclic) {x y : (B.Arc × Bool) × Fin n} (h : B.turnSum x y ≠ 0) :
    B.endSideAt y.1 = B.endSideAt x.1 ∧
      B.endSideAt (x.1.1, !x.1.2) = B.endSideAt x.1 + 1 ∧ B.depth x.1 < B.depth y.1 := by
  rw [turnSum, Matrix.sum_apply] at h
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [weightMatrix, Matrix.diagonal_mul] at hl
  have hG := right_ne_zero_of_mul hl
  rw [show 4 * l + 4 = 4 * (l + 1) from rfl] at hG
  refine ⟨?_, ?_, ?_⟩
  · have := B.endSideAt_of_pow_ne_zero hG
    rwa [show Fin.ofNat 4 (4 * (l + 1)) = 0 from Fin.ext (by simp), add_zero] at this
  · rw [show 4 * (l + 1) = 4 * l + 3 + 1 from rfl, pow_succ', Matrix.mul_apply] at hG
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hG
    obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero (left_ne_zero_of_mul hz)
    exact (B.strandStep_eq_some hM).1
  · have := congrFun (congrFun (B.strandMatrix_pow_four_mul hB (l + 1)
      (fun d => if d = B.depth y.1 then 1 else 0)) x) y
    rw [weightMatrix, weightMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, if_pos rfl,
      mul_one] at this
    by_contra hlt
    exact hG (this.trans (by rw [if_neg (by omega), zero_mul]))

/-- The rest at the outer sides leads from the lowest to the highest side. -/
theorem cornerDefect_ne_zero (hB : B.IsAcyclic) {x y : (B.Arc × Bool) × Fin n}
    (h : B.cornerDefect x y ≠ 0) : B.endSideAt x.1 = 0 ∧ B.endSideAt y.1 = 3 := by
  rw [cornerDefect] at h
  simp only [Matrix.add_apply] at h
  by_contra hc
  refine h ?_
  have h₁ : B.tripleStep x y = 0 := by_contra fun hne => hc (B.tripleStep_ne_zero hne)
  have h₂ : (B.tripleStep * B.turnSum) x y = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => by_contra fun hz => hc ?_
    obtain ⟨hx, hz3⟩ := B.tripleStep_ne_zero (left_ne_zero_of_mul hz)
    exact ⟨hx, (B.turnSum_ne_zero hB (right_ne_zero_of_mul hz)).1.trans hz3⟩
  have h₃ : (edgeMatrix B.farStep * B.turnSum) x y = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => by_contra fun hz => hc ?_
    obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero (left_ne_zero_of_mul hz)
    obtain ⟨hx, hzx, -, -, hlt⟩ := B.farStep_eq_some hM
    obtain ⟨hy, hs, -⟩ := B.turnSum_ne_zero hB (right_ne_zero_of_mul hz)
    rw [hy, hzx]
    rw [hzx] at hs hlt
    have he : x.1 = (x.1.1, false) := Prod.ext rfl hx
    simp only [Bool.not_true] at hs
    rw [← he] at hs
    revert hs hlt
    generalize B.endSideAt x.1 = a
    generalize B.endSideAt (x.1.1, true) = b
    revert a b; decide
  have h₄ : (B.oppMatrix * B.turnSum * B.oppMatrix * B.arcMatrix) x y = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun v _ => by_contra fun hv => hc ?_
    have hl := left_ne_zero_of_mul hv
    rw [oppMatrix_mul_mul_oppMatrix] at hl
    obtain ⟨hs, -, -⟩ := B.turnSum_ne_zero hB hl
    obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero (right_ne_zero_of_mul hv)
    rw [arcStep] at hM
    split_ifs at hM with hvl
    have hy : y.1 = (v.1.1, true) := (Prod.ext_iff.1 (Option.some.inj hM)).1.symm
    -- the opposite of the lower end is reached by a step
    rw [turnSum, Matrix.sum_apply] at hl
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
    rw [weightMatrix, Matrix.diagonal_mul, pow_succ, Matrix.mul_apply] at hl
    obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hl)
    obtain ⟨M', hM'⟩ := exists_eq_some_of_edgeMatrix_ne_zero (right_ne_zero_of_mul hw)
    obtain ⟨hstep, hvw, -⟩ := B.strandStep_eq_some hM'
    have hvw' : v.1 = (w.1.1, !w.1.2) := by simpa [oppEnd_oppEnd] using congrArg B.oppEnd hvw
    have hw2 : w.1.2 = true := by simpa [hvw'] using hvl
    have hlt := B.endSideAt_lt w.1.1
    simp only [endSideAt_oppEnd] at hs
    rw [hw2, Bool.not_true] at hvw' hstep
    rw [show w.1 = (w.1.1, true) from Prod.ext rfl hw2] at hstep
    rw [hy, hvw']
    rw [hvw'] at hs
    revert hs hstep hlt
    generalize B.endSideAt (w.1.1, false) = a
    generalize B.endSideAt (w.1.1, true) = b
    generalize B.endSideAt x.1 = c
    revert a b c; decide
  rw [h₁, h₂, h₃, h₄]
  rfl

/-- The runs followed by a long arc leave a short arc for an end on a higher side. -/
theorem turnSum_mul_farStep_ne_zero (hB : B.IsAcyclic) {x y : (B.Arc × Bool) × Fin n}
    (h : (B.turnSum * edgeMatrix B.farStep) x y ≠ 0) :
    x.1.2 = false ∧ y.1.2 = true ∧ B.endSideAt (x.1.1, !x.1.2) < B.endSideAt y.1 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hzx, hs, -⟩ := B.turnSum_ne_zero hB (left_ne_zero_of_mul hz)
  obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero (right_ne_zero_of_mul hz)
  obtain ⟨-, hy, hne, -, hlt⟩ := B.farStep_eq_some hM
  rw [hzx] at hne hlt
  refine ⟨?_, by rw [hy], ?_⟩
  · obtain ⟨⟨p, _ | _⟩, c⟩ := x
    · rfl
    · have hlt' := B.endSideAt_lt p
      simp only [Bool.not_true] at hs
      rw [hs] at hlt'
      exfalso
      revert hlt hlt'
      generalize B.endSideAt (p, true) = a
      generalize B.endSideAt y.1 = b
      revert a b; decide
  · rw [hs]
    revert hne hlt
    generalize B.endSideAt x.1 = a
    generalize B.endSideAt y.1 = b
    revert a b; decide

/-- Arcs lead from lower ends and backwards from upper ends. -/
theorem arcBack_ne_zero {x y : (B.Arc × Bool) × Fin n} (h : B.arcBackMatrix x y ≠ 0) :
    x.1.2 = true ∧ y.1 = (x.1.1, false) := by
  obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero h
  rw [arcBack] at hM
  split_ifs at hM with hx
  exact ⟨hx, (Prod.ext_iff.1 (Option.some.inj hM)).1.symm⟩

variable {W : TypeD (B.Pos × Fin n)}

/-- **Straightening.** -/
theorem isHomotopyEquivalent_shortcut (hW : B.IsDefined W) (hB : B.IsAcyclic) :
    (shortcut W (B.block_δ_self hW 0) (B.block_δ_self hW 1)).IsHomotopyEquivalent W := by
  classical
  set X := B.turnSum + B.oppMatrix * B.turnSum * B.oppMatrix with hX
  set E := B.cornerDefect + B.turnSum * edgeMatrix B.farStep with hE
  set EL : Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2) :=
    Matrix.of fun x y =>
      if B.endSideAt (x.1.1, !x.1.2) < B.endSideAt y.1 then E x y else 0 with hEL
  set ER := E + EL with hER
  set R := B.arcBackMatrix * EL + ER * B.arcBackMatrix with hR
  have hup : ∀ e : B.Arc × Bool, B.endSideAt e = 3 → e.2 = true :=
    fun e => B.eq_true_of_endSideAt_eq_three
  have hEud : ∀ x y, E x y ≠ 0 → x.1.2 = false ∧ y.1.2 = true := fun x y h => by
    by_cases hc : B.cornerDefect x y = 0
    · have h' : (B.turnSum * edgeMatrix B.farStep) x y ≠ 0 := fun h' => h (by simp [hE, hc, h'])
      exact ⟨(B.turnSum_mul_farStep_ne_zero hB h').1, (B.turnSum_mul_farStep_ne_zero hB h').2.1⟩
    · obtain ⟨h₀, h₃⟩ := B.cornerDefect_ne_zero hB hc
      exact ⟨B.eq_false_of_endSideAt_eq_zero h₀, hup _ h₃⟩
  have hELud : ∀ x y, EL x y ≠ 0 → x.1.2 = false ∧ y.1.2 = true := fun x y h => by
    rw [hEL, Matrix.of_apply] at h
    split_ifs at h
    exacts [hEud x y h, absurd rfl h]
  have hER' : ∀ x y, ER x y =
      if B.endSideAt (x.1.1, !x.1.2) < B.endSideAt y.1 then 0 else E x y := fun x y => by
    rw [hER, Matrix.add_apply, hEL, Matrix.of_apply]
    split_ifs
    exacts [CharTwo.add_self_eq_zero _, add_zero _]
  have hERud : ∀ x y, ER x y ≠ 0 → x.1.2 = false ∧ y.1.2 = true := fun x y h => by
    rw [hER'] at h
    split_ifs at h
    exacts [absurd rfl h, hEud x y h]
  have hRlt : ∀ x y, R x y ≠ 0 → B.endSideAt x.1 < B.endSideAt y.1 := by
    intro x y h
    rw [hR, Matrix.add_apply] at h
    by_cases hl : (B.arcBackMatrix * EL) x y = 0
    · have hr : (ER * B.arcBackMatrix) x y ≠ 0 := fun hr => h (by rw [hl, hr, add_zero])
      rw [Matrix.mul_apply] at hr
      obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
      obtain ⟨hzt, hzy⟩ := B.arcBack_ne_zero (right_ne_zero_of_mul hz)
      have hxz := left_ne_zero_of_mul hz
      rw [hER'] at hxz
      split_ifs at hxz with hlt
      · exact absurd rfl hxz
      have hc : B.cornerDefect x z ≠ 0 := fun hc => by
        have h' : (B.turnSum * edgeMatrix B.farStep) x z ≠ 0 := fun h' =>
          hxz (by simp [hE, hc, h'])
        exact hlt (B.turnSum_mul_farStep_ne_zero hB h').2.2
      obtain ⟨h₀, h₃⟩ := B.cornerDefect_ne_zero hB hc
      rw [h₀, Fin.pos_iff_ne_zero, hzy]
      intro hz0
      have hx3 : B.endSideAt (x.1.1, !x.1.2) = 3 := by
        rw [h₃, not_lt] at hlt
        exact le_antisymm (Fin.le_last _) hlt
      refine hc ?_
      have h0 := congrFun (congrFun (B.wrap_mul_cornerDefect_mul_wrap hB) x) z
      rw [wrap, wrapBelow, Matrix.mul_diagonal, Matrix.diagonal_mul, if_pos ⟨h₀, hx3⟩, if_pos
        ⟨h₃, by rw [hzt]; exact hz0⟩, one_mul, mul_one] at h0
      exact h0
    · rw [Matrix.mul_apply] at hl
      obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
      obtain ⟨hxt, hzx⟩ := B.arcBack_ne_zero (left_ne_zero_of_mul hz)
      have hzy := right_ne_zero_of_mul hz
      rw [hEL, Matrix.of_apply] at hzy
      split_ifs at hzy with hlt
      · rw [hzx] at hlt
        simpa [show ((x.1.1, true) : B.Arc × Bool) = x.1 from Prod.ext rfl hxt.symm] using hlt
      · exact absurd rfl hzy
  have hXside : ∀ x y, X x y ≠ 0 → B.endSideAt x.1 = B.endSideAt y.1 ∧
      B.depth x.1 + B.depth (B.oppEnd x.1) < B.depth y.1 + B.depth (B.oppEnd y.1) := by
    intro x y h
    have hd : ∀ e : B.Arc × Bool, B.endSideAt (e.1, !e.2) = B.endSideAt e + 1 →
        B.depth (B.oppEnd e) = 0 := fun e he => B.depth_oppEnd fun h' => by
      rw [he] at h'
      revert h'
      generalize B.endSideAt e = a
      revert a; decide
    rw [hX, Matrix.add_apply, oppMatrix_mul_mul_oppMatrix] at h
    by_cases hl : B.turnSum x y = 0
    · obtain ⟨hs, hst, hlt⟩ := B.turnSum_ne_zero hB
        (show B.turnSum (B.oppEnd x.1, x.2) (B.oppEnd y.1, y.2) ≠ 0 from
          fun hr => h (by rw [hl, hr, add_zero]))
      dsimp only at hs hst hlt
      have := hd _ hst
      rw [oppEnd_oppEnd] at this
      simp only [endSideAt_oppEnd, add_left_inj] at hs
      exact ⟨hs.symm, by omega⟩
    · obtain ⟨hs, hst, hlt⟩ := B.turnSum_ne_zero hB hl
      have := hd _ hst
      exact ⟨hs.symm, by omega⟩
  have hXv : B.IsSideValued X := by
    refine ⟨fun x y h => by_contra fun hne => h.ne (hXside x y hne).1.symm, fun x y _ => ?_⟩
    simp only [hX, Matrix.add_apply, oppMatrix_mul_mul_oppMatrix, oppEnd_oppEnd]
    exact add_comm _ _
  have hRv : B.IsSideValued R := by
    refine ⟨fun x y h => by_contra fun hne => h.not_gt (hRlt x y hne), fun x y h => ?_⟩
    rw [show R x y = 0 from by_contra fun hne => (hRlt x y hne).ne h]
    exact by_contra fun hne => (hRlt _ _ hne).ne (by simp [endSideAt_oppEnd, h])
  set K := 4 * (2 * Fintype.card (B.Arc × Bool) + 1)
  have hnil : (X + R) ^ K = 0 := by
    refine pow_eq_zero_of_rank_lt (fun x => (B.endSideAt x.1).val *
      (2 * Fintype.card (B.Arc × Bool) + 1) + (B.depth x.1 + B.depth (B.oppEnd x.1))) ?_ ?_
    · intro x y h
      have hb : ∀ f, B.depth f ≤ Fintype.card (B.Arc × Bool) := fun f => Finset.card_le_univ _
      have := hb x.1
      have := hb (B.oppEnd x.1)
      by_cases hl : X x y = 0
      · have hlt := hRlt x y fun hr => h (by rw [Matrix.add_apply, hl, hr, add_zero])
        have := Nat.mul_le_mul_right (2 * Fintype.card (B.Arc × Bool) + 1)
          (Nat.succ_le_of_lt (Fin.lt_def.1 hlt))
        rw [Nat.succ_mul] at this
        omega
      · obtain ⟨hs, hlt⟩ := hXside x y hl
        rw [hs]
        omega
    · intro x
      have hb : ∀ f, B.depth f ≤ Fintype.card (B.Arc × Bool) := fun f => Finset.card_le_univ _
      have := hb x.1
      have := hb (B.oppEnd x.1)
      have := Nat.mul_le_mul_right (2 * Fintype.card (B.Arc × Bool) + 1)
        (Nat.le_of_lt_succ (B.endSideAt x.1).isLt)
      omega
  set P := 1 + (X + R) with hP
  set Q := ∑ k ∈ Finset.range K, (X + R) ^ k
  have hself : ∀ A : Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2),
      A + A = 0 := fun A => Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _
  have hgeom : ∀ k, P * (∑ i ∈ Finset.range k, (X + R) ^ i) = 1 + (X + R) ^ k := by
    intro k
    induction k with
    | zero => simp [hself]
    | succ k ih =>
      rw [Finset.sum_range_succ, Matrix.mul_add, ih, hP, Matrix.add_mul, Matrix.one_mul,
        ← pow_succ']
      calc _ = 1 + (X + R) ^ (k + 1) + ((X + R) ^ k + (X + R) ^ k) := by abel
        _ = _ := by rw [hself, add_zero]
  have hPQ : P * Q = 1 := by rw [hgeom, hnil, add_zero]
  have hQP : Q * P = 1 := mul_eq_one_comm.1 hPQ
  have hPv : B.IsSideValued P := IsSideValued.one.add (hXv.add hRv)
  have hQv : B.IsSideValued Q := IsSideValued.sum _ fun k _ => (hXv.add hRv).pow k
  have hmain : (B.arcMatrix + B.tripleStep) * P = P * B.arcMatrix := by
    have hΔR : B.tripleStep * R = 0 := by
      ext x y
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun z _ => by_contra fun hz => ?_
      have := hRlt z y (right_ne_zero_of_mul hz)
      rw [(B.tripleStep_ne_zero (left_ne_zero_of_mul hz)).2] at this
      exact absurd this (not_lt.2 (Fin.le_last _))
    have hud : ∀ F : Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2),
        (∀ x y, F x y ≠ 0 → x.1.2 = false ∧ y.1.2 = true) →
          B.arcMatrix * F = 0 ∧ F * B.arcMatrix = 0 := fun F hF => by
      constructor <;> ext x y <;> rw [Matrix.mul_apply] <;>
        refine Finset.sum_eq_zero fun z _ => by_contra fun hz => ?_
      · obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero (left_ne_zero_of_mul hz)
        rw [arcStep] at hM
        split_ifs at hM
        have := (hF z y (right_ne_zero_of_mul hz)).1
        rw [← (Prod.ext_iff.1 (Option.some.inj hM)).1] at this
        exact Bool.noConfusion this
      · obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero (right_ne_zero_of_mul hz)
        rw [arcStep, if_pos (hF x z (left_ne_zero_of_mul hz)).2] at hM
        exact absurd hM (by simp)
    obtain ⟨hDL, hLD⟩ := hud EL hELud
    obtain ⟨hDR, hRD⟩ := hud ER hERud
    have hgen : ∀ L M : Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2),
        B.arcMatrix * L = 0 → L * B.arcMatrix = 0 → B.arcMatrix * M = 0 → M * B.arcMatrix = 0 →
        B.arcMatrix * (B.arcBackMatrix * L + M * B.arcBackMatrix) +
          (B.arcBackMatrix * L + M * B.arcBackMatrix) * B.arcMatrix = L + M := by
      intro L M hDL hLD hDM hMD
      calc _ = (B.arcMatrix * B.arcBackMatrix) * L + (B.arcMatrix * M) * B.arcBackMatrix +
            (B.arcBackMatrix * (L * B.arcMatrix) + M * (B.arcBackMatrix * B.arcMatrix)) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = ((B.arcMatrix * B.arcBackMatrix + B.arcBackMatrix * B.arcMatrix) * L +
            M * (B.arcMatrix * B.arcBackMatrix + B.arcBackMatrix * B.arcMatrix)) := by
            rw [hDM, hLD, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc B.arcBackMatrix _ L,
              hDL, ← Matrix.mul_assoc M B.arcMatrix, hMD]
            simp
        _ = _ := by rw [B.arcMatrix_anticomm, Matrix.one_mul, Matrix.mul_one]
    have hcomm : B.arcMatrix * R + R * B.arcMatrix = E := by
      refine (hgen EL ER hDL hLD hDR hRD).trans ?_
      calc EL + (E + EL) = E + (EL + EL) := by abel
        _ = E := by rw [hself, add_zero]
    have hdef : B.tripleStep * (1 + X) + B.arcMatrix * X + X * B.arcMatrix = E := B.defect_eq hB
    have : (B.arcMatrix + B.tripleStep) * P + P * B.arcMatrix = 0 := by
      rw [hP]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hΔR, add_zero]
      simp only [Matrix.mul_add, Matrix.mul_one] at hdef
      calc _ = (B.arcMatrix + B.arcMatrix) +
            ((B.tripleStep + B.tripleStep * X + B.arcMatrix * X + X * B.arcMatrix) +
              (B.arcMatrix * R + R * B.arcMatrix)) := by abel
        _ = 0 := by rw [hdef, hcomm, hself, hself, add_zero]
    calc (B.arcMatrix + B.tripleStep) * P =
          ((B.arcMatrix + B.tripleStep) * P + P * B.arcMatrix) + P * B.arcMatrix := by
          rw [add_assoc, hself, add_zero]
      _ = _ := by rw [this, zero_add]
  have h₁ : P.submatrix (B.cornerEnd hW) (B.cornerEnd hW) *
      Q.submatrix (B.cornerEnd hW) (B.cornerEnd hW) = 1 := by
    rw [Matrix.submatrix_mul_equiv, hPQ, Matrix.submatrix_one_equiv]
  have h₂ : Q.submatrix (B.cornerEnd hW) (B.cornerEnd hW) *
      P.submatrix (B.cornerEnd hW) (B.cornerEnd hW) = 1 := by
    rw [Matrix.submatrix_mul_equiv, hQP, Matrix.submatrix_one_equiv]
  have h₃ : (B.arcMatrix + B.tripleStep).submatrix (B.cornerEnd hW) (B.cornerEnd hW) *
      P.submatrix (B.cornerEnd hW) (B.cornerEnd hW) =
      P.submatrix (B.cornerEnd hW) (B.cornerEnd hW) *
        B.arcMatrix.submatrix (B.cornerEnd hW) (B.cornerEnd hW) := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hmain]
  refine isHomotopyEquivalent_of_cornerMatrix
    (P := P.submatrix (B.cornerEnd hW) (B.cornerEnd hW))
    (Q := Q.submatrix (B.cornerEnd hW) (B.cornerEnd hW))
    ⟨(B.isAlgebraValued_submatrix hW hPv hW).eq_zero_of_lt,
      (B.isAlgebraValued_submatrix hW hPv hW).opp_apply⟩
    ⟨(B.isAlgebraValued_submatrix hW hQv hW).eq_zero_of_lt,
      (B.isAlgebraValued_submatrix hW hQv hW).opp_apply⟩ h₁ h₂ ?_
  rw [B.cornerMatrix_shortcut hW, B.cornerMatrix_δ hW]
  exact h₃

end ArcSystem

end BorderedFloer.CurvePairing
