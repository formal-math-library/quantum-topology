/-
Values at `X_1` of the words in `τ₊`, `τ₋` of torus knots.
-/
import Canon.Lemmas.DAHA.TypeA.Symmetries
import Canon.Lemmas.DAHA.TypeA.ModularColumn
import Canon.Lemmas.DAHA.TypeA.StableDunkl

/-!
# Torus knots

A positive word in `τ₊`, `τ₋` carries `X_1` to a multiple of a positive word in `X_1`, `Y_1`.  Its
evaluation depends only on the first column of its matrix, and on the rank through one
polynomial in `q`, `t` and `a = t^N`.

## Main definitions

* `DAHA.TypeA.plusLetters`, `DAHA.TypeA.minusLetters`: the substitutions of the automorphisms.

## Main results

* `DAHA.TypeA.exists_polynomial_evaluation_word`: the values of the words of a torus knot.
* `DAHA.TypeA.exists_conjugate_column_pos`: non-central matrices are conjugate to one with a
  column in the positive or negative quadrant.
-/

noncomputable section

namespace DAHA.TypeA

/-- The substitution `Y ↦ X Y`. -/
def plusLetters : List Bool → List Bool
  | [] => []
  | true :: w => true :: plusLetters w
  | false :: w => true :: false :: plusLetters w

/-- The substitution `X ↦ Y X`. -/
def minusLetters : List Bool → List Bool
  | [] => []
  | true :: w => false :: true :: minusLetters w
  | false :: w => false :: minusLetters w

/-- The substitution `Y ↦ X Y` on the end of a word. -/
theorem plusLetters_append (w : List Bool) :
    plusLetters (w ++ [true]) = plusLetters w ++ [true] := by
  induction w with
  | nil => rfl
  | cons l w ih => cases l <;> simp [plusLetters, ih]

/-- The substitution `X ↦ Y X` on the end of a word. -/
theorem minusLetters_append (w : List Bool) :
    minusLetters (w ++ [true]) = (minusLetters w ++ [false]) ++ [true] := by
  induction w with
  | nil => rfl
  | cons l w ih => cases l <;> simp [minusLetters, ih]

/-- The counts of `Y ↦ X Y`. -/
theorem plusLetters_counts (w : List Bool) :
    (plusLetters w).count true = w.count true + w.count false ∧
      (plusLetters w).count false = w.count false ∧
      2 * pairCount (plusLetters w) + w.count false = 2 * pairCount w + w.count false ^ 2 := by
  induction w with
  | nil => simp [plusLetters, pairCount]
  | cons l w ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    cases l <;> simp [plusLetters, pairCount, h1, h2, -List.count_true_add_count_false]
    · exact ⟨by omega, by linear_combination h3⟩
    · exact ⟨by omega, h3⟩

/-- The counts of `X ↦ Y X`. -/
theorem minusLetters_counts (w : List Bool) :
    (minusLetters w).count true = w.count true ∧
      (minusLetters w).count false = w.count true + w.count false ∧
      2 * pairCount (minusLetters w) = 2 * pairCount w + w.count true ^ 2 + w.count true := by
  induction w with
  | nil => simp [minusLetters, pairCount]
  | cons l w ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    cases l <;> simp [minusLetters, pairCount, h1, h2, -List.count_true_add_count_false]
    · exact ⟨by omega, by linear_combination h3⟩
    · exact ⟨by omega, by linear_combination h3⟩

/-- The pairs of a word followed by `X_1`. -/
theorem pairCount_append (w : List Bool) :
    pairCount (w ++ [true]) = pairCount w + w.count false := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    cases l
    · simp [pairCount, ih]; omega
    · simp [pairCount, ih]

section Matrices

/-- The first columns after a further letter. -/
theorem modularImage_of_mul (g : FreeGroup (Fin 2)) :
    ((modularImage (FreeGroup.of 0 * g)).1 0 0 =
        (modularImage g).1 0 0 + (modularImage g).1 1 0 ∧
      (modularImage (FreeGroup.of 0 * g)).1 1 0 = (modularImage g).1 1 0) ∧
    (modularImage (FreeGroup.of 1 * g)).1 0 0 = (modularImage g).1 0 0 ∧
      (modularImage (FreeGroup.of 1 * g)).1 1 0 =
        (modularImage g).1 0 0 + (modularImage g).1 1 0 := by
  simp [modularImage, coe_upperLetter, coe_lowerLetter, Matrix.mul_apply, Fin.sum_univ_two]

/-- The first column after exchanging the letters and composing with `τ₊ τ₋⁻¹ τ₊`. -/
theorem modularImage_swapLetters_mul (g : FreeGroup (Fin 2)) :
    (modularImage (swapLetters g * sigmaWord)).1 0 0 = -(modularImage g).1 1 0 ∧
      (modularImage (swapLetters g * sigmaWord)).1 1 0 = -(modularImage g).1 0 0 := by
  have h : ∀ i j, (modularImage (swapLetters g)).1 i j = (modularImage g).1 i.rev j.rev := by
    induction g using FreeGroup.induction_on with
    | C1 => intro i j; fin_cases i <;> fin_cases j <;> simp
    | of l =>
      intro i j
      fin_cases l <;> fin_cases i <;> fin_cases j <;>
        simp [swapLetters, modularImage, coe_upperLetter, coe_lowerLetter]
    | inv_of l ih =>
      intro i j
      have h00 := ih 0 0
      have h01 := ih 0 1
      have h10 := ih 1 0
      have h11 := ih 1 1
      fin_cases i <;> fin_cases j <;>
        simp_all [map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    | mul a b ha hb =>
      intro i j
      simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, ha, hb,
        Fin.sum_univ_two]
      exact add_comm _ _
  have hs : (modularImage sigmaWord).1 = !![0, 1; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigmaWord, modularImage, coe_upperLetter, coe_lowerLetter, Matrix.mul_apply,
        Matrix.adjugate_fin_two, Fin.sum_univ_two]
  rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, hs]
  simp [Matrix.mul_apply, h, Fin.sum_univ_two]

/-- A matrix other than `±1` is conjugate to one whose first column has entries with positive
product. -/
theorem exists_conjugate_column_pos (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (h1 : M ≠ 1)
    (h2 : M ≠ -1) :
    ∃ H : Matrix.SpecialLinearGroup (Fin 2) ℤ, 0 < (H * M * H⁻¹).1 0 0 * (H * M * H⁻¹).1 1 0 := by
  have hc : ∃ H : Matrix.SpecialLinearGroup (Fin 2) ℤ, (H * M * H⁻¹).1 1 0 ≠ 0 := by
    by_cases hc : M.1 1 0 = 0
    · refine ⟨ModularGroup.S, fun hb => ?_⟩
      have hb' : M.1 0 1 = 0 := by
        simpa [ModularGroup.coe_S, Matrix.mul_apply, Matrix.SpecialLinearGroup.coe_inv,
          Matrix.adjugate_fin_two, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
          using hb
      have hdet : M.1 0 0 * M.1 1 1 = 1 := by
        have := M.2
        rw [Matrix.det_fin_two, hc, hb', mul_zero, sub_zero] at this
        exact this
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩
      · refine h1 ?_
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hc, hb', ha, hd]
      · refine h2 ?_
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hc, hb', ha, hd]
    · exact ⟨1, by simpa using hc⟩
  obtain ⟨H, hH⟩ := hc
  set N := H * M * H⁻¹
  set k : ℤ := 1 + |N.1 0 0|
  refine ⟨ModularGroup.T ^ k * H, ?_⟩
  rw [show ModularGroup.T ^ k * H * M * (ModularGroup.T ^ k * H)⁻¹ =
    ModularGroup.T ^ k * N * (ModularGroup.T ^ k)⁻¹ by simp [N]; group]
  simp [Matrix.mul_apply, Matrix.adjugate_fin_two, Fin.sum_univ_two, ModularGroup.coe_T_zpow, k,
    Matrix.vecMul, dotProduct]
  have h3 : 1 ≤ |N.1 1 0| := Int.one_le_abs hH
  have h4 := neg_abs_le (N.1 0 0 * N.1 1 0)
  rw [abs_mul] at h4
  nlinarith [sq_abs (N.1 1 0), congrArg (|N.1 0 0| * ·) (sq_abs (N.1 1 0)),
    mul_le_mul h3 h3 zero_le_one (abs_nonneg _),
    mul_nonneg (mul_nonneg (abs_nonneg (N.1 0 0)) (abs_nonneg (N.1 1 0))) (sub_nonneg.2 h3)]

end Matrices

variable {K : Type*} [Field K] {n : ℕ} {q e v c : Kˣ}

/-- The two automorphisms on positive words in `X_1` and `Y_1`. -/
theorem scalarTauWord_letterProd (w : List Bool) :
    let X : ScaledAlgebra n q e v := ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
    let Y : ScaledAlgebra n q e v := ((y 0 : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
    scalarTauWord n q e v c (.of 0) (letterProd X Y w) =
        (((c ^ (-(w.count false : ℤ))) : Kˣ) : K) • letterProd X Y (plusLetters w) ∧
      scalarTauWord n q e v c (.of 1) (letterProd X Y w) =
        (((c ^ (w.count true : ℤ)) : Kˣ) : K) • letterProd X Y (minusLetters w) := by
  intro X Y
  have px : scalarTauWord n q e v c (.of 0) X = X :=
    congrArg Units.val (piHom_apply c⁻¹).1
  have py : scalarTauWord n q e v c (.of 0) Y = (↑c⁻¹ : K) • (X * Y) := by
    rw [Algebra.smul_def]
    exact congrArg Units.val (piHom_y (n := n) (q := q) (e := e) (v := v) c⁻¹)
  have mx : scalarTauWord n q e v c (.of 1) X = (c : K) • (Y * X) := by
    rw [Algebra.smul_def, ← mul_assoc]
    exact congrArg Units.val (xHom_apply (n := n) (q := q) (e := e) (v := v) c).1
  have my : scalarTauWord n q e v c (.of 1) Y = Y :=
    congrArg Units.val (map_y_zero (xHom_apply c).2.1 (xHom_apply c).2.2)
  induction w with
  | nil => simp [letterProd, plusLetters, minusLetters]
  | cons l w ih =>
    obtain ⟨h1, h2⟩ := ih
    have hp : ∀ l w, letterProd X Y (l :: w) = (if l then X else Y) * letterProd X Y w :=
      fun l w => by simp [letterProd]
    cases l with
    | true =>
      refine ⟨?_, ?_⟩
      · rw [hp, if_pos rfl, map_mul, px, h1, plusLetters, hp, if_pos rfl, mul_smul_comm]
        simp
      · rw [hp, if_pos rfl, map_mul, mx, h2, minusLetters, hp, hp, if_pos rfl,
          if_neg (by decide), smul_mul_smul_comm, mul_assoc, ← Units.val_mul, ← zpow_one_add]
        congr 3
        simp [add_comm]
    | false =>
      refine ⟨?_, ?_⟩
      · rw [hp, if_neg (by decide), map_mul, py, h1, plusLetters, hp, hp, if_pos rfl,
          if_neg (by decide), smul_mul_smul_comm, mul_assoc, ← Units.val_mul, ← zpow_neg_one,
          ← zpow_add]
        congr 3
        simp
      · rw [hp, if_neg (by decide), map_mul, my, h2, minusLetters, hp, if_neg (by decide),
          mul_smul_comm]
        simp

/-- A word in `τ₊`, `τ₋` that carries `X_1` to a multiple of a positive word in `X_1`, `Y_1`,
for every rank and all parameters. -/
theorem exists_word_letterProd.{u'} (r s : ℕ) (hr : 0 < r) (h : r.Coprime s) :
    ∃ (g : FreeGroup (Fin 2)) (w : List Bool),
      (modularImage g).1 0 0 = r ∧ (modularImage g).1 1 0 = s ∧
      w.count true + 1 = r ∧ w.count false = s ∧
      ∀ {K : Type u'} [Field K] (n : ℕ) (q e v c : Kˣ),
        scalarTauWord n q e v c g ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) =
          (((c ^ (2 * (pairCount (w ++ [true]) : ℤ) - r * s)) : Kˣ) : K) •
            letterProd ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
              ((y 0 : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) (w ++ [true]) := by
  induction hN : r + s using Nat.strong_induction_on generalizing r s with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · obtain rfl : r = 1 := by simpa using h
    refine ⟨1, [], by simp, by simp, by simp, by simp, fun n q e v c => ?_⟩
    simp [letterProd, pairCount]
  rcases Nat.lt_or_ge s r with hlt | hge
  · obtain ⟨g, w, ha, hc, h1, h2, hg⟩ :=
      ih (r - s + s) (by omega) (r - s) s (by omega) ((Nat.coprime_sub_self_left hlt.le).2 h) rfl
    obtain ⟨p1, p2, -⟩ := plusLetters_counts w
    obtain ⟨-, -, p3⟩ := plusLetters_counts (w ++ [true])
    refine ⟨.of 0 * g, plusLetters w, ?_, ?_, by omega, by omega, fun n q e v c => ?_⟩
    · rw [(modularImage_of_mul g).1.1, ha, hc]; omega
    · rw [(modularImage_of_mul g).1.2, hc]
    rw [map_mul, AlgEquiv.mul_apply, hg, map_smul, (scalarTauWord_letterProd _).1,
      plusLetters_append, smul_smul, ← Units.val_mul, ← zpow_add]
    rw [← plusLetters_append]
    congr 3
    simp only [List.count_append, List.count_singleton, h2, beq_iff_eq,
      Bool.true_eq_false, if_false, add_zero] at p3 ⊢
    zify [hlt.le] at p3 ⊢
    linear_combination -p3
  · obtain ⟨g, w, ha, hc, h1, h2, hg⟩ :=
      ih (r + (s - r)) (by omega) r (s - r) hr ((Nat.coprime_sub_self_right hge).2 h) rfl
    obtain ⟨p1, p2, -⟩ := minusLetters_counts w
    obtain ⟨-, -, p3⟩ := minusLetters_counts (w ++ [true])
    refine ⟨.of 1 * g, minusLetters w ++ [false], ?_, ?_, ?_, ?_, fun n q e v c => ?_⟩
    · rw [(modularImage_of_mul g).2.1, ha]
    · rw [(modularImage_of_mul g).2.2, ha, hc]; omega
    · simp; omega
    · simp; omega
    rw [map_mul, AlgEquiv.mul_apply, hg, map_smul, (scalarTauWord_letterProd _).2,
      minusLetters_append, smul_smul, ← Units.val_mul, ← zpow_add]
    rw [← minusLetters_append]
    congr 3
    rw [Nat.cast_sub hge]
    simp only [List.count_append, List.count_singleton, ← h1, beq_self_eq_true, if_true]
      at p3 ⊢
    zify at p3 ⊢
    linear_combination -p3

/-- The values at `X_1` of all words of a torus knot come from the stable value of one word, without
the letter `X_1` if the knot is a trivial one. -/
theorem exists_stableWord_evaluation_word.{u'} (r s : ℕ) (hr : 0 < r) (h : r.Coprime s) :
    ∃ w : List Bool, (r = 1 ∨ s = 1 → w.count true = 0) ∧
      ∀ {K : Type u'} [Field K] (n : ℕ) (q e v c : Kˣ), (v : K) ^ 2 ≠ 1 → c * c * e = q →
        ∀ g : FreeGroup (Fin 2),
          ((modularImage g).1 0 0, (modularImage g).1 1 0) ∈
              ({((r : ℤ), (s : ℤ)), (-(r : ℤ), -(s : ℤ)), ((s : ℤ), (r : ℤ)),
                (-(s : ℤ), -(r : ℤ))} : Set (ℤ × ℤ)) →
            scaledEvaluation n q e v
                (scalarTauWord n q e v c g ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)) =
              ((c ^ (-((r : ℤ) * s)) * v ^ (-((n : ℤ) * (r + s))) : Kˣ) : K) *
                MvPolynomial.eval₂ (Int.castRingHom K)
                  ![(q : K), (v : K) ^ 2, ((v : K) ^ 2) ^ (n + 1)] (stableWord w) := by
  wlog hs : s = 1 → r = 1 generalizing r s
  · obtain ⟨w, hw, hR⟩ := this s r (by omega) h.symm (by omega)
    refine ⟨w, fun h => hw h.symm, fun n q e v c hv hq g hg => ?_⟩
    rw [hR n q e v c hv hq g (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢; tauto),
      mul_comm (s : ℤ), add_comm (s : ℤ)]
  obtain ⟨g₀, w, ha, hc, hw1, hw2, hg₀⟩ := exists_word_letterProd.{u'} r s hr h
  refine ⟨w, fun h => by have := h.elim id hs; omega, fun {K} _ n q e v c hv hq g hg => ?_⟩
  set V : FreeGroup (Fin 2) → K := fun g =>
    scaledEvaluation n q e v (scalarTauWord n q e v c g ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v))
    with hV
  have hinv : ∀ g g' : FreeGroup (Fin 2),
      (modularImage g).1 0 0 * (modularImage g').1 1 0 =
        (modularImage g).1 1 0 * (modularImage g').1 0 0 → V g = V g' := by
    refine fun g g' h => eq_of_modularImage_column (scalarTauWord n q e v c) ?_ V
      (fun g h hgh => by rw [hV]; simp only [hgh]) (fun g => ?_)
      (evaluation_word_sigma_sq hv hq) h
    · simp only [scalarTauWord, FreeGroup.lift_apply_of]
      exact scalarTauWord_braid n q e v c
    · show scaledEvaluation n q e v _ = _
      rw [map_mul, AlgEquiv.mul_apply]
      refine congrArg (fun a => scaledEvaluation n q e v (scalarTauWord n q e v c g a)) ?_
      exact congrArg Units.val (piHom_apply c⁻¹).1
  have hbase : V g₀ = ((c ^ (-((r : ℤ) * s)) * v ^ (-((n : ℤ) * (r + s))) : Kˣ) : K) *
      MvPolynomial.eval₂ (Int.castRingHom K) ![(q : K), (v : K) ^ 2, ((v : K) ^ 2) ^ (n + 1)]
        (stableWord w) := by
    rw [hV]
    simp only [hg₀, map_smul, smul_eq_mul, evaluation_letterProd, pairCount_append]
    rw [← mul_assoc, ← Units.val_mul, ← mul_assoc]
    congr 3
    · have hz : e * q⁻¹ = (c * c)⁻¹ := by rw [← hq, mul_inv_rev, mul_inv_cancel_left]
      rw [hz, ← zpow_natCast, inv_zpow', mul_zpow, ← zpow_add, ← zpow_add]
      congr 1
      push_cast
      ring
    · rw [← hw1, ← hw2, ← List.count_true_add_count_false w]
      push_cast
      ring_nf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hg
  rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  iterate 2 refine (hinv g g₀ ?_).trans hbase; rw [h1, h2, ha, hc]; ring
  iterate 2
    refine ((evaluation_word_swap hv hq g).symm.trans (hinv _ g₀ ?_)).trans hbase
    obtain ⟨e1, e2⟩ := modularImage_swapLetters_mul g
    rw [e1, e2, h1, h2, ha, hc]
    ring

/-- The values at `X_1` of all words of a torus knot come from one polynomial in `q`, `t` and
`a = t^N`. -/
theorem exists_polynomial_evaluation_word.{u'} (r s : ℕ) (hr : 0 < r) (h : r.Coprime s) :
    ∃ R : MvPolynomial (Fin 3) ℤ, MvPolynomial.constantCoeff R = 1 ∧
      ∀ {K : Type u'} [Field K] (n : ℕ) (q e v c : Kˣ), (v : K) ^ 2 ≠ 1 → c * c * e = q →
        ∀ g : FreeGroup (Fin 2),
          ((modularImage g).1 0 0, (modularImage g).1 1 0) ∈
              ({((r : ℤ), (s : ℤ)), (-(r : ℤ), -(s : ℤ)), ((s : ℤ), (r : ℤ)),
                (-(s : ℤ), -(r : ℤ))} : Set (ℤ × ℤ)) →
            scaledEvaluation n q e v
                (scalarTauWord n q e v c g ((xUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)) =
              ((c ^ (-((r : ℤ) * s)) * v ^ (-((n : ℤ) * (r + s))) : Kˣ) : K) *
                MvPolynomial.eval₂ (Int.castRingHom K)
                  ![(q : K), (v : K) ^ 2, ((v : K) ^ 2) ^ (n + 1)] R :=
  (exists_stableWord_evaluation_word r s hr h).imp' stableWord fun w hw =>
    ⟨constantCoeff_stableWord w, hw.2⟩

end DAHA.TypeA
