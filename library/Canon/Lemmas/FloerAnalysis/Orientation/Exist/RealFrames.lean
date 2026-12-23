/-
Invertible real matrices depending smoothly on a point of a torus, with values given at finitely
many points.
-/
import Canon.Lemmas.Matrix.DetPosConnected
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Prescribing frames at finitely many points of a torus

A matrix of positive determinant is the end of a smooth path of invertible matrices that starts at
the identity.  A function of the point of a torus that is one at one of finitely many points and
zero at the others, put into such paths, gives smooth fields of invertible matrices with any values
of positive determinant at these points.

## Main results

* `FloerAnalysis.Orientation.exists_smoothPath_of_det_pos`: the path.
* `FloerAnalysis.Orientation.exists_matrixField`: the field.
-/

open scoped ContDiff
open Matrix

noncomputable section

namespace FloerAnalysis.Orientation

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- A product of families of matrices with smooth entries has smooth entries. -/
theorem contDiff_mul_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → Matrix n n ℝ} (hA : ∀ i j, ContDiff ℝ ∞ fun t => A t i j)
    (hB : ∀ i j, ContDiff ℝ ∞ fun t => B t i j) (i j : n) :
    ContDiff ℝ ∞ fun t => (A t * B t) i j := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hA i k).mul (hB k j)

/-- A matrix of positive determinant is joined to the identity by a smooth path of invertible
matrices. -/
theorem exists_smoothPath_of_det_pos {A : Matrix n n ℝ} (hA : 0 < A.det) :
    ∃ γ : ℝ → Matrix n n ℝ, (∀ i j, ContDiff ℝ ∞ fun t => γ t i j) ∧ γ 0 = 1 ∧ γ 1 = A ∧
      ∀ t, (γ t).det ≠ 0 := by
  let Joined : Matrix n n ℝ → Prop := fun A => ∃ γ : ℝ → Matrix n n ℝ,
    (∀ i j, ContDiff ℝ ∞ fun t => γ t i j) ∧ γ 0 = 1 ∧ γ 1 = A ∧ ∀ t, (γ t).det ≠ 0
  change Joined A
  have hone : Joined 1 := ⟨fun _ => 1, fun i j => contDiff_const, rfl, rfl, fun _ => by simp⟩
  have hmul : ∀ {A B}, Joined A → Joined B → Joined (A * B) := by
    rintro A B ⟨γ, hγ, h0, h1, hd⟩ ⟨δ, hδ, k0, k1, kd⟩
    exact ⟨fun t => γ t * δ t, contDiff_mul_entries hγ hδ, by simp [h0, k0], by simp [h1, k1],
      fun t => by rw [det_mul]; exact mul_ne_zero (hd t) (kd t)⟩
  have hlist : ∀ L : List (TransvectionStruct n ℝ),
      Joined (L.map TransvectionStruct.toMatrix).prod := fun L => by
    induction L with
    | nil => exact hone
    | cons t L ih =>
      rw [List.map_cons, List.prod_cons]
      refine hmul ⟨fun u => transvection t.i t.j (u * t.c), fun i j => ?_, by simp,
        by simp [TransvectionStruct.toMatrix], fun u => by
          rw [det_transvection_of_ne _ _ t.hij]; exact one_ne_zero⟩ ih
      simp only [transvection, Matrix.add_apply, Matrix.single_apply]
      split_ifs
      · exact contDiff_const.add (contDiff_id.mul contDiff_const)
      · exact contDiff_const.add contDiff_const
  obtain ⟨L, L', D, rfl⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  refine hmul (hmul (hlist L) ?_) (hlist L')
  have hD : 0 < (diagonal D).det := by
    rwa [det_mul, det_mul, TransvectionStruct.det_toMatrix_prod,
      TransvectionStruct.det_toMatrix_prod, one_mul, mul_one] at hA
  clear hA
  induction hk : (Finset.univ.filter fun k => D k < 0).card using Nat.strong_induction_on
    generalizing D with
  | _ m ih =>
    rw [det_diagonal] at hD
    have hne : ∀ k, D k ≠ 0 := fun k h =>
      hD.ne' (Finset.prod_eq_zero (Finset.mem_univ k) h)
    by_cases hneg : ∃ i, D i < 0
    · obtain ⟨i, hi⟩ := hneg
      obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ D j < 0 := by
        by_contra hcon
        simp only [not_exists, not_and, not_lt] at hcon
        have h1 : 0 ≤ ∏ k ∈ Finset.univ.erase i, D k :=
          Finset.prod_nonneg fun k hk => hcon k (Finset.ne_of_mem_erase hk)
        rw [← Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i)] at hD
        nlinarith
      obtain ⟨L₀, hL₀⟩ := exists_list_transvection_mul_diagonal_neg hji.symm D
      rw [hL₀]
      refine hmul (hlist L₀) (ih _ ?_ _ ?_ rfl)
      · rw [← hk]
        refine Finset.card_lt_card ⟨fun k hk' => ?_, fun hsub => ?_⟩
        · rw [Finset.mem_filter] at hk' ⊢
          refine ⟨Finset.mem_univ k, ?_⟩
          have h2 := hk'.2
          split_ifs at h2 with h
          · rcases h with rfl | rfl <;> linarith
          · exact h2
        · have h3 := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
          rw [Finset.mem_filter, if_pos (Or.inl rfl)] at h3
          linarith [h3.2]
      · have h2 := congrArg det hL₀
        rw [det_mul, TransvectionStruct.det_toMatrix_prod, one_mul, det_diagonal] at h2
        exact h2 ▸ hD
    · simp only [not_exists, not_lt] at hneg
      have hpos : ∀ k, 0 < D k := fun k => lt_of_le_of_ne (hneg k) (hne k).symm
      refine ⟨fun t => diagonal fun k => Real.exp (t * Real.log (D k)), fun i j => ?_, ?_, ?_,
        fun t => ?_⟩
      · by_cases h : i = j
        · subst h
          simp only [diagonal_apply_eq]
          exact (contDiff_id.mul contDiff_const).exp
        · simp only [diagonal_apply_ne _ h]
          exact contDiff_const
      · simp
      · simp [Real.exp_log (hpos _)]
      · rw [det_diagonal]
        exact Finset.prod_ne_zero_iff.2 fun k _ => (Real.exp_pos _).ne'

/-- **Matrices with given values at finitely many points.** There is a field of invertible real
matrices on the torus, smooth in the angles, with given values of positive determinant at finitely
many points. -/
theorem exists_matrixField {d : ℕ} {P : Set (Fin d → Circle)} (hP : P.Finite)
    (A : (Fin d → Circle) → Matrix n n ℝ) (hA : ∀ σ ∈ P, 0 < (A σ).det) :
    ∃ M : (Fin d → Circle) → Matrix n n ℝ,
      (∀ i j, ContDiff ℝ ∞ fun φ : Fin d → ℝ => M (fun k => Circle.exp (φ k)) i j) ∧
      (∀ σ, (M σ).det ≠ 0) ∧ ∀ σ ∈ P, M σ = A σ := by
  classical
  let D : (Fin d → Circle) → (Fin d → Circle) → ℝ := fun σ τ =>
    ∑ k, Complex.normSq ((σ k : ℂ) - (τ k : ℂ))
  have hD : ∀ {σ τ}, σ ≠ τ → D σ τ ≠ 0 := fun {σ τ} h h0 => h (funext fun k => Subtype.ext (by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).1 h0 k
      (Finset.mem_univ k)
    exact sub_eq_zero.1 (Complex.normSq_eq_zero.1 this)))
  let b : (Fin d → Circle) → (Fin d → Circle) → ℝ := fun x σ =>
    ∏ y ∈ hP.toFinset.erase x, D σ y / D x y
  have hb : ∀ x, ContDiff ℝ ∞ fun φ : Fin d → ℝ => b x fun k => Circle.exp (φ k) := fun x => by
    refine contDiff_prod fun y _ => ContDiff.div_const (ContDiff.sum fun k _ => ?_) _
    simp only [Complex.normSq_apply, Circle.coe_exp, Complex.sub_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    fun_prop
  suffices h : ∀ s : Finset (Fin d → Circle), s ⊆ hP.toFinset →
      ∃ M : (Fin d → Circle) → Matrix n n ℝ,
        (∀ i j, ContDiff ℝ ∞ fun φ : Fin d → ℝ => M (fun k => Circle.exp (φ k)) i j) ∧
        (∀ σ, (M σ).det ≠ 0) ∧ ∀ σ ∈ P, M σ = if σ ∈ s then A σ else 1 by
    obtain ⟨M, hs, hd, hM⟩ := h hP.toFinset subset_rfl
    exact ⟨M, hs, hd, fun σ hσ => (hM σ hσ).trans (if_pos (hP.mem_toFinset.2 hσ))⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => 1, fun _ _ => contDiff_const, fun _ => by simp,
      fun _ _ => by simp⟩
  | insert x s hx ih =>
    intro hs
    obtain ⟨M, hMs, hMd, hM⟩ := ih ((Finset.subset_insert x s).trans hs)
    have hxP : x ∈ P := hP.mem_toFinset.1 (hs (Finset.mem_insert_self x s))
    obtain ⟨γ, hγ, h0, h1, hd⟩ := exists_smoothPath_of_det_pos (hA x hxP)
    refine ⟨fun σ => γ (b x σ) * M σ, contDiff_mul_entries (fun i j => (hγ i j).comp (hb x)) hMs,
      fun σ => by rw [det_mul]; exact mul_ne_zero (hd _) (hMd σ), fun σ hσ => ?_⟩
    simp only [hM σ hσ]
    by_cases h : σ = x
    · subst h
      have : b σ σ = 1 :=
        Finset.prod_eq_one fun y hy => div_self (hD (Finset.ne_of_mem_erase hy).symm)
      simp [this, h1, hx]
    · have : b x σ = 0 := Finset.prod_eq_zero
        (Finset.mem_erase.2 ⟨h, hP.mem_toFinset.2 hσ⟩) (by simp [D])
      simp [this, h0, Finset.mem_insert, h]

end FloerAnalysis.Orientation
