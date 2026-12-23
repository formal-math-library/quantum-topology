/-
Real changes of frame with prescribed values at the two ends of the line.
-/
import Canon.Lemmas.FloerAnalysis.CR.GLPath
import Canon.Lemmas.FloerAnalysis.CR.MatrixSmooth
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Real changes of frame

A smooth path of frames of totally real subspaces that are constant near both ends of the line
can be changed, by real matrices, to one that takes prescribed values near both ends, up to a sign
of one basis vector at the end `+∞`.

## Main results

* `FloerAnalysis.CR.exists_normalised_frame`.
-/

open Complex Matrix
open scoped ContDiff

namespace FloerAnalysis.CR

variable {d : ℕ}

/-- A smooth change of parameter that is the identity up to `a` and stops at `b`. -/
theorem exists_stopping_map {a b : ℝ} (hab : a < b) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t, t ≤ a → τ t = t) ∧ (∀ t, b ≤ t → τ t = b) ∧
      ∀ t, τ t ≤ b := by
  refine ⟨fun t => t + (b - t) * Real.smoothTransition ((t - a) / (b - a)),
    contDiff_id.add ((contDiff_const.sub contDiff_id).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))),
    fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
  · simp [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith : t - a ≤ 0) (by linarith : 0 ≤ b - a))]
  · simp [Real.smoothTransition.one_of_one_le
      ((one_le_div (by linarith : 0 < b - a)).2 (by linarith : b - a ≤ t - a))]
  · rcases le_or_gt b t with ht | ht
    · simp [Real.smoothTransition.one_of_one_le
        ((one_le_div (by linarith : 0 < b - a)).2 (by linarith : b - a ≤ t - a))]
    · have := Real.smoothTransition.le_one ((t - a) / (b - a))
      nlinarith

/-- Complexification of real matrices preserves invertibility. -/
theorem det_ofReal_ne_zero {r : Matrix (Fin d) (Fin d) ℝ} (hr : r.det ≠ 0) :
    (Complex.ofRealHom.mapMatrix r).det ≠ 0 := by
  rw [← RingHom.map_det]
  exact Complex.ofReal_ne_zero.2 hr

/-- A smooth family of real matrices is smooth as a family of complex matrices. -/
theorem contDiff_ofReal_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : E → Matrix (Fin d) (Fin d) ℝ} (hr : ∀ i j, ContDiff ℝ ∞ fun x => r x i j) (i j : Fin d) :
    ContDiff ℝ ∞ fun x => Complex.ofRealHom.mapMatrix (r x) i j :=
  Complex.ofRealCLM.contDiff.comp (hr i j)

/-- A frame that spans, near `-∞`, the real span of `E` is carried to `E` there by a smooth path
of real matrices that is constant near `+∞`. -/
theorem exists_realChange_atBot {g : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hg : ∀ i j, ContDiff ℝ ∞ fun t => g t i j) (hg0 : ∀ t, (g t).det ≠ 0)
    {E : Matrix (Fin d) (Fin d) ℂ} (hE : E.det ≠ 0) {b : ℝ}
    (h : ∀ t, t ≤ b → ∃ r : Matrix (Fin d) (Fin d) ℝ, g t * Complex.ofRealHom.mapMatrix r = E) :
    ∃ R : ℝ → Matrix (Fin d) (Fin d) ℝ, (∀ i j, ContDiff ℝ ∞ fun t => R t i j) ∧
      (∀ t, (R t).det ≠ 0) ∧ (∀ t, t ≤ b - 1 → g t * Complex.ofRealHom.mapMatrix (R t) = E) ∧
      ∀ t, b ≤ t → R t = R b := by
  obtain ⟨τ, hτ, hτa, hτb, hτle⟩ := exists_stopping_map (sub_one_lt b)
  have key' : ∀ t, g (τ t) *
      Complex.ofRealHom.mapMatrix (((g (τ t))⁻¹ * E).map Complex.re) = E := fun t => by
    obtain ⟨r, hr⟩ := h (τ t) (hτle t)
    have : ((g (τ t))⁻¹ * E).map Complex.re = r := by
      rw [← hr, Matrix.nonsing_inv_mul_cancel_left _ _ (hg0 _).isUnit]
      ext i j
      simp
    rw [this, hr]
  refine ⟨fun t => ((g (τ t))⁻¹ * E).map Complex.re, fun i j => ?_, fun t h' => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · exact Complex.reCLM.contDiff.comp (contDiff_matrix_mul_entry (P := fun x => (g (τ x))⁻¹)
      (Q := fun _ => E) (contDiff_matrix_inv (A := fun x => g (τ x))
      (fun k l => (hg k l).comp hτ) fun t => hg0 _) (fun k l => contDiff_const) i j)
  · refine hE ?_
    rw [← key' t, Matrix.det_mul, ← RingHom.map_det, h', map_zero, mul_zero]
  · simpa only [hτa t ht] using key' t
  · simp only [hτb t ht, hτb b le_rfl]

/-- The real diagonal matrix with the entry `ε` at `k₀` and `1` elsewhere has determinant `ε`. -/
theorem det_flip (k₀ : Fin d) (ε : ℝ) :
    (Matrix.diagonal (Function.update 1 k₀ ε)).det = ε := by
  rw [Matrix.det_diagonal]
  simp [Finset.prod_update_of_mem]

/-- A frame whose real spans are those of `Em` up to `-T` and of `Ep` from `T` on is changed by a
smooth path of invertible real matrices into one that equals `Em` near `-∞`, and `Ep` with the
vector `k₀` multiplied by a sign `ε` near `+∞`. -/
theorem exists_normalised_frame (k₀ : Fin d) {g : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hg : ∀ i j, ContDiff ℝ ∞ fun t => g t i j) (hg0 : ∀ t, (g t).det ≠ 0)
    {Em Ep : Matrix (Fin d) (Fin d) ℂ} (hEm : Em.det ≠ 0) (hEp : Ep.det ≠ 0) {T : ℝ}
    (hm : ∀ t, t ≤ -T → ∃ r : Matrix (Fin d) (Fin d) ℝ, g t * Complex.ofRealHom.mapMatrix r = Em)
    (hp : ∀ t, T ≤ t → ∃ r : Matrix (Fin d) (Fin d) ℝ, g t * Complex.ofRealHom.mapMatrix r = Ep) :
    ∃ (ε : ℝ) (R : ℝ → Matrix (Fin d) (Fin d) ℝ) (T' : ℝ), (ε = 1 ∨ ε = -1) ∧ 0 ≤ T' ∧ T ≤ T' ∧
      (∀ i j, ContDiff ℝ ∞ fun t => R t i j) ∧ (∀ t, (R t).det ≠ 0) ∧
      (∀ t, t ≤ -T' → g t * Complex.ofRealHom.mapMatrix (R t) = Em) ∧
      ∀ t, T' ≤ t → g t * Complex.ofRealHom.mapMatrix (R t) =
        Ep * Complex.ofRealHom.mapMatrix (Matrix.diagonal (Function.update 1 k₀ ε)) := by
  obtain ⟨S, hS, -, hTS⟩ : ∃ S : ℝ, 0 < S ∧ 0 ≤ S ∧ T ≤ S :=
    ⟨max T 1, by positivity, by positivity, le_max_left _ _⟩
  obtain ⟨Rm, hRm, hRm0, hRmE, hRmc⟩ :=
    exists_realChange_atBot hg hg0 hEm (b := -S) fun t ht => hm t (by linarith)
  obtain ⟨Rp, hRp, hRp0, hRpE, hRpc⟩ :=
    exists_realChange_atBot (g := fun t => g (-t)) (fun i j => (hg i j).comp contDiff_neg)
      (fun t => hg0 (-t)) hEp (b := -S) fun t ht => hp (-t) (by linarith)
  obtain ⟨ε, hε, hpos⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      0 < ((Rm (-S))⁻¹ * (Rp (-S) * Matrix.diagonal (Function.update 1 k₀ ε))).det := by
    simp only [Matrix.det_mul, det_flip]
    have hne : (Rm (-S))⁻¹.det * (Rp (-S)).det ≠ 0 := mul_ne_zero
      (((Matrix.isUnit_nonsing_inv_det_iff).2 (hRm0 (-S)).isUnit).ne_zero) (hRp0 (-S))
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  obtain ⟨P, hP, hP0, hPl, hPr⟩ := exists_smooth_path_of_det_pos hpos
  set D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (Function.update 1 k₀ ε) with hD
  set A := Rm (-S) with hA
  set B := Rp (-S) * D with hB
  have hB0 : B.det ≠ 0 := by
    rw [hB, Matrix.det_mul, hD, det_flip]
    rcases hε with h | h <;> simp [h, hRp0]
  refine ⟨ε, fun t => Rm t * P ((t + S) / (2 * S)) * B⁻¹ * (Rp (-t) * D), S + 1, hε, by linarith,
    by linarith, fun i j => ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact contDiff_matrix_mul_entry (P := fun t => Rm t * P ((t + S) / (2 * S)) * B⁻¹)
      (Q := fun t => Rp (-t) * D)
      (contDiff_matrix_mul_entry (P := fun t => Rm t * P ((t + S) / (2 * S))) (Q := fun _ => B⁻¹)
        (contDiff_matrix_mul_entry (P := Rm) (Q := fun t => P ((t + S) / (2 * S))) hRm
          fun k l => (hP k l).comp ((contDiff_id.add contDiff_const).div_const _))
        fun k l => contDiff_const)
      (contDiff_matrix_mul_entry (P := fun t => Rp (-t)) (Q := fun _ => D)
        (fun k l => (hRp k l).comp contDiff_neg) fun k l => contDiff_const) i j
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', hD, det_flip]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (hRm0 t) (hP0 _).ne') (inv_ne_zero hB0))
      (mul_ne_zero (hRp0 _) ?_)
    rcases hε with h | h <;> simp [h]
  · dsimp only
    rw [hPl _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      hRpc (-t) (by linarith), ← hB, mul_one,
      Matrix.nonsing_inv_mul_cancel_right _ _ hB0.isUnit]
    exact hRmE t (by linarith)
  · dsimp only
    rw [hPr _ (by rw [le_div_iff₀ (by linarith)]; linarith), hRmc t (by linarith),
      Matrix.mul_nonsing_inv_cancel_left _ _ (hRm0 _).isUnit,
      Matrix.mul_nonsing_inv _ hB0.isUnit, one_mul, map_mul, ← mul_assoc]
    have := hRpE (-t) (by linarith)
    rw [neg_neg] at this
    rw [this]

end FloerAnalysis.CR
