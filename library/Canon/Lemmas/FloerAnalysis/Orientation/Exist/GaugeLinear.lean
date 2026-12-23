/-
Complex linear fields of real linear maps of `ℂ^d`: rotations, matrices, loops.
-/
import Canon.Lemmas.FloerAnalysis.CR.GLPath
import Canon.Lemmas.FloerAnalysis.CR.ArgLift
import Canon.Lemmas.FloerAnalysis.CR.MatrixSmooth
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Setting

/-!
# Complex linear fields

A real linear map of `ℂ^d` that commutes with `i` is given by a complex matrix.  A smooth loop of
invertible such maps is, up to turns of the first coordinate, smoothly null homotopic.

## Main definitions

* `FloerAnalysis.Orientation.ofMatrix`, `FloerAnalysis.Orientation.toMatrixC`: the two
  translations.

## Main results

* `FloerAnalysis.Orientation.exists_loop_homotopy`: loops are turns of the first coordinate.
-/

open Matrix Set
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- The real linear map of a complex matrix. -/
def ofMatrix (M : Matrix (Fin d) (Fin d) ℂ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (Matrix.toLin' M).toContinuousLinearMap.restrictScalars ℝ

/-- The map of a matrix, applied. -/
@[simp]
theorem ofMatrix_apply (M : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    ofMatrix M v = M *ᵥ v := rfl

/-- The matrix of the values at the standard basis. -/
def toMatrixC (W : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => W (Pi.single j 1) i

/-- The map of a product. -/
theorem ofMatrix_mul (M N : Matrix (Fin d) (Fin d) ℂ) :
    ofMatrix (M * N) = ofMatrix M * ofMatrix N := by
  ext v : 1
  simp [← Matrix.mulVec_mulVec]

/-- The map of the identity matrix. -/
@[simp]
theorem ofMatrix_one : ofMatrix (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext v : 1
  simp

/-- Maps of matrices commute with `i`. -/
theorem commute_ofMatrix (M : Matrix (Fin d) (Fin d) ℂ) :
    Commute (ofMatrix M) (Gauge.mulI d) := by
  ext v : 1
  simp [Matrix.mulVec_smul]

/-- A map that commutes with `i` is complex linear. -/
theorem map_complex_smul {W : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : Commute W (Gauge.mulI d))
    (c : ℂ) (v : Fin d → ℂ) : W (c • v) = c • W v := by
  have hI : W (Complex.I • v) = Complex.I • W v := DFunLike.congr_fun h.eq v
  have e : ∀ w : Fin d → ℂ, c • w = c.re • w + c.im • (Complex.I • w) := fun w => by
    funext k
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im c]
    ring
  rw [e, e, map_add, map_smul, map_smul, hI]

/-- A map that commutes with `i` is that of its matrix. -/
theorem ofMatrix_toMatrixC {W : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : Commute W (Gauge.mulI d)) :
    ofMatrix (toMatrixC W) = W := by
  ext v : 1
  conv_rhs => rw [pi_eq_sum_univ' v, map_sum]
  funext i
  simp only [ofMatrix_apply, Matrix.mulVec, dotProduct, toMatrixC, Matrix.of_apply, Finset.sum_apply,
    map_complex_smul h, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The map of a matrix is invertible when its determinant does not vanish. -/
theorem isUnit_ofMatrix {M : Matrix (Fin d) (Fin d) ℂ} (h : M.det ≠ 0) : IsUnit (ofMatrix M) :=
  ⟨⟨ofMatrix M, ofMatrix M⁻¹,
    by rw [← ofMatrix_mul, Matrix.mul_nonsing_inv _ h.isUnit, ofMatrix_one],
    by rw [← ofMatrix_mul, Matrix.nonsing_inv_mul _ h.isUnit, ofMatrix_one]⟩, rfl⟩

/-- An invertible complex linear map has a matrix with nonzero determinant. -/
theorem det_toMatrixC_ne_zero {W : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : Commute W (Gauge.mulI d))
    (hu : IsUnit W) : (toMatrixC W).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  refine hv (((ContinuousLinearMap.isUnit_iff_bijective).1 hu).1 ?_)
  rw [map_zero, ← hv0, ← ofMatrix_apply, ofMatrix_toMatrixC h]

/-- The inverse of a map that commutes with `i` commutes with it. -/
theorem commute_inverse {W : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : Commute W (Gauge.mulI d))
    (hu : IsUnit W) : Commute (Ring.inverse W) (Gauge.mulI d) := by
  obtain ⟨u, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact h.units_inv_left

/-- Real multiples of a map that commutes with `i` commute with it. -/
theorem commute_smul {W : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : Commute W (Gauge.mulI d)) (c : ℝ) :
    Commute (c • W) (Gauge.mulI d) := by
  ext v : 1
  have hI : W (Complex.I • v) = Complex.I • W v := DFunLike.congr_fun h.eq v
  simp [hI, smul_comm c Complex.I]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth matrices give smooth maps. -/
theorem contDiff_ofMatrix {M : E → Matrix (Fin d) (Fin d) ℂ}
    (h : ∀ i j, ContDiff ℝ ∞ fun x => M x i j) : ContDiff ℝ ∞ fun x => ofMatrix (M x) :=
  contDiff_clm_apply_iff.2 fun v => contDiff_pi.2 fun i => by
    simp only [ofMatrix_apply, Matrix.mulVec, dotProduct]
    exact ContDiff.sum fun j _ => (h i j).mul contDiff_const

/-- Smooth maps give smooth matrices. -/
theorem contDiff_toMatrixC {W : E → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : ContDiff ℝ ∞ W)
    (i j : Fin d) : ContDiff ℝ ∞ fun x => toMatrixC (W x) i j :=
  contDiff_pi.1 (h.clm_apply contDiff_const) i

/-- Rotations of two speeds compose to that of the sum. -/
theorem endRotation_add (φ ψ : Fin d → ℝ) (s : ℝ) :
    TR.endRotation (φ + ψ) s = TR.endRotation φ s * TR.endRotation ψ s := by
  ext v k
  simp [add_mul, Complex.exp_add, mul_assoc]

/-- The rotations are invertible. -/
theorem isUnit_endRotation (φ : Fin d → ℝ) (s : ℝ) : IsUnit (TR.endRotation φ s) := by
  have h : ∀ a : ℝ, TR.endRotation φ a * TR.endRotation φ (-a) = 1 := fun a => by
    ext v : 1
    simpa using TR.endRotation_neg_apply φ (-a) v
  exact ⟨⟨TR.endRotation φ s, TR.endRotation φ (-s), h s, by simpa using h (-s)⟩, rfl⟩

/-- The rotations commute with `i`. -/
theorem commute_endRotation (φ : Fin d → ℝ) (s : ℝ) :
    Commute (TR.endRotation φ s) (Gauge.mulI d) := by
  ext v : 1
  exact TR.endRotation_smul_I φ s v

/-- The rotations depend smoothly on speeds and time. -/
theorem contDiff_endRotation' {φ : E → Fin d → ℝ} {s : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ fun x => TR.endRotation (φ x) (s x) :=
  contDiff_clm_apply_iff.2 fun _ => contDiff_pi.2 fun k =>
    (((Complex.ofRealCLM.contDiff.comp (contDiff_pi.1 hφ k)).mul contDiff_const).mul
      (Complex.ofRealCLM.contDiff.comp hs)).cexp.mul contDiff_const

/-- The derivative of a rotation, in the frame it makes. -/
theorem derivWithin_endRotation (φ : Fin d → ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin (TR.endRotation φ) (Icc 0 1) s = diagI φ * TR.endRotation φ s := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h : HasDerivAt (TR.endRotation φ) (deriv (TR.endRotation φ) s) s :=
    ((TR.contDiff_endRotation φ (n := 1)).differentiable (by simp) s).hasDerivAt
  rw [h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
  have h1 : HasDerivAt (fun r => TR.endRotation φ r v) (deriv (TR.endRotation φ) s v) s := by
    exact (((ContinuousLinearMap.apply ℝ (Fin d → ℂ) v).hasFDerivAt).comp_hasDerivAt s h :)
  have h2 : HasDerivAt (fun r => TR.endRotation φ r v)
      (diagI φ (TR.endRotation φ s v)) s := by
    refine hasDerivAt_pi.2 fun k => ?_
    simp only [TR.endRotation_apply, diagI, CR.diagTerm_apply]
    have := ((((hasDerivAt_id (s : ℂ)).const_mul ((φ k : ℂ) * Complex.I)).cexp).mul_const
      (v k)).comp_ofReal
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  exact h1.unique h2

/-- The rotation of a matrix. -/
theorem endRotation_eq_ofMatrix (φ : Fin d → ℝ) :
    TR.endRotation φ 1 = ofMatrix (diagonal fun k => Complex.exp (φ k * Complex.I)) := by
  ext v k
  simp [Matrix.mulVec_diagonal]

/-- No turn leaves the ends. -/
theorem shiftEnd_zero (a : Fin d → ℝ) : shiftEnd 0 a = a := by
  funext i
  simp [shiftEnd]

/-- A turn is added. -/
theorem shiftEnd_eq_add (k : ℤ) (a : Fin d → ℝ) : shiftEnd k a = a + shiftEnd k 0 := by
  funext i
  simp only [shiftEnd, Pi.add_apply, Pi.zero_apply]
  split_ifs <;> simp

/-- Whole turns are not seen at the time one. -/
theorem endRotation_shiftEnd_one (k : ℤ) (a : Fin d → ℝ) :
    TR.endRotation (shiftEnd k a) 1 = TR.endRotation a 1 := by
  ext v i
  simp only [TR.endRotation_apply, shiftEnd]
  split_ifs
  · refine congrArg (· * v i) (Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩)
    push_cast
    ring
  · rfl

/-- **Loops.** A smooth loop of invertible complex linear maps, one for `T ≤ |t|`, is joined to
the identity after some number `k` of turns backwards of the first coordinate, carried out by a
given step function `χ`. -/
theorem exists_loop_homotopy {L : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {T : ℝ}
    (hL : ContDiff ℝ ∞ L) (hu : ∀ t, IsUnit (L t)) (hI : ∀ t, Commute (L t) (Gauge.mulI d))
    (h1 : ∀ t, T ≤ |t| → L t = 1) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχm : ∀ t, t ≤ -T → χ t = 0) (hχp : ∀ t, T ≤ t → χ t = 1) :
    ∃ (k : ℤ) (P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), ContDiff ℝ ∞ P ∧
      (∀ a, IsUnit (P a) ∧ Commute (P a) (Gauge.mulI d)) ∧ (∀ t, P (0, t) = 1) ∧
      (∀ t, P (1, t) = L t * TR.endRotation (χ t • shiftEnd (-k) 0) 1) ∧
      ∀ s t, T ≤ |t| → P (s, t) = 1 := by
  set M : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => toMatrixC (L t) with hM
  have hMs : ∀ i j, ContDiff ℝ ∞ fun t => M t i j := contDiff_toMatrixC hL
  have hMd : ∀ t, (M t).det ≠ 0 := fun t => det_toMatrixC_ne_zero (hI t) (hu t)
  have hM1 : ∀ t, T ≤ |t| → M t = 1 := fun t ht => by
    ext i j
    simp [hM, h1 t ht, toMatrixC, Matrix.one_apply, Pi.single_apply]
  obtain ⟨θ, hθ, hθd⟩ := CR.exists_argument (CR.contDiff_matrix_det hMs).continuous hMd
  have hexp : ∀ t, T ≤ |t| → Complex.exp (θ t * Complex.I) = 1 := fun t ht => by
    have h := hθd t
    rw [hM1 t ht] at h
    simpa using h.symm
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1
    (show Complex.exp ((θ T - θ (-T) : ℝ) * Complex.I) = 1 by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexp T (le_abs_self T),
        hexp (-T) (by rw [abs_neg]; exact le_abs_self T), div_one])
  have hm' : θ T - θ (-T) = 2 * Real.pi * m := by
    have := congrArg Complex.im hm
    simp at this
    linarith
  set ψ : ℝ → Fin d → ℝ := fun t => χ t • shiftEnd (-m) 0 with hψ
  set D : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t => diagonal fun k => Complex.exp (ψ t k * Complex.I)
    with hD
  have hDd : ∀ t, (D t).det = Complex.exp ((∑ k, ψ t k : ℝ) * Complex.I) := fun t => by
    rw [hD, det_diagonal, ← Complex.exp_sum]
    simp [Finset.sum_mul]
  have hD1 : ∀ t, T ≤ |t| → D t = 1 := fun t ht => by
    rw [hD]
    refine (congrArg diagonal (funext fun k => ?_)).trans diagonal_one
    rcases le_abs.1 ht with h | h
    · simp only [hψ, hχp t h, one_smul, shiftEnd, Pi.zero_apply]
      split_ifs
      · rw [show (((0 + 2 * Real.pi * ((-m : ℤ) : ℝ) : ℝ)) : ℂ) * Complex.I =
          (-m : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I _
      · simp
    · simp [hψ, hχm t (by linarith)]
  have hψs : ContDiff ℝ ∞ ψ := hχ.smul contDiff_const
  have hDs : ∀ i j, ContDiff ℝ ∞ fun t => D t i j := fun i j => by
    by_cases h : i = j
    · subst h
      simpa [hD] using ((Complex.ofRealCLM.contDiff.comp (contDiff_pi.1 hψs i)).mul
        contDiff_const).cexp
    · simp only [hD, Matrix.diagonal_apply_ne _ h]
      exact contDiff_const
  have hsum : ∀ t, ∑ k, ψ t k = χ t * ∑ k : Fin d, (if (k : ℕ) = 0 then (-2 * Real.pi * m) else 0) :=
    fun t => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [hψ, shiftEnd]
  obtain ⟨P, hP, hPd, hP0, hP1, hPo⟩ := exists_smooth_nullhomotopy (L := fun t => M t * D t)
    (T := T) (fun i j => by
      simp only [Matrix.mul_apply]
      exact ContDiff.sum fun l _ => (hMs i l).mul (hDs l j))
    (fun t => by rw [det_mul, hDd]; exact mul_ne_zero (hMd t) (Complex.exp_ne_zero _))
    (fun t ht => by simp [hM1 t ht, hD1 t ht])
    (θ := fun t => θ t + ∑ k, ψ t k)
    (hθ.add (continuous_finsetSum _ fun k _ => (contDiff_pi.1 hψs k).continuous))
    (fun t => by
      rw [det_mul, hDd, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      conv_lhs => rw [hθd t]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring)
    (by
      rw [hsum, hsum, hχm _ le_rfl, hχp _ le_rfl, zero_mul, add_zero, one_mul]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · -- in dimension zero the determinant is one
        have h0 : ∀ t, Complex.exp (θ t * Complex.I) = 1 := fun t => by
          simpa [Matrix.det_isEmpty] using (hθd t).symm
        have hc : (θ '' univ).Subsingleton := by
          refine (Set.countable_range fun n : ℤ => (n : ℝ) * (2 * Real.pi)).isTotallyDisconnected _
            ?_ (isPreconnected_univ.image _ hθ.continuousOn)
          rintro _ ⟨u, -, rfl⟩
          obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h0 u)
          exact ⟨n, by simpa using (congrArg Complex.im hn).symm⟩
        simpa using hc (mem_image_of_mem θ (mem_univ (-T))) (mem_image_of_mem θ (mem_univ T))
      · rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d) (fun k _ hk => if_neg fun h => hk (Fin.ext h))
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        linarith)
  refine ⟨m, fun a => ofMatrix (P a), contDiff_ofMatrix hP,
    fun a => ⟨isUnit_ofMatrix (hPd a), commute_ofMatrix _⟩, fun t => by simp [hP0],
    fun t => ?_, fun s t ht => by simp [hPo s t ht]⟩
  simp only [hP1, ofMatrix_mul, hM, ofMatrix_toMatrixC (hI t), hD, endRotation_eq_ofMatrix, hψ]

end FloerAnalysis.Orientation
