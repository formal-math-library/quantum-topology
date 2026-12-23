/-
Paths of invertible linear maps with prescribed values on one vector.
-/
import Canon.Lemmas.Matrix.DetPosConnected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Frames along a path of vectors

A path of nonzero vectors in a finite-dimensional space is the image of a fixed vector under a path
of invertible linear maps, and the maps at the two ends can be prescribed when their determinants
have the same sign.

## Main results

* `EulerVect.exists_framePath`
-/

open Set Module

namespace EulerVect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A path of nonzero vectors is the image of a vector under a path of invertible linear maps,
which may start at any map with the right value. -/
theorem exists_framePath_start {f : ℝ → E} (hf : ContinuousOn f (Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) {e : E} {A : E →L[ℝ] E} (hA : A.det ≠ 0)
    (hAe : A e = f 0) :
    ∃ h : ℝ → E →L[ℝ] E, Continuous h ∧ h 0 = A ∧ (∀ t, 0 < A.det * (h t).det) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, h t e = f t := by
  -- the path, made constant outside the interval
  set c : ℝ → ℝ := fun t => max 0 (min 1 t) with hc
  have hcm : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcc : Continuous c := by fun_prop
  have hF : Continuous fun t => f (c t) := hf.comp_continuous hcc hcm
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hf.norm
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) ‖f t₀‖ (norm_pos_iff.2 (h0 t₀ ht₀))
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  set s : ℝ := 1 / ((N : ℝ) + 1) with hs
  have hs0 : 0 < s := by positivity
  -- the maps on the first `k` of the short intervals
  have key : ∀ k : ℕ, ∃ h : ℝ → E →L[ℝ] E, Continuous h ∧ h 0 = A ∧
      (∀ t, 0 < A.det * (h t).det) ∧ ∀ t, h t e = f (c (min t (k * s))) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => A, continuous_const, rfl, fun _ => mul_self_pos.2 hA, fun t => ?_⟩
      rw [hAe]
      congr 1
      simp [hc]
    | succ k ih =>
      obtain ⟨h, hcont, hstart, hdet, hval⟩ := ih
      have hk0 : 0 ≤ (k : ℝ) * s := by positivity
      have hk1 : ((k + 1 : ℕ) : ℝ) * s = k * s + s := by push_cast; ring
      rw [hk1]
      generalize (k : ℝ) * s = K at hk0 hval
      have ha0 : ‖f (c K)‖ ≠ 0 := norm_ne_zero_iff.2 (h0 _ (hcm _))
      obtain ⟨φ, hφ, hφa⟩ := exists_dual_vector ℝ (f (c K)) ha0
      set w : ℝ → E := fun t => f (c (max K (min t (K + s)))) - f (c K) with hw
      have hwc : Continuous w := (hF.comp (by fun_prop)).sub continuous_const
      have hws : ∀ t, ‖w t‖ < ‖f (c K)‖ := fun t => by
        refine lt_of_lt_of_le ?_ (hmin (hcm K))
        rw [hw, ← dist_eq_norm]
        refine hunif _ (hcm _) _ (hcm _) (lt_of_le_of_lt ?_ hN)
        rw [Real.dist_eq]
        have h1 : K ≤ max K (min t (K + s)) := le_max_left _ _
        have h2 : max K (min t (K + s)) ≤ K + s := max_le (by linarith) (min_le_right _ _)
        generalize max K (min t (K + s)) = x at h1 h2
        have h3 : c K ≤ c x := by simp only [hc]; gcongr
        have h4 : c x ≤ c K + s := by
          simp only [hc]
          rw [← max_add_add_right, ← min_add_add_right]
          exact max_le_max (by linarith) (min_le_min (by linarith) h2)
        rw [abs_le]
        constructor <;> linarith
      have hT : ∀ t, 0 < (ContinuousLinearMap.id ℝ E +
          (‖f (c K)‖⁻¹ • φ).smulRight (w t)).det := fun t => by
        have h1 : (ContinuousLinearMap.id ℝ E + (‖f (c K)‖⁻¹ • φ).smulRight (w t)).det =
            1 + ‖f (c K)‖⁻¹ * φ (w t) := by
          refine Eq.trans ?_ (LinearMap.transvection.det (‖f (c K)‖⁻¹ • φ).toLinearMap (w t))
          exact congrArg LinearMap.det (LinearMap.ext fun x => by
            simp [LinearMap.transvection.apply])
        have h2 : |φ (w t)| < ‖f (c K)‖ := by
          refine lt_of_le_of_lt ?_ (hws t)
          simpa [hφ] using φ.le_opNorm (w t)
        have h3 : 0 < ‖f (c K)‖ := norm_pos_iff.2 (h0 _ (hcm _))
        rw [h1, ← mul_pos_iff_of_pos_left h3, mul_add, mul_inv_cancel_left₀ h3.ne', mul_one]
        linarith [(abs_lt.1 h2).1]
      refine ⟨fun t => (ContinuousLinearMap.id ℝ E +
        (‖f (c K)‖⁻¹ • φ).smulRight (w t)).comp (h t), ?_, ?_, fun t => ?_, fun t => ?_⟩
      · exact (continuous_const.add (((ContinuousLinearMap.smulRightL ℝ E E
          (‖f (c K)‖⁻¹ • φ)).continuous.comp hwc))).clm_comp hcont
      · have : w 0 = 0 := by
          rw [hw]
          simp only
          rw [min_eq_left (by linarith), max_eq_left hk0, sub_self]
        ext x
        simp [this, hstart]
      · have h1 : ((ContinuousLinearMap.id ℝ E +
            (‖f (c K)‖⁻¹ • φ).smulRight (w t)).comp (h t)).det =
            (ContinuousLinearMap.id ℝ E + (‖f (c K)‖⁻¹ • φ).smulRight (w t)).det * (h t).det :=
          LinearMap.det_comp _ _
        rw [h1, mul_left_comm]
        exact mul_pos (hT t) (hdet t)
      · show h t e + (‖f (c K)‖⁻¹ • φ (h t e)) • w t = _
        rw [hval]
        rcases le_total t K with ht | ht
        · have : w t = 0 := by
            rw [hw]
            simp only
            rw [min_eq_left (by linarith), max_eq_left ht, sub_self]
          rw [this, smul_zero, add_zero, min_eq_left ht, min_eq_left (by linarith)]
        · rw [min_eq_right ht, hφa, hw]
          simp only
          rw [max_eq_right (le_min ht (by linarith))]
          simp [inv_mul_cancel₀ ha0]
  obtain ⟨h, hcont, hstart, hdet, hval⟩ := key (N + 1)
  refine ⟨h, hcont, hstart, hdet, fun t ht => ?_⟩
  rw [hval]
  congr 1
  have : ((N + 1 : ℕ) : ℝ) * s = 1 := by
    rw [hs]
    push_cast
    field_simp
  rw [this, hc]
  simp [ht.1, ht.2]

/-- A linear map of positive determinant which fixes a vector is joined to the identity by
invertible maps fixing the vector. -/
theorem exists_stabiliserPath {e : E} (he : e ≠ 0) {C : E →L[ℝ] E} (hC : 0 < C.det)
    (hCe : C e = e) :
    ∃ c : ℝ → E →L[ℝ] E, Continuous c ∧ c 0 = ContinuousLinearMap.id ℝ E ∧ c 1 = C ∧
      (∀ t, 0 < (c t).det) ∧ ∀ t, c t e = e := by
  classical
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl (ℝ ∙ e)
  let b : Basis (Unit ⊕ Fin (finrank ℝ V)) ℝ E :=
    (((Basis.singleton Unit ℝ).map (LinearEquiv.toSpanNonzeroSingleton ℝ E e he)).prod
      (finBasis ℝ V)).map (Submodule.prodEquivOfIsCompl _ _ hV)
  have hb : b (Sum.inl ()) = e := by simp [b]
  set M := LinearMap.toMatrix b b C.toLinearMap with hM
  have hcol : ∀ i, M i (Sum.inl ()) = if i = Sum.inl () then 1 else 0 := fun i => by
    rw [hM, LinearMap.toMatrix_apply, hb]
    show b.repr (C e) i = _
    rw [hCe, ← hb, Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  have hblock : ∀ (B : Matrix Unit (Fin (finrank ℝ V)) ℝ)
      (D : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ),
      (Matrix.fromBlocks 1 B 0 D).det = D.det := fun B D => by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hMb : M = Matrix.fromBlocks 1 M.toBlocks₁₂ 0 M.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
    congr 1
    · ext i j
      simp [Matrix.toBlocks₁₁, hcol]
    · ext i j
      simp [Matrix.toBlocks₂₁, hcol]
  have hD : M.toBlocks₂₂ ∈ Matrix.DetPos _ := by
    show 0 < M.toBlocks₂₂.det
    rw [← hblock M.toBlocks₁₂, ← hMb, hM, LinearMap.det_toMatrix]
    exact hC
  have hj := (Matrix.joinedIn_detPos_one hD).symm
  let Φ : Matrix _ _ ℝ →ₗ[ℝ] E →L[ℝ] E :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ (Matrix.toLin b b).toLinearMap
  refine ⟨fun t => Φ (Matrix.fromBlocks 1 (t • M.toBlocks₁₂) 0 (hj.somePath.extend t)),
    Φ.continuous_of_finiteDimensional.comp (by fun_prop), ?_, ?_, fun t => ?_, fun t => ?_⟩
  · show Φ _ = _
    rw [Path.extend_zero, zero_smul, Matrix.fromBlocks_one]
    ext x
    simp [Φ]
  · show Φ _ = _
    rw [Path.extend_one, one_smul, ← hMb]
    ext x
    simp [Φ, hM]
  · have h1 : (Φ (Matrix.fromBlocks 1 (t • M.toBlocks₁₂) 0 (hj.somePath.extend t))).det =
        (hj.somePath.extend t).det := by
      rw [← hblock (t • M.toBlocks₁₂)]
      exact LinearMap.det_toLin b _
    rw [h1]
    exact hj.somePath_mem _
  · show Matrix.toLin b b _ e = e
    rw [← hb, Matrix.toLin_self]
    simp

/-- **Frames along a path of vectors.**  A path of nonzero vectors is the image of a vector under a
path of invertible linear maps with given ends, when the determinants of the ends have the same
sign. -/
theorem exists_framePath {f : ℝ → E} (hf : ContinuousOn f (Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) {e : E} {A B : E →L[ℝ] E} (hAe : A e = f 0)
    (hBe : B e = f 1) (hAB : 0 < A.det * B.det) :
    ∃ g : ℝ → E →L[ℝ] E, Continuous g ∧ g 0 = A ∧ g 1 = B ∧ (∀ t, (g t).det ≠ 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g t e = f t := by
  have hA : A.det ≠ 0 := left_ne_zero_of_mul hAB.ne'
  obtain ⟨h, hh, hh0, hdet, hval⟩ := exists_framePath_start hf h0 hA hAe
  have h1 := hdet 1
  let L := (h 1).toContinuousLinearEquivOfDetNeZero (right_ne_zero_of_mul h1.ne')
  have hL : ∀ x, L x = h 1 x := fun x => rfl
  have he : e ≠ 0 := by
    rintro rfl
    exact h0 0 (left_mem_Icc.2 zero_le_one) (by rw [← hAe, map_zero])
  set C : E →L[ℝ] E := (L.symm : E →L[ℝ] E).comp B with hC
  have hLC : (h 1).comp C = B := by
    ext x
    show h 1 (L.symm (B x)) = B x
    rw [← hL, L.apply_symm_apply]
  have hCdet : 0 < C.det := by
    have h2 : B.det = (h 1).det * C.det := by
      rw [← hLC]
      exact LinearMap.det_comp _ _
    rw [h2, ← mul_assoc] at hAB
    exact (pos_iff_pos_of_mul_pos hAB).1 h1
  obtain ⟨c, hc, hc0, hc1, hcdet, hce⟩ := exists_stabiliserPath he hCdet (by
    show L.symm (B e) = e
    rw [hBe, L.symm_apply_eq, hL, hval 1 (right_mem_Icc.2 zero_le_one)])
  refine ⟨fun t => (h t).comp (c t), hh.clm_comp hc, ?_, ?_, fun t => ?_, fun t ht => ?_⟩
  · show (h 0).comp (c 0) = A
    rw [hh0, hc0, ContinuousLinearMap.comp_id]
  · show (h 1).comp (c 1) = B
    rw [hc1, hLC]
  · have h2 : ((h t).comp (c t)).det = (h t).det * (c t).det := LinearMap.det_comp _ _
    rw [h2]
    exact mul_ne_zero (right_ne_zero_of_mul (hdet t).ne') (hcdet t).ne'
  · show h t (c t e) = f t
    rw [hce, hval t ht]

end EulerVect
