/-
The local degree of a differentiable map of `ℝ³` is the sign of its Jacobian determinant.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Degree
import Canon.Lemmas.TopManifold.InversionReverses
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# The degree read from the derivative

A composite of a map with itself has degree one, so transvections and positive diagonal maps
have degree one, and the reflections in the coordinate planes have degree minus one: the degree
of an invertible linear map is the sign of its determinant. Near a point where its derivative
is invertible, a map is homotopic to its linearisation by maps that send no other point to the
value there, so it has the same degree.

## Main results

* `Hyperbolic.carries_affine`: the degree of an affine isomorphism.
* `Hyperbolic.carries_of_hasFDerivAt`: the degree of a differentiable injective map.
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree Filter
open Matrix (toEuclideanCLM)

namespace Hyperbolic

/-- A composite of a homeomorphism with itself has degree one. -/
theorem carries_comp_self (h : E3 ≃ₜ E3) (u : E3) : Carries stdClass stdClass (h ∘ h) u := by
  obtain ⟨d, hd, hh⟩ := exists_mapDegree isOpen_univ isPreconnected_univ h.continuous.continuousOn
    h.injective.injOn
  have := carries_comp_degree (hh u trivial) (hh (h u) trivial)
  rwa [show d * d = 1 by rcases hd with rfl | rfl <;> rfl, one_smul] at this

/-- A translation has degree one. -/
theorem carries_add_left (v u : E3) : Carries stdClass stdClass (v + ·) u := by
  convert carries_comp_self (Homeomorph.addLeft ((1 / 2 : ℝ) • v)) u using 1
  funext x
  simp [← add_assoc, ← add_smul]
  norm_num

/-- A matrix of nonzero determinant as a homeomorphism of `ℝ³`. -/
def matrixHomeomorph (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.det ≠ 0) : E3 ≃ₜ E3 where
  toFun := toEuclideanCLM (𝕜 := ℝ) M
  invFun := toEuclideanCLM (𝕜 := ℝ) M⁻¹
  left_inv x := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM), map_one]
    rfl
  right_inv x := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM), map_one]
    rfl
  continuous_toFun := ContinuousLinearMap.continuous _
  continuous_invFun := ContinuousLinearMap.continuous _

/-- The matrix of the reflection of the coordinate `i`. -/
def reflectionMatrix (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun j => if j = i then -1 else 1

/-- The reflections of the coordinates have degree minus one. -/
theorem carries_reflectionMatrix (i : Fin 3) (u : E3) :
    Carries stdClass ((-1 : ℤ) • stdClass) (toEuclideanCLM (𝕜 := ℝ) (reflectionMatrix i)) u := by
  refine carries_of_semiconj_reflect
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 i)).toHomeomorph) (fun v => ?_) u
  ext j
  simp [reflectionMatrix, Matrix.mulVec_diagonal, DoubleModels.reflect, Function.update_apply,
    Equiv.piCongrLeft'_apply]
  rcases eq_or_ne j i with rfl | hj
  · simp
  · have : Equiv.swap 0 i j ≠ 0 := fun h => hj <| by
      rw [← Equiv.swap_apply_self 0 i j, h, Equiv.swap_apply_left]
    simp [hj, this]

/-- A product of matrices is the composite of the maps. -/
theorem coe_toEuclideanCLM_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ⇑(toEuclideanCLM (𝕜 := ℝ) (A * B)) =
      toEuclideanCLM (𝕜 := ℝ) A ∘ toEuclideanCLM (𝕜 := ℝ) B := by
  rw [map_mul]
  rfl

/-- **The degree of an invertible matrix** is the sign of its determinant. -/
theorem carries_toEuclideanCLM (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.det ≠ 0) (u : E3) :
    Carries stdClass ((SignType.sign M.det : ℤ) • stdClass) (toEuclideanCLM (𝕜 := ℝ) M) u := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (P := fun M => ∀ u, Carries stdClass ((SignType.sign M.det : ℤ) • stdClass)
      (toEuclideanCLM (𝕜 := ℝ) M) u) M hM (fun D hD u => ?_) (fun t u => ?_)
    (fun A B hA hB ihA ihB u => ?_) u
  ·
    rw [Matrix.det_diagonal] at hD
    have hmul : ∀ (A B : Matrix (Fin 3) (Fin 3) ℝ) (a b : ℤ),
        (∀ u, Carries stdClass (a • stdClass) (toEuclideanCLM (𝕜 := ℝ) A) u) →
        (∀ u, Carries stdClass (b • stdClass) (toEuclideanCLM (𝕜 := ℝ) B) u) →
        ∀ u, Carries stdClass ((b * a) • stdClass) (toEuclideanCLM (𝕜 := ℝ) (A * B)) u := by
      intro A B a b hA hB u
      rw [coe_toEuclideanCLM_mul]
      exact carries_comp_degree (hB u) (hA _)
    have hs : ∀ (s : Finset (Fin 3)) (u : E3), Carries stdClass
        (((-1 : ℤ) ^ s.card) • stdClass) (toEuclideanCLM (𝕜 := ℝ)
          (Matrix.diagonal fun j => if j ∈ s then (-1 : ℝ) else 1)) u := by
      intro s
      induction s using Finset.induction with
      | empty => intro u; simp [Carries.self]
      | insert i s hi ih =>
        intro u
        have h := hmul _ _ _ _ (carries_reflectionMatrix i) ih u
        rw [← pow_succ, reflectionMatrix, Matrix.diagonal_mul_diagonal] at h
        rw [Finset.card_insert_of_notMem hi]
        rw [show (fun j => if j ∈ insert i s then (-1 : ℝ) else 1) =
          fun j => (if j = i then -1 else 1) * if j ∈ s then -1 else 1 from funext fun j => by
            by_cases hj : j = i
            · subst hj; simp [hi]
            · simp [hj]]
        exact h
    have hroot : (Matrix.diagonal fun j => Real.sqrt |D j|).det ≠ 0 := by
      simp [Matrix.det_diagonal, Finset.prod_ne_zero_iff,
        Finset.prod_ne_zero_iff.1 hD]
    have habs : ∀ u, Carries stdClass ((1 : ℤ) • stdClass)
        (toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun j => |D j|)) u := fun u => by
      rw [one_smul]
      convert carries_comp_self (matrixHomeomorph _ hroot) u using 1
      rw [show (Matrix.diagonal fun j => |D j|) =
        (Matrix.diagonal fun j => Real.sqrt |D j|) * Matrix.diagonal fun j => Real.sqrt |D j| by
          simp [Matrix.diagonal_mul_diagonal, Real.mul_self_sqrt], coe_toEuclideanCLM_mul]
      rfl
    have key := hmul _ _ _ _ (hs (Finset.univ.filter fun j => D j < 0)) habs u
    rw [one_mul, Matrix.diagonal_mul_diagonal] at key
    rw [Matrix.det_diagonal]
    convert key using 3
    · rw [Fin.prod_univ_three, sign_mul, sign_mul]
      rw [Finset.card_filter, Fin.sum_univ_three]
      have h := fun j => Finset.prod_ne_zero_iff.1 hD j (Finset.mem_univ j)
      rcases lt_or_gt_of_ne (h 0) with h0 | h0 <;> rcases lt_or_gt_of_ne (h 1) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (h 2) with h2 | h2 <;>
          simp [h0, h1, h2, h0.not_gt, h1.not_gt, h2.not_gt, sign_neg, sign_pos]
    · congr 2
      funext j
      by_cases hj : D j < 0
      · simp [hj, abs_of_neg hj]
      · simp [hj, abs_of_nonneg (not_lt.1 hj)]
  ·
    obtain ⟨i, j, hij, c⟩ := t
    simp only [Matrix.TransvectionStruct.toMatrix_mk]
    rw [Matrix.det_transvection_of_ne _ _ hij, sign_one, SignType.coe_one, one_smul]
    have hd : (Matrix.transvection i j (c / 2)).det ≠ 0 := by
      simp [Matrix.det_transvection_of_ne _ _ hij]
    have e : Matrix.transvection i j (c / 2) * Matrix.transvection i j (c / 2) =
        Matrix.transvection i j c := by
      rw [Matrix.transvection_mul_transvection_same _ _ hij, add_halves]
    rw [← e, coe_toEuclideanCLM_mul]
    exact carries_comp_self (matrixHomeomorph _ hd) u
  ·
    rw [coe_toEuclideanCLM_mul, Matrix.det_mul, sign_mul, SignType.coe_mul, mul_comm]
    exact carries_comp_degree (ihB u) (ihA _)

/-- **The degree of an affine isomorphism.** -/
theorem carries_affine {L : E3 →L[ℝ] E3} (hL : L.det ≠ 0) (a b u : E3) :
    Carries stdClass ((SignType.sign L.det : ℤ) • stdClass) (fun x => b + L (x - a)) u := by
  set M := (toEuclideanCLM (𝕜 := ℝ)).symm L
  have hLM : toEuclideanCLM (𝕜 := ℝ) M = L := by simp [M]
  have hdet : M.det = L.det := by
    rw [← hLM, ContinuousLinearMap.det]
    exact (LinearMap.det_toLin _ _).symm
  have h := carries_comp_degree (carries_toEuclideanCLM M (hdet ▸ hL) u)
    (by rw [one_smul]; exact carries_add_left (b - L a) _ :
      Carries stdClass ((1 : ℤ) • stdClass) (b - L a + ·) _)
  rw [mul_one, hdet, hLM] at h
  exact h.congr (Eventually.of_forall fun x => by simp [map_sub]; abel)

/-- **The local degree of a differentiable map** at a point where its Jacobian determinant is not
zero is the sign of the determinant. -/
theorem carries_of_hasFDerivAt {U : Set E3} (hU : IsOpen U) {g : E3 → E3}
    (hc : ContinuousOn g U) (hi : InjOn g U) {u : E3} (hu : u ∈ U) {L : E3 →L[ℝ] E3}
    (hg : HasFDerivAt g L u) (hL : L.det ≠ 0) :
    Carries stdClass ((SignType.sign L.det : ℤ) • stdClass) g u := by
  set a : E3 → E3 := fun x => g u + L (x - u)
  have ha := carries_affine hL u (g u) u
  let e : E3 ≃L[ℝ] E3 := L.toContinuousLinearEquivOfDetNeZero hL
  have he : ∀ w, ‖w‖ ≤ ‖(e.symm : E3 →L[ℝ] E3)‖ * ‖L w‖ := fun w => by
    refine le_trans (le_of_eq ?_) ((e.symm : E3 →L[ℝ] E3).le_opNorm (L w))
    exact congrArg norm (e.symm_apply_apply w).symm
  set K := ‖(e.symm : E3 →L[ℝ] E3)‖
  obtain ⟨ε₁, hε₁, hd₁⟩ := Metric.eventually_nhds_iff.1
    (hg.isLittleO.def (show (0 : ℝ) < 1 / (2 * (K + 1)) by positivity))
  obtain ⟨ε₂, hε₂, hU₂⟩ := Metric.isOpen_iff.1 hU u hu
  set r := min ε₁ ε₂
  have hr : 0 < r := lt_min hε₁ hε₂
  let j : Metric.ball u r → E3 := Subtype.val
  have hj : IsOpenEmbedding j := Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  let p : Metric.ball u r := ⟨u, Metric.mem_ball_self hr⟩
  have hsub : Metric.ball u r ⊆ U := (Metric.ball_subset_ball (min_le_right _ _)).trans hU₂
  have hgc : Continuous (g ∘ j) := (hc.mono hsub).domRestrict
  have hgi : Function.Injective (g ∘ j) := (hi.mono hsub).injective
  have hac : Continuous (a ∘ j) := by unfold a j; fun_prop
  have hai : Function.Injective (a ∘ j) := fun x y h =>
    Subtype.ext (sub_left_injective (e.injective (add_left_cancel h)))
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ j hj p 3).2 (stdClass u)
  refine Carries.intro hj p hgc hgi α hα ?_
  let H : C(Metric.ball u r × unitInterval, E3) :=
    ⟨fun q => (1 - (q.2 : ℝ)) • (g ∘ j) q.1 + (q.2 : ℝ) • (a ∘ j) q.1,
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        (hgc.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_snd).smul (hac.comp continuous_fst))⟩
  refine (homologyAlong.map_eq_iff_of_homotopy _ (g ∘ j) (a ∘ j) hgc hgi hac hai
    (show (g ∘ j) p = (a ∘ j) p by simp [a, j, p]) H (fun q => by simp [H])
    (fun q => by simp [H]) (fun q hq t hH => ?_) α).2 (ha.map_eq hj hac hai α hα)
  have hqu : (q : E3) - u ≠ 0 := sub_ne_zero.2 fun h => hq (Subtype.ext h)
  have hrem := hd₁ (lt_of_lt_of_le (Metric.mem_ball.1 q.2) (min_le_left ε₁ ε₂))
  have hzero : L (q - u) + (1 - (t : ℝ)) • (g q - g u - L (q - u)) = 0 := by
    have h : (1 - (t : ℝ)) • g q + (t : ℝ) • (g u + L (q - u)) = g u := hH
    rw [← sub_eq_zero] at h
    refine Eq.trans ?_ h
    module
  have h1 : ‖L (q - u)‖ ≤ ‖g q - g u - L (q - u)‖ := by
    have h := congrArg norm (eq_neg_of_add_eq_zero_left hzero)
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 t.2.2)] at h
    exact h.trans_le
      ((mul_le_mul_of_nonneg_right (sub_le_self 1 t.2.1) (norm_nonneg _)).trans (one_mul _).le)
  have hK : 0 ≤ K := norm_nonneg _
  have h2 : 0 < ‖(q : E3) - u‖ := norm_pos_iff.2 hqu
  have h3 := (he (q - u)).trans (mul_le_mul_of_nonneg_left (h1.trans hrem) hK)
  rw [div_mul_eq_mul_div, one_mul, mul_div_assoc', le_div_iff₀ (by positivity)] at h3
  nlinarith

end Hyperbolic
