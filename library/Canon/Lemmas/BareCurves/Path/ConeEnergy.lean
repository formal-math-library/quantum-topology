/-
Energy bounds for two-forms near the form of the cone.
-/
import Canon.Lemmas.BareCurves.ConifoldPath

/-!
# Energy near the form of the cone

Off the zero section of the resolved conifold, the form of the cone bounds the energy of complex
curves, and so does each two-form that is near it.  We also show that sums and bounded multiples of
conical forms are conical.

## Main results

* `BareCurves.sq_norm_le_coneForm`, `BareCurves.sq_norm_le_standardForm`: the energy bounds of the
  form of the cone, and of its sum with the area form of the line.
* `BareCurves.energy_of_abs_sub_le`: the energy bounds of forms near an invariant one.
* `BareCurves.IsConicalOn.add`, `BareCurves.IsConicalOn.smul`, `BareCurves.isConicalOn_coneForm`.
-/

open ConifoldTransition Manifold Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (areaForm_apply coneForm coneForm_apply standardForm
  standardForm_isAsymptotic standardForm_isKahlerForm)
open scoped ContDiff

noncomputable section

namespace BareCurves

section Tangent

variable {x v : Coord}

/-- The form of the cone on a complex line. -/
theorem coneForm_complexStructure (x v : Coord) :
    coneForm ![v, complexStructure x v] = level v := by
  rw [coneForm_apply]
  simp [level, complexStructure, Complex.normSq_apply]

/-- The form of the cone is invariant under the complex structure. -/
theorem coneForm_map_complexStructure (x u v : Coord) :
    coneForm ![complexStructure x u, complexStructure x v] = coneForm ![u, v] := by
  simp only [coneForm_apply, complexStructure, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    Complex.I_mul_re, Complex.I_mul_im]
  ring

/-- Pauli matrices multiply lengths by those of their vectors. -/
private theorem normSq_add_normSq (n : Fin 3 → ℝ) (a b : ℂ) :
    Complex.normSq (n 2 * a + (n 0 - n 1 * Complex.I) * b) +
      Complex.normSq ((n 0 + n 1 * Complex.I) * a - n 2 * b) =
        n ⬝ᵥ n * (Complex.normSq a + Complex.normSq b) := by
  simp only [Complex.normSq_apply, dotProduct, Fin.sum_univ_three]
  simp
  ring

/-- The first component of a tangent vector is bounded by its matrix. -/
theorem dotProduct_mul_level_le (hv : v ∈ resolvedConifoldTangent x) :
    v.1 ⬝ᵥ v.1 * level x ≤ 4 * level v := by
  obtain ⟨⟨h1, -⟩, -, h2⟩ := hv
  have h3 (a b : ℂ) : Complex.normSq (a - b) ≤ 2 * (Complex.normSq a + Complex.normSq b) := by
    have h := Complex.normSq_nonneg (a + b)
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im] at h ⊢
    linarith
  have key (j : Fin 2) : v.1 ⬝ᵥ v.1 * (Complex.normSq (x.2 0 j) + Complex.normSq (x.2 1 j)) ≤
      4 * (Complex.normSq (v.2 0 j) + Complex.normSq (v.2 1 j)) := by
    have h4 := congrFun (congrFun h2 0) j
    have h5 := congrFun (congrFun h2 1) j
    simp only [lineProjection, lineProjectionDeriv, Matrix.add_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul] at h4 h5
    have h6 : v.1 2 * x.2 0 j + (v.1 0 - v.1 1 * Complex.I) * x.2 1 j =
        v.2 0 j - (x.1 2 * v.2 0 j + (x.1 0 - x.1 1 * Complex.I) * v.2 1 j) := by
      linear_combination 2 * h4
    have h7 : (v.1 0 + v.1 1 * Complex.I) * x.2 0 j - v.1 2 * x.2 1 j =
        v.2 1 j - ((x.1 0 + x.1 1 * Complex.I) * v.2 0 j - x.1 2 * v.2 1 j) := by
      linear_combination 2 * h5
    rw [← normSq_add_normSq, h6, h7]
    have h8 := normSq_add_normSq x.1 (v.2 0 j) (v.2 1 j)
    rw [h1, one_mul] at h8
    linarith [h3 (v.2 0 j) (x.1 2 * v.2 0 j + (x.1 0 - x.1 1 * Complex.I) * v.2 1 j),
      h3 (v.2 1 j) ((x.1 0 + x.1 1 * Complex.I) * v.2 0 j - x.1 2 * v.2 1 j)]
  simp only [level, Fin.sum_univ_two]
  linarith [key 0, key 1]

/-- The norm of the first component. -/
private theorem sq_norm_fst_le (v : Coord) : ‖v.1‖ ^ 2 ≤ v.1 ⬝ᵥ v.1 := by
  have h0 : 0 ≤ v.1 ⬝ᵥ v.1 := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine (Real.le_sqrt (norm_nonneg _) h0).1 ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    fun i => Real.le_sqrt_of_sq_le ?_)
  rw [Real.norm_eq_abs, sq_abs, sq]
  exact Finset.single_le_sum (f := fun i => v.1 i * v.1 i) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- **The form of the cone bounds the energy** of complex curves off the zero section. -/
theorem sq_norm_le_coneForm {r : ℝ} (hr : 0 < r) (hx : r ≤ level x)
    (hv : v ∈ resolvedConifoldTangent x) :
    ‖v‖ ^ 2 ≤ max 2 (4 / r) * coneForm ![v, complexStructure x v] := by
  have h0 := level_nonneg v
  rw [coneForm_complexStructure]
  rcases max_choice ‖v.1‖ ‖v.2‖ with h | h <;> rw [Prod.norm_def, h]
  · refine (sq_norm_fst_le v).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) h0))
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    exact (mul_le_mul_of_nonneg_left hx (Finset.sum_nonneg fun i _ => mul_self_nonneg _)).trans
      (dotProduct_mul_level_le hv)
  · exact (StatementNotions.CurveArea.norm_snd_sq_le v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)

/-- The form of the cone with the area form of the line bounds the energy of complex curves. -/
theorem sq_norm_le_standardForm {c : ℝ} (hc : 0 < c) (hv : v ∈ resolvedConifoldTangent x) :
    ‖v‖ ^ 2 ≤ max 2 (1 / c) * standardForm c x ![v, complexStructure x v] := by
  have h0 := level_nonneg v
  have h1 : 0 ≤ v.1 ⬝ᵥ v.1 := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h2 : standardForm c x ![v, complexStructure x v] = level v + c * (v.1 ⬝ᵥ v.1) := by
    rw [← coneForm_complexStructure x v]
    have h3 := hv.1.1
    have h4 := hv.2.1
    simp only [dotProduct, Fin.sum_univ_three] at h3 h4
    simp only [standardForm, ContinuousAlternatingMap.add_apply, add_right_inj,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, areaForm_apply, complexStructure,
      cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
    linear_combination c * (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2) * h3 -
      c * (x.1 0 * v.1 0 + x.1 1 * v.1 1 + x.1 2 * v.1 2) * h4
  rw [h2]
  rcases max_choice ‖v.1‖ ‖v.2‖ with h | h <;> rw [Prod.norm_def, h]
  · refine (sq_norm_fst_le v).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)))
    rw [one_div, mul_add, inv_mul_cancel_left₀ hc.ne']
    exact le_add_of_nonneg_left (by positivity)
  · refine (StatementNotions.CurveArea.norm_snd_sq_le v).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    linarith [mul_nonneg hc.le h1]

end Tangent

section Linear

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {f g : E [⋀^Fin 2]→L[ℝ] ℝ} {A : E →L[ℝ] E} {D : E →L[ℝ] V} {b C : ℝ}

/-- **Forms near an invariant form** bound the energy. -/
theorem energy_of_abs_sub_le (hA : ∀ v, A (A v) = -v) (hf : ∀ v w, f ![A v, A w] = f ![v, w])
    (hb : 0 ≤ b) (hC : 0 ≤ C) (hbC : b * C ≤ 1 / 2) (hD : ∀ v, ‖D v‖ ^ 2 ≤ C * f ![v, A v])
    (h0 : ∀ v, 0 ≤ f ![v, A v]) (hg : ∀ v w, |g ![v, w] - f ![v, w]| ≤ b * (‖D v‖ * ‖D w‖)) :
    (∀ v, f ![v, A v] ≤ 2 * g ![v, A v]) ∧
      (∀ v w, |g ![v, w]| ≤ 3 * √(g ![v, A v]) * √(g ![w, A w])) ∧
      ∀ v, ‖D v‖ ^ 2 ≤ 2 * C * g ![v, A v] := by
  have h1 (v w : E) : ‖D v‖ * ‖D w‖ ≤ C * (√(f ![v, A v]) * √(f ![w, A w])) := by
    have h2 (v : E) : ‖D v‖ ≤ √C * √(f ![v, A v]) := by
      rw [← Real.sqrt_mul hC]
      exact Real.le_sqrt_of_sq_le (hD v)
    refine (mul_le_mul (h2 v) (h2 w) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hC]
  have h2 (v w : E) : |g ![v, w] - f ![v, w]| ≤ 1 / 2 * (√(f ![v, A v]) * √(f ![w, A w])) := by
    refine (hg v w).trans ((mul_le_mul_of_nonneg_left (h1 v w) hb).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbC (by positivity)
  have h3 (v : E) : f ![v, A v] ≤ 2 * g ![v, A v] := by
    have h4 := (abs_le.1 (h2 v (A v))).1
    rw [hf, Real.mul_self_sqrt (h0 v)] at h4
    linarith
  refine ⟨h3, fun v w => ?_, fun v => (hD v).trans ?_⟩
  · have h4 := abs_apply_two_le_of_invariant hA hf h0 v w
    have h5 : |g ![v, w]| ≤ 3 / 2 * (√(f ![v, A v]) * √(f ![w, A w])) := by
      have h6 := abs_add_le (f ![v, w]) (g ![v, w] - f ![v, w])
      rw [add_sub_cancel] at h6
      linarith [h2 v w]
    have h6 (v : E) : √(f ![v, A v]) ≤ √2 * √(g ![v, A v]) := by
      rw [← Real.sqrt_mul two_pos.le]
      exact Real.sqrt_le_sqrt (h3 v)
    refine h5.trans ((mul_le_mul_of_nonneg_left (mul_le_mul (h6 v) (h6 w) (Real.sqrt_nonneg _)
      (by positivity)) (by norm_num)).trans_eq ?_)
    rw [mul_mul_mul_comm, Real.mul_self_sqrt two_pos.le]
    ring
  · rw [mul_comm 2 C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h3 v) hC

end Linear

section Conical

variable {η η' : ℝ → Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} {S : Set ℝ}

/-- Conical forms are conical for fewer times. -/
theorem IsConicalOn.mono {S' : Set ℝ} (h : IsConicalOn η S) (hS : S' ⊆ S) : IsConicalOn η S' := by
  obtain ⟨r, hr, B, R, hR, h⟩ := h
  exact ⟨r, hr, B, R, hR, fun s hs => h s (hS hs)⟩

/-- Sums of conical forms are conical. -/
theorem IsConicalOn.add (h : IsConicalOn η S) (h' : IsConicalOn η' S) :
    IsConicalOn (fun s => η s + η' s) S := by
  obtain ⟨r, hr, B, R, hR, h⟩ := h
  obtain ⟨r', hr', B', R', -, h'⟩ := h'
  refine ⟨min r r', lt_min hr hr', B + B', max R R', hR.trans_le (le_max_left _ _),
    fun s hs x hx hxR W hW => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h s hs x hx ((le_max_left _ _).trans hxR) W
    (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)) hW)
  obtain ⟨h1', h2', h3', h4'⟩ := h' s hs x hx ((le_max_right _ _).trans hxR) W
    (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)) hW)
  have h5 : endForm (η s + η' s) = endForm (η s) + endForm (η' s) := rfl
  have h6 := h1.differentiableAt (by simp)
  have h6' := h1'.differentiableAt (by simp)
  rw [h5, extDeriv_add h6 h6', fderiv_add h6 h6', h2, h2', add_zero]
  exact ⟨h1.add h1', rfl, (norm_add_le _ _).trans (add_le_add h3 h3'),
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_add_le _ _) (norm_nonneg _)).trans
      ((add_mul _ _ _).trans_le (add_le_add h4 h4'))⟩

/-- Bounded multiples of conical forms are conical. -/
theorem IsConicalOn.smul (h : IsConicalOn η S) {c : ℝ → ℝ} {M : ℝ} (hc : ∀ s ∈ S, |c s| ≤ M) :
    IsConicalOn (fun s => c s • η s) S := by
  obtain ⟨r, hr, B, R, hR, h⟩ := h
  refine ⟨r, hr, M * B, R, hR, fun s hs x hx hxR W hW => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h s hs x hx hxR W hW
  have h5 : endForm (c s • η s) = c s • endForm (η s) := rfl
  have hM := (abs_nonneg _).trans (hc s hs)
  rw [h5, _root_.extDeriv_smul, fderiv_const_smul (h1.differentiableAt (by simp)), h2, smul_zero]
  refine ⟨h1.const_smul (c s), rfl, ?_, ?_⟩
  · rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul (hc s hs) h3 (norm_nonneg _) hM
  · refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_smul_le _ _)
      (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (hc s hs) h4 (by positivity) hM

/-- The form of the cone is conical. -/
theorem isConicalOn_coneForm (S : Set ℝ) : IsConicalOn (fun _ _ => coneForm) S := by
  have h (c : ℝ) (hc : 0 < c) := isConicalOn_const (standardForm_isKahlerForm c hc)
    (standardForm_isAsymptotic c) S
  convert ((h 1 one_pos).smul (c := fun _ => 2) fun _ _ => le_rfl).add
    ((h 2 two_pos).smul (c := fun _ => -1) fun _ _ => le_rfl) using 3 with s x
  simp only [Pi.add_apply, Pi.smul_apply, standardForm]
  module

end Conical

end BareCurves
