/-
No smooth almost complex structure of the Hopf field is an isometry of the cone metric.
-/
import Canon.Lemmas.InstantonFloer.HopfStructure
import Canon.Lemmas.InstantonFloer.ProductCobordism
import Mathlib.Analysis.Calculus.Taylor

/-!
# Isometric almost complex structures along the Hopf link

An almost complex structure on a cobordism of pairs is smooth, also along the surface, while the
metric has cone angle `π` there.  On the cylinder over the Hopf link of two great circles, with the
product of the line and the cone metric of `z₁ z₂`, the structure that belongs to the left-invariant
field `e₁` and is an isometry away from the surface is determined by the metric.  At the points
`(1 + s j) / √(1 + s²)` its entries are functions of `|s|` which are not three times differentiable
at `s = 0`.  So no smooth structure of this field is an isometry.

## Main results

* `ComplementaryLemmas.not_contDiff_sq_div`: the function `s² / (1 + s² + 4 |s|)` is not three times
  continuously differentiable.
* `ComplementaryLemmas.not_isOrthogonal_greatHopf`: no almost complex structure of the field `e₁` on the
  cylinder over the Hopf link is orthogonal for the cone metric.
-/

open scoped Quaternion ContDiff Topology
open Filter Matrix SingularInstanton

noncomputable section

namespace ComplementaryLemmas

/-- An isometry `A` of the quadratic form `diag(1, 1, p, r)` with `A² = -1` that carries the first
vector of the basis to a multiple of the second carries the third to a multiple of the last, by a
factor of square `p / r`. -/
theorem mul_sq_eq_of_isometry {A : Matrix (Fin 4) (Fin 4) ℝ} {p r : ℝ} (hp : p ≠ 0)
    (hA : A * A = -1) (hG : Aᵀ * diagonal ![1, 1, p, r] * A = diagonal ![1, 1, p, r])
    (h1 : A 1 0 ≠ 0) (h2 : A 2 0 = 0) (h3 : A 3 0 = 0) : r * A 3 2 ^ 2 = p := by
  have hS : Aᵀ * diagonal ![1, 1, p, r] = -(diagonal ![1, 1, p, r] * A) := by
    have h := congrArg (· * A) hG
    simp only [Matrix.mul_assoc, hA] at h
    rw [← h, mul_neg, Matrix.mul_one, mul_neg, neg_neg]
  have h22 := congrFun (congrFun hS 2) 2
  have h23 := congrFun (congrFun hS 2) 3
  have a0 := congrFun (congrFun hA 2) 0
  have a2 := congrFun (congrFun hA 2) 2
  simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply, h2, h3] at h22 h23 a0 a2
  have e21 : A 2 1 = 0 := a0.resolve_right h1
  have e22 : A 2 2 = 0 := by
    have h : p * A 2 2 = 0 := by linarith
    exact (mul_eq_zero.1 h).resolve_left hp
  rw [e21, e22] at a2
  linear_combination A 3 2 * h23 - p * a2

/-- The function `s² / (1 + s² + 4 |s|)` is not three times continuously differentiable. -/
theorem not_contDiff_sq_div {g : ℝ → ℝ} (hs : ∀ s ≠ 0, g s = s ^ 2 / (1 + s ^ 2 + 4 * |s|)) :
    ¬ContDiff ℝ 3 g := by
  intro hg
  have hT := taylor_isLittleO_univ (x₀ := 0) (n := 3) hg
  have key (c : ℝ) (hc : c ≠ 0) : Tendsto
      (fun s => (g (c * s) - taylorWithinEval g 3 Set.univ 0 (c * s)) / s ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => c * s) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => c * s) (𝓝 0) (𝓝 (c * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 := (hT.comp_tendsto h0).tendsto_div_nhds_zero.mul_const (c ^ 3)
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := ne_of_gt hs
    simp only [Function.comp_apply, sub_zero]
    field_simp
  have h0 : g 0 = 0 := by
    have h1 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      (hg.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℝ => s ^ 2 / (1 + s ^ 2 + 4 * |s|)) (𝓝[>] 0) (𝓝 0) := by
      have : ContinuousAt (fun s : ℝ => s ^ 2 / (1 + s ^ 2 + 4 * |s|)) 0 := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs'
    exact (hs s (ne_of_gt hs')).symm
  have hlim := (((key 2 two_ne_zero).sub ((key 1 one_ne_zero).const_mul 4)).sub
    ((key (-1) (by norm_num)).const_mul 4)).add (key (-2) (by norm_num))
  have hlim' : Tendsto (fun s : ℝ => 8 * (4 + 3 * s) / ((1 + 4 * s ^ 2 + 8 * s) *
      (1 + s ^ 2 + 4 * s))) (𝓝[>] 0) (𝓝 32) := by
    have : ContinuousAt (fun s : ℝ => 8 * (4 + 3 * s) / ((1 + 4 * s ^ 2 + 8 * s) *
        (1 + s ^ 2 + 4 * s))) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    norm_num at h
    exact h
  have := tendsto_nhds_unique hlim (hlim'.neg.congr' ?_)
  · norm_num at this
  filter_upwards [self_mem_nhdsWithin] with s hs'
  have hs0 : 0 < s := hs'
  have e1 := hs (2 * s) (by positivity)
  have e2 := hs (1 * s) (by positivity)
  have e3 := hs (-1 * s) (by simp [hs0.ne'])
  have e4 := hs (-2 * s) (by simp [hs0.ne'])
  rw [e1, e2, e3, e4]
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, h0, abs_mul, abs_of_pos hs0]
  simp
  field_simp
  ring

/-- The complex coordinates of the point `(1 + s j) / √(1 + s²)` of the sphere. -/
theorem coord_one_add_smul (s : ℝ) :
    coordOne (‖(1 + s • imUnit 1 : ℍ[ℝ])‖⁻¹ • (1 + s • imUnit 1)) = ((√(1 + s ^ 2))⁻¹ : ℝ) ∧
      coordTwo (‖(1 + s • imUnit 1 : ℍ[ℝ])‖⁻¹ • (1 + s • imUnit 1)) =
        ((√(1 + s ^ 2))⁻¹ * s : ℝ) := by
  have e : (imUnit 1).re = 0 ∧ (imUnit 1).imI = 0 ∧ (imUnit 1).imJ = 1 ∧ (imUnit 1).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hn : ‖(1 + s • imUnit 1 : ℍ[ℝ])‖ = √(1 + s ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    congr 1
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [e]
  rw [hn]
  constructor
  · apply Complex.ext <;> simp [coordOne, e]
  · apply Complex.ext <;> simp [coordTwo, e]

/-- The coefficients of the cone metric of `z₁ z₂` at the point `(1 + s j) / √(1 + s²)`. -/
theorem hopf_one_add_smul (s : ℝ) :
    hopfFn (‖(1 + s • imUnit 1 : ℍ[ℝ])‖⁻¹ • (1 + s • imUnit 1)) = ((1 + s ^ 2)⁻¹ * s : ℝ) ∧
      hopfP (‖(1 + s • imUnit 1 : ℍ[ℝ])‖⁻¹ • (1 + s • imUnit 1)) =
        4 * ((1 + s ^ 2)⁻¹ * |s|) + ((1 + s ^ 2)⁻¹ * (1 - s ^ 2)) ^ 2 ∧
      hopfQ (‖(1 + s • imUnit 1 : ℍ[ℝ])‖⁻¹ • (1 + s • imUnit 1)) = 0 ∧
      hopfR (‖(1 + s • imUnit 1 : ℍ[ℝ])‖⁻¹ • (1 + s • imUnit 1)) =
        4 * ((1 + s ^ 2)⁻¹ * |s|) + 1 := by
  obtain ⟨h1, h2⟩ := coord_one_add_smul s
  have hp : 0 < 1 + s ^ 2 := by positivity
  have hi : (√(1 + s ^ 2))⁻¹ ^ 2 = (1 + s ^ 2)⁻¹ := by rw [inv_pow, Real.sq_sqrt hp.le]
  have hF : hopfFn (‖(1 + s • imUnit 1 : ℍ[ℝ])‖⁻¹ • (1 + s • imUnit 1)) =
      ((1 + s ^ 2)⁻¹ * s : ℝ) := by
    rw [hopfFn, h1, h2, ← Complex.ofReal_mul, ← mul_assoc, ← sq, hi]
  have hA : hopfA (‖(1 + s • imUnit 1 : ℍ[ℝ])‖⁻¹ • (1 + s • imUnit 1)) =
      ((1 + s ^ 2)⁻¹ * (1 - s ^ 2) : ℝ) := by
    rw [hopfA, h1, h2, ← Complex.ofReal_pow, ← Complex.ofReal_pow, mul_pow, hi]
    push_cast
    ring
  have hB : hopfB (‖(1 + s • imUnit 1 : ℍ[ℝ])‖⁻¹ • (1 + s • imUnit 1)) = Complex.I := by
    rw [hopfB, h1, h2, ← Complex.ofReal_pow, ← Complex.ofReal_pow, mul_pow, hi,
      ← Complex.ofReal_add, show (1 + s ^ 2)⁻¹ + (1 + s ^ 2)⁻¹ * s ^ 2 = 1 by field_simp,
      Complex.ofReal_one, mul_one]
  have hK : hopfK (‖(1 + s • imUnit 1 : ℍ[ℝ])‖⁻¹ • (1 + s • imUnit 1)) =
      4 * ((1 + s ^ 2)⁻¹ * |s|) := by
    rw [hopfK, hF, Complex.norm_real, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hp.le),
      Real.norm_eq_abs]
  refine ⟨hF, ?_, ?_, ?_⟩
  · rw [hopfP, hK, hA, Complex.normSq_ofReal, ← sq]
  · rw [hopfQ, hA, hB, Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, add_zero]
  · rw [hopfR, hK, hB, Complex.normSq_I]

/-- **No smooth structure of the Hopf field is an isometry.**  On the cylinder over the Hopf link of
two great circles, with the cone metric of `z₁ z₂`, no almost complex structure that belongs to the
field `e₁` on the ends is orthogonal. -/
theorem not_isOrthogonal_greatHopf {M : Form} {a : AuxData greatHopf M}
    (ha : a.metric = coneMetric hopfFn) {J : TangentField greatHopf.link}
    (hJ : J.toFun = sphereField 0) (j : AlmostComplexStructure greatHopf.linkCylinder J J) :
    ¬j.IsOrthogonal a.productCobordism.metric := by
  intro hj
  let y : ℝ → ℍ[ℝ] := fun s => 1 + s • imUnit 1
  have hy (s : ℝ) : y s ≠ 0 := fun h => by
    have h1 := (coord_one_add_smul s).1
    have h2 : (1 + s • imUnit 1 : ℍ[ℝ]) = 0 := h
    rw [h2, smul_zero, map_zero, eq_comm, Complex.ofReal_eq_zero, inv_eq_zero,
      Real.sqrt_eq_zero'] at h1
    nlinarith [sq_nonneg s]
  have hf : ContDiff ℝ 3 fun s => j.toFun 0 (‖y s‖⁻¹ • y s) 3 2 := by
    rw [← contDiffOn_univ]
    have h : ContDiffOn ℝ 3 (fun p : ℝ × ℍ[ℝ] => j.toFun p.1 (‖p.2‖⁻¹ • p.2) 3 2) {p | p.2 ≠ 0} :=
      mod_cast contDiffOn_infty.1 (j.isAlmostComplex.contDiffOn 3 2) 3
    have hl : ContDiff ℝ 3 fun s : ℝ => ((0 : ℝ), y s) := contDiff_const.prodMk (by fun_prop)
    exact h.comp hl.contDiffOn fun s _ => hy s
  refine not_contDiff_sq_div (g := fun s =>
    (1 - j.toFun 0 (‖y s‖⁻¹ • y s) 3 2 ^ 2) * (1 + s ^ 2) / 4) (fun s hs => ?_) (by fun_prop)
  obtain ⟨hF, hP, hQ, hR⟩ := hopf_one_add_smul s
  have hx : ‖‖y s‖⁻¹ • y s‖ = 1 := norm_smul_inv_norm (hy s)
  set x := ‖y s‖⁻¹ • y s with hxy
  have hF0 : hopfFn x ≠ 0 := by
    rw [hF, Complex.ofReal_ne_zero]
    positivity
  have hS : ((0 : ℝ), x) ∉ greatHopf.linkCylinder := fun h =>
    hF0 ((exists_eq_greatHopf_link_iff hx).1 h)
  have hK : hopfK x ≠ 0 := by simp [hopfK, hF0]
  have hG : a.productCobordism.metric 0 x =
      diagonal ![1, 1, hopfP x / hopfK x, hopfR x / hopfK x] := by
    show productGram (a.metric x) = _
    rw [ha, coneMetric_hopfFn_apply x hF0, hQ, zero_div]
    ext μ ν
    fin_cases μ <;> fin_cases ν <;> rfl
  obtain ⟨r, hr, hv⟩ := j.field₁ x hx
  have h1 := hv 0
  have h2 := hv 1
  have h3 := hv 2
  simp [hJ, sphereField, frameField, hx] at h1 h2 h3
  have hj' := hj 0 x hx hS
  rw [hG] at hj'
  have hP0 : 0 < hopfP x := by
    rw [hP]
    positivity
  have key := mul_sq_eq_of_isometry (div_ne_zero hP0.ne' hK) (j.isAlmostComplex.mul_self 0 x hx)
    hj' (h1.trans_ne hr.ne') h2 h3
  rw [div_mul_eq_mul_div, div_left_inj' hK, hP, hR] at key
  have hp : 0 < 1 + s ^ 2 := by positivity
  rw [eq_div_iff (by positivity)]
  field_simp at key ⊢
  linear_combination -key

end ComplementaryLemmas
