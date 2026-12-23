import Canon.Geometry.Hyperbolic.Lobachevsky
import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric

noncomputable section

open scoped OnePoint Real
open UpperHalfSpace

namespace LobachevskySanity

section Lobachevsky

open Real

/-- `Λ(0) = 0`. -/
theorem lob_zero : lobachevsky 0 = 0 := by
  simp only [lobachevsky, intervalIntegral.integral_same, neg_zero]

/-- `Λ` is odd. -/
theorem lob_neg (θ : ℝ) : lobachevsky (-θ) = -lobachevsky θ := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := -θ) (fun x => log |2 * sin x|)
  simp only [sin_neg, mul_neg, abs_neg, neg_neg, neg_zero] at h
  rw [lobachevsky, lobachevsky, h, intervalIntegral.integral_symm]

/-- `Λ(π/2) = 0`, from `∫_0^{π/2} log sin x dx = -(π/2) log 2`. -/
theorem lob_pi_div_two : lobachevsky (π / 2) = 0 := by
  have h : ∫ x in (0 : ℝ)..π / 2, log |2 * sin x| =
      ∫ x in (0 : ℝ)..π / 2, (log 2 + log (sin x)) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le (by positivity)] at hx
    have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
    rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * sin x), log_mul two_ne_zero hs.ne']
  have hls : IntervalIntegrable (fun x => log (sin x)) MeasureTheory.volume 0 (π / 2) :=
    intervalIntegrable_log_sin
  rw [lobachevsky, h, intervalIntegral.integral_add intervalIntegrable_const hls,
    intervalIntegral.integral_const, integral_log_sin_zero_pi_div_two, smul_eq_mul]
  ring

/-- Degenerate case: `f(α, 0) = 0`. The `j = 0` term of Habiro's sum is `1`, and its log is `0`. -/
theorem borromeanTermExponent_zero (α : ℝ) : borromeanTermExponent α 0 = 0 := by
  simp [borromeanTermExponent, lob_zero]

/-- Test (concrete value): `f(π/4, π/4) = (2/3) Λ(π/4)`, from `Λ(π/2) = Λ(0) = 0`. -/
theorem borromeanTermExponent_pi_div_four :
    borromeanTermExponent (π / 4) (π / 4) = 2 / 3 * lobachevsky (π / 4) := by
  rw [borromeanTermExponent, sub_self, show π / 4 + π / 4 = π / 2 by ring,
    show 2 * (π / 4) = π / 2 by ring, lob_pi_div_two, lob_zero]
  ring

/-- Degenerate case: the empty product `g_i(0) = 1` (the `j = 0` term of the sum is `1`). -/
theorem figureEightTermBound_zero (r i : ℕ) : figureEightTermBound r i 0 = 1 := by
  rw [figureEightTermBound, Finset.Icc_eq_empty (by norm_num), Finset.prod_empty]

/-- Characterisation: `g_i(i) = 0` for `i ≥ 1` (the factor `k = i` is `sin 0`), so the sum stops
at `j = i - 1`. -/
theorem figureEightTermBound_self (r i : ℕ) (hi : 1 ≤ i) : figureEightTermBound r i i = 0 := by
  rw [figureEightTermBound]
  exact Finset.prod_eq_zero (i := i) (Finset.mem_Icc.2 ⟨hi, le_rfl⟩) (by simp)

/-- Test (sign): `g_2(1) = 4 sin (π/6) sin (π/2) = 2` at `r = 12`, whereas the product of the
factors `t^{m/2} - t^{-m/2}` is `-2`. -/
theorem figureEightTermBound_twelve_two_one : figureEightTermBound 12 2 1 = 2 := by
  have h1 : 2 * π * (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / ((12 : ℕ) : ℝ) = π / 6 := by
    push_cast; ring
  have h2 : 2 * π * (((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / ((12 : ℕ) : ℝ) = π / 2 := by
    push_cast; ring
  rw [figureEightTermBound, Finset.Icc_self, Finset.prod_singleton, h1, h2, sin_pi_div_six,
    sin_pi_div_two]
  norm_num

/-- `g(0; 0, …, 0) = 4Λ(0) + 3Λ(0) - Λ(0) = 0`. -/
theorem quantumSixjExponent_zero : quantumSixjExponent 0 0 0 = 0 := by
  simp [quantumSixjExponent, lob_zero]

/-- Characterisation (signs and counts): with all `U_i = V_j = 0`,
`g(Z) = 4Λ(Z) + 3Λ(-Z) - Λ(Z) = 0` for every `Z`, since `Λ` is odd. -/
theorem quantumSixjExponent_zero_zero (Z : ℝ) : quantumSixjExponent 0 0 Z = 0 := by
  simp only [quantumSixjExponent, Pi.zero_apply, sub_zero, zero_sub, lob_neg,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The value `v(0, 0, 0) = 0`. -/
theorem quantumSixjVolumeTerm_zero : quantumSixjVolumeTerm 0 0 0 = 0 := by
  simp [quantumSixjVolumeTerm, lob_zero]

/-- Degenerate case: `v(α, β, 0) = (1/2)(-Λ(β - α) - Λ(α - β)) = 0` (`Λ` is odd). -/
theorem quantumSixjVolumeTerm_right_zero (α β : ℝ) : quantumSixjVolumeTerm α β 0 = 0 := by
  simp only [quantumSixjVolumeTerm, add_zero, sub_zero]
  rw [show α - β = -(β - α) by ring, lob_neg]
  ring

/-- Test (normalisation): `v(π/6, π/6, π/6) = (1/2)(Λ(π/2) - 3Λ(π/6)) = -(3/2) Λ(π/6)`.
Since `Λ(π/6) > 0`, this fixes the factor `1/2`. -/
theorem quantumSixjVolumeTerm_pi_div_six :
    quantumSixjVolumeTerm (π / 6) (π / 6) (π / 6) = -(3 / 2) * lobachevsky (π / 6) := by
  rw [quantumSixjVolumeTerm, show π / 6 + π / 6 + π / 6 = π / 2 by ring,
    show π / 6 + π / 6 - π / 6 = π / 6 by ring, lob_pi_div_two]
  ring

end Lobachevsky

/-- The point `(x, y, z)` of `H³`. -/
def pt (x y z : ℝ) (hz : 0 < z) : UpperHalfSpace := ⟨!₂[x, y, z], by simpa using hz⟩

@[simp] theorem pt_zero (x y z : ℝ) (hz : 0 < z) : (pt x y z hz).1 0 = x := rfl
@[simp] theorem pt_one (x y z : ℝ) (hz : 0 < z) : (pt x y z hz).1 1 = y := rfl
@[simp] theorem pt_two (x y z : ℝ) (hz : 0 < z) : (pt x y z hz).1 2 = z := rfl

theorem hermitianMatrix_re_zero_zero (p : UpperHalfSpace) :
    (hermitianMatrix p 0 0).re = (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) / p.1 2 := rfl

theorem hermitianMatrix_re_one_one (p : UpperHalfSpace) :
    (hermitianMatrix p 1 1).re = 1 / p.1 2 := rfl

/-- Entrywise evaluation of Hermitian matrices, keeping real expressions inside the casts. -/
local macro "entry_simp" : tactic =>
  `(tactic| simp [hermitianMatrix, idealPointMatrix, Complex.smul_re, Complex.smul_im,
    -Complex.real_smul, -Complex.ofReal_add, -Complex.ofReal_sub, -Complex.ofReal_mul,
    -Complex.ofReal_div, -Complex.ofReal_pow, -Complex.ofReal_inv, -Complex.ofReal_exp,
    -Complex.ofReal_neg])

/-- If every generator `m i` has `(m i)₁₁ ≤ (m i)₀₀`, i.e. lies outside the unit hemisphere, so does
the hull: `x² + y² + z² ≥ 1`. -/
theorem one_le_of_mem_hyperbolicHull {ι : Type*} [Fintype ι]
    (m : ι → Matrix (Fin 2) (Fin 2) ℂ) (hm : ∀ i, (m i 1 1).re ≤ (m i 0 0).re)
    {p : UpperHalfSpace} (hp : p ∈ hyperbolicHull m) :
    1 ≤ p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 := by
  obtain ⟨c, hc, h⟩ := hp
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) h
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).re) h
  simp only [hermitianMatrix_re_zero_zero, hermitianMatrix_re_one_one, Matrix.sum_apply,
    Complex.re_sum, Matrix.smul_apply, Complex.smul_re, smul_eq_mul] at h0 h1
  have hle : ∑ i, c i * (m i 1 1).re ≤ ∑ i, c i * (m i 0 0).re :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i) (hc i)
  rw [← h0, ← h1, div_le_div_iff_of_pos_right p.height_pos] at hle
  exact hle

/-- The ideal tetrahedron with vertices `∞, 0, 1, i`. -/
def cornerSimplex : Set UpperHalfSpace :=
  idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (Complex.I : OnePoint ℂ)]

/-- Degenerate case: the vertex is not a ray through itself. -/
theorem infty_not_mem_linkOfIdealVertex (P : Set UpperHalfSpace) :
    ∞ ∉ linkOfIdealVertex P ∞ := fun h => h.1 rfl

/-- Test (the link of a vertex of an ideal tetrahedron is the Euclidean triangle): the point
`(1 + i)/4` inside the triangle `0, 1, i` is in the link of `∞`. The vertical ray over it lies in
the tetrahedron above height `1`. -/
theorem interior_mem_linkOfIdealVertex :
    ((⟨1 / 4, 1 / 4⟩ : ℂ) : OnePoint ℂ) ∈ linkOfIdealVertex cornerSimplex ∞ := by
  refine ⟨OnePoint.coe_ne_infty _, 1, fun p a b hb hab hp => ?_⟩
  refine ⟨![a - 3 / 8 * b, b / 2, b / 4, b / 4], fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num <;> linarith
  · rw [hp, Fin.sum_univ_four]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [idealPointMatrix, Complex.normSq_mk] <;> ring

/-- Non-instance: `2`, outside the triangle `0, 1, i`, is not in the link of `∞`. -/
theorem two_not_mem_linkOfIdealVertex :
    ((2 : ℂ) : OnePoint ℂ) ∉ linkOfIdealVertex cornerSimplex ∞ := by
  rintro ⟨-, R, hR⟩
  have hz0 : 0 < |R| + 1 := by positivity
  have hRz : R * (|R| + 1)⁻¹ ≤ |R| + 1 := by
    rw [mul_inv_le_iff₀ hz0]
    nlinarith [le_abs_self R, abs_nonneg R]
  obtain ⟨c, hc, h⟩ := hR (pt 2 0 (|R| + 1) hz0) (|R| + 1) (|R| + 1)⁻¹ (inv_pos.2 hz0) hRz (by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> entry_simp <;>
      ((try field_simp); (try ring)))
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).im) h
  have h01' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).re) h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).re) h
  simp [Fin.sum_univ_four, hermitianMatrix, idealPointMatrix, Complex.smul_re, Complex.smul_im,
    -Complex.real_smul, -Complex.ofReal_div, -Complex.ofReal_inv, -Complex.ofReal_add]
    at h01 h01' h11
  have e : (2 : ℝ) / (|R| + 1) = 2 * (|R| + 1)⁻¹ := div_eq_mul_inv 2 _
  have e' : (1 : ℝ) / (|R| + 1) = (|R| + 1)⁻¹ := one_div _
  linarith [hc 1, hc 2, hc 3, inv_pos.2 hz0]

/-- For `n = 3`, `Σ_{α,β,γ}` is the ideal simplex with vertices `∞` and the three base
vertices. -/
theorem idealPolygonalCone_three (α : Fin 3 → ℝ) :
    idealPolygonalCone α = idealSimplex ![∞, (idealPolygonVertex α 0 : OnePoint ℂ),
      (idealPolygonVertex α 1 : OnePoint ℂ), (idealPolygonVertex α 2 : OnePoint ℂ)] := by
  ext p
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨![c none, c (some 0), c (some 1), c (some 2)], fun i => ?_, ?_⟩
    · fin_cases i <;> simp [hc]
    · rw [h, Fintype.sum_option, Fin.sum_univ_three, Fin.sum_univ_four]
      simp [add_assoc]
  · rintro ⟨c, hc, h⟩
    refine ⟨fun o => o.elim (c 0) ![c 1, c 2, c 3], fun o => ?_, ?_⟩
    · cases o with
      | none => exact hc 0
      | some k => fin_cases k <;> simp [hc]
    · rw [h, Fintype.sum_option, Fin.sum_univ_three, Fin.sum_univ_four]
      simp [add_assoc]

/-- Characterisation (the base lies on the unit hemisphere, with apex `∞`): every point of `Σ_α`
has `x² + y² + z² ≥ 1`. -/
theorem one_le_of_mem_idealPolygonalCone {n : ℕ} (α : Fin n → ℝ) {p : UpperHalfSpace}
    (hp : p ∈ idealPolygonalCone α) : 1 ≤ p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 := by
  refine one_le_of_mem_hyperbolicHull _ (fun o => ?_) hp
  cases o with
  | none => simp [idealPointMatrix]
  | some k =>
    have h : Complex.normSq (idealPolygonVertex α k) = 1 := by
      rw [Complex.normSq_eq_norm_sq, idealPolygonVertex, Complex.norm_exp_ofReal_mul_I, one_pow]
    simp [idealPointMatrix, h]

/-- Test (vertex normalisation, arcs `2αₖ`): `Σ_{π/2, π/2}` is the cone on the geodesic
`-1, 1`, and `(0, 0, 2)` lies in it. -/
theorem mem_idealPolygonalCone_digon :
    pt 0 0 2 two_pos ∈ idealPolygonalCone ![π / 2, π / 2] := by
  have h0 : idealPolygonVertex ![π / 2, π / 2] 0 = 1 := by
    rw [idealPolygonVertex, show Finset.Iio (0 : Fin 2) = ∅ by
      ext j; fin_cases j <;> simp]
    simp
  have h1 : idealPolygonVertex ![π / 2, π / 2] 1 = -1 := by
    rw [idealPolygonVertex, show Finset.Iio (1 : Fin 2) = {0} by
      ext j; fin_cases j <;> simp]
    simp only [Finset.sum_singleton, Matrix.cons_val_zero]
    rw [show ((2 * (π / 2) : ℝ) : ℂ) = (π : ℂ) by push_cast; ring, Complex.exp_pi_mul_I]
  refine ⟨fun o => o.elim (3 / 2) fun _ => 1 / 4, fun o => ?_, ?_⟩
  · cases o <;> norm_num
  · rw [Fintype.sum_option, Fin.sum_univ_two]
    simp only [Option.elim, h0, h1]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> entry_simp <;> norm_num

/-- Agreement: at `n = 4`, `α = π/3` (so `β = π/3`), `N_{α,β}` is the regular ideal drum
`regularDrum 4` of `Canon.Geometry.Hyperbolic.IdealPolyhedron`. -/
theorem parallelIdealPolygons_four_pi_div_three :
    parallelIdealPolygons 4 (π / 3) = regularDrum 4 := by
  have hh : parallelPolygonsHeight 4 (π / 3) = regularDrumHeight 4 := by
    rw [parallelPolygonsHeight, regularDrumHeight, Real.cos_pi_div_three,
      show ((4 : ℕ) : ℝ) = 4 by norm_num, Real.cos_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) / 2 ^ 2 - (1 / 2) ^ 2 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_div_cancel_right₀ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have hv : parallelPolygonsVertex 4 (π / 3) = regularDrumVertex 4 := by
    funext l j
    rw [parallelPolygonsVertex, regularDrumVertex, hh]
  rw [parallelIdealPolygons, hyperbolicHull, hv]
  rfl

/-- Degenerate case: at `α = π/2` (`β = 0`) the height is `0`, so the two `n`-gons coincide. -/
theorem parallelPolygonsHeight_pi_div_two (n : ℕ) : parallelPolygonsHeight n (π / 2) = 0 := by
  simp [parallelPolygonsHeight, Real.cos_pi_div_two]

/-- Characterisation (`T₁` on the unit hemisphere, `T₂ = e^h T₁` above it): for `cos α ≥ 0`,
every point of the sector has `x² + y² + z² ≥ 1`. -/
theorem one_le_of_mem_sectorOfParallelPolygons (n : ℕ) (α : ℝ) (hα : 0 ≤ Real.cos α)
    {p : UpperHalfSpace} (hp : p ∈ sectorOfParallelPolygons n α) :
    1 ≤ p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 := by
  have hs : 0 ≤ Real.sin (π / n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (div_le_self Real.pi_pos.le (by exact_mod_cast hn))
  have hh : 0 ≤ parallelPolygonsHeight n α := by
    rw [parallelPolygonsHeight]
    exact mul_nonneg zero_le_two (Real.arsinh_nonneg_iff.2 (by positivity))
  have ht := Real.one_le_exp hh
  have hti := (inv_le_one_of_one_le₀ ht).trans ht
  have hω : Complex.normSq (Complex.exp (2 * π * Complex.I / n)) = 1 := by
    rw [Complex.normSq_eq_norm_sq,
      show 2 * π * Complex.I / n = ((2 * π / n : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_pow]
  simp only [sectorOfParallelPolygons] at hp
  generalize Real.exp (parallelPolygonsHeight n α) = t at ht hti hp
  refine one_le_of_mem_hyperbolicHull _ (fun i => ?_) hp
  fin_cases i <;>
    simp [idealPointMatrix, hω, -Complex.ofReal_inv] <;> nlinarith

/-- Characterisation (`Q` excludes `C₁`): the axis point `(0, 0, z)`, `z ≥ 1`, lies in the cone
`C₁` on the lower triangle, so it is not in `Q = (S ∪ C₂) - C₁`. -/
theorem axis_not_mem_quadrilateralCone (n : ℕ) (α z : ℝ) (hz : 1 ≤ z) :
    pt 0 0 z (by linarith) ∉ quadrilateralCone n α := by
  have hz0 : 0 < z := by linarith
  have hmem : pt 0 0 z hz0 ∈ sectorCone n 1 := by
    have hzi : z⁻¹ ≤ z := (inv_le_one_of_one_le₀ hz).trans hz
    refine ⟨![z - z⁻¹, z⁻¹, 0, 0], fun i => ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith [inv_pos.2 hz0]
    · rw [Fin.sum_univ_four]
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> entry_simp
      all_goals field_simp
  exact fun h => h.2 hmem

section ValueFacts

open Real

/-- `Λ(π/6) > 0`: on `(0, π/6)` one has `0 < 2 sin x < 1`, so `-log |2 sin x| > 0`. -/
theorem lob_pi_div_six_pos : 0 < lobachevsky (π / 6) := by
  have hint : IntervalIntegrable (fun x => log |2 * sin x|) MeasureTheory.volume 0 (π / 6) := by
    have h : (fun x => log |2 * sin x|) = log ∘ fun x => 2 * sin x :=
      funext fun x => Real.log_abs _
    rw [h]
    exact ((MeromorphicOn.const (2 : ℝ)).fun_mul
      analyticOnNhd_sin.meromorphicOn).intervalIntegrable_log
  rw [lobachevsky, ← intervalIntegral.integral_neg]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (f := fun x => -log |2 * sin x|)
    hint.neg (fun x hx => ?_) (by positivity)
  have hs0 : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
  have hs1 : sin x < sin (π / 6) :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1, pi_pos]) (by linarith [pi_pos]) hx.2
  rw [sin_pi_div_six] at hs1
  rw [abs_of_pos (by linarith), neg_pos]
  exact log_neg (by linarith) (by linarith)

/-- Value of `g`: with `U = (-π/6, 0, 0, 0)`, `V = (π/6, 0, 0)` and `Z = 0`,
`g = Λ(π/6) + Λ(π/6) = 2Λ(π/6)`, which is positive; this rules out the junk value `0` (and a
`V_j - Z` read as `Z - V_j`, which gives `0`).
Catalogue: qt-def-the-function-g-z-a-i. -/
theorem quantumSixjExponent_test :
    quantumSixjExponent ![-(π / 6), 0, 0, 0] ![π / 6, 0, 0] 0 = 2 * lobachevsky (π / 6) ∧
      0 < quantumSixjExponent ![-(π / 6), 0, 0, 0] ![π / 6, 0, 0] 0 := by
  have h : quantumSixjExponent ![-(π / 6), 0, 0, 0] ![π / 6, 0, 0] 0 =
      2 * lobachevsky (π / 6) := by
    simp [quantumSixjExponent, Fin.sum_univ_four, Fin.sum_univ_three, lob_zero]
    ring
  exact ⟨h, h ▸ mul_pos two_pos lob_pi_div_six_pos⟩

/-- For `s ≥ 1` every generator of `C_s` lies outside the unit hemisphere, hence so does `C_s`. -/
theorem one_le_of_mem_sectorCone (n : ℕ) {s : ℝ} (hs : 1 ≤ s) {p : UpperHalfSpace}
    (hp : p ∈ sectorCone n s) : 1 ≤ p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 := by
  have hsi := (inv_le_one_of_one_le₀ hs).trans hs
  have hω : Complex.normSq (Complex.exp (2 * π * Complex.I / n)) = 1 := by
    rw [Complex.normSq_eq_norm_sq,
      show 2 * π * Complex.I / n = ((2 * π / n : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_pow]
  refine one_le_of_mem_hyperbolicHull _ (fun i => ?_) hp
  fin_cases i <;>
    simp [idealPointMatrix, hω, -Complex.ofReal_inv] <;> nlinarith

/-- The point `(s, 0, 1)` on the vertical geodesic over the ideal vertex `s` lies in `C_s`. -/
theorem pt_mem_sectorCone (n : ℕ) (s : ℝ) : pt s 0 1 one_pos ∈ sectorCone n s := by
  refine ⟨![1, 0, 1, 0], fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_four]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> entry_simp
    all_goals ring

/-- For `x > 1` the point `(x, 0, 1)` is not in `C₁`: every point of `C₁` has `x ≤ 1`, since the
generators `1`, `ω` of its base have real part at most `1`. -/
theorem pt_not_mem_sectorCone_one (n : ℕ) {x : ℝ} (hx : 1 < x) :
    pt x 0 1 one_pos ∉ sectorCone n 1 := by
  have hω : (Complex.exp (2 * π * Complex.I / n)).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [show 2 * π * Complex.I / n = ((2 * π / n : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rintro ⟨c, hc, h⟩
  generalize Complex.exp (2 * π * Complex.I / n) = ω at hω h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).re) h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).re) h
  simp [Fin.sum_univ_four, hermitianMatrix, idealPointMatrix, Complex.smul_re,
    -Complex.real_smul, -Complex.ofReal_div, -Complex.ofReal_inv, -Complex.ofReal_add]
    at h01 h11
  linarith [hc 0, hc 1, hc 2, hc 3, mul_le_mul_of_nonneg_left hω (hc 3)]

/-- Membership in `C₁ = sectorCone 4 1`: `(0, 0, 2)` is in it and `(0, 0, 1/2)`, below the unit
hemisphere, is not; this rules out the junk values `∅` and `Set.univ`.
Catalogue: qt-con-sector-decomposition-of-n-and-the-quadrilateral-cone-q. -/
theorem sectorCone_test :
    pt 0 0 2 two_pos ∈ sectorCone 4 1 ∧ pt 0 0 (1 / 2) (by norm_num) ∉ sectorCone 4 1 := by
  refine ⟨⟨![3 / 2, 1 / 2, 0, 0], fun i => ?_, ?_⟩, fun h => ?_⟩
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_four]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> entry_simp
    all_goals norm_num
  · have := one_le_of_mem_sectorCone 4 le_rfl h
    norm_num at this

/-- Membership in `S_{α,β}` at `n = 4`, `α = π/3`: the centre `(0, 0, 1)` of `T₁` is in it and
`(0, 0, 1/2)`, below the unit hemisphere, is not; this rules out the junk values `∅` and
`Set.univ`.
Catalogue: qt-con-sector-decomposition-of-n-and-the-quadrilateral-cone-q. -/
theorem sectorOfParallelPolygons_test :
    pt 0 0 1 one_pos ∈ sectorOfParallelPolygons 4 (π / 3) ∧
      pt 0 0 (1 / 2) (by norm_num) ∉ sectorOfParallelPolygons 4 (π / 3) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [sectorOfParallelPolygons]
    refine ⟨![1, 0, 0, 0, 0, 0], fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> entry_simp
  · have := one_le_of_mem_sectorOfParallelPolygons 4 (π / 3)
      (by rw [Real.cos_pi_div_three]; norm_num) h
    norm_num at this

/-- The height of `N_{π/3, π/3}` for `n = 4` is positive: `sinh (h/2) = √2/2`. -/
theorem parallelPolygonsHeight_four_pi_div_three_pos : 0 < parallelPolygonsHeight 4 (π / 3) := by
  rw [parallelPolygonsHeight, Real.cos_pi_div_three, show ((4 : ℕ) : ℝ) = 4 by norm_num,
    Real.cos_pi_div_four, Real.sin_pi_div_four, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    show (2 : ℝ) / 2 ^ 2 - (1 / 2) ^ 2 = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact mul_pos two_pos (Real.arsinh_pos_iff.2 (by positivity))

/-- Membership in `Q` at `n = 4`, `α = π/3`: the point `(e^h, 0, 1)` over the ideal vertex `e^h`
is in `C₂` but not in `C₁`, hence in `Q`; the axis point `(0, 0, 1)` is in `C₁`, hence not in
`Q`. This rules out the junk values `∅` and `Set.univ`.
Catalogue: qt-con-sector-decomposition-of-n-and-the-quadrilateral-cone-q. -/
theorem quadrilateralCone_test :
    pt (Real.exp (parallelPolygonsHeight 4 (π / 3))) 0 1 one_pos ∈ quadrilateralCone 4 (π / 3) ∧
      pt 0 0 1 one_pos ∉ quadrilateralCone 4 (π / 3) :=
  ⟨⟨Or.inr (pt_mem_sectorCone 4 _),
      pt_not_mem_sectorCone_one 4
        (Real.one_lt_exp_iff.2 parallelPolygonsHeight_four_pi_div_three_pos)⟩,
    axis_not_mem_quadrilateralCone 4 (π / 3) 1 le_rfl⟩

end ValueFacts

end LobachevskySanity
