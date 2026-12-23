/-
Tests for the upper half-plane with its complex structure and the action of `SL(2, ℤ)`.
-/
import Canon.Analysis.Complex.UpperHalfPlaneSet
import Canon.NumberTheory.ModularForms.MoebiusAction
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Tests for `Complex.upperHalfPlane`

* Points: `i` lies in the upper half-plane; real numbers, `-i` and complex conjugates of its
  points do not.
* The upper half-plane is convex, its closure is the closed half-plane `Im z ≥ 0`, so it is not
  closed, and it is the set of values of the points of Mathlib's type `ℍ`.
* The complex structure: the chart at every point is the inclusion into `ℂ`, which is analytic;
  a function on `ℂ` restricts to an analytic function on the upper half-plane exactly when it
  is analytic at the points of the upper half-plane; the reflection `z ↦ -z̄` maps the upper
  half-plane to itself and is not analytic; the identification with Mathlib's complex manifold
  `ℍ` is analytic in both directions.
* The action: `c z + d ≠ 0`, `Im (γ z) > 0` and `Im (γ z) = Im z / |c z + d|²`; the matrix
  `T = (1 1; 0 1)` acts as `z ↦ z + 1`, its powers as `z ↦ z + n`, the matrix `S = (0 -1; 1 0)`
  as `z ↦ -1 / z`, fixing the point `i`, and `(2 1; 1 1)` sends `i` to `(3 + i) / 2`; `-1` acts
  trivially; the stabiliser of `i` consists of the matrices `(a b; -b a)`; the action is not a
  right action and is not transitive; each matrix acts by an analytic map.
* The action is Mathlib's action of `SL(2, ℤ)` on `ℍ`, and the restriction to integer matrices
  of `UpperHalfPlane.sl2Moebius`.
* An open subset of `ℂ` with an action of `SL(2, ℤ)` by analytic maps that has these points and
  this formula for the action is the upper half-plane.
-/

namespace Complex

namespace upperHalfPlane

open scoped MatrixGroups UpperHalfPlane Manifold ContDiff

/-! ### Points -/

/-- The point `i` lies in the upper half-plane. -/
theorem I_mem : I ∈ upperHalfPlane.1 := by
  change 0 < I.im
  simp

/-- No real number lies in the upper half-plane. -/
theorem ofReal_notMem (x : ℝ) : (x : ℂ) ∉ upperHalfPlane.1 := by
  change ¬ 0 < (x : ℂ).im
  simp

/-- The point `-i` does not lie in the upper half-plane. -/
theorem neg_I_notMem : -I ∉ upperHalfPlane.1 := by
  change ¬ 0 < (-I).im
  simp

/-- The complex conjugate of a point of the upper half-plane is not in the upper half-plane. -/
theorem conj_notMem {z : ℂ} (hz : z ∈ upperHalfPlane.1) :
    (starRingEnd ℂ) z ∉ upperHalfPlane.1 := by
  have hz' : 0 < z.im := hz
  change ¬ 0 < ((starRingEnd ℂ) z).im
  rw [conj_im]
  linarith

/-! ### The subset of `ℂ` -/

/-- The closure of the upper half-plane is the closed half-plane `Im z ≥ 0`. -/
theorem closure_eq : closure (upperHalfPlane.1 : Set ℂ) = {z | 0 ≤ z.im} :=
  closure_setOfPred_lt_im 0

/-- The upper half-plane is not closed in `ℂ`: the point `0` is in its closure. -/
theorem not_isClosed : ¬ IsClosed (upperHalfPlane.1 : Set ℂ) := by
  intro h
  have h0 : (0 : ℂ) ∈ closure (upperHalfPlane.1 : Set ℂ) := by
    rw [closure_eq]
    change (0 : ℝ) ≤ (0 : ℂ).im
    simp
  rw [h.closure_eq] at h0
  simpa using ofReal_notMem 0 h0

/-- The upper half-plane is convex. -/
theorem convex : Convex ℝ (upperHalfPlane.1 : Set ℂ) := by
  intro z hz w hw s t hs ht hst
  have hz' : 0 < z.im := hz
  have hw' : 0 < w.im := hw
  change 0 < (s • z + t • w).im
  simp only [add_im, smul_im, smul_eq_mul]
  rcases hs.eq_or_lt with rfl | hs'
  · have : t = 1 := by linarith
    subst this
    simpa using hw'
  · have h1 : 0 < s * z.im := mul_pos hs' hz'
    have h2 : 0 ≤ t * w.im := mul_nonneg ht hw'.le
    linarith

/-- The set is Mathlib's `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem coe_domain :
    (upperHalfPlane.1 : Set ℂ) = UpperHalfPlane.upperHalfPlaneSet :=
  rfl

/-- The upper half-plane is the set of values of the points of Mathlib's type `ℍ`. -/
theorem range_coe : Set.range ((↑) : ℍ → ℂ) = upperHalfPlane.1 := by
  ext z
  exact ⟨fun ⟨w, hw⟩ => hw ▸ w.im_pos, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩

/-! ### The complex structure -/

/-- The chart of the upper half-plane at any of its points is the inclusion into `ℂ`. -/
theorem chartAt_apply (z w : upperHalfPlane.1) : chartAt ℂ z w = (w : ℂ) :=
  rfl

/-- The inclusion of the upper half-plane into `ℂ` is analytic. -/
theorem contMDiff_coe : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω ((↑) : upperHalfPlane.1 → ℂ) :=
  contMDiff_subtype_val

/-- The restriction to the upper half-plane of a function on `ℂ` is analytic for the complex
structure of the upper half-plane exactly when the function is analytic at every point of the
upper half-plane. -/
theorem contMDiff_restrict_iff {F : ℂ → ℂ} :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : upperHalfPlane.1 => F z) ↔
      AnalyticOnNhd ℂ F upperHalfPlane.1 := by
  constructor
  · intro h z hz
    exact (contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp (h ⟨z, hz⟩))).analyticAt
  · intro h z
    exact contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr (h z z.2).contDiffAt)

/-- Complex conjugation is nowhere complex differentiable. -/
theorem not_differentiableAt_conj (z : ℂ) : ¬ DifferentiableAt ℂ (starRingEnd ℂ) z := by
  intro h
  have h1 : HasFDerivAt (starRingEnd ℂ) ((fderiv ℂ (starRingEnd ℂ) z).restrictScalars ℝ) z :=
    h.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (starRingEnd ℂ) (conjCLE : ℂ →L[ℝ] ℂ) z := conjCLE.hasFDerivAt
  have h3 := h1.unique h2
  have h4 := congrArg (fun L : ℂ →L[ℝ] ℂ => L I) h3
  have h5 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h3
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, conj_I, map_one] at h4 h5
  have h6 : fderiv ℂ (starRingEnd ℂ) z I = I * fderiv ℂ (starRingEnd ℂ) z 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [h4, h5, mul_one] at h6
  have h7 := congrArg im h6
  simp at h7
  norm_num at h7

/-- The reflection `z ↦ -z̄` in the imaginary axis maps the upper half-plane to itself. -/
theorem neg_conj_mem {z : ℂ} (hz : z ∈ upperHalfPlane.1) :
    -(starRingEnd ℂ) z ∈ upperHalfPlane.1 := by
  have hz' : 0 < z.im := hz
  change 0 < (-(starRingEnd ℂ) z).im
  simpa using hz'

/-- The reflection `z ↦ -z̄` of the upper half-plane is not analytic: the structure of the upper
half-plane is the complex one, and not only that of a real surface. -/
theorem not_contMDiff_neg_conj :
    ¬ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : upperHalfPlane.1 =>
      (⟨-(starRingEnd ℂ) z, neg_conj_mem z.2⟩ : upperHalfPlane.1)) := by
  intro h
  have h1 : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : upperHalfPlane.1 => -(starRingEnd ℂ) (z : ℂ)) :=
    contMDiff_coe.comp h
  have h2 : AnalyticAt ℂ (fun z : ℂ => -(starRingEnd ℂ) z) I :=
    contMDiff_restrict_iff.mp h1 I I_mem
  refine not_differentiableAt_conj I ?_
  have h3 := h2.differentiableAt.neg
  simpa using h3

/-- The map from Mathlib's complex manifold `ℍ` to the upper half-plane that sends a point to
its value is analytic. -/
theorem contMDiff_ofUpperHalfPlane :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : ℍ => (⟨(z : ℂ), z.im_pos⟩ : upperHalfPlane.1)) :=
  fun z => (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ Set.univ z).mp
    (UpperHalfPlane.contMDiff_coe z)

/-- The inverse map, from the upper half-plane to Mathlib's complex manifold `ℍ`, is analytic:
the two are the same complex manifold. -/
theorem contMDiff_toUpperHalfPlane :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : upperHalfPlane.1 => (⟨(z : ℂ), z.2⟩ : ℍ)) := by
  intro z
  have h := (UpperHalfPlane.contMDiffAt_ofComplex (n := ω) z.2).comp z (contMDiff_coe z)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  exact (UpperHalfPlane.ofComplex_apply_of_im_pos w.2).symm

/-! ### The action: denominator, imaginary part -/

/-- The action on the points of the upper half-plane, written `γ • z` in these tests, is the
action that the definition carries. -/
theorem instMulAction_eq : upperHalfPlane.instMulAction = upperHalfPlane.2.1 :=
  rfl

/-- The value of `γ z` as a complex number. -/
theorem coe_smul (γ : SL(2, ℤ)) (z : upperHalfPlane.1) :
    ((γ • z : upperHalfPlane.1) : ℂ) =
      ((γ 0 0 : ℤ) * (z : ℂ) + (γ 0 1 : ℤ)) / ((γ 1 0 : ℤ) * (z : ℂ) + (γ 1 1 : ℤ)) :=
  rfl

/-- The denominator `c z + d` does not vanish on the upper half-plane. -/
theorem denom_ne_zero (γ : SL(2, ℤ)) (z : upperHalfPlane.1) :
    ((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + (γ 1 1 : ℤ) ≠ 0 := by
  intro h0
  have hm : ((γ • z : upperHalfPlane.1) : ℂ) ∈ upperHalfPlane.1 := (γ • z).2
  rw [coe_smul, h0, div_zero] at hm
  have h1 : (0 : ℝ) < (0 : ℂ).im := hm
  simp at h1

/-- `Im (γ z) = Im z / |c z + d|²`. -/
theorem im_smul (γ : SL(2, ℤ)) (z : upperHalfPlane.1) :
    ((γ • z : upperHalfPlane.1) : ℂ).im =
      (z : ℂ).im / normSq (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + (γ 1 1 : ℤ)) := by
  have hq' : normSq (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + (γ 1 1 : ℤ)) ≠ 0 := by
    simpa [normSq_eq_zero] using denom_ne_zero γ z
  have h := γ.det_coe
  rw [Matrix.det_fin_two] at h
  have h' : ((γ 0 0 : ℤ) : ℝ) * (γ 1 1 : ℤ) - (γ 0 1 : ℤ) * (γ 1 0 : ℤ) = 1 := by exact_mod_cast h
  rw [coe_smul, div_im]
  simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, add_re, mul_re, sub_zero]
  field_simp
  linear_combination (z : ℂ).im * h'

/-- Every point `γ z` has strictly positive imaginary part. -/
theorem im_smul_pos (γ : SL(2, ℤ)) (z : upperHalfPlane.1) :
    0 < ((γ • z : upperHalfPlane.1) : ℂ).im :=
  (γ • z).2

/-! ### Values -/

/-- The matrix `T = (1 1; 0 1)` acts as the translation `z ↦ z + 1`. -/
theorem T_smul (z : upperHalfPlane.1) :
    ((ModularGroup.T • z : upperHalfPlane.1) : ℂ) = z + 1 := by
  rw [coe_smul]
  simp [ModularGroup.coe_T]

/-- The powers of `T` act as the translations `z ↦ z + n`. -/
theorem T_zpow_smul (n : ℤ) (z : upperHalfPlane.1) :
    ((ModularGroup.T ^ n • z : upperHalfPlane.1) : ℂ) = z + n := by
  rw [coe_smul]
  simp [ModularGroup.coe_T_zpow]

/-- The matrix `S = (0 -1; 1 0)` acts as the inversion `z ↦ -1 / z`. -/
theorem S_smul (z : upperHalfPlane.1) :
    ((ModularGroup.S • z : upperHalfPlane.1) : ℂ) = -1 / z := by
  rw [coe_smul]
  simp [ModularGroup.coe_S]

/-- The inversion `S` fixes the point `i`. -/
theorem S_smul_I (z : upperHalfPlane.1) (hz : (z : ℂ) = I) : ModularGroup.S • z = z := by
  apply Subtype.ext
  rw [S_smul, hz]
  simp [div_eq_mul_inv]

/-- The upper half-plane has the point `i`, and the inversion `S` fixes it. -/
theorem exists_S_smul_eq_self :
    ∃ z : upperHalfPlane.1, (z : ℂ) = I ∧ ModularGroup.S • z = z :=
  ⟨⟨I, I_mem⟩, rfl, S_smul_I _ rfl⟩

/-- The matrix `(2 1; 1 1)` sends `i` to `(3 + i) / 2`. -/
theorem smul_I_of_two_one_one_one (γ : SL(2, ℤ)) (z : upperHalfPlane.1) (h00 : γ 0 0 = 2)
    (h01 : γ 0 1 = 1) (h10 : γ 1 0 = 1) (h11 : γ 1 1 = 1) (hz : (z : ℂ) = I) :
    ((γ • z : upperHalfPlane.1) : ℂ) = (3 + I) / 2 := by
  have h2 : (I + 1 : ℂ) ≠ 0 := by
    intro h
    have := congrArg re h
    simp at this
  rw [coe_smul, h00, h01, h10, h11, hz]
  push_cast
  rw [one_mul, div_eq_div_iff h2 two_ne_zero]
  ring_nf
  rw [I_sq]
  ring

/-- The matrix `-1` acts trivially: the action is not faithful. -/
theorem neg_one_smul (z : upperHalfPlane.1) : (-1 : SL(2, ℤ)) • z = z := by
  apply Subtype.ext
  have hz : (z : ℂ) ≠ 0 := by
    intro h0
    have h1 : (0 : ℝ) < (z : ℂ).im := z.2
    rw [h0] at h1
    simp at h1
  rw [coe_smul]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
    not_false_eq_true, neg_zero]
  push_cast
  field_simp
  ring

/-! ### The stabiliser of `i`, and two failures -/

/-- A matrix fixes `i` exactly when it has the form `(a b; -b a)`. -/
theorem smul_I_eq_iff (γ : SL(2, ℤ)) (z : upperHalfPlane.1) (hz : (z : ℂ) = I) :
    γ • z = z ↔ γ 0 0 = γ 1 1 ∧ γ 0 1 = -γ 1 0 := by
  have hq := denom_ne_zero γ z
  rw [Subtype.ext_iff, coe_smul, div_eq_iff hq, hz, Complex.ext_iff]
  simp only [add_re, mul_re, intCast_re, I_re, intCast_im, I_im, add_im, mul_im, mul_zero,
    mul_one, sub_zero, zero_mul, add_zero, zero_add, zero_sub]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have : ((γ 0 0 : ℤ) : ℝ) = (γ 1 1 : ℤ) := by linarith
      exact_mod_cast this
    · have : ((γ 0 1 : ℤ) : ℝ) = -(γ 1 0 : ℤ) := by linarith
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    push_cast
    constructor <;> ring

/-- The rule is not a right action: `(T S) i ≠ S (T i)`. -/
theorem exists_mul_smul_ne :
    ∃ (γ δ : SL(2, ℤ)) (z : upperHalfPlane.1), (γ * δ) • z ≠ δ • (γ • z) := by
  refine ⟨ModularGroup.T, ModularGroup.S, ⟨I, I_mem⟩, fun h => ?_⟩
  rw [mul_smul, S_smul_I ⟨I, I_mem⟩ rfl] at h
  have h1 := congrArg (fun w : upperHalfPlane.1 => (w : ℂ).re) h
  simp only [T_smul, S_smul] at h1
  norm_num [div_re, normSq] at h1

/-- The action of `SL(2, ℤ)` is not transitive: no matrix sends `i` to `2 i`. -/
theorem not_exists_smul_I_eq_two_mul_I (z w : upperHalfPlane.1) (hz : (z : ℂ) = I)
    (hw : (w : ℂ) = 2 * I) : ¬ ∃ γ : SL(2, ℤ), γ • z = w := by
  rintro ⟨γ, h⟩
  have h1 := im_smul γ z
  rw [h, hw, hz] at h1
  have hn : normSq (((γ 1 0 : ℤ) : ℂ) * I + (γ 1 1 : ℤ)) =
      (((γ 1 0) ^ 2 + (γ 1 1) ^ 2 : ℤ) : ℝ) := by
    simp [normSq_apply]
    ring
  rw [hn] at h1
  have hpos : (((γ 1 0) ^ 2 + (γ 1 1) ^ 2 : ℤ) : ℝ) ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
  have h2 : (((2 * ((γ 1 0) ^ 2 + (γ 1 1) ^ 2) : ℤ)) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    push_cast at h1 hpos
    field_simp at h1
    simp at h1
    linarith
  have h3 : 2 * ((γ 1 0) ^ 2 + (γ 1 1) ^ 2) = 1 := by exact_mod_cast h2
  omega

/-- Each matrix of `SL(2, ℤ)` acts on the upper half-plane by an analytic map. -/
theorem contMDiff_const_smul (γ : SL(2, ℤ)) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : upperHalfPlane.1 => γ • z) :=
  upperHalfPlane.2.2 γ

/-- Each matrix acts by the restriction of a function that is holomorphic on the upper
half-plane. -/
theorem exists_differentiableOn_eq_smul (γ : SL(2, ℤ)) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlane.1 ∧
      ∀ z : upperHalfPlane.1, f z = ((γ • z : upperHalfPlane.1) : ℂ) := by
  refine ⟨fun z => ((γ 0 0 : ℤ) * z + (γ 0 1 : ℤ)) / ((γ 1 0 : ℤ) * z + (γ 1 1 : ℤ)), ?_,
    fun z => rfl⟩
  intro z hz
  have hq := denom_ne_zero γ ⟨z, hz⟩
  have hnum : DifferentiableAt ℂ (fun w : ℂ => ((γ 0 0 : ℤ) : ℂ) * w + (γ 0 1 : ℤ)) z := by
    fun_prop
  have hden : DifferentiableAt ℂ (fun w : ℂ => ((γ 1 0 : ℤ) : ℂ) * w + (γ 1 1 : ℤ)) z := by
    fun_prop
  exact (hnum.div hden hq).differentiableWithinAt

/-! ### Mathlib's action, and the action of `SL(2, ℝ)` -/

/-- The action is Mathlib's action of `SL(2, ℤ)` on `ℍ`. -/
theorem coe_smul_eq_coe_smul (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • (⟨(z : ℂ), z.im_pos⟩ : upperHalfPlane.1) : upperHalfPlane.1) : ℂ) =
      ((γ • z : ℍ) : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, coe_smul]
  simp

/-- The action is the restriction to integer matrices of the Möbius action of `SL(2, ℝ)`. -/
theorem coe_smul_eq_coe_sl2Moebius (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • (⟨(z : ℂ), z.im_pos⟩ : upperHalfPlane.1) : upperHalfPlane.1) : ℂ) =
      ((UpperHalfPlane.sl2Moebius (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) z : ℍ) :
        ℂ) := by
  rw [coe_smul]
  simp [UpperHalfPlane.sl2Moebius]

/-! ### The points and the formula determine the upper half-plane -/

/-- An open subset of `ℂ` with an action of `SL(2, ℤ)` by analytic maps is the upper half-plane
as soon as its points are the complex numbers of strictly positive imaginary part and the matrix
with rows `(a, b)` and `(c, d)` sends `z` to `(a z + b) / (c z + d)`. -/
theorem eq_upperHalfPlane
    (D : (H : TopologicalSpace.Opens ℂ) × {_action : MulAction SL(2, ℤ) H //
      ∀ γ : SL(2, ℤ), ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω fun z : H => γ • z})
    (hD : ∀ z : ℂ, z ∈ D.1 ↔ 0 < z.im)
    (h : ∀ (γ : SL(2, ℤ)) (z : D.1), ((D.2.1.smul γ z : D.1) : ℂ) =
      ((γ 0 0 : ℤ) * (z : ℂ) + (γ 0 1 : ℤ)) / ((γ 1 0 : ℤ) * (z : ℂ) + (γ 1 1 : ℤ))) :
    D = upperHalfPlane := by
  obtain ⟨U, act, hc⟩ := D
  have hU : U = upperHalfPlane.1 := TopologicalSpace.Opens.ext (Set.ext hD)
  subst hU
  have hact : act = upperHalfPlane.2.1 := by
    refine MulAction.ext ?_
    funext γ z
    exact Subtype.ext (h γ z)
  subst hact
  rfl

end upperHalfPlane

end Complex
