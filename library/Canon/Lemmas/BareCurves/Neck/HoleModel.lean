/-
A model of the thin curves near a node of elliptic type.
-/
import Canon.Lemmas.BareCurves.Neck.CircleParts
import Canon.Lemmas.BareCurves.Neck.TurnModel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# A model of the hole

On the normal planes of the conic `z₁² + z₂² = 4` we write down a rotation that turns the radius to
the last coordinate on the boundary circle and a multiple of `(1, i, 0)` to it at the end.  In
holomorphic coordinates it is given by the function `s + √5 + 1 / s`, which vanishes at minus the
golden ratio.

## Main results

* `BareCurves.exists_isHoleModel`: a model over which solutions split.
-/

open Complex Metric Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- The first coordinate of the normal planes. -/
private def holeCoord (s : ℂ) : (Fin 3 → ℂ) →L[ℂ] ℂ :=
  (2 * s)⁻¹ • (.proj 0 + I • .proj 1) + (s / 2) • (.proj 0 - I • .proj 1)

private def holeFactor (s : ℂ) : ℂ := s + √5 + s⁻¹

/-- This bump function is one near the zero of the factor. -/
private def holeBump : ContDiffBump (-(Real.goldenRatio : ℂ)) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def holeAngle (s : ℂ) : ℂ := -I * (holeBump s : ℝ)

private def holeCut (s : ℂ) : ℝ := Real.smoothTransition ((‖s‖ ^ 2 - 9) / 7)

private def holeRadius (s : ℂ) : Fin 3 → ℂ :=
  ((1 - holeCut s) / 2 * s) • ![1, -I, 0] + ((1 + holeCut s) / 2 * s⁻¹) • ![1, I, 0]

private theorem holeCoord_apply (s : ℂ) (v : Fin 3 → ℂ) : holeCoord s v =
    (2 * s)⁻¹ * (v 0 + I * v 1) + s / 2 * (v 0 - I * v 1) := rfl

private theorem holeCoord_vectors (s : ℂ) :
    holeCoord s ![1, -I, 0] = s⁻¹ ∧ holeCoord s ![1, I, 0] = s := by
  rw [holeCoord_apply, holeCoord_apply]
  constructor <;> simp <;> ring

private theorem contDiff_cut : ContDiff ℝ ∞ holeCut :=
  Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const 7)

private theorem sqrt_five : (√5 : ℂ) = 2 * Real.goldenRatio - 1 := by
  rw [Real.goldenRatio]
  push_cast
  ring

private theorem golden_sq : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
  exact_mod_cast Real.goldenRatio_sq

private theorem mul_factor {s : ℂ} (hs : s ≠ 0) :
    s * holeFactor s = (s + Real.goldenRatio) * (s + Real.goldenRatio - 1) := by
  rw [holeFactor, sqrt_five]
  linear_combination mul_inv_cancel₀ hs - golden_sq

private theorem ne_zero {s : ℂ} (hs : 9 / 10 < ‖s‖) : s ≠ 0 :=
  norm_pos_iff.1 (by linarith)

private theorem add_golden_ne_zero {s : ℂ} (hs : 9 / 10 < ‖s‖) :
    s + Real.goldenRatio - 1 ≠ 0 := fun h => by
  have h3 : s = ((1 - Real.goldenRatio : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination h
  rw [h3, Complex.norm_real, Real.norm_eq_abs, lt_abs] at hs
  have h4 := Real.one_lt_goldenRatio
  obtain h5 | h5 := hs
  · linarith
  · nlinarith [Real.goldenRatio_sq]

private theorem eq_of_factor {s : ℂ} (hs : 9 / 10 < ‖s‖) (h : holeFactor s = 0) :
    s = -Real.goldenRatio := by
  have h1 := mul_factor (ne_zero hs)
  rw [h, mul_zero, eq_comm, mul_eq_zero] at h1
  exact eq_neg_of_add_eq_zero_left (h1.resolve_right (add_golden_ne_zero hs))

private theorem eventually_angle {s : ℂ} (hs : 9 / 10 < ‖s‖) (h : holeFactor s = 0) :
    ∀ᶠ a in 𝓝 s, holeAngle a = -I := by
  rw [eq_of_factor hs h]
  filter_upwards [holeBump.eventuallyEq_one] with a ha
  simp [holeAngle, ha]

private theorem isTurnData : IsTurnData {s | 9 / 10 < ‖s‖} holeTangent holeCoord holeFactor
    holeAngle holeRadius where
  isOpen := isOpen_lt continuous_const continuous_norm
  differentiableOn s hs := ((((differentiableAt_id.const_mul 2).inv
    (mul_ne_zero two_ne_zero (ne_zero hs))).smul_const _).add
      ((differentiableAt_id.div_const 2).smul_const _)).differentiableWithinAt
  differentiableOn_factor s hs := ((differentiableAt_id.add_const _).add
    (differentiableAt_inv (ne_zero hs))).differentiableWithinAt
  contDiffOn_angle :=
    (contDiff_const.mul (ofRealCLM.contDiff.comp holeBump.contDiff)).contDiffOn
  contDiffOn_radius := by
    have h1 : ContDiff ℝ ∞ fun s => (holeCut s : ℂ) := ofRealCLM.contDiff.comp contDiff_cut
    refine ContDiff.contDiffOn ?_ |>.add ((((contDiff_const.add h1).div_const 2).contDiffOn.mul
      (contDiffOn_id.inv fun s hs => ne_zero hs)).smul contDiffOn_const)
    exact (((contDiff_const.sub h1).div_const 2).mul contDiff_id).smul contDiff_const
  coord_eq_zero_iff s hs v := by
    have hs0 := ne_zero hs
    simp only [holeCoord_apply, holeTangent]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(v 0 + I * v 1) / 2, funext fun i => ?_⟩
      have h3 : v 0 - I * v 1 = -((v 0 + I * v 1) * (s ^ 2)⁻¹) := by
        field_simp at h1 ⊢
        linear_combination h1
      fin_cases i
      · simp
        linear_combination h3 / 2
      · simp
        linear_combination (I / 2) * h3 + v 1 * I_mul_I
      · simpa using h2
    · rintro ⟨c, rfl⟩
      have h1 : ![1 - (s ^ 2)⁻¹, -I * (1 + (s ^ 2)⁻¹), 0] =
          ![1, -I, 0] - (s ^ 2)⁻¹ • ![1, I, 0] := by
        ext i
        fin_cases i <;> simp
        ring
      rw [← holeCoord_apply, h1, map_smul, map_sub, map_smul, (holeCoord_vectors s).1,
        (holeCoord_vectors s).2]
      constructor
      · rw [smul_eq_mul, smul_eq_mul]
        field_simp
        ring
      · simp
  coord_radius s hs := by
    have hs0 := ne_zero hs
    constructor
    · rw [holeRadius, map_add, map_smul, map_smul, (holeCoord_vectors s).1,
        (holeCoord_vectors s).2, smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc,
        mul_inv_cancel₀ hs0, inv_mul_cancel₀ hs0]
      ring
    · simp [holeRadius]
  coord_last s hs := by simp [holeCoord_apply]
  angle_sq s hs h0 := by simp [(eventually_angle hs h0).self_of_nhds]
  eventually_eq s hs h0 := by
    filter_upwards [eventually_angle hs h0] with a ha using
      ha.trans (eventually_angle hs h0).self_of_nhds.symm

/-- At the end of the hole. -/
private theorem holeCut_eq_one {s : ℂ} (hs : 4 ≤ ‖s‖) : holeCut s = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

/-- Near its boundary circle. -/
private theorem holeCut_eq_zero {s : ℂ} (hs : ‖s‖ ≤ 3) : holeCut s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg s])

private theorem golden_mem : Real.goldenRatio ∈ Ioo (3 / 2 : ℝ) 2 :=
  ⟨by nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos], Real.goldenRatio_lt_two⟩

private theorem norm_golden : ‖(-Real.goldenRatio : ℂ)‖ = Real.goldenRatio := by
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.goldenRatio_pos.le]

private theorem holeAngle_eventuallyEq {s : ℂ} (hs : ‖s‖ = 1 ∨ 4 ≤ ‖s‖) :
    holeAngle =ᶠ[𝓝 s] fun _ => 0 := by
  have h1 : s ∉ tsupport holeBump := by
    rw [holeBump.tsupport_eq, mem_closedBall, dist_eq_norm, not_le]
    have h2 := golden_mem
    have h3 := norm_golden
    change 1 / 2 < _
    obtain hs | hs := hs
    · linarith [norm_sub_norm_le (-Real.goldenRatio : ℂ) s, norm_sub_rev (-Real.goldenRatio : ℂ) s,
        h2.1]
    · linarith [norm_sub_norm_le s (-Real.goldenRatio : ℂ), h2.2]
  filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with a ha
  simp [holeAngle, ha]

private theorem factor_ne_zero {s : ℂ} (hs : ‖s‖ = 1 ∨ 4 ≤ ‖s‖) : holeFactor s ≠ 0 := fun h => by
  have h1 := golden_mem
  rw [eq_of_factor (by obtain h | h := hs <;> linarith) h, norm_golden] at hs
  obtain h | h := hs
  · linarith [h1.1]
  · linarith [h1.2]

private theorem norm_sqrt_five : ‖(√5 : ℂ)‖ ≤ 9 / 4 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact Real.sqrt_le_iff.2 (by norm_num)

private def holeLead (s : ℂ) : ℂ := s + holeCut s * (√5 + s⁻¹)

private theorem holeLead_ne_zero {s : ℂ} (hs : 9 / 10 < ‖s‖) : holeLead s ≠ 0 := by
  by_cases h3 : ‖s‖ ≤ 3
  · rw [holeLead, holeCut_eq_zero h3]
    simpa using ne_zero hs
  · intro h
    have h1 : ‖(√5 : ℂ) + s⁻¹‖ ≤ 9 / 4 + 1 / 3 := by
      refine norm_add_le_of_le norm_sqrt_five ?_
      rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have h2 : ‖(holeCut s : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, holeCut, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have h4 := norm_mul_le_of_le h2 h1
    rw [← norm_neg, ← eq_neg_of_add_eq_zero_left h] at h4
    linarith

private theorem isTurnModel : IsTurnModel {s | 9 / 10 < ‖s‖} holeTangent
    (turnField holeCoord holeFactor holeAngle holeRadius)
    (termField holeCoord holeFactor holeAngle) fun s => holeLead s • holeRadius s -
      (holeLead s * ((holeAngle s - -I) / holeFactor s)) • ![0, 0, 1] := by
  have h1 : ContDiff ℝ ∞ fun s => (holeCut s : ℂ) := ofRealCLM.contDiff.comp contDiff_cut
  have h2 : ContDiffOn ℝ ∞ holeLead {s | 9 / 10 < ‖s‖} := contDiffOn_id.add (h1.contDiffOn.mul
    (contDiffOn_const.add (contDiffOn_id.inv fun s hs => ne_zero hs)))
  refine isTurnData.isTurnModel h2 (h2.mul (isTurnData.contDiffOn_sub_div fun s hs h0 => ?_))
    fun s hs => ⟨.inl (holeLead_ne_zero hs), ?_, ?_⟩
  · exact (eventually_angle hs h0).self_of_nhds
  · by_cases h0 : holeFactor s = 0
    · simp [h0, (eventually_angle hs h0).self_of_nhds]
    · field_simp
      ring
  · linear_combination (holeLead s / holeFactor s) * I_mul_I

private theorem holeTurn {s : ℂ} (hs : ‖s‖ = 1 ∨ 4 ≤ ‖s‖) :
    turnField holeCoord holeFactor holeAngle holeRadius s (holeRadius s) =
        (holeFactor s)⁻¹ • ![0, 0, 1] ∧
      turnField holeCoord holeFactor holeAngle holeRadius s ![0, 0, 1] =
        -(holeFactor s • holeRadius s) ∧
      termField holeCoord holeFactor holeAngle s = 0 ∧ (holeAngle s - -I) / holeFactor s =
        I * (holeFactor s)⁻¹ := by
  have hs' : 9 / 10 < ‖s‖ := by obtain h | h := hs <;> linarith
  have hθ := holeAngle_eventuallyEq hs
  have hθ0 : holeAngle s = 0 := hθ.self_of_nhds
  obtain ⟨h1, h2⟩ := isTurnData.coord_radius s hs'
  refine ⟨?_, ?_, ContinuousLinearMap.ext fun v => ?_, ?_⟩
  · rw [turnField_apply, h1, h2, hθ0]
    simp
  · rw [turnField_apply, isTurnData.coord_last s hs', hθ0]
    simp
  · rw [termField_apply, hθ.fderiv_eq]
    simp
  · rw [hθ0, zero_sub, neg_neg, div_eq_mul_inv]

private theorem factor_of_norm_eq {s : ℂ} (hs : ‖s‖ = 1) :
    s⁻¹ = conj s ∧ holeFactor s = (2 * s.re + √5 : ℝ) := by
  have h1 : s⁻¹ = conj s := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hs]
    simp
  refine ⟨h1, ?_⟩
  rw [holeFactor, h1, add_right_comm, Complex.add_conj]
  push_cast
  rfl

private theorem isHoleModel : IsHoleModel (turnField holeCoord holeFactor holeAngle holeRadius)
    (termField holeCoord holeFactor holeAngle) fun s => holeLead s • holeRadius s -
      (holeLead s * ((holeAngle s - -I) / holeFactor s)) • ![0, 0, 1] := by
  refine ⟨isTurnModel, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := holeTurn (.inr hs)
    have hx := factor_ne_zero (.inr hs)
    have hp : holeLead s = holeFactor s := by
      simp [holeLead, holeFactor, holeCut_eq_one hs, add_assoc]
    intro q
    have hq : q • ![1, I, 0] = holeFactor s • holeRadius s := by
      have hs0 : s ≠ 0 := norm_pos_iff.1 (by linarith)
      have h5 : q = holeFactor s * s⁻¹ := by
        simp only [q, holeFactor]
        field_simp
      have h6 : holeRadius s = s⁻¹ • ![1, I, 0] := by simp [holeRadius, holeCut_eq_one hs]
      rw [h5, h6, smul_smul]
    refine ⟨?_, h2.trans (congrArg _ hq.symm), h3, ?_⟩
    · rw [hq, map_smul, h1, smul_inv_smul₀ hx]
    · dsimp only
      rw [hq, h4, hp, mul_left_comm, mul_inv_cancel₀ hx, mul_one]
  · obtain ⟨h1, h2, h3, h4⟩ := holeTurn (.inl hs)
    obtain ⟨hs0, hx⟩ := factor_of_norm_eq hs
    have hε : ![(s.re : ℂ), s.im, 0] = holeRadius s := by
      rw [holeRadius, holeCut_eq_zero (hs.trans_le (by norm_num)), hs0, Complex.re_eq_add_conj,
        Complex.im_eq_sub_conj, mul_comm 2 I, ← div_div, Complex.div_I]
      ext i
      fin_cases i <;> simp <;> ring
    have hp : holeLead s = s := by simp [holeLead, holeCut_eq_zero (hs.trans_le (by norm_num))]
    have hpos : 0 < 2 * s.re + √5 := by
      linarith [(Real.lt_sqrt zero_le_two).2 (by norm_num : (2 : ℝ) ^ 2 < 5), neg_abs_le s.re,
        Complex.abs_re_le_norm s]
    refine ⟨(2 * s.re + √5)⁻¹, inv_pos.2 hpos, ?_, ?_, ?_⟩
    · rw [hε, h1, hx, Complex.ofReal_inv]
    · rw [hε, h2, hx, Complex.ofReal_inv, inv_inv]
    · dsimp only
      rw [hε, hp, h4, hx, Complex.ofReal_inv, smul_sub, smul_smul, mul_comm I]

/-- With this function the term is real on the boundary circle. -/
private def holeShift (s : ℂ) : ℂ := I * (Real.goldenRatio - 1 - s) / (s + Real.goldenRatio - 1)

private theorem add_shift {s : ℂ} (hs : ‖s‖ = 1 ∨ 4 ≤ ‖s‖) :
    (holeAngle s - -I) / holeFactor s + holeShift s = I * (s⁻¹ - s) / holeFactor s := by
  have hs' : 9 / 10 < ‖s‖ := by obtain h | h := hs <;> linarith
  have h1 := factor_ne_zero hs
  have h2 := add_golden_ne_zero hs'
  have h3 := mul_factor (ne_zero hs')
  have h4 := golden_sq
  rw [(holeTurn hs).2.2.2, holeShift]
  generalize (Real.goldenRatio : ℂ) = k at *
  have h5 : s * (s + k - 1) ≠ 0 := mul_ne_zero (ne_zero hs') h2
  refine mul_left_cancel₀ (mul_ne_zero h5 h1) ?_
  have h6 : s * (s + k - 1) * holeFactor s *
      (I * (holeFactor s)⁻¹ + I * (k - 1 - s) / (s + k - 1)) =
        I * (s * (s + k - 1) + (k - 1 - s) * (s * holeFactor s)) := by
    field_simp
  have h7 : s * (s + k - 1) * holeFactor s * (I * (s⁻¹ - s) / holeFactor s) =
      I * ((1 - s ^ 2) * (s + k - 1)) := by
    field_simp [ne_zero hs']
  rw [h6, h7, h3]
  linear_combination I * (s + k - 1) * h4

private theorem norm_shift {s : ℂ} (hs : 8 ≤ ‖s‖) :
    ‖I * (s⁻¹ - s) / holeFactor s + I - I * √5 / s‖ ≤ 6 / ‖s‖ ^ 2 := by
  have h0 : s ≠ 0 := norm_pos_iff.1 (by linarith)
  have h1 := factor_ne_zero (.inr (by linarith : 4 ≤ ‖s‖))
  have h2 : I * (s⁻¹ - s) / holeFactor s + I - I * √5 / s =
      -I * (3 * s + √5) / (s ^ 2 * holeFactor s) := by
    have h3 : s * holeFactor s = s ^ 2 + √5 * s + 1 := by
      rw [holeFactor]
      field_simp
    have h4 : (√5 : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have h5 : (I * (s⁻¹ - s) / holeFactor s + I - I * √5 / s) * (s ^ 2 * holeFactor s) =
        I * (s - s ^ 3) + I * (s - √5) * (s * holeFactor s) := by
      field_simp
      ring
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 h0) h1), h5, h3]
    linear_combination (-I * s) * h4
  have h3 : ‖-I * (3 * s + √5)‖ ≤ 3 * ‖s‖ + 9 / 4 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact norm_add_le_of_le (by simp) norm_sqrt_five
  have h4 : ‖s‖ ≤ ‖holeFactor s‖ + 9 / 4 + 1 / 8 := by
    have h6 : ‖s⁻¹‖ ≤ 1 / 8 := by
      rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have h7 : s = holeFactor s - √5 - s⁻¹ := by
      rw [holeFactor]
      ring
    exact (congrArg norm h7).trans_le
      (norm_sub_le_of_le (norm_sub_le_of_le le_rfl norm_sqrt_five) h6)
  rw [h2, norm_div, norm_mul (s ^ 2), norm_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ‖s‖]

private theorem splitsHole : SplitsHole (termField holeCoord holeFactor holeAngle) := by
  intro ρ hρ
  refine ⟨500 / ρ + 21 + ρ, (ρ / 16) ^ 2, by positivity, ?_⟩
  intro r hr t ht w A φ hw hd h0
  have hr' := Real.sqrt_pos.2 hr.1
  have hrr := Real.mul_self_sqrt hr.1.le
  have hδ : √r < ρ / 16 := (Real.sqrt_lt' (by positivity)).2 hr.2
  have hr1 : (√r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  have hn (a : ℂ) : ‖a / √r‖ = ‖a‖ / √r := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr'.le]
  have hA {a : ℂ} (ha : √r ≤ ‖a‖) : 9 / 10 < ‖a / √r‖ := by
    rw [hn]
    exact (by norm_num : (9 / 10 : ℝ) < 1).trans_le ((one_le_div hr').2 ha)
  have hb (s : ℂ) (hs : s ∈ {s : ℂ | 9 / 10 < ‖s‖}) (h : holeFactor s = 0) : holeAngle s = -I :=
    (eventually_angle hs h).self_of_nhds
  have hm {s : ℂ} (hs : 9 / 10 < ‖s‖) : DifferentiableAt ℂ holeShift s :=
    ((differentiableAt_id.const_sub _).const_mul I).div
      ((differentiableAt_id.add_const _).sub_const 1) (add_golden_ne_zero hs)
  let κ (a : ℂ) : ℂ :=
    ((holeAngle (a / √r) - -I) / holeFactor (a / √r) + holeShift (a / √r)) / √r
  have hφ (a : ℂ) : φ a = √r * holeCoord (a / √r) (w a) := by
    have h1 : (r : ℂ) = √r * √r := by exact_mod_cast hrr.symm
    simp only [φ, holeCoord_apply, h1]
    field_simp
    ring
  have hk : Continuous fun a : ℂ => a / √r := continuous_id.div_const _
  have hw' (i : Fin 3) : ContinuousOn (fun a => w a i) A :=
    (continuous_apply i).comp_continuousOn hw
  have hφw : ContinuousOn φ A := by
    refine (continuousOn_id.mul (((hw' 0).sub (continuousOn_const.mul (hw' 1))).div_const 2)).add
      ((continuousOn_const.div continuousOn_id fun a ha => ?_).mul
        (((hw' 0).add (continuousOn_const.mul (hw' 1))).div_const 2))
    exact norm_pos_iff.1 (hr'.trans_le ha.1)
  have hκ : ContinuousOn κ A := by
    refine (((isTurnData.contDiffOn_sub_div hb).continuousOn.comp hk.continuousOn
      fun a ha => hA ha.1).add fun a ha => ?_).div_const _
    exact ((hm (hA ha.1)).continuousAt.comp_of_eq hk.continuousAt rfl).continuousWithinAt
  refine exists_circleSections hρ ⟨hr.1, hr.2.trans_le (by nlinarith)⟩ ht hφw (hw' 2) hκ
    (fun a ha ha' => ?_) (fun a ha => ?_) (k := I * √5) (by simpa using norm_sqrt_five)
      fun a ha => ?_
  · obtain ⟨h1, h2⟩ := hd a ⟨ha.le, ha'⟩ ha
    obtain ⟨h3, h4⟩ := isTurnData.differentiableAt hb (hA ha.le) (hm (hA ha.le)) h1 h2
    constructor
    · rw [funext hφ]
      exact h3.const_mul _
    · convert h4 using 4
      simp only [κ, hφ]
      field_simp
  · obtain ⟨h1, h2⟩ := h0 a ⟨ha.ge, by linarith⟩ ha
    have h3 : ‖a / √r‖ = 1 := by rw [hn, ha, div_self hr'.ne']
    obtain ⟨h4, h5⟩ := factor_of_norm_eq h3
    refine ⟨h1, h2, ?_⟩
    have h6 : κ a = ((2 * (a / √r).im / (2 * (a / √r).re + √5) / √r : ℝ) : ℂ) := by
      simp only [κ]
      rw [add_shift (.inl h3), h4, h5, ← neg_sub, Complex.sub_conj]
      push_cast
      linear_combination (-2 * (a / √r).im / (2 * (a / √r).re + √5) / √r : ℂ) * I_mul_I
    rw [h6, Complex.ofReal_im]
  · have h1 : 8 ≤ ‖a / √r‖ := by
      rw [hn, le_div_iff₀ hr']
      linarith
    have h2 : κ a + I / √r - I * √5 / a = (I * ((a / √r)⁻¹ - a / √r) / holeFactor (a / √r) + I -
        I * √5 / (a / √r)) / √r := by
      simp only [κ]
      rw [add_shift (.inr (by linarith))]
      field_simp
    rw [h2, norm_div, Complex.norm_real, Real.norm_of_nonneg hr'.le, div_le_iff₀ hr']
    refine (norm_shift h1).trans_eq ?_
    rw [hn]
    field_simp

/-- **The model of a hole.** -/
theorem exists_isHoleModel : ∃ N W e, IsHoleModel N W e ∧ SplitsHole W :=
  ⟨_, _, _, isHoleModel, splitsHole⟩

end BareCurves
