/-
The complex structure pulled back by a map that is close to the identity.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Stab.CayleyTransform
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Multiplication by `i` conjugated by `1 + M`

For a real linear map `M` with `1 + M` invertible, `(1 + M)⁻¹ i (1 + M)` is the complex
structure for which `1 + M` is complex linear.  When `M` is small it is close to `i`, so on the
plane times the plane it is tamed by the product of two invariant forms of comparable size.

## Main results

* `FloerAnalysis.Stab.conjI`: the conjugate; `FloerAnalysis.Stab.one_add_mul_conjI`: its
  defining property; `FloerAnalysis.Stab.norm_conjI_sub_le`: it is close to `i`.
* `FloerAnalysis.Stab.conjI_pos`: the taming on the product of two planes.
-/

open scoped ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.Stab

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  {M : E →L[ℝ] E}

/-- The endomorphism `(1 + M)⁻¹ i (1 + M)`, given by its deviation from `i`. -/
def conjI (M : E →L[ℝ] E) : E →L[ℝ] E :=
  Scaling.ofDeviation (Ring.inverse (1 + M) - 1)

omit [FiniteDimensional ℝ E] in
/-- The conjugate, written out. -/
theorem conjI_eq (hu : IsUnit (1 + M)) :
    conjI M = Ring.inverse (1 + M) * Scaling.mulI E * (1 + M) := by
  rw [conjI, Scaling.ofDeviation, add_sub_cancel]
  obtain ⟨u, hu⟩ := hu
  rw [← hu, Ring.inverse_unit, Ring.inverse_unit, inv_inv]

omit [FiniteDimensional ℝ E] in
/-- The map `1 + M` carries the conjugate to `i`. -/
theorem one_add_mul_conjI (hu : IsUnit (1 + M)) :
    (1 + M) * conjI M = Scaling.mulI E * (1 + M) := by
  rw [conjI_eq hu, ← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]

omit [FiniteDimensional ℝ E] in
/-- The conjugate squares to `-1`. -/
theorem conjI_mul_self (hu : IsUnit (1 + M)) : conjI M * conjI M = -1 := by
  refine Scaling.ofDeviation_mul_self ?_
  rw [add_sub_cancel]
  exact hu.ringInverse

omit [FiniteDimensional ℝ E] in
/-- A complex linear map conjugates `i` to `i`. -/
theorem conjI_of_commute (hu : IsUnit (1 + M)) (h : Scaling.mulI E * M = M * Scaling.mulI E) :
    conjI M = Scaling.mulI E := by
  rw [conjI_eq hu, mul_assoc, mul_add, mul_one, h,
    show Scaling.mulI E + M * Scaling.mulI E = (1 + M) * Scaling.mulI E by rw [add_mul, one_mul],
    ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

/-- `1 + M` is invertible for `M` of norm at most `1 / 2`. -/
theorem isUnit_one_add_of_norm_le (hM : ‖M‖ ≤ 1 / 2) : IsUnit (1 + M) := by
  refine Scaling.isUnit_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  have h1 : v = -M v := eq_neg_of_add_eq_zero_left hv
  have h2 : ‖v‖ ≤ 1 / 2 * ‖v‖ := by
    conv_lhs => rw [h1, norm_neg]
    exact (M.le_opNorm v).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg v))
  exact norm_le_zero_iff.1 (by linarith)

/-- For small `M` the conjugate is close to `i`. -/
theorem norm_conjI_sub_le (hM : ‖M‖ ≤ 1 / 2) : ‖conjI M - Scaling.mulI E‖ ≤ 4 * ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set w := (conjI M - Scaling.mulI E) v with hw
  have hI : ∀ z : E, ‖Scaling.mulI E z‖ = ‖z‖ := fun z => by
    show ‖Complex.I • z‖ = _
    rw [norm_smul, Complex.norm_I, one_mul]
  have hkey : w = Scaling.mulI E (M v) - M (Scaling.mulI E v) - M w := by
    have h := ContinuousLinearMap.ext_iff.1 (one_add_mul_conjI (isUnit_one_add_of_norm_le hM)) v
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, add_apply,
      one_apply_eq_self, map_add] at h
    rw [hw, sub_apply, map_sub, eq_sub_iff_add_eq'.2 h]
    abel
  have h1 : ‖w‖ ≤ ‖M‖ * ‖v‖ + ‖M‖ * ‖v‖ + ‖M‖ * ‖w‖ := by
    calc ‖w‖ = ‖Scaling.mulI E (M v) - M (Scaling.mulI E v) - M w‖ := by rw [← hkey]
      _ ≤ ‖Scaling.mulI E (M v)‖ + ‖M (Scaling.mulI E v)‖ + ‖M w‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := by
        refine add_le_add (add_le_add ?_ ?_) (M.le_opNorm _)
        · rw [hI]
          exact M.le_opNorm v
        · exact (M.le_opNorm _).trans (le_of_eq (by rw [hI]))
  nlinarith [norm_nonneg w, norm_nonneg v, norm_nonneg M]

/-- The conjugate is smooth in `M` where `1 + M` is invertible. -/
theorem contDiffAt_conjI (hu : IsUnit (1 + M)) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (conjI (E := E)) M := by
  have hinv : ContDiffAt ℝ n (Ring.inverse (M₀ := E →L[ℝ] E)) (1 + M) := by
    obtain ⟨u, hu⟩ := hu
    rw [← hu]
    exact u.contDiffAt_ringInverse
  have h : ContDiffAt ℝ n (fun m : E →L[ℝ] E => Ring.inverse (1 + m) - 1) M :=
    (ContDiffAt.comp M (g := Ring.inverse (M₀ := E →L[ℝ] E)) (f := fun m : E →L[ℝ] E => 1 + m)
      hinv (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const
  refine ContDiffAt.comp M (g := Scaling.ofDeviation (E := E))
    (f := fun m : E →L[ℝ] E => Ring.inverse (1 + m) - 1) (Scaling.contDiffAt_ofDeviation ?_) h
  rw [add_sub_cancel]
  exact hu.ringInverse

end General

open scoped InnerProductSpace

/-- A symmetric form of the plane invariant under `i` is a multiple of the inner product. -/
theorem invariantForm_apply {B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hs : ∀ v w, B v w = B w v)
    (hI : ∀ v w : ℂ, B (Complex.I * v) (Complex.I * w) = B v w) (v w : ℂ) :
    B v w = B 1 1 * ⟪v, w⟫_ℝ := by
  have hII : B Complex.I Complex.I = B 1 1 := by simpa using hI 1 1
  have h1I : B 1 Complex.I = 0 := by
    have h := hI 1 Complex.I
    rw [mul_one, Complex.I_mul_I, map_neg, hs] at h
    linarith
  have hdec : ∀ z : ℂ, z = z.re • (1 : ℂ) + z.im • Complex.I := fun z => by
    simp [Complex.real_smul, Complex.re_add_im]
  conv_lhs => rw [hdec v, hdec w]
  simp only [map_add, map_smul, add_apply, smul_apply, hs Complex.I 1, h1I, hII, smul_eq_mul,
    Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **Taming on the product of two planes.**  A map close to `i` is tamed by the sum of two
invariant forms whose sizes lie in `[m, K]`. -/
theorem conjI_pos {B₁ B₂ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hs₁ : ∀ v w, B₁ v w = B₁ w v)
    (hs₂ : ∀ v w, B₂ v w = B₂ w v)
    (hI₁ : ∀ v w : ℂ, B₁ (Complex.I * v) (Complex.I * w) = B₁ v w)
    (hI₂ : ∀ v w : ℂ, B₂ (Complex.I * v) (Complex.I * w) = B₂ v w) {m K : ℝ}
    (h₁ : B₁ 1 1 ∈ Set.Icc m K) (h₂ : B₂ 1 1 ∈ Set.Icc m K) (hm : 0 < m) {M : ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hM : ‖M‖ ≤ 1 / 2) (hMK : 8 * K * ‖M‖ < m) {v : ℂ × ℂ} (hv : v ≠ 0) :
    0 < B₁ (Complex.I * v.1) (conjI M v).1 + B₂ (Complex.I * v.2) (conjI M v).2 := by
  set e := (conjI M - Scaling.mulI (ℂ × ℂ)) v with he
  have hnum : conjI M v = (Complex.I * v.1, Complex.I * v.2) + e := by
    rw [he, sub_apply]
    exact (add_sub_cancel (Scaling.mulI (ℂ × ℂ) v) _).symm
  have heb : ‖e‖ ≤ 4 * ‖M‖ * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (norm_conjI_sub_le hM) (norm_nonneg v))
  have hterm : ∀ {B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ}, (∀ a b, B a b = B b a) →
      (∀ a b : ℂ, B (Complex.I * a) (Complex.I * b) = B a b) → B 1 1 ∈ Set.Icc m K →
      ∀ a ε : ℂ, ‖a‖ ≤ ‖v‖ → ‖ε‖ ≤ ‖e‖ →
        m * ‖a‖ ^ 2 - K * (4 * ‖M‖ * ‖v‖ ^ 2) ≤ B (Complex.I * a) (Complex.I * a + ε) := by
    intro B hs hI hB a ε ha hε
    rw [invariantForm_apply hs hI, inner_add_right, real_inner_self_eq_norm_sq, norm_mul,
      Complex.norm_I, one_mul]
    have hc := abs_le.1 (abs_real_inner_le_norm (Complex.I * a) ε)
    rw [norm_mul, Complex.norm_I, one_mul] at hc
    have h4 : ‖a‖ * ‖ε‖ ≤ 4 * ‖M‖ * ‖v‖ ^ 2 := by
      calc ‖a‖ * ‖ε‖ ≤ ‖v‖ * (4 * ‖M‖ * ‖v‖) :=
            mul_le_mul ha (hε.trans heb) (norm_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    nlinarith [hB.1, hB.2, hc.1, sq_nonneg ‖a‖, norm_nonneg M, sq_nonneg ‖v‖]
  have ha₁ := hterm hs₁ hI₁ h₁ v.1 e.1 (norm_fst_le v) (norm_fst_le e)
  have ha₂ := hterm hs₂ hI₂ h₂ v.2 e.2 (norm_snd_le v) (norm_snd_le e)
  rw [hnum]
  have hmax : ‖v‖ ^ 2 ≤ ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
    rw [Prod.norm_def]
    rcases max_cases ‖v.1‖ ‖v.2‖ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖]
  have hpos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  simp only [Prod.fst_add, Prod.snd_add] at *
  nlinarith

end FloerAnalysis.Stab
