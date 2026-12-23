/-
Absorbing perturbations of the Cauchy-Riemann operator on small discs.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth.DifferenceQuotient

/-!
# Absorption on small discs

A map supported in a small disc whose `∂ₛ + i ∂ₜ` is bounded by a small multiple of its
derivative, by its values times a function that is small in `L^p` against a power of the radius,
and by a function `F`, has derivatives bounded in `L^p` and values bounded uniformly by `F`.
The difference quotient of a quasilinear equation is compared with its linearisation, with an
error governed by the oscillation of the derivatives of the coefficients.
-/

open MeasureTheory Filter Set Metric
open Complex (I)
open scoped Topology ENNReal NNReal ContDiff

noncomputable section

namespace FloerAnalysis.GLUA

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
  {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A pointwise bound by two functions in `L^p` bounds the norm by the sum of their norms. -/
theorem toReal_eLpNorm_le_add {G : Type*} [NormedAddCommGroup G] (hp : 1 ≤ p) {f : α → E}
    {a : α → F} {b : α → G} (ha : MemLp a p μ) (hb : MemLp b p μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖a x‖ + ‖b x‖) :
    (eLpNorm f p μ).toReal ≤ (eLpNorm a p μ).toReal + (eLpNorm b p μ).toReal := by
  rw [← ENNReal.toReal_add ha.eLpNorm_lt_top.ne hb.eLpNorm_lt_top.ne]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha.eLpNorm_lt_top.ne, hb.eLpNorm_lt_top.ne⟩) ?_
  refine (eLpNorm_mono_ae_real (g := fun x => ‖a x‖ + ‖b x‖) h).trans ?_
  refine (eLpNorm_add_le ha.1.norm hb.1.norm hp).trans ?_
  rw [eLpNorm_norm, eLpNorm_norm]

/-- The norm of a real multiple. -/
theorem toReal_eLpNorm_const_mul {c : ℝ} (hc : 0 ≤ c) (f : α → ℝ) :
    (eLpNorm (fun x => c * f x) p μ).toReal = c * (eLpNorm f p μ).toReal := by
  rw [show (fun x => c * f x) = c • f from rfl, eLpNorm_const_smul, ENNReal.toReal_mul]
  simp [abs_of_nonneg hc]

/-- A constant for absorption on discs: with `δ` small against it and `k` small in `L^p` against
a power of the radius, the derivatives and the values of a map supported in the disc are bounded
by `F`. -/
def IsAbsorptionConstant (p : ℝ≥0∞) (d : ℕ) (C : ℝ) : Prop :=
  ∀ (c : ℝ × ℝ) (r δ : ℝ) (f a b : ℝ × ℝ → Fin d → ℂ) (k F : ℝ × ℝ → ℝ),
    0 < r → 0 ≤ δ → C * δ ≤ 1 / 4 → MemLp k p volume → MemLp F p volume →
    C * r ^ (1 - 2 / p.toReal) * (eLpNorm k p volume).toReal ≤ 1 / 4 →
    Continuous f → tsupport f ⊆ closedBall c r → MemLp a p volume → MemLp b p volume →
    HasWeakPartial univ (1, 0) f a → HasWeakPartial univ (0, 1) f b →
    (∀ᵐ x, ‖a x + I • b x‖ ≤ δ * ‖b x‖ + |k x| * ‖f x‖ + |F x|) →
    (∀ x, ‖f x‖ ≤ C * r ^ (1 - 2 / p.toReal) * (eLpNorm F p volume).toReal) ∧
      (eLpNorm a p volume).toReal ≤ C * (eLpNorm F p volume).toReal ∧
      (eLpNorm b p volume).toReal ≤ C * (eLpNorm F p volume).toReal

/-- Absorption on a disc has a constant. -/
theorem exists_absorbed_bound {p : ℝ≥0∞} (hp : 2 < p) (hp' : p ≠ ⊤) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ IsAbsorptionConstant p d C := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_bound_of_small_support hp hp' d
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp.le
  refine ⟨2 * C₀ + 1, by positivity, fun c r δ f a b k F hr hδ hsm hk hF hks hf hsupp ha hb hwa hwb
    hpt => ?_⟩
  obtain ⟨hfs, has, hbs⟩ := hC c r f a b hr hf hsupp ha hb hwa hwb
  set n := (eLpNorm (fun x => a x + I • b x) p volume).toReal
  set N := (eLpNorm F p volume).toReal
  set K := (eLpNorm k p volume).toReal
  set ρ := r ^ (1 - 2 / p.toReal)
  have hn : 0 ≤ n := ENNReal.toReal_nonneg
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hρ : 0 ≤ ρ := Real.rpow_nonneg hr.le _
  set S := C₀ * ρ * n
  have hS : 0 ≤ S := by positivity
  have h1 : n ≤ δ * (eLpNorm b p volume).toReal + S * K + N := by
    refine (toReal_eLpNorm_le_add hp1 (a := fun x => δ * ‖b x‖ + S * |k x|) (b := F)
      ((hb.norm.const_mul δ).add (hk.norm.const_mul S)) hF ?_).trans (add_le_add_left ?_ _)
    · filter_upwards [hpt] with x hx
      refine hx.trans ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ δ * ‖b x‖ + S * |k x|)]
      nlinarith [mul_le_mul_of_nonneg_left (hfs x) (abs_nonneg (k x))]
    · refine (toReal_eLpNorm_le_add hp1 (hb.norm.const_mul δ) (hk.norm.const_mul S)
        (.of_forall fun x => ?_)).trans (le_of_eq ?_)
      · exact norm_add_le _ _
      · rw [toReal_eLpNorm_const_mul hδ, toReal_eLpNorm_const_mul hS, eLpNorm_norm, eLpNorm_norm]
  have h2 : n ≤ 2 * N := by
    have h3 := mul_le_mul_of_nonneg_left hbs hδ
    have h4 : C₀ * δ ≤ 1 / 4 := le_trans (by nlinarith) hsm
    have h5 : C₀ * ρ * K ≤ 1 / 4 := le_trans (by nlinarith [mul_nonneg hρ hK]) hks
    nlinarith [mul_le_mul_of_nonneg_left h4 hn, mul_le_mul_of_nonneg_left h5 hn]
  refine ⟨fun x => ?_, has.trans ?_, hbs.trans ?_⟩
  · refine (hfs x).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hC₀ hρ), mul_nonneg hρ hN]
  · nlinarith
  · nlinarith

variable [NormedSpace ℝ E] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The difference quotient of `x ↦ B x - A x g`, for the increment `h ξ`, minus a linearisation,
is bounded by the distance of the derivatives to it. -/
theorem norm_quotient_sub_linear_le {S : Set E} (hS : Convex ℝ S) {A : E → V →L[ℝ] V} {B : E → V}
    {DA : E → E →L[ℝ] V →L[ℝ] V} {DB : E → E →L[ℝ] V}
    (hA : ∀ z ∈ S, HasFDerivWithinAt A (DA z) S z) (hB : ∀ z ∈ S, HasFDerivWithinAt B (DB z) S z)
    {A₀ : E →L[ℝ] V →L[ℝ] V} {B₀ : E →L[ℝ] V} {η : ℝ}
    (hη : ∀ z ∈ S, ‖DA z - A₀‖ ≤ η ∧ ‖DB z - B₀‖ ≤ η) {x y ξ : E} {h : ℝ} (hh : h ≠ 0)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x - y = h • ξ) (g : V) :
    ‖h⁻¹ • (B x - B y - (A x - A y) g) - (B₀ ξ - A₀ ξ g)‖ ≤ η * ‖ξ‖ * (1 + ‖g‖) := by
  have hb := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le' hB (fun z hz => (hη z hz).2) hy hx
  have ha := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le' hA (fun z hz => (hη z hz).1) hy hx
  rw [hxy, map_smul, norm_smul] at ha hb
  have e : h⁻¹ • (B x - B y - (A x - A y) g) - (B₀ ξ - A₀ ξ g) =
      h⁻¹ • ((B x - B y - h • B₀ ξ) - (A x - A y - h • A₀ ξ) g) := by
    simp only [sub_apply, smul_apply, smul_sub, inv_smul_smul₀ hh]
    abel
  rw [e, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hh)]
  refine (norm_sub_le _ _).trans ((add_le_add hb (ContinuousLinearMap.le_of_opNorm_le _ ha g)).trans
    (le_of_eq ?_))
  ring

/-- The combination of the two cut off partials: small multiples of the derivative, the right
side, and the slope times the map. -/
theorem norm_cut_dbar_le {d : ℕ} {T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hT : ∀ x, ‖I • x - T x‖ ≤ δ * ‖x‖) {χ χs χt : ℝ} {ws wt w R : Fin d → ℂ}
    (heq : ws + T wt = R) :
    ‖(χ • ws + χs • w) + I • (χ • wt + χt • w)‖ ≤
      δ * ‖χ • wt + χt • w‖ + ‖χ • R‖ + (1 + δ) * (|χs| + |χt|) * ‖w‖ := by
  have e : (χ • ws + χs • w) + I • (χ • wt + χt • w) =
      (I • (χ • wt + χt • w) - T (χ • wt + χt • w)) + χ • R + (χs • w + χt • T w) := by
    simp only [← heq, map_add, map_smul, smul_add]
    abel
  have hTw : ‖T w‖ ≤ (1 + δ) * ‖w‖ := by
    have h1 := norm_sub_le (I • w) (I • w - T w)
    rw [sub_sub_cancel, norm_smul, Complex.norm_I, one_mul] at h1
    linarith [hT w]
  rw [e]
  refine norm_add₃_le.trans (add_le_add (add_le_add (hT _) le_rfl) ?_)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_left hTw (abs_nonneg χt), mul_nonneg hδ
    (mul_nonneg (abs_nonneg χs) (norm_nonneg w))]

end FloerAnalysis.GLUA
