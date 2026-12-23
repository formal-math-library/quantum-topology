/-
The motion of the points which turns the direction of an equivariant function near an orbit.
-/
import Canon.Lemmas.CassonGordon.Section.PhaseField
import Canon.Lemmas.CassonGordon.Section.Tube
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The flow which turns the direction

The flow of the field of `Canon.Lemmas.CassonGordon.Section.PhaseField` turns the direction by
the time as long as the turned direction stays in the neighbourhood of the regular orbit, and it
turns the value itself where the norm is small.

## Main result

* `Manifold.exists_phase_flow`: the flow.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Topology

noncomputable section

namespace Manifold

variable {G : Type*} [CommGroup G] [Fintype G] (χ : G →* Circle)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MulAction G N]
  {M : Type*} [TopologicalSpace M] [CompactSpace M]

/-- **The flow which turns the direction.** -/
theorem exists_phase_flow (hsm : ∀ g : G, ContMDiff I I ∞ (g • · : N → N)) {e : N → M}
    (he : IsOpenEmbedding e) (s : C(M, ℂ)) (hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ (s ∘ e))
    (hseq : ∀ (g : G) y, s (e (g • y)) = χ g * s (e y))
    (hC : ∀ x ∉ range e, ∃ g : G, ‖s x‖⁻¹ • s x = (χ g : ℂ))
    (hreg : ∀ y, ‖s (e y)‖ ≤ 2 → Surjective (mfderiv I 𝓘(ℝ, ℂ) (s ∘ e) y)) :
    ∃ (c : Circle) (O : Set ℂ) (Φ : ℝ → N → N),
      IsOpen O ∧ (∀ g : G, (χ g * c : ℂ) ∈ O) ∧ (∀ g : G, (χ g : ℂ) ∉ O) ∧
      Continuous (fun p : ℝ × N => Φ p.1 p.2) ∧ (∀ y, Φ 0 y = y) ∧
      ∀ y (a : ℝ), 1 / 2 ≤ ‖s (e y)‖ →
        (∀ t ∈ uIcc 0 a, Complex.exp (t * Complex.I) * (‖s (e y)‖⁻¹ • s (e y)) ∈ O) →
        ‖s (e (Φ a y))‖⁻¹ • s (e (Φ a y)) =
            Complex.exp (a * Complex.I) * (‖s (e y)‖⁻¹ • s (e y)) ∧
          1 / 2 ≤ ‖s (e (Φ a y))‖ ∧
          (‖s (e y)‖ < 3 / 2 → s (e (Φ a y)) = Complex.exp (a * Complex.I) * s (e y)) := by
  obtain ⟨c, O, μ, W, K, hO, hcO, hχO, hμ1, hK, hW0, hWsm, hWim, hWband⟩ :=
    exists_phase_field χ hsm he s hs hseq hC hreg
  obtain ⟨Φ, hΦsm, hΦ0, hΦc, -, -, -, -⟩ :=
    exists_contMDiff_flow hWsm hK (fun x _ => BoundarylessManifold.isInteriorPoint) hW0
  refine ⟨c, O, Φ, hO, hcO, hχO, hΦsm.continuous, hΦ0, fun y a hy hseg => ?_⟩
  let σ : N → ℂ := s ∘ e
  let u : ℝ → ℂ := fun t => σ (Φ t y)
  have hu0 : u 0 = s (e y) := congrArg σ (hΦ0 y)
  have huc : Continuous u := hs.continuous.comp
    (hΦsm.comp (contMDiff_id.prodMk contMDiff_const)).continuous
  let D : ℝ → ℂ := fun t =>
    DFunLike.coe (F := E →L[ℝ] ℂ) (mfderiv I 𝓘(ℝ, ℂ) σ (Φ t y)) (W (Φ t y))
  have hud : ∀ t, HasDerivAt u (D t) t := fun t => by
    have h := ((hs.mdifferentiableAt (by simp) (x := Φ t y)).hasMFDerivAt).comp t (hΦc y t)
    refine hasDerivAt_iff_hasFDerivAt.2
      ((hasMFDerivAt_iff_hasFDerivAt.1 h).congr_fderiv (ContinuousLinearMap.ext_ring ?_))
    show DFunLike.coe (F := E →L[ℝ] ℂ) (mfderiv I 𝓘(ℝ, ℂ) σ (Φ t y)) ((1 : ℝ) • W (Φ t y)) =
      (1 : ℝ) • D t
    rw [one_smul, one_smul]
  -- where the norm is small it does not change
  have hconst : ∀ t r, 1 / 3 < ‖u t‖ → ‖u t‖ < 3 / 2 → ‖u (t + r)‖ = ‖u t‖ := by
    intro t r h1 h2
    have hn : ∀ q, (q, ‖u (t + q)‖ ^ 2) ∈ Prod.snd ⁻¹' Ioo (1 / 9 : ℝ) (9 / 4) →
        HasDerivAt (fun q => ‖u (t + q)‖ ^ 2) 0 q := by
      rintro q ⟨hq1, hq2⟩
      have hq1' : 1 / 3 < ‖u (t + q)‖ := by nlinarith [norm_nonneg (u (t + q))]
      have hq2' : ‖u (t + q)‖ < 3 / 2 := by nlinarith [norm_nonneg (u (t + q))]
      have h := ((hud (t + q)).comp_const_add t q).norm_sq
      convert h using 1
      have hD : D (t + q) = μ (‖u (t + q)‖⁻¹ • u (t + q)) • (Complex.I * u (t + q)) :=
        hWband _ hq1' hq2'
      rw [hD, inner_smul_right, Complex.inner]
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
        Complex.I_im]
      ring
    have hc : Continuous fun q => ‖u (t + q)‖ ^ 2 := by fun_prop
    have h := eq_add_smul_of_hasDerivAt hc
      (isOpen_Ioo.preimage continuous_snd) hn (r := r) fun q _ => by
        simp only [mem_preimage, smul_zero, add_zero, mem_Ioo]
        constructor <;> nlinarith [norm_nonneg (u t)]
    simp only [smul_zero, add_zero] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  -- so it stays away from zero
  have hlow : ∀ t, 1 / 2 ≤ ‖u t‖ := by
    intro t
    rcases lt_or_ge ‖u 0‖ (3 / 2) with h | h
    · have h1 := hconst 0 t (by rw [hu0]; linarith) h
      rw [zero_add] at h1
      rw [h1, hu0]
      exact hy
    · by_contra hcon
      rw [not_le] at hcon
      obtain ⟨q, -, hq⟩ := intermediate_value_uIcc (huc.norm.continuousOn (s := uIcc t 0))
        (show (1 : ℝ) ∈ uIcc ‖u t‖ ‖u 0‖ from ⟨inf_le_left.trans (by linarith),
          le_trans (by linarith) le_sup_right⟩)
      have hq' : ‖u q‖ = 1 := hq
      have h1 := hconst q (-q) (by rw [hq']; norm_num) (by rw [hq']; norm_num)
      rw [add_neg_cancel, hq'] at h1
      linarith
  -- the direction
  let w : ℝ → ℂ := fun t => Complex.exp (-(t * Complex.I)) * (‖u t‖⁻¹ • u t)
  have hne : ∀ t, u t ≠ 0 := fun t => norm_pos_iff.1 (by linarith [hlow t])
  have hwc : Continuous w := (by fun_prop : Continuous fun t : ℝ =>
    Complex.exp (-(t * Complex.I))).mul ((huc.norm.inv₀ fun t => norm_ne_zero_iff.2 (hne t)).smul huc)
  have hcancel : ∀ (t : ℝ) (z : ℂ),
      Complex.exp (t * Complex.I) * (Complex.exp (-(t * Complex.I)) * z) = z := fun t z => by
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hwd : ∀ t, (t, w t) ∈ {p : ℝ × ℂ | Complex.exp (p.1 * Complex.I) * p.2 ∈ O} →
      HasDerivAt w 0 t := by
    intro t ht
    have hμt : μ (‖u t‖⁻¹ • u t) = 1 := hμ1 _ (by
      have h : Complex.exp (t * Complex.I) * w t ∈ O := ht
      rwa [show Complex.exp (t * Complex.I) * w t = ‖u t‖⁻¹ • u t from hcancel t _] at h)
    have him : (conj (u t) * D t).im = ‖u t‖ ^ 2 := by
      have := hWim (Φ t y) (show 1 / 3 < ‖u t‖ by linarith [hlow t])
      rw [show μ (‖s (e (Φ t y))‖⁻¹ • s (e (Φ t y))) = 1 from hμt, one_mul] at this
      exact this
    have hdir : HasDerivAt (fun t => ‖u t‖⁻¹ • u t) (Complex.I * (‖u t‖⁻¹ • u t)) t := by
      have h := ((contDiffAt_inv_norm_smul (hne t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        t (hud t)
      refine h.congr_deriv ?_
      rw [eq_smul_add_smul_mul_I (hne t) (D t), fderiv_inv_norm_smul (hne t), him,
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 (hne t))), one_smul]
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-(t * Complex.I)))
        (Complex.exp (-(t * Complex.I)) * -Complex.I) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).neg.cexp
    exact (hexp.mul hdir).congr_deriv (by ring)
  have hseg' : ∀ t ∈ uIcc 0 a, (t, w 0 + t • (0 : ℂ)) ∈
      {p : ℝ × ℂ | Complex.exp (p.1 * Complex.I) * p.2 ∈ O} := by
    intro t ht
    show Complex.exp (t * Complex.I) * (w 0 + t • (0 : ℂ)) ∈ O
    simpa [w, hu0] using hseg t ht
  have hw := eq_add_smul_of_hasDerivAt hwc (hO.preimage (by fun_prop)) hwd hseg'
  rw [smul_zero, add_zero] at hw
  have hdir : ‖u a‖⁻¹ • u a = Complex.exp (a * Complex.I) * (‖s (e y)‖⁻¹ • s (e y)) := by
    rw [← hcancel a (‖u a‖⁻¹ • u a)]
    show Complex.exp (a * Complex.I) * w a = _
    rw [hw]
    simp [w, hu0]
  refine ⟨hdir, hlow a, fun h => ?_⟩
  have h1 := hconst 0 a (by rw [hu0]; linarith) (by rwa [hu0])
  rw [zero_add, hu0] at h1
  show u a = _
  calc u a = ‖u a‖ • (‖u a‖⁻¹ • u a) := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hne a)), one_smul]
    _ = _ := by
        rw [hdir, h1, ← mul_smul_comm, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 (hu0 ▸ hne 0)), one_smul]

end Manifold
