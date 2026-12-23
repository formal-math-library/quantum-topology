/-
Equations for small functions on a punctured surface as equations for all functions.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Clamp
import Canon.Lemmas.EmbeddedContact.Nearby.CoordinateTerm
import Canon.Lemmas.EmbeddedContact.Nearby.NearlyLinear

/-!
# Equations for small functions

On a punctured surface with a vector field `Y` without zeros we consider the equations
`df(Y) + i df(i Y) = R (z, f(z), df(Y), df(i Y))`.  If `R` is defined for small vectors only, we
compose it with a map of all vectors to the small ones.  So small solutions are Hölder continuous
with their derivatives.

## Main results

* `EmbeddedContact.exists_jet_clamp`: smooth maps to small vectors.
* `EmbeddedContact.exists_forall_isFullTerm`: terms for small vectors extend to all vectors.
* `EmbeddedContact.exists_forall_norm_discJet_comp_sub_le`: small solutions in a coordinate.
-/

universe u

open Complex FarFloer.Taubes FloerAnalysis MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M}

/-- Terms with a larger slope. -/
theorem IsTameTerm.mono {Y : v.Domain → ℂ} {K ε ε' r : ℝ}
    {R : v.Domain → ℂ × ℂ × ℂ → ℂ} (h : IsTameTerm v Y K ε r R) (hε : ε ≤ ε') :
    IsTameTerm v Y K ε' r R :=
  { h with
    norm_fderiv_snd_le := fun z q P hz hq =>
      (h.norm_fderiv_snd_le z q P hz hq).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg P)) }

/-- **Smooth maps to small vectors** that do not mix the value and the derivatives, with one bound
for the slope. -/
theorem exists_jet_clamp : ∃ C ≥ 1, ∀ {r r₁ : ℝ}, 0 ≤ r → r < r₁ → ∃ χ : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ,
    ContDiff ℝ ∞ χ ∧ (∀ q, ‖q‖ ≤ r → χ q = q) ∧ (∀ q, ‖χ q‖ < r₁) ∧
      ∀ q q', ‖fderiv ℝ χ q q'‖ ≤ C * ‖q'‖ ∧ ‖(fderiv ℝ χ q q').1‖ ≤ C * ‖q'.1‖ := by
  obtain ⟨C, hC, h⟩ := exists_ball_clamp ℂ
  refine ⟨max C 1, le_max_right _ _, fun {r r₁} hr hr₁ => ?_⟩
  obtain ⟨χ, hχ, h1, h2, h3⟩ := h hr hr₁
  have hd (w u : ℂ) : ‖fderiv ℝ χ w u‖ ≤ max C 1 * ‖u‖ :=
    (fderiv ℝ χ w).le_of_opNorm_le ((norm_fderiv_le_of_lip' ℝ hC.le
      (.of_forall fun w' => h3 w' w)).trans (le_max_left _ _)) u
  refine ⟨fun q => (χ q.1, χ q.2.1, χ q.2.2), (hχ.comp contDiff_fst).prodMk
    ((hχ.comp (contDiff_fst.comp contDiff_snd)).prodMk (hχ.comp (contDiff_snd.comp contDiff_snd))),
    fun q hq => ?_, fun q => max_lt (h2 _) (max_lt (h2 _) (h2 _)), fun q q' => ?_⟩
  · exact Prod.ext (h1 _ ((norm_fst_le q).trans hq)) (Prod.ext
      (h1 _ ((norm_fst_le q.2).trans ((norm_snd_le q).trans hq)))
      (h1 _ ((norm_snd_le q.2).trans ((norm_snd_le q).trans hq))))
  · have k1 (w : ℂ) : HasFDerivAt χ (fderiv ℝ χ w) w := (hχ.differentiable (by simp) w).hasFDerivAt
    have k2 : HasFDerivAt (fun q : ℂ × ℂ × ℂ => q.2) (.snd ℝ ℂ (ℂ × ℂ)) q := hasFDerivAt_snd
    have k3 := (((k1 q.1).comp q hasFDerivAt_fst).prodMk
      (((k1 q.2.1).comp q k2.fst).prodMk ((k1 q.2.2).comp q k2.snd))).fderiv
    have k4 : fderiv ℝ (fun q : ℂ × ℂ × ℂ => (χ q.1, χ q.2.1, χ q.2.2)) q q' =
        (fderiv ℝ χ q.1 q'.1, fderiv ℝ χ q.2.1 q'.2.1, fderiv ℝ χ q.2.2 q'.2.2) :=
      DFunLike.congr_fun k3 q'
    rw [k4]
    exact ⟨max_le ((hd _ _).trans (by gcongr; exact norm_fst_le q')) (max_le
      ((hd _ _).trans (by gcongr; exact (norm_fst_le q'.2).trans (norm_snd_le q')))
      ((hd _ _).trans (by gcongr; exact (norm_snd_le q'.2).trans (norm_snd_le q')))), hd _ _⟩

variable (Y : v.Domain → ℂ)

/-- **Terms for small vectors extend to all vectors**, with larger bounds. -/
theorem exists_forall_isFullTerm : ∃ C > 0, ∀ {r r₁ : ℝ}, 0 ≤ r → r < r₁ →
    ∃ χ : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ, (∀ q, ‖q‖ ≤ r → χ q = q) ∧ (∀ q, ‖χ q‖ < r₁) ∧
      ∀ {K ε : ℝ} {R : v.Domain → ℂ × ℂ × ℂ → ℂ}, IsTameTerm v Y K ε r₁ R →
        IsFullTerm v Y (C * K) (C * ε) fun z q => R z (χ q) := by
  obtain ⟨C, hC, h⟩ := exists_jet_clamp
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C, hC0, fun {r r₁} hr hr₁ => ?_⟩
  obtain ⟨χ, hχ, h1, h2, h3⟩ := h hr hr₁
  refine ⟨χ, h1, h2, fun {K ε R} hR => ?_⟩
  -- the derivative of the extension
  have hD {z : v.Domain} (hz : z ∈ v.interior) (q q' : ℂ × ℂ × ℂ) :
      fderiv ℝ (fun q => R z (χ q)) q q' = fderiv ℝ (R z) (χ q) (fderiv ℝ χ q q') :=
    DFunLike.congr_fun (fderiv_comp q (((hR.contDiffOn hz).contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 (h2 q)))).differentiableAt (by simp))
        (hχ.differentiable (by simp) q)) q'
  have hK {z : v.Domain} (hz : z ∈ v.interior) : 0 ≤ K :=
    (norm_nonneg _).trans (hR.norm_fderiv_le z (χ 0) hz (h2 0))
  refine ⟨hR.contMDiffOn.comp (f := fun x : v.Domain × ℂ × ℂ × ℂ => (x.1, χ x.2))
      (contMDiffOn_fst.prodMk (hχ.contMDiff.comp contMDiff_snd).contMDiffOn) fun x hx =>
        ⟨hx.1, mem_ball_zero_iff.2 (h2 _)⟩, fun z q hz => ?_, fun z q P hz => ?_, fun z q hz => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0.le (hK hz)) fun q' => ?_
    rw [hD hz, mul_comm C, mul_assoc]
    exact ((fderiv ℝ (R z) (χ q)).le_of_opNorm_le (hR.norm_fderiv_le z _ hz (h2 q)) _).trans
      (mul_le_mul_of_nonneg_left (h3 q q').1 (hK hz))
  · have hε : 0 ≤ ε := by
      have := (norm_nonneg _).trans (hR.norm_fderiv_snd_le z (χ q) (1, 0) hz (h2 q))
      simpa using this
    have h4 : fderiv ℝ χ q (0, P) = (0, (fderiv ℝ χ q (0, P)).2) :=
      Prod.ext (by simpa using (h3 q (0, P)).2) rfl
    rw [hD hz, h4, mul_comm C, mul_assoc]
    refine (hR.norm_fderiv_snd_le z _ _ hz (h2 q)).trans (mul_le_mul_of_nonneg_left
      ((norm_snd_le _).trans ((h3 q (0, P)).1.trans_eq ?_)) hε)
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg P)]
  · have h4 : K ≤ C * K * (1 + ‖q‖) := by
      have := hK hz
      calc K = 1 * K * (1 + 0) := by ring
        _ ≤ _ := by gcongr; exact norm_nonneg q
    exact ⟨(hR.norm_mfderiv_le z (χ q) hz (h2 q)).1.trans h4,
      (hR.norm_mfderiv_le z (χ q) hz (h2 q)).2.trans h4⟩

/-- The operator of a function in terms of its derivatives. -/
theorem surfaceOperator_zero_eq (f : v.Domain → ℂ) {z : v.Domain} (hz : z ∈ v.interior) :
    surfaceOperator v Y 0 f z = (fieldJet Y f z).2.1 + I * (fieldJet Y f z).2.2 := by
  obtain ⟨L, hL, h⟩ := surfaceOperator_of_mem (X := Y) (T := 0) (f := f) hz
  rw [h, fieldJet, ← hL]
  simp

/-- **Small solutions** are Hölder continuous with their derivatives. -/
theorem exists_forall_norm_discJet_comp_sub_le [T1Space v.Domain] : ∃ ε > 0, ∀ K K₁ r r₁ ρ : ℝ,
    r < r₁ → 0 < ρ → ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ψ : ℂ → v.Domain} {b : ℂ → ℂ},
      IsCoordinate v Y Ψ b (ball 0 ρ) →
      (∀ ζ ∈ ball (0 : ℂ) ρ, ‖b ζ‖ ≤ K₁ ∧ ‖(b ζ)⁻¹‖ ≤ K₁ ∧ ‖fderiv ℝ b ζ‖ ≤ K₁) →
      ∀ {R : v.Domain → ℂ × ℂ × ℂ → ℂ} {f : v.Domain → ℂ}, IsTameTerm v Y K ε r₁ R →
        IsTermSolution v Y R f → (∀ z ∈ v.interior, ‖fieldJet Y f z‖ ≤ r) →
        ∀ z ∈ ball (0 : ℂ) (ρ / 4), ∀ w ∈ ball (0 : ℂ) (ρ / 4),
          ‖discJet (f ∘ Ψ) z - discJet (f ∘ Ψ) w‖ ≤ C * ‖z - w‖ ^ (1 / 3 : ℝ) := by
  obtain ⟨C₀, hC₀, h⟩ := exists_forall_isFullTerm Y
  obtain ⟨ε, hε, h'⟩ := exists_forall_norm_discJet_comp_le Y
  refine ⟨ε / C₀, by positivity, fun K K₁ r r₁ ρ hr₁ hρ => ?_⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  rcases lt_or_ge r 0 with hr | hr
  · exact ⟨0, le_rfl, fun {Ψ b} hΨ _ {R f} _ _ hf => absurd ((norm_nonneg _).trans
      (hf (Ψ 0) (hΨ.mem_interior h0))) hr.not_ge⟩
  obtain ⟨χ, hχ, -, hχR⟩ := h hr hr₁
  obtain ⟨C, hC, h'⟩ := h' (C₀ * |K| + (2 * r + C₀ * |K| * r)) K₁ ρ hρ
  set μ := (MeasureTheory.volume : Measure ℂ).restrict (ball 0 ρ)
  set N := (μ univ ^ (2 : ENNReal).toReal⁻¹).toReal * ((1 + 2 * |K₁|) * r)
  have hN : 0 ≤ N := by positivity
  refine ⟨C * (1 + N), by positivity, fun {Ψ b} hΨ hb {R f} hR hf hfr => ?_⟩
  have hK : |K| = K := abs_of_nonneg ((norm_nonneg _).trans (hR.norm_fderiv_le _ 0
    (hΨ.mem_interior h0) (norm_zero.trans_lt (hr.trans_lt hr₁))))
  have hK₁ : |K₁| = K₁ := abs_of_nonneg ((norm_nonneg _).trans (hb 0 h0).1)
  rw [hK] at h'
  have hR' := hχR hR
  have hf' : IsTermSolution v Y (fun z q => R z (χ q)) f :=
    ⟨hf.contMDiffOn, fun z hz => by rw [hf.operator_eq z hz, hχ _ (hfr z hz)]⟩
  have hd (z : v.Domain) (hz : z ∈ v.interior) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z :=
    (hf.contMDiffOn.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)
  have hR0 (z : v.Domain) (hz : z ∈ v.interior) : ‖R z (χ 0)‖ ≤ 2 * r + C₀ * K * r := by
    have k1 := hR'.norm_sub_le hz 0 (fieldJet Y f z)
    have k2 : ‖R z (χ (fieldJet Y f z))‖ ≤ 2 * r := by
      rw [← hf'.operator_eq z hz, surfaceOperator_zero_eq Y f hz]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul]
      have k3 := (norm_snd_le (fieldJet Y f z)).trans (hfr z hz)
      linarith [norm_fst_le (fieldJet Y f z).2, norm_snd_le (fieldJet Y f z).2]
    rw [zero_sub, norm_neg] at k1
    have k3 : C₀ * K * ‖fieldJet Y f z‖ ≤ C₀ * K * r :=
      mul_le_mul_of_nonneg_left (hfr z hz) (by rw [← hK]; positivity)
    linarith [norm_le_norm_add_norm_sub' (R z (χ 0)) (R z (χ (fieldJet Y f z)))]
  have hfN : eLpNorm (discJet (f ∘ Ψ)) 2 μ ≤ ENNReal.ofReal N := by
    have k1 : ∀ᵐ ζ ∂μ, ‖discJet (f ∘ Ψ) ζ‖ ≤ (1 + 2 * |K₁|) * r := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      have hζ' := hΨ.mem_interior hζ
      rw [discJet_comp hΨ hζ (hd _ hζ')]
      refine (norm_turnJet_le _ _).trans ?_
      rw [RCLike.norm_conj, hK₁]
      have := (norm_nonneg _).trans (hb ζ hζ).1
      exact mul_le_mul (by linarith [(hb ζ hζ).1]) (hfr _ hζ') (norm_nonneg _) (by positivity)
    refine (eLpNorm_le_of_ae_bound k1).trans_eq ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal]
    exact ENNReal.rpow_ne_top_of_nonneg (by simp) (by simpa [μ] using measure_ball_lt_top.ne)
  refine fun z hz w hw => (h' hΨ hb (hR'.mono ?_) (by rw [mul_div_cancel₀ _ hC₀.ne'])
    (fun ζ hζ => (hR0 _ (hΨ.mem_interior hζ)).trans ?_) hf' hN hfN z hz).2 w hw
  · have : 0 ≤ C₀ * K * r := by rw [← hK]; positivity
    linarith
  · have : 0 ≤ C₀ * K := by rw [← hK]; positivity
    linarith

end EmbeddedContact
