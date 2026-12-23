/-
The derivative of the equation in the time of a perturbed path of families over the triangle.
-/
import Canon.Lemmas.FloerAnalysis.TR.ParametrisedRegular
import Canon.Lemmas.FloerAnalysis.TR.RegularOpen
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCloseness
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyFamily
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedConjugation
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedReparam
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficientMaps
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.TriangleDensity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularityOpen

/-!
# The derivative in the time

For a member of a space of perturbations of a path of families over the triangle the derivative of
the equation in the time is given by the derivatives of the two coefficients in the time.  These
are continuous in the parameters, the time, the point and the value together, and vanish off a
compact part of the strip, as the path is constant on the ends.  So the derivative in the time is
continuous into `L^p` in the parameters, the time and the section, and with it the whole derivative
of the equation; its being onto with finite dimensional kernel is an open condition.

## Main results

* `FloerAnalysis.TriangleHomotopy.IsPerturbation.exists_isPuncturedCoeff_member`: coefficients
  with the time as parameter.
* `FloerAnalysis.TriangleHomotopy.IsPerturbation.continuousOn_deriv_time`: the derivatives of
  the coefficients.
* `FloerAnalysis.TriangleHomotopy.IsPerturbation.tendsto_fderiv_time`: the continuity in `L^p`.
* `FloerAnalysis.TriangleHomotopy.IsPerturbation.eventually_surjective_fderiv_time`: openness.
-/

open MeasureTheory Set Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal
open HeegaardFloer.PathCoefficients (coefficients)
open FloerAnalysis.Continuation FloerAnalysis.FamilySpace

noncomputable section

namespace FloerAnalysis

open Punctured (PuncturedSections puncturedMap puncturedDomain IsPuncturedCoeff)

/-- A compact part of the strip without the origin has finite measure. -/
theorem puncturedMeasure_lt_top_of_isCompact {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : K ⊆ triangleStrip) : puncturedMeasure ({0} : Finset ℝ) K < ⊤ := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (Punctured.continuousOn_puncturedDensity.mono (puncturedStrip_zero.symm ▸ hKs))
  rw [puncturedMeasure, withDensity_apply _ hK.measurableSet]
  refine (setLIntegral_mono (g := fun _ => ENNReal.ofReal M) measurable_const fun x hx =>
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM x hx))).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top)

/-- A section read at a point is continuous in the section and the point. -/
theorem continuousOn_rep_uncurry {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    ContinuousOn (fun b : PuncturedSections d isSpaced_zero p × (ℝ × ℝ) =>
      Punctured.rep b.1 b.2) (univ ×ˢ triangleStrip) := by
  obtain ⟨Cs, hCs, hsup⟩ :=
    Punctured.exists_norm_rep_le (d := d) (hC := isSpaced_zero) (p := p) hp hp'
  rintro ⟨η, q⟩ hq
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 : ∀ᶠ b in 𝓝[univ ×ˢ triangleStrip] (η, q),
      dist (Punctured.rep η b.2) (Punctured.rep η q) < ε / 2 := by
    have hc1 : ContinuousWithinAt (fun b : PuncturedSections d isSpaced_zero p × (ℝ × ℝ) =>
        Punctured.rep η b.2) (univ ×ˢ triangleStrip) (η, q) :=
      (((Punctured.continuousOn_rep η).mono (subset_of_eq puncturedStrip_zero.symm)) q hq.2).comp
        continuous_snd.continuousWithinAt fun b hb => hb.2
    exact Metric.tendsto_nhds.1 hc1 _ (half_pos hε)
  have h2 : ∀ᶠ b in 𝓝[univ ×ˢ triangleStrip] (η, q), Cs * ‖b.1 - η‖ < ε / 2 := by
    have hc2 : Continuous fun b : PuncturedSections d isSpaced_zero p × (ℝ × ℝ) =>
        Cs * ‖b.1 - η‖ := by fun_prop
    exact hc2.continuousWithinAt.eventually_lt_const (by simpa using half_pos hε)
  filter_upwards [h1, h2] with b hb₁ hb₂
  refine (dist_triangle _ (Punctured.rep η b.2) _).trans_lt ?_
  have h3 := hsup (b.1 - η) b.2
  rw [map_sub, Pi.sub_apply, ← dist_eq_norm] at h3
  linarith

/-- Two fields given by jets and pairs of coefficients that vanish off a set of finite measure are
close in `L^p` when the coefficients are close on the set and the jets are close in `L^p`. -/
theorem norm_sub_le_of_coefficients {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {c c₀ : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))}
    {Z Z₀ : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))}
    {A A₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {B B₀ : ℝ × ℝ → Fin d → ℂ}
    (hc : c =ᵐ[puncturedMeasure {0}] fun q => A q (Z q).2.2 + Punctured.scale {0} q • B q)
    (hc₀ : c₀ =ᵐ[puncturedMeasure {0}] fun q => A₀ q (Z₀ q).2.2 + Punctured.scale {0} q • B₀ q)
    {K : Set (ℝ × ℝ)} (hK : MeasurableSet K) (hKμ : puncturedMeasure ({0} : Finset ℝ) K ≠ ⊤)
    {e M : ℝ} (he : 0 ≤ e) (hM : 0 ≤ M) (hA : ∀ q ∈ K, ‖A q - A₀ q‖ ≤ e)
    (hB : ∀ q ∈ K, ‖B q - B₀ q‖ ≤ e) (hA₀ : ∀ q ∈ K, ‖A₀ q‖ ≤ M)
    (hout : ∀ q ∈ triangleStrip, q ∉ K → A q = 0 ∧ A₀ q = 0 ∧ B q = 0 ∧ B₀ q = 0) :
    ‖c - c₀‖ ≤ e * ‖Z‖ + M * ‖Z - Z₀‖ +
      (puncturedMeasure ({0} : Finset ℝ) K ^ p.toReal⁻¹).toReal * e := by
  set φ : ℝ × ℝ → ℝ := fun q => e * ‖Z q‖
  set ψ : ℝ × ℝ → ℝ := fun q => M * ‖(Z - Z₀ : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q‖
  set χ : ℝ × ℝ → ℝ := K.indicator fun _ => e
  have hle : ∀ᵐ q ∂puncturedMeasure ({0} : Finset ℝ), ‖(c - c₀ : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))) q‖ ≤ ‖(φ + ψ + χ) q‖ := by
    filter_upwards [Lp.coeFn_sub c c₀, hc, hc₀, Lp.coeFn_sub Z Z₀,
      Punctured.ae_mem_puncturedStrip ({0} : Finset ℝ)] with q h₁ h₂ h₃ h₄ hq
    rw [puncturedStrip_zero] at hq
    have hpos : 0 ≤ (φ + ψ + χ) q :=
      add_nonneg (add_nonneg (mul_nonneg he (norm_nonneg _)) (mul_nonneg hM (norm_nonneg _)))
        (indicator_nonneg (fun _ _ => he) q)
    rw [Real.norm_of_nonneg hpos, h₁, Pi.sub_apply, h₂, h₃]
    set T₁ := (Z q).2.2
    set T₀ := (Z₀ q).2.2
    set σ := Punctured.scale ({0} : Finset ℝ) q
    by_cases hqK : q ∈ K
    · have hT : ‖T₁ - T₀‖ ≤ ‖(Z - Z₀ : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q‖ := by
        rw [h₄]
        exact (norm_snd_le (Z q - Z₀ q).2).trans (norm_snd_le (Z q - Z₀ q))
      have hT₁ : ‖T₁‖ ≤ ‖Z q‖ := (norm_snd_le (Z q).2).trans (norm_snd_le (Z q))
      have hsplit : A q T₁ + σ • B q - (A₀ q T₀ + σ • B₀ q) =
          (A q - A₀ q) T₁ + A₀ q (T₁ - T₀) + σ • (B q - B₀ q) := by
        simp only [FunLike.coe_sub, Pi.sub_apply, map_sub, smul_sub]
        abel
      rw [hsplit]
      refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
      · exact ((A q - A₀ q).le_opNorm T₁).trans
          (mul_le_mul (hA q hqK) hT₁ (norm_nonneg _) he)
      · exact ((A₀ q).le_opNorm _).trans (mul_le_mul (hA₀ q hqK) hT (norm_nonneg _) hM)
      · simp only [χ, indicator_of_mem hqK, norm_smul, σ,
          Real.norm_of_nonneg (Punctured.scale_spec _ q).1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Punctured.scale_spec _ q).2.1).trans
          (hB q hqK)
    · obtain ⟨h₅, h₆, h₇, h₈⟩ := hout q hq hqK
      rw [h₅, h₆, h₇, h₈]
      simpa using hpos
  have hχm : AEStronglyMeasurable χ (puncturedMeasure ({0} : Finset ℝ)) := aestronglyMeasurable_const.indicator hK
  have hφm : AEStronglyMeasurable φ (puncturedMeasure ({0} : Finset ℝ)) := ((Lp.aestronglyMeasurable _).norm).const_mul e
  have hψm : AEStronglyMeasurable ψ (puncturedMeasure ({0} : Finset ℝ)) := ((Lp.aestronglyMeasurable _).norm).const_mul M
  have hb : eLpNorm (c - c₀ : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))) p (puncturedMeasure ({0} : Finset ℝ)) ≤ ENNReal.ofReal e * eLpNorm Z p (puncturedMeasure ({0} : Finset ℝ)) +
      ENNReal.ofReal M * eLpNorm (Z - Z₀ : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) p (puncturedMeasure ({0} : Finset ℝ)) +
        (puncturedMeasure ({0} : Finset ℝ)) K ^ p.toReal⁻¹ * ENNReal.ofReal e := by
    refine (eLpNorm_mono_ae hle).trans ?_
    refine (eLpNorm_add_le (hφm.add hψm) hχm (Fact.out)).trans (add_le_add
      ((eLpNorm_add_le hφm hψm (Fact.out)).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))) ?_)
    · rw [show φ = e • fun q => ‖Z q‖ from rfl, eLpNorm_const_smul,
        eLpNorm_norm, Real.enorm_eq_ofReal he]
    · rw [show ψ = M • fun q => ‖(Z - Z₀ : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q‖ from rfl,
        eLpNorm_const_smul, eLpNorm_norm, Real.enorm_eq_ofReal hM]
    · rw [eLpNorm_indicator_eq_eLpNorm_restrict hK]
      refine (eLpNorm_le_of_ae_bound (C := e) (Eventually.of_forall fun _ => by
        rw [Real.norm_of_nonneg he])).trans_eq ?_
      rw [Measure.restrict_apply_univ]
  have hL : (puncturedMeasure ({0} : Finset ℝ)) K ^ p.toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hKμ
  have hfin : eLpNorm Z p (puncturedMeasure ({0} : Finset ℝ)) ≠ ⊤ := (Lp.eLpNorm_lt_top _).ne
  have hfin' : eLpNorm (Z - Z₀ : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) p (puncturedMeasure ({0} : Finset ℝ)) ≠ ⊤ := (Lp.eLpNorm_lt_top _).ne
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def]
  refine (ENNReal.toReal_mono (by finiteness) hb).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal he, ENNReal.toReal_ofReal hM]

/-- Near a section bounded by `r₀` the sections are bounded by a given larger bound. -/
theorem exists_closedBall_rep_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {ξ₀ : PuncturedSections d isSpaced_zero p} {r₀ r : ℝ} (hr : r₀ < r)
    (hle : ∀ q, ‖Punctured.rep ξ₀ q‖ ≤ r₀) :
    ∃ ε₀ > 0, ∀ η ∈ closedBall ξ₀ ε₀, ∀ q, ‖Punctured.rep η q‖ ≤ r := by
  obtain ⟨Cs, hCs, hsup⟩ :=
    Punctured.exists_norm_rep_le (d := d) (hC := isSpaced_zero) (p := p) hp hp'
  refine ⟨(r - r₀) / (Cs + 1), div_pos (sub_pos.2 hr) (by linarith), fun η hη q => ?_⟩
  rw [mem_closedBall_iff_norm] at hη
  have h1 := norm_add_le (Punctured.rep ξ₀ q) (Punctured.rep (η - ξ₀) q)
  rw [← Pi.add_apply, ← map_add, add_sub_cancel] at h1
  rw [le_div_iff₀ (by linarith)] at hη
  nlinarith [hsup (η - ξ₀) q, hle q, norm_nonneg (η - ξ₀)]

/-- The choice of the bounds of the coefficients and of the jets in an `ε` argument. -/
theorem add_add_lt_of_small {ε M n n₀ c L : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hn₀ : 0 ≤ n₀)
    (hL : 0 ≤ L) (hn : n ≤ n₀ + c) (hc : c ≤ min 1 (ε / (4 * (M + 1)))) :
    ε / (4 * (n₀ + 1 + L)) * n + M * c + L * (ε / (4 * (n₀ + 1 + L))) < ε := by
  have he : 0 ≤ ε / (4 * (n₀ + 1 + L)) := by positivity
  have h₁ : ε / (4 * (n₀ + 1 + L)) * (n + L) ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left
      (by linarith [hc.trans (min_le_left _ _)] : n + L ≤ n₀ + 1 + L) he).trans
      (le_of_eq (by field_simp))
  have h₂ : M * c ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left (hc.trans (min_le_right _ _)) hM).trans (by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  linarith [mul_add (ε / (4 * (n₀ + 1 + L))) n L, mul_comm L (ε / (4 * (n₀ + 1 + L)))]

/-- Maps on a product with the line converge when their values at the unit of the line and their
parts in the other factor converge. -/
theorem tendsto_of_tendsto_apply_inr {α E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {l : Filter α} {G : α → ℝ × E →L[ℝ] L}
    {G₀ : ℝ × E →L[ℝ] L} (hcol : Tendsto (fun a => G a (1, 0)) l (𝓝 (G₀ (1, 0))))
    (hsl : Tendsto (fun a => (G a).comp (ContinuousLinearMap.inr ℝ ℝ E)) l
      (𝓝 (G₀.comp (ContinuousLinearMap.inr ℝ ℝ E)))) : Tendsto G l (𝓝 G₀) := by
  have hsplit : ∀ A : ℝ × E →L[ℝ] L, A =
      (A.comp (ContinuousLinearMap.inr ℝ ℝ E)).comp (ContinuousLinearMap.snd ℝ ℝ E) +
        ContinuousLinearMap.smulRightL ℝ (ℝ × E) L (ContinuousLinearMap.fst ℝ ℝ E) (A (1, 0)) :=
    fun A => ContinuousLinearMap.ext fun v => by
      have hv : v = v.1 • ((1 : ℝ), (0 : E)) + ((0 : ℝ), v.2) := by simp
      conv_lhs => rw [hv, map_add, map_smul]
      simp [add_comm]
  have h' := ((((ContinuousLinearMap.compL ℝ (ℝ × E) E L).flip
    (ContinuousLinearMap.snd ℝ ℝ E)).continuous.tendsto _).comp hsl).add
      (((ContinuousLinearMap.smulRightL ℝ (ℝ × E) L
        (ContinuousLinearMap.fst ℝ ℝ E)).continuous.tendsto _).comp hcol)
  rw [hsplit G₀]
  exact h'.congr fun a => (hsplit (G a)).symm

namespace TriangleHomotopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a₁ a₂ a₃ : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {T : ℝ} {m : ℕ} {J : ℝ → Family (Fin d → ℂ) (SymmetricProductSpace S d)}
  {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {δ : ℝ} {h : ℕ → ℂ × ℝ → ℝ} {O : Set (SymmetricProductSpace S d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y v : SymmetricProductSpace S d}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}

namespace IsPerturbation

variable (H : IsPerturbation a₁ a₂ a₃ B V g Jab Jbc Jac T J Y δ h O)

include H

/-- In a chart family a member gives coefficients with the time as parameter. -/
theorem exists_isPuncturedCoeff_member (θ : ℕ → Fin m → ℝ)
    (hcoef : HasTriangleCoefficients a₁ a₂ a₃ B V g Jab Jbc Jac T)
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R) :
    ∃ R', IsPuncturedCoeff ({0} : Finset ℝ) (univ : Set ℝ) ρ R'
      (triangleLead Φ (member J Y h θ)) (triangleZero Φ (member J Y h θ)) := by
  have hf : ContDiff ℝ ∞ fun b : EuclideanSpace ℝ (Fin 1) × (ℂ × (Fin d → ℂ)) =>
      (b.1 0, b.2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst).prodMk contDiff_snd
  obtain ⟨R', hR⟩ := hcoef x y v Φ Ψ V₀ W₀ ρ R hc univ
    (fun r : EuclideanSpace ℝ (Fin 1) =>
      ⟨member J Y h θ (r 0), H.isTriangleFamily_member θ (r 0)⟩) isOpen_univ fun x₀ =>
    ((H.contDiffOn_member θ x₀).comp hf.contDiffOn
      fun b (hb : b ∈ univ ×ˢ _) => ⟨mem_univ _, hb.2⟩).congr fun _ _ => rfl
  refine ⟨R', ?_⟩
  have h' := hR.comp_clm ((ContinuousLinearMap.id ℝ ℝ).smulRight
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
  simp only [preimage_univ] at h'
  convert h' using 3 with q z q z <;> simp [triangleLead, triangleZero]

/-- On the ends the members do not depend on the time. -/
theorem member_eq_of_ends (θ : ℕ → Fin m → ℝ) (t τ : ℝ) {q : ℝ × ℝ} (hq : q ∈ triangleStrip)
    (he : trianglePoint q ∈ incomingEnd T ∨ Complex.I * trianglePoint q ∈ incomingEnd T ∨
      trianglePoint q ∈ outgoingEnd T) :
    member J Y h θ t (trianglePoint q) = member J Y h θ τ (trianglePoint q) :=
  IsTriangleFamily.eq_on_ends (H.isTriangleFamily_member θ t) (H.isTriangleFamily_member θ τ) _
    (trianglePoint_mem hq) he

/-- A function that is smooth in the point, the value of the series, the time and the vector has,
read along the series, a derivative in the time that is continuous in all of them. -/
theorem continuousOn_deriv_series_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : (ℝ × ℝ) × (((Fin m → ℝ) × ℝ) × (Fin d → ℂ)) → G}
    (hf : ContDiffOn ℝ ∞ f
      (triangleStrip ×ˢ ((ball (0 : Fin m → ℝ) (2 * δ) ×ˢ univ) ×ˢ ball 0 ρ))) :
    ContinuousOn (fun q : ((ℕ → Fin m → ℝ) × ℝ) × ((ℝ × ℝ) × (Fin d → ℂ)) =>
        deriv (fun t => f (q.2.1, ((series h q.1.1 (trianglePoint q.2.1, t), t), q.2.2))) q.1.2)
      (univ ×ˢ (triangleStrip ×ˢ ball 0 ρ)) := by
  set Ot : Set (((Fin m → ℝ) × ℝ) × (Fin d → ℂ)) :=
    (ball (0 : Fin m → ℝ) (2 * δ) ×ˢ univ) ×ˢ ball 0 ρ
  have hOt : IsOpen Ot := (isOpen_ball.prod isOpen_univ).prod isOpen_ball
  set pt : ((ℕ → Fin m → ℝ) × ℝ) × ((ℝ × ℝ) × (Fin d → ℂ)) →
      (ℝ × ℝ) × (((Fin m → ℝ) × ℝ) × (Fin d → ℂ)) :=
    fun q => (q.2.1, ((series h q.1.1 (trianglePoint q.2.1, q.1.2), q.1.2), q.2.2))
  set D : ((ℕ → Fin m → ℝ) × ℝ) × ((ℝ × ℝ) × (Fin d → ℂ)) → G := fun q =>
    iteratedFDeriv ℝ 1 (fun z => f ((pt q).1, z)) (pt q).2
      fun _ => ((iteratedFDeriv ℝ 1 (series h q.1.1) (trianglePoint q.2.1, q.1.2)
        fun _ => ((0 : ℂ), (1 : ℝ)), (1 : ℝ)), (0 : Fin d → ℂ))
  have hpt : MapsTo pt (univ ×ˢ (triangleStrip ×ˢ ball (0 : Fin d → ℂ) ρ))
      (triangleStrip ×ˢ Ot) := fun q hq =>
    ⟨hq.2.1, ⟨mem_ball_zero_iff.2 (H.norm_series_lt _ _), mem_univ _⟩, hq.2.2⟩
  have htp : ContinuousOn
      (fun q : ((ℕ → Fin m → ℝ) × ℝ) × ((ℝ × ℝ) × (Fin d → ℂ)) =>
        (q.1.1, (trianglePoint q.2.1, q.1.2))) (univ ×ˢ (triangleStrip ×ˢ ball 0 ρ)) :=
    (continuous_fst.comp continuous_fst).continuousOn.prodMk
      ((contDiffOn_trianglePoint.continuousOn.comp
        (continuous_fst.comp continuous_snd).continuousOn fun q hq => hq.2.1.1).prodMk
        (continuous_snd.comp continuous_fst).continuousOn)
  have hptc : ContinuousOn pt (univ ×ˢ (triangleStrip ×ˢ ball 0 ρ)) :=
    (continuous_fst.comp continuous_snd).continuousOn.prodMk
      (((H.bumps.continuous_series.comp_continuousOn htp).prodMk
        (continuous_snd.comp continuous_fst).continuousOn).prodMk
        (continuous_snd.comp continuous_snd).continuousOn)
  have hD : ContinuousOn D (univ ×ˢ (triangleStrip ×ˢ ball 0 ρ)) :=
    continuous_eval.comp_continuousOn
      (((continuousOn_iteratedFDeriv_section uniqueDiffOn_triangleStrip hOt hf 1).comp hptc
        hpt).prodMk (continuousOn_pi.2 fun _ =>
          ((continuous_eval.comp_continuousOn
            (((H.bumps.continuous_iteratedFDeriv_series 1).comp_continuousOn htp).prodMk
              continuousOn_const)).prodMk continuousOn_const).prodMk continuousOn_const))
  refine hD.congr fun q hq => ?_
  have hm := hpt hq
  have hfx : HasFDerivAt (fun z => f ((pt q).1, z))
      (fderiv ℝ (fun z => f ((pt q).1, z)) (pt q).2) (pt q).2 :=
    ((((hf.comp (f := fun z => ((pt q).1, z)) (contDiff_const.prodMk contDiff_id).contDiffOn
      fun z hz => ⟨hm.1, hz⟩) : ContDiffOn ℝ ∞ (fun z => f ((pt q).1, z)) Ot).contDiffAt
        (hOt.mem_nhds hm.2)).differentiableAt (by simp)).hasFDerivAt
  have hs : HasDerivAt (fun t => series h q.1.1 (trianglePoint q.2.1, t))
      (fderiv ℝ (series h q.1.1) (trianglePoint q.2.1, q.1.2) ((0 : ℂ), (1 : ℝ))) q.1.2 :=
    (((H.bumps.contDiff_series q.1.1).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt
      q.1.2 ((hasDerivAt_const q.1.2 _).prodMk (hasDerivAt_id q.1.2))
  have hline := (hs.prodMk (hasDerivAt_id q.1.2)).prodMk (hasDerivAt_const q.1.2 q.2.2)
  refine (hfx.comp_hasDerivAt (f := fun t =>
    ((series h q.1.1 (trianglePoint q.2.1, t), t), q.2.2)) q.1.2 hline).deriv.trans ?_
  simp only [D, pt, iteratedFDeriv_one_apply]

/-- **The derivatives of the coefficients in the time are continuous.** -/
theorem continuousOn_deriv_time
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R) :
    ContinuousOn (fun q : ((ℕ → Fin m → ℝ) × ℝ) × ((ℝ × ℝ) × (Fin d → ℂ)) =>
        deriv (fun t => triangleLead Φ (member J Y h q.1.1) q.2.1 (t, q.2.2)) q.1.2)
      (univ ×ˢ (triangleStrip ×ˢ ball 0 ρ)) ∧
    ContinuousOn (fun q : ((ℕ → Fin m → ℝ) × ℝ) × ((ℝ × ℝ) × (Fin d → ℂ)) =>
        deriv (fun t => triangleZero Φ (member J Y h q.1.1) q.2.1 (t, q.2.2)) q.1.2)
      (univ ×ˢ (triangleStrip ×ˢ ball 0 ρ)) := by
  have hcoord : ∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
      (fun b : ((ℝ × ℝ) × (((Fin m → ℝ) × ℝ) × (Fin d → ℂ))) × (Fin d → ℂ) => coefficients
        (fun x => perturbed Y b.1.2.1.1 (J b.1.2.1.2 (trianglePoint b.1.1))) x₀ (0, b.2))
      ((triangleStrip ×ˢ (ball (0 : Fin m → ℝ) (2 * δ) ×ˢ (univ : Set ℝ)) ×ˢ
        ball (0 : Fin d → ℂ) ρ) ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) := fun x₀ => by
    refine ((H.contDiffOn_perturbed x₀).comp (f := fun b :
      ((ℝ × ℝ) × (((Fin m → ℝ) × ℝ) × (Fin d → ℂ))) × (Fin d → ℂ) =>
      (b.1.2.1.1, (b.1.2.1.2, (trianglePoint b.1.1, b.2)))) ?_ fun b hb =>
        ⟨hb.1.2.1.1, mem_univ _, trianglePoint_mem hb.1.1, hb.2⟩).congr fun b _ => rfl
    exact ((contDiff_fst.comp (contDiff_fst.comp (contDiff_snd.comp
      contDiff_fst))).contDiffOn).prodMk (((contDiff_snd.comp (contDiff_fst.comp
        (contDiff_snd.comp contDiff_fst))).contDiffOn).prodMk
      ((contDiffOn_trianglePoint.comp (contDiff_fst.comp contDiff_fst).contDiffOn
        fun b hb => hb.1.1.1).prodMk contDiff_snd.contDiffOn))
  have hsub : MapsTo (fun q : (ℝ × ℝ) × (((Fin m → ℝ) × ℝ) × (Fin d → ℂ)) => (q.1, q.2.2))
      (triangleStrip ×ˢ (ball (0 : Fin m → ℝ) (2 * δ) ×ˢ (univ : Set ℝ)) ×ˢ
        ball (0 : Fin d → ℂ) ρ) V₀ := fun q hq => hc.subset_source ⟨hq.1, hq.2.2⟩
  obtain ⟨hA, hB⟩ := contDiffOn_chartA_chartB_family (Φ := Φ) hc.isOpen_source hc.contMDiffOn
    hc.isInvertible (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn hsub
    (fun q : (ℝ × ℝ) × (((Fin m → ℝ) × ℝ) × (Fin d → ℂ)) =>
      perturbed Y q.2.1.1 (J q.2.1.2 (trianglePoint q.1))) hcoord
  exact ⟨H.continuousOn_deriv_series_comp hA, H.continuousOn_deriv_series_comp hB⟩

omit H in
/-- The derivative in the time is, pointwise, given by the derivatives of the coefficients. -/
theorem fderiv_puncturedMap_time_ae (hp : 2 < p) (hp' : p ≠ ⊤) (θ : ℕ → Fin m → ℝ) {R' : ℝ}
    (hab : IsPuncturedCoeff ({0} : Finset ℝ) (univ : Set ℝ) ρ R'
      (triangleLead Φ (member J Y h θ)) (triangleZero Φ (member J Y h θ)))
    {τ : ℝ} {η : PuncturedSections d isSpaced_zero p} (hη : ∃ r < ρ, ∀ q, ‖Punctured.rep η q‖ ≤ r) :
    fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p) (triangleLead Φ (member J Y h θ))
        (triangleZero Φ (member J Y h θ))) (τ, η) (1, 0) =ᵐ[puncturedMeasure {0}] fun q =>
      deriv (fun t => triangleLead Φ (member J Y h θ) q (t, Punctured.rep η q)) τ
          ((η : Lp (TR.Jet d) p (puncturedMeasure {0})) q).2.2 +
        Punctured.scale {0} q •
          deriv (fun t => triangleZero Φ (member J Y h θ) q (t, Punctured.rep η q)) τ := by
  filter_upwards [Punctured.fderiv_puncturedMap_ae hp hp' hab
      (z := (τ, η)) ⟨mem_univ _, hη⟩ (1, 0),
    Lp.coeFn_zero (TR.Jet d) p (puncturedMeasure {0}), Punctured.rep_ae_eq η,
    Punctured.ae_mem_puncturedStrip ({0} : Finset ℝ)] with q e₁ e₂ e₃ hq
  rw [e₁, show ((0 : PuncturedSections d isSpaced_zero p) :
    Lp (TR.Jet d) p (puncturedMeasure {0})) q = 0 from e₂]
  set Z : TR.Jet d := (η : Lp (TR.Jet d) p (puncturedMeasure {0})) q
  obtain ⟨r, hr, hle⟩ := hη
  have hv : Punctured.rep η q ∈ ball (0 : Fin d → ℂ) ρ :=
    mem_ball_zero_iff.2 ((hle q).trans_lt hr)
  have e₃' : Z.1 = Punctured.rep η q := e₃
  have hd := (Punctured.differentiableAt_jetExpr hab (mem_univ τ) hq (z := Z) (e₃' ▸ hv)).2
  have hline : HasDerivAt (fun t : ℝ => (t, Z)) ((1 : ℝ), (0 : TR.Jet d)) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ Z)
  have hmt : ∀ t : ℝ, MapsTo (fun z : Fin d → ℂ => (q, t, z)) (ball 0 ρ)
      (Punctured.puncturedStrip ({0} : Finset ℝ) ×ˢ (univ : Set ℝ) ×ˢ ball 0 ρ) :=
    fun t z hz => ⟨hq, mem_univ _, hz⟩
  have hι : ContDiff ℝ ∞ fun t : ℝ => (q, t, Punctured.rep η q) :=
    contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have hA : DifferentiableAt ℝ
      (fun t => triangleLead Φ (member J Y h θ) q (t, Punctured.rep η q)) τ :=
    (contDiffOn_univ.1 (hab.contDiffOn_lead.comp hι.contDiffOn
      fun t _ => hmt t hv)).differentiable (by simp) τ
  have hB : DifferentiableAt ℝ
      (fun t => triangleZero Φ (member J Y h θ) q (t, Punctured.rep η q)) τ :=
    (contDiffOn_univ.1 (hab.contDiffOn_zero.comp hι.contDiffOn
      fun t _ => hmt t hv)).differentiable (by simp) τ
  refine (hd.hasFDerivAt.comp_hasDerivAt τ hline).unique ?_
  refine ((((hA.hasDerivAt.clm_apply (hasDerivAt_const τ Z.2.2)).const_add Z.2.1).add
    (hB.hasDerivAt.const_smul (Punctured.scale {0} q))).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)).congr_deriv (by simp)
  simp [TR.jetExpr, Punctured.scaledZero, e₃']

omit H in
/-- The section read at a compact part, with the parameters and the time, is continuous and stays
in the domain of the coefficients. -/
theorem continuousOn_time_fields (H : IsPerturbation a₁ a₂ a₃ B V g Jab Jbc Jac T J Y δ h O)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R)
    {r : ℝ} (hr : r < ρ) {E : Set (PuncturedSections d isSpaced_zero p)}
    (hE : ∀ η ∈ E, ∀ q, ‖Punctured.rep η q‖ ≤ r) {K : Set (ℝ × ℝ)} (hKs : K ⊆ triangleStrip) :
    ContinuousOn (fun b : (((ℕ → Fin m → ℝ) × ℝ) × PuncturedSections d isSpaced_zero p) ×
        (ℝ × ℝ) => deriv (fun t => triangleLead Φ (member J Y h b.1.1.1) b.2
          (t, Punctured.rep b.1.2 b.2)) b.1.1.2) ((univ ×ˢ E) ×ˢ K) ∧
    ContinuousOn (fun b : (((ℕ → Fin m → ℝ) × ℝ) × PuncturedSections d isSpaced_zero p) ×
        (ℝ × ℝ) => deriv (fun t => triangleZero Φ (member J Y h b.1.1.1) b.2
          (t, Punctured.rep b.1.2 b.2)) b.1.1.2) ((univ ×ˢ E) ×ˢ K) := by
  have hpair : ContinuousOn (fun b : (((ℕ → Fin m → ℝ) × ℝ) ×
      PuncturedSections d isSpaced_zero p) × (ℝ × ℝ) => (b.1.2, b.2)) ((univ ×ˢ E) ×ˢ K) :=
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
  have hmaps : MapsTo (fun b : (((ℕ → Fin m → ℝ) × ℝ) ×
      PuncturedSections d isSpaced_zero p) × (ℝ × ℝ) => (b.1.2, b.2)) ((univ ×ˢ E) ×ˢ K)
      (univ ×ˢ triangleStrip) := fun b hb => ⟨mem_univ _, hKs hb.2⟩
  have hrep := (continuousOn_rep_uncurry (d := d) hp hp').comp hpair hmaps
  have hin : MapsTo (fun b : (((ℕ → Fin m → ℝ) × ℝ) × PuncturedSections d isSpaced_zero p) ×
      (ℝ × ℝ) => (b.1.1, (b.2, Punctured.rep b.1.2 b.2))) ((univ ×ˢ E) ×ˢ K)
      (univ ×ˢ (triangleStrip ×ˢ ball 0 ρ)) := fun b hb =>
    ⟨mem_univ _, hKs hb.2, mem_ball_zero_iff.2 ((hE _ hb.1.2 b.2).trans_lt hr)⟩
  have hinc : ContinuousOn (fun b : (((ℕ → Fin m → ℝ) × ℝ) × PuncturedSections d isSpaced_zero p) ×
      (ℝ × ℝ) => (b.1.1, (b.2, Punctured.rep b.1.2 b.2))) ((univ ×ˢ E) ×ˢ K) :=
    (continuous_fst.comp continuous_fst).continuousOn.prodMk
      (continuous_snd.continuousOn.prodMk hrep)
  have hA := (H.continuousOn_deriv_time hc).1.comp hinc hin
  have hB := (H.continuousOn_deriv_time hc).2.comp hinc hin
  exact ⟨hA.congr fun b _ => rfl, hB.congr fun b _ => rfl⟩

/-- **The derivative in the time is continuous** in the parameters, the time and the section. -/
theorem tendsto_fderiv_time (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : HasTriangleCoefficients a₁ a₂ a₃ B V g Jab Jbc Jac T)
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R)
    (θ₀ : ℕ → Fin m → ℝ) (τ₀ : ℝ) {ξ₀ : PuncturedSections d isSpaced_zero p}
    (hξ₀ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ₀ q‖ ≤ r) :
    Tendsto (fun a : ((ℕ → Fin m → ℝ) × ℝ) × PuncturedSections d isSpaced_zero p =>
        fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
          (triangleLead Φ (member J Y h a.1.1)) (triangleZero Φ (member J Y h a.1.1)))
          (a.1.2, a.2) (1, 0))
      (𝓝 ((θ₀, τ₀), ξ₀))
      (𝓝 (fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
          (triangleLead Φ (member J Y h θ₀)) (triangleZero Φ (member J Y h θ₀)))
          (τ₀, ξ₀) (1, 0))) := by
  obtain ⟨r₀, hr₀, hle₀⟩ := hξ₀
  obtain ⟨r, hr, hrρ⟩ := exists_between hr₀
  obtain ⟨ε₀, hε₀, hball⟩ := exists_closedBall_rep_le hp hp' hr hle₀
  obtain ⟨K, hKs, hKc, hKend⟩ := exists_compact_of_notMem_ends T
  obtain ⟨hFA, hFB⟩ := H.continuousOn_time_fields hp hp' hc hrρ hball hKs
  set a₀ : ((ℕ → Fin m → ℝ) × ℝ) × PuncturedSections d isSpaced_zero p := ((θ₀, τ₀), ξ₀)
  have hD : univ ×ˢ closedBall ξ₀ ε₀ ∈ 𝓝 a₀ :=
    prod_mem_nhds univ_mem (closedBall_mem_nhds _ hε₀)
  have hU : ∀ {G : Type} [NormedAddCommGroup G]
      {F : ((ℕ → Fin m → ℝ) × ℝ) × PuncturedSections d isSpaced_zero p → ℝ × ℝ → G},
      ContinuousOn (Function.uncurry F) ((univ ×ˢ closedBall ξ₀ ε₀) ×ˢ K) → ∀ ε > 0,
      ∀ᶠ a in 𝓝 a₀, ∀ q ∈ K, ‖F a q - F a₀ q‖ ≤ ε := fun {G} _ {F} hF ε hε => by
    obtain ⟨v, hv, hv'⟩ := hKc.mem_uniformity_of_prod hF (mem_of_mem_nhds hD)
      (Metric.dist_mem_uniformity hε)
    rw [nhdsWithin_eq_nhds.2 hD] at hv
    exact mem_of_superset hv fun a ha q hq => by rw [← dist_eq_norm]; exact (hv' a ha q hq).le
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
    (hFA.comp (f := fun q => (a₀, q)) (continuous_const.prodMk continuous_id).continuousOn
      fun q hq => ⟨mem_of_mem_nhds hD, hq⟩)
  set L : ℝ := (puncturedMeasure ({0} : Finset ℝ) K ^ p.toReal⁻¹).toReal
  have hzero : ∀ (a : ((ℕ → Fin m → ℝ) × ℝ) × PuncturedSections d isSpaced_zero p) (q : ℝ × ℝ),
      q ∈ triangleStrip → q ∉ K →
      deriv (fun t => triangleLead Φ (member J Y h a.1.1) q (t, Punctured.rep a.2 q)) a.1.2 = 0 ∧
      deriv (fun t => triangleZero Φ (member J Y h a.1.1) q (t, Punctured.rep a.2 q)) a.1.2 = 0 :=
    fun a q hq hqK => by
    have heq : ∀ t, member J Y h a.1.1 t (trianglePoint q) =
        member J Y h a.1.1 a.1.2 (trianglePoint q) := fun t =>
      H.member_eq_of_ends a.1.1 t a.1.2 hq (hKend q ⟨hq, hqK⟩)
    constructor
    · simp only [triangleLead, heq, deriv_const]
    · simp only [triangleZero, heq, deriv_const]
  set Λ : ℝ := ‖(ξ₀ : Lp (TR.Jet d) p (puncturedMeasure {0}))‖ + 1 + L
  have hΛ : 0 < Λ := by positivity
  refine tendsto_iff_norm_sub_tendsto_zero.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  set e : ℝ := ε / (4 * Λ) with hedef
  have he : 0 < e := by positivity
  have hj : ∀ᶠ a in 𝓝 a₀, ‖(a.2 : Lp (TR.Jet d) p (puncturedMeasure {0})) - (ξ₀ : Lp (TR.Jet d) p (puncturedMeasure {0}))‖ ≤
      min 1 (ε / (4 * (max M 0 + 1))) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 ((continuous_subtype_val.comp continuous_snd).tendsto
      a₀)).eventually_le_const (lt_min one_pos (by positivity))
  have hUA := hU (F := fun a q => deriv (fun t => triangleLead Φ (member J Y h a.1.1) q
    (t, Punctured.rep a.2 q)) a.1.2) hFA e he
  have hUB := hU (F := fun a q => deriv (fun t => triangleZero Φ (member J Y h a.1.1) q
    (t, Punctured.rep a.2 q)) a.1.2) hFB e he
  filter_upwards [hUA, hUB, hj, hD] with a ha hb hj haD
  obtain ⟨Ra, haba⟩ := H.exists_isPuncturedCoeff_member a.1.1 hcoef hc
  obtain ⟨R₁, hab₁⟩ := H.exists_isPuncturedCoeff_member θ₀ hcoef hc
  have hnorm := norm_sub_le_of_coefficients
    (fderiv_puncturedMap_time_ae hp hp' a.1.1 haba (τ := a.1.2) ⟨r, hrρ, hball _ haD.2⟩)
    (fderiv_puncturedMap_time_ae hp hp' θ₀ hab₁ (τ := τ₀)
      ⟨r, hrρ, hball _ (mem_closedBall_self hε₀.le)⟩)
    hKc.measurableSet (puncturedMeasure_lt_top_of_isCompact hKc hKs).ne he.le
    (le_max_right M 0) ha hb (fun q hq => (hM q hq).trans (le_max_left _ _)) fun q hq hqK =>
      ⟨(hzero a q hq hqK).1, (hzero a₀ q hq hqK).1, (hzero a q hq hqK).2, (hzero a₀ q hq hqK).2⟩
  rw [Real.dist_eq, sub_zero, abs_norm]
  refine hnorm.trans_lt (add_add_lt_of_small hε (le_max_right M 0) (norm_nonneg _)
    ENNReal.toReal_nonneg ?_ hj)
  exact norm_le_norm_add_norm_sub' _ _

/-- The derivative in the section is continuous in the parameters, the time and the section. -/
theorem tendsto_fderiv_slice [CompactSpace S] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : HasTriangleCoefficients a₁ a₂ a₃ B V g Jab Jbc Jac T)
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R)
    (θ₀ : ℕ → Fin m → ℝ) (τ₀ : ℝ) {ξ₀ : PuncturedSections d isSpaced_zero p}
    (hξ₀ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ₀ q‖ ≤ r) :
    Tendsto (fun a : ((ℕ → Fin m → ℝ) × ℝ) × PuncturedSections d isSpaced_zero p =>
        fderiv ℝ (fun η => puncturedMap (hC := isSpaced_zero) (p := p)
          (triangleLead Φ (member J Y h a.1.1)) (triangleZero Φ (member J Y h a.1.1))
          (a.1.2, η)) a.2)
      (𝓝 ((θ₀, τ₀), ξ₀))
      (𝓝 (fderiv ℝ (fun η => puncturedMap (hC := isSpaced_zero) (p := p)
          (triangleLead Φ (member J Y h θ₀)) (triangleZero Φ (member J Y h θ₀))
          (τ₀, η)) ξ₀)) := by
  obtain ⟨r₀, hr₀, hle₀⟩ := hξ₀
  obtain ⟨r, hr, hrρ⟩ := exists_between hr₀
  obtain ⟨R₀, hab⟩ := hcoef.exists_const hc
    ⟨member J Y h θ₀ τ₀, H.isTriangleFamily_member θ₀ τ₀⟩ 0
  obtain ⟨R₁, hab₁, hunif⟩ := exists_end_bound_of_agree T hab
  have hends : ∀ a : ((ℕ → Fin m → ℝ) × ℝ) × PuncturedSections d isSpaced_zero p,
      ∀ z ∈ puncturedTriangle,
        z ∈ incomingEnd T ∨ Complex.I * z ∈ incomingEnd T ∨ z ∈ outgoingEnd T →
          member J Y h a.1.1 a.1.2 z = member J Y h θ₀ τ₀ z := fun a =>
    IsTriangleFamily.eq_on_ends (H.isTriangleFamily_member a.1.1 a.1.2)
      (H.isTriangleFamily_member θ₀ τ₀)
  have habn : ∀ a : ((ℕ → Fin m → ℝ) × ℝ) × PuncturedSections d isSpaced_zero p,
      IsPuncturedCoeff ({0} : Finset ℝ) (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₁
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h a.1.1 a.1.2)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h a.1.1 a.1.2) :=
    fun a => by
      obtain ⟨R', hn⟩ := hcoef.exists_const hc
        ⟨member J Y h a.1.1 a.1.2, H.isTriangleFamily_member a.1.1 a.1.2⟩ 0
      exact hunif R' _ (hends a) hn
  have heq : ∀ (θ : ℕ → Fin m → ℝ) (τ : ℝ),
      (fun η : PuncturedSections d isSpaced_zero p => puncturedMap (hC := isSpaced_zero) (p := p)
        (triangleLead Φ (member J Y h θ)) (triangleZero Φ (member J Y h θ)) (τ, η)) =
      fun η => puncturedMap (hC := isSpaced_zero) (p := p)
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h θ τ)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h θ τ) (0, η) :=
    fun θ τ => funext fun η => (puncturedMap_const Φ (member J Y h θ) τ 0 η).symm
  simp only [heq]
  refine Punctured.tendsto_fderiv_puncturedMap_slice hp hp' hab₁ habn
    (mem_univ (0 : EuclideanSpace ℝ (Fin 0))) hrρ (sub_pos.2 hr)
    (fun q => by linarith [hle₀ q]) (fun ε hε => ?_) (continuous_snd.tendsto _)
  have ht : Tendsto (fun a : ((ℕ → Fin m → ℝ) × ℝ) × PuncturedSections d isSpaced_zero p =>
      member J Y h a.1.1 a.1.2) (𝓝 ((θ₀, τ₀), ξ₀)) (𝓝 (member J Y h θ₀ τ₀)) :=
    ((H.continuous_member).comp (f := fun a : ((ℕ → Fin m → ℝ) × ℝ) ×
      PuncturedSections d isSpaced_zero p => a.1) continuous_fst).tendsto _
  have hsm : ∀ (θ : ℕ → Fin m → ℝ) (τ : ℝ) (x₀ : SymmetricProductSpace S d),
      ContDiffOn ℝ ∞ (familyCoefficients (member J Y h θ τ) x₀)
        (familyDomain (Fin d → ℂ) x₀) := fun θ τ =>
    contDiffOn_coefficients_family (J := member J Y h θ τ) (H.isTriangleFamily_member θ τ).1
  refine (hc.eventually_coefficients_close
    (J := fun a : ((ℕ → Fin m → ℝ) × ℝ) × PuncturedSections d isSpaced_zero p =>
      member J Y h a.1.1 a.1.2) (J₀ := member J Y h θ₀ τ₀)
    (fun a => hsm a.1.1 a.1.2) (hsm θ₀ τ₀) hends ht
    (0 : EuclideanSpace ℝ (Fin 0)) hrρ hε).mono fun i hi q hq w hw =>
      ⟨(hi q hq w hw).1, (hi q hq w hw).2.2⟩

/-- Near a bounded section the equations of the members are differentiable. -/
theorem eventually_differentiableAt_time (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : HasTriangleCoefficients a₁ a₂ a₃ B V g Jab Jbc Jac T)
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R)
    (θ₀ : ℕ → Fin m → ℝ) (τ₀ : ℝ) {ξ₀ : PuncturedSections d isSpaced_zero p}
    (hξ₀ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ₀ q‖ ≤ r) :
    ∀ᶠ a : ((ℕ → Fin m → ℝ) × ℝ) × PuncturedSections d isSpaced_zero p in
      𝓝 ((θ₀, τ₀), ξ₀), DifferentiableAt ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
        (triangleLead Φ (member J Y h a.1.1)) (triangleZero Φ (member J Y h a.1.1)))
        (a.1.2, a.2) := by
  obtain ⟨r₀, hr₀, hle₀⟩ := hξ₀
  obtain ⟨r, hr, hrρ⟩ := exists_between hr₀
  obtain ⟨ε₀, hε₀, hball⟩ := exists_closedBall_rep_le hp hp' hr hle₀
  have hnear : closedBall ξ₀ ε₀ ∈ 𝓝 ξ₀ := closedBall_mem_nhds ξ₀ hε₀
  filter_upwards [prod_mem_nhds (x := (θ₀, τ₀)) univ_mem hnear] with a ha
  obtain ⟨R', hab⟩ := H.exists_isPuncturedCoeff_member a.1.1 hcoef hc
  have hb : ∀ q, ‖Punctured.rep a.2 q‖ ≤ r := hball a.2 ha.2
  have hdom : (a.1.2, a.2) ∈ puncturedDomain (hC := isSpaced_zero) (p := p) univ ρ :=
    ⟨mem_univ _, r, hrρ, hb⟩
  exact ((Punctured.contDiffOn_puncturedMap hp hp' hab).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds hdom)).differentiableAt
      (by simp)

/-- **The surjectivity of the whole derivative is open** in the parameters, the time and the
section, where its part in the section has finite dimensional kernel. -/
theorem eventually_surjective_fderiv_time [CompactSpace S] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : HasTriangleCoefficients a₁ a₂ a₃ B V g Jab Jbc Jac T)
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R)
    {θ₀ : ℕ → Fin m → ℝ} {τ₀ : ℝ} {ξ₀ : PuncturedSections d isSpaced_zero p}
    (hξ₀ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ₀ q‖ ≤ r)
    (hker : FiniteDimensional ℝ (fderiv ℝ (fun η => puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ (member J Y h θ₀)) (triangleZero Φ (member J Y h θ₀)) (τ₀, η)) ξ₀).ker)
    (hsurj : Function.Surjective (fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ (member J Y h θ₀)) (triangleZero Φ (member J Y h θ₀))) (τ₀, ξ₀))) :
    ∀ᶠ a : ((ℕ → Fin m → ℝ) × ℝ) × PuncturedSections d isSpaced_zero p in
      𝓝 ((θ₀, τ₀), ξ₀), Function.Surjective (fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
        (triangleLead Φ (member J Y h a.1.1)) (triangleZero Φ (member J Y h a.1.1)))
        (a.1.2, a.2)) := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  have hdiff := H.eventually_differentiableAt_time hp hp' hcoef hc θ₀ τ₀ hξ₀
  have hd₀ := hdiff.self_of_nhds
  have hG := tendsto_of_tendsto_apply_inr (H.tendsto_fderiv_time hp hp' hcoef hc θ₀ τ₀ hξ₀) (by
    rw [fderiv_comp_inr_eq_slice hd₀]
    exact (H.tendsto_fderiv_slice hp hp' hcoef hc θ₀ τ₀ hξ₀).congr'
      (hdiff.mono fun a ha => (fderiv_comp_inr_eq_slice ha).symm))
  have : FiniteDimensional ℝ ((fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ (member J Y h θ₀)) (triangleZero Φ (member J Y h θ₀))) (τ₀, ξ₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ (PuncturedSections d isSpaced_zero p))).ker := by
    rw [fderiv_comp_inr_eq_slice hd₀]
    exact hker
  have := finiteDimensional_ker_of_comp_inr (fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
    (triangleLead Φ (member J Y h θ₀)) (triangleZero Φ (member J Y h θ₀))) (τ₀, ξ₀))
  exact hG.eventually (eventually_surjective_of_closedComplemented hsurj
    (Submodule.ClosedComplemented.of_finiteDimensional _))

end IsPerturbation

end TriangleHomotopy

end FloerAnalysis
