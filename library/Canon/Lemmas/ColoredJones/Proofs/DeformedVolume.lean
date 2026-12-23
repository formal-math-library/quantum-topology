/-
The volume of the deformed hyperbolic structures from the analytic volume.
-/
import Canon.ColoredJones.AnalyticVolume
import Canon.Lemmas.ColoredJones.Proofs.TorusVariation
import Canon.Lemmas.FurtherNotions.CuspShape
import Canon.Lemmas.FurtherNotions.LogCoordinate
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The volume of the deformed hyperbolic structures

Near the complete structure a point of the geometric component of a knot stands for a deformed
hyperbolic structure, whose holonomy has the eigenvalues `m = e ^ u` and `ℓ = e ^ v` on the meridian
and the longitude.  Its volume is the sum of the volumes of the ideal simplices of a chain that
bounds the torus.  It differs from the volume of the complete structure by the analytic volume less
`2 Re u Im v`.

## Main result

* `ColoredJones.Determination.IsAnalyticVolume.volume_sub`
-/

noncomputable section

open Filter Set Metric TopologicalRecursion Matrix
open FurtherNotions.DeterminationPotential FurtherNotions.CuspShape
open Published2.KleinModel (idealPoint)
open scoped Topology Manifold MatrixGroups OnePoint

namespace ColoredJones.Determination.IsAnalyticVolume

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {x ℓ : X → ℂ}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {c : X}
  {D : Determination x ℓ} {V S : X → ℝ}

/-- **The volume of the deformed structures.**  Let `ρ` be a holomorphic family of representations
near the complete structure `c` in which the meridian `μ` and the longitude `lam` fix the point at
infinity, with eigenvalues `m`, `m ^ 2 = x`, and `ℓ`, and let only their products fix it at `c`.
For a chain `z` that bounds `N` times the torus, the volume of `ρ p` less that of `ρ c` is `N` times
`Vol_a - 2 Re u Im v`. -/
theorem volume_sub (h : D.IsAnalyticVolume K c V S) {G : Type*} [Group G] {μ lam : G}
    {z : (Fin 4 → G) →₀ ℤ} {N : ℕ} (hz : BoundsTorus μ lam z N)
    {ρ : X → G →* SL(2, ℂ)}
    (hρ : ∀ᶠ p in 𝓝 c, ∀ g i j, DifferentiableAt ℂ
      ((fun q => (ρ q g).1 i j) ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))
    (hfix : ∀ᶠ p in 𝓝 c, (ρ p μ).1 1 0 = 0 ∧ (ρ p lam).1 1 0 = 0 ∧ (ρ p μ).1 0 0 ^ 2 = x p ∧
      (ρ p lam).1 0 0 = ℓ p)
    (hcusp : ∀ g, (ρ c g).1 1 0 = 0 → g ∈ Subgroup.closure {μ, lam}) :
    ∀ᶠ p in 𝓝 c,
      Published2.ChainVolume.chainVolume (Hyperbolic.moebius.comp (ρ p)) (idealPoint ∞) z -
          Published2.ChainVolume.chainVolume (Hyperbolic.moebius.comp (ρ c)) (idealPoint ∞) z =
        N * (V p - Real.log ‖x p‖ * (D.logL p).im) := by
  obtain ⟨σ, hσ0, hσ, hinv, hζ⟩ := FurtherNotions.LogCoordinate.exists_coordinate
    (D.sheet_regular h.mem_sheet) h.isGeometricCurve.map_point
  have hσ' : Tendsto σ (𝓝 0) (𝓝 c) := hσ0 ▸ hσ
  -- the vertices of different peripheral classes stay apart
  have hsep : ∀ᶠ p in 𝓝 c, ∀ s ∈ z.support, ∀ i j, (ρ p ((s i)⁻¹ * s j)).1 1 0 = 0 →
      (s i)⁻¹ * s j ∈ Subgroup.closure {μ, lam} := by
    refine (eventually_all_finset _).2 fun s _ => eventually_all.2 fun i => eventually_all.2
      fun j => ?_
    by_cases hg : (s i)⁻¹ * s j ∈ Subgroup.closure {μ, lam}
    · exact .of_forall fun _ _ => hg
    · have h1 := (hρ.self_of_nhds ((s i)⁻¹ * s j) 1 0).continuousAt
      have h2 : ContinuousAt (fun p => (ρ p ((s i)⁻¹ * s j)).1 1 0) c := by
        refine (ContinuousAt.comp h1 ((chartAt ℂ c).continuousAt (mem_chart_source ℂ c))).congr ?_
        filter_upwards [(chartAt ℂ c).open_source.mem_nhds (mem_chart_source ℂ c)] with q hq
        simp [(chartAt ℂ c).left_inv hq]
      exact (h2.eventually_ne fun e => hg (hcusp _ e)).mono fun p hp e => absurd e hp
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hζ.and ((hσ'.eventually
    (D.isOpen_sheet.mem_nhds h.mem_sheet)).and ((hσ'.eventually hρ).and
      ((hσ'.eventually hfix).and (hσ'.eventually hsep)))))
  filter_upwards [hinv, (FurtherNotions.LogCoordinate.tendsto_log (D.sheet_regular h.mem_sheet)
    h.isGeometricCurve.map_point).eventually (ball_mem_nhds 0 hr)] with p hp hpr
  set ζ := Complex.log (x p)
  have hpath : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ) * ζ) ζ t := fun t => by
    simpa using (hasDerivAt_id t).ofReal_comp.mul_const ζ
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * ζ ∈ ball (0 : ℂ) r := fun t ht => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.1 hpr)
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ =>
      N * (V (σ (s * ζ)) - s * ζ.re * (D.logL (σ (s * ζ))).im) -
        Published2.ChainVolume.chainVolume (Hyperbolic.moebius.comp (ρ (σ (s * ζ))))
          (idealPoint ∞) z) 0 t := fun t ht => by
    have hev : ∀ᶠ s : ℝ in 𝓝 t, (s : ℂ) * ζ ∈ ball (0 : ℂ) r :=
      (hpath t).continuousAt.eventually_mem (isOpen_ball.mem_nhds (hmem t ht))
    obtain ⟨⟨hx, hT⟩, hs, hd, hf, hsp⟩ := hball _ (hmem t ht)
    have hℓ : ℓ (σ (t * ζ)) ≠ 0 := D.exp_logL _ hs ▸ Complex.exp_ne_zero _
    obtain ⟨-, h0, hdx⟩ := D.sheet_regular hs
    have hne : dlog x (σ (t * ζ)) ≠ 0 := div_ne_zero hdx (by simpa using h0)
    -- the logarithm of the longitude
    set b := dlog ℓ (σ (t * ζ)) / dlog x (σ (t * ζ))
    have hL : HasDerivAt (D.logL ∘ σ) b (t * ζ) := hT _ _
      (hasDerivAt_log D.isOpen_sheet D.continuousOn_logL D.exp_logL hs
        (analyticAt_longitude h.isGeometricCurve hℓ))
    -- the analytic volume
    have hV : HasDerivAt (fun ζ => Complex.I * (V (σ ζ) + Complex.I * S (σ ζ)))
        (D.logL (σ (t * ζ))) (t * ζ) := by
      have h4 := hT (fun q => Complex.I * (V q + Complex.I * S q))
        (D.logL (σ (t * ζ)) * dlog x (σ (t * ζ)))
        ((((h.hasDerivAt _ hs).const_mul 2).congr_of_eventuallyEq (.of_forall fun z => by
          simp only [Function.comp_apply]
          ring)).congr_deriv (by ring))
      rwa [mul_div_cancel_right₀ _ hne] at h4
    have hV' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hV.comp t (hpath t))
    have hL' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hL.comp t (hpath t))
    -- the eigenvalues along the segment
    have hentry : ∀ g i j, ∃ a, HasDerivAt (fun s : ℝ => (ρ (σ (s * ζ)) g).1 i j) a t :=
      fun g i j => ⟨_, HasDerivAt.comp (h₂ := (fun q => (ρ q g).1 i j) ∘ σ) t
        (hT _ _ (hd g i j).hasDerivAt) (hpath t)⟩
    obtain ⟨m', hm'⟩ := hentry μ 0 0
    have hl' : HasDerivAt (fun s : ℝ => ℓ (σ (s * ζ))) (ℓ (σ (t * ζ)) * (b * ζ)) t := by
      refine ((hL.comp t (hpath t)).cexp.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [hev] with s hs'
        exact (D.exp_logL _ (hball _ hs').2.1).symm
      · simp [D.exp_logL _ hs]
    have hm2 : (ρ (σ (t * ζ)) μ).1 0 0 ^ 2 = Complex.exp (t * ζ) := hf.2.2.1.trans hx
    have hm0 : (ρ (σ (t * ζ)) μ).1 0 0 ≠ 0 := fun e => Complex.exp_ne_zero (t * ζ) (by
      rw [← hm2, e, zero_pow two_ne_zero])
    have hmd : m' / (ρ (σ (t * ζ)) μ).1 0 0 = ζ / 2 := by
      have h1 := (hm'.pow 2).unique ((hpath t).cexp.congr_of_eventuallyEq (by
        filter_upwards [hev] with s hs'
        exact (hball _ hs').2.2.2.1.2.2.1.trans (hball _ hs').1.1))
      rw [div_eq_div_iff hm0 two_ne_zero]
      refine mul_left_cancel₀ hm0 ?_
      rw [← hm2] at h1
      norm_num at h1
      linear_combination h1
    have hlm : Real.log ‖(ρ (σ (t * ζ)) μ).1 0 0‖ = t * ζ.re / 2 := by
      have h1 := congrArg (fun w => Real.log ‖w‖) hm2
      simp [Complex.norm_exp] at h1
      linarith
    have hll : Real.log ‖ℓ (σ (t * ζ))‖ = (D.logL (σ (t * ζ))).re := by
      rw [← D.exp_logL _ hs, Complex.norm_exp, Real.log_exp]
    have hvol := hz.hasDerivAt_chainVolume (ρ := fun s : ℝ => ρ (σ (s * ζ)))
      (fun g i j => (hentry g i j).elim fun _ h => h.differentiableAt)
      (hev.mono fun s hs' => ⟨(hball _ hs').2.2.2.1.1, (hball _ hs').2.2.2.1.2.1⟩) hsp
    have hl0 : (fun s : ℝ => (ρ (σ (s * ζ)) lam).1 0 0) =ᶠ[𝓝 t] fun s => ℓ (σ (s * ζ)) :=
      hev.mono fun s hs' => (hball _ hs').2.2.2.1.2.2.2
    have hreg : Published2.RegulatorForm.regulatorForm (fun s : ℝ => (ρ (σ (s * ζ)) μ).1 0 0)
        (fun s : ℝ => (ρ (σ (s * ζ)) lam).1 0 0) t 1 =
          t * ζ.re / 2 * (b * ζ).im - (D.logL (σ (t * ζ))).re * (ζ / 2).im := by
      rw [Published2.RegulatorForm.Sanity.regulatorForm_apply, fderiv_apply_one_eq_deriv,
        fderiv_apply_one_eq_deriv, hm'.deriv, (hl'.congr_of_eventuallyEq hl0).deriv, hmd, hlm,
        hf.2.2.2, hll, mul_div_cancel_left₀ _ hℓ]
    rw [hreg] at hvol
    refine ((((hV'.congr_of_eventuallyEq (.of_forall fun s => ?_)).sub
      (((hasDerivAt_id t).mul_const ζ.re).mul hL')).const_mul (N : ℝ)).sub hvol).congr_deriv ?_
    · simp
    · simp
      ring
  have hconst := constant_of_has_deriv_right_zero
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  have hlog : Real.log ‖x p‖ = ζ.re := by simp [ζ, Complex.log_re]
  simp [hp, hσ0, h.volume_eq] at hconst
  rw [hlog]
  linarith

end ColoredJones.Determination.IsAnalyticVolume

end
