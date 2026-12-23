/-
Finitely many perturbations of a family make the equation of a triangle onto.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TR.Augmented
import Canon.Lemmas.FloerAnalysis.TR.CokernelVanishing
import Canon.Lemmas.FloerAnalysis.TRI.FamilyPerturbationValue
import Canon.Lemmas.FloerAnalysis.TRI.FreePoints
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOperators
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip
import Canon.Lemmas.FloerAnalysis.TRI.WeightedScale

/-!
# Perturbations that make the equation of a triangle onto

A non-constant holomorphic triangle whose value at `1` is off the closed set `C` has an open set
of interior points off the three ends, with values off `C`, at which its differential does not
vanish.  In the coordinates of the strip fields that are zero on `C`, cut off near such a point,
give perturbation terms of any value there, so a functional that kills the range of the equation
and these terms vanishes: finitely many of them complete a closed range of finite codimension in
the weighted space of the punctured strip.

## Main results

* `FloerAnalysis.exists_free_open`: free points in the strip over any open set of the disc.
* `FloerAnalysis.exists_finite_perturbations_on`: terms supported in any open set of values off
  the closed set complete the range.
* `FloerAnalysis.exists_cutoff_on_disc`: a cut off function carried to the disc.
-/

open MeasureTheory Set Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal
open HeegaardFloer.PathCoefficients (coefficients)
open FloerAnalysis.GLUB (fibreDeriv)

noncomputable section

namespace FloerAnalysis

/-- A cut off function with compact support in the open strip is the pull back of one on the plane
that is supported in the open disc, near the image of the support. -/
theorem exists_cutoff_on_disc {ρ : ℝ × ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρs : tsupport ρ ⊆ openStrip) (hρI : ∀ p, ρ p ∈ Icc (0 : ℝ) 1) :
    ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ z, ψ z ∈ Icc (0 : ℝ) 1) ∧
      tsupport ψ ⊆ (fun p : ℝ × ℝ => stripMap (p.1 + p.2 * Complex.I)) '' tsupport ρ ∧
      ∀ p ∈ openStrip, ψ (stripMap (p.1 + p.2 * Complex.I)) = ρ p := by
  classical
  set h : ℝ × ℝ → ℂ := fun p => stripMap (p.1 + p.2 * Complex.I) with hh
  set g : ℂ → ℝ × ℝ := fun z => ((stripInv z).re, (stripInv z).im) with hg
  set ψ : ℂ → ℝ := fun z => if ‖z‖ < 1 then ρ (g z) else 0 with hψ
  have hre : ∀ p ∈ openStrip, ((p.1 : ℂ) + p.2 * Complex.I).re ∈ Ioo (0 : ℝ) 1 := fun p hp => by
    rw [re_coord]; exact hp.1
  have hhg : ∀ z, ‖z‖ < 1 → h (g z) = z := fun z hz => by
    simp only [hh, hg, Complex.re_add_im]
    exact stripMap_stripInv hz
  have hgh : ∀ p ∈ openStrip, g (h p) = p := fun p hp => by
    simp only [hg, hh, stripInv_stripMap (Ioo_subset_Icc_self (hre p hp))]
    exact Prod.ext (re_coord p) (im_coord p)
  have hK : IsCompact (h '' tsupport ρ) := hρc.image_of_continuousOn fun p hp => by
    refine ((StripDisc.contDiffAt_stripMap (n := 0) ?_).continuousAt.comp
      (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * Complex.I).continuousAt
      ).continuousWithinAt
    exact exp_pi_I_mul_add_I_ne_zero (hre p (hρs hp)).1.le (hre p (hρs hp)).2.le
  have hoff : ∀ z ∉ h '' tsupport ρ, ψ z = 0 := fun z hz => by
    by_cases hz1 : ‖z‖ < 1
    · refine (if_pos hz1).trans ?_
      by_contra hne
      exact hz ⟨g z, subset_tsupport ρ hne, hhg z hz1⟩
    · exact if_neg hz1
  have hts : tsupport ψ ⊆ h '' tsupport ρ :=
    closure_minimal (fun z hz => by_contra fun hn => hz (hoff z hn)) hK.isClosed
  refine ⟨ψ, contDiff_iff_contDiffAt.2 fun z => ?_, HasCompactSupport.intro hK hoff, fun z => ?_,
    hts, fun p hp => ?_⟩
  · by_cases hz : z ∈ h '' tsupport ρ
    · obtain ⟨p, hp, rfl⟩ := hz
      have hlt : ‖h p‖ < 1 := norm_stripMap_lt (hre p (hρs hp)).1 (hre p (hρs hp)).2
      have hne : h p ≠ -Complex.I := fun e => by simp [e] at hlt
      have hsl : halfPlanePoint (h p) ∈ Complex.slitPlane := by
        refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
        rw [im_halfPlanePoint, Complex.normSq_eq_norm_sq]
        exact (div_pos (by nlinarith [norm_nonneg (h p)])
          (Complex.normSq_pos.2 (one_sub_I_mul_ne_zero hne))).ne'
      have hd : ContDiffAt ℝ ∞ stripInv (h p) := StripDisc.contDiffAt_stripInv hne hsl
      refine (hρ.contDiffAt.comp (h p) ((Complex.reCLM.contDiff.contDiffAt.comp _ hd).prodMk
        (Complex.imCLM.contDiff.contDiffAt.comp _ hd))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with w hw
      exact if_pos hw
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hz) fun w hw => hoff w hw))
  · rw [hψ]
    dsimp only
    split_ifs
    exacts [hρI _, ⟨le_rfl, zero_le_one⟩]
  · exact (if_pos (norm_stripMap_lt (hre p hp).1 (hre p hp).2)).trans (congrArg ρ (hgh p hp))

section FreeOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
  {J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {f : ℂ → X}

/-- The part of the disc off the three ends of size `T`. -/
def offEnds (T : ℝ) : Set ℂ :=
  {z | ‖1 + Complex.I * z‖ < Real.exp (Real.pi * T) * ‖1 - Complex.I * z‖ ∧
    ‖1 + Complex.I * (Complex.I * z)‖ <
      Real.exp (Real.pi * T) * ‖1 - Complex.I * (Complex.I * z)‖ ∧
    ‖1 - Complex.I * z‖ < Real.exp (Real.pi * T) * ‖1 + Complex.I * z‖}

/-- A non-constant solution has over every open set of the disc an open set of points of the
strip at which `∂u/∂t` does not vanish. -/
theorem exists_free_open
    (hJ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : ℂ × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (Metric.ball 0 1 ×ˢ univ))
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      J z x (J z x v) = -v)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (Metric.ball 0 1))
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z Complex.I = J z (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (1 : ℂ)))
    (hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, ∃ z' ∈ Metric.ball (0 : ℂ) 1, f z ≠ f z')
    {O : Set ℂ} (hO : IsOpen O) (hOne : O.Nonempty) (hOb : O ⊆ Metric.ball 0 1) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ openStrip ∧
      ∀ p ∈ U, stripMap (p.1 + p.2 * Complex.I) ∈ O ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (cornerForm 1 f) p (0, 1) ≠ 0 := by
  obtain ⟨z, hzO, hdz⟩ := exists_isOpen_mfderiv_ne_zero Metric.isOpen_ball
    (convex_ball 0 1).isPreconnected hJ hsq hf heq hne hO hOne hOb
  have hz := hOb hzO
  set u := cornerForm 1 f with hu
  set p : ℝ × ℝ := ((stripInv z).re, (stripInv z).im) with hp
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hcoord : ((p.1 : ℂ) + p.2 * Complex.I) = stripInv z := Complex.re_add_im _
  have hpz : stripMap ((p.1 : ℂ) + p.2 * Complex.I) = z := by
    rw [hcoord, stripMap_stripInv hz1]
  have hpS : p ∈ openStrip := ⟨⟨re_stripInv_pos hz1, re_stripInv_lt_one hz1⟩, mem_univ _⟩
  have hmap : MapsTo (fun q : ℝ × ℝ => stripMap (q.1 + q.2 * Complex.I)) openStrip
      (Metric.ball 0 1) := fun q hq => mem_ball_zero_iff.2
    (norm_stripMap_lt (by rw [re_coord]; exact hq.1.1) (by rw [re_coord]; exact hq.1.2))
  have hsmap : ∀ q ∈ openStrip,
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => stripMap (q.1 + q.2 * Complex.I)) q := fun q hq =>
    (StripDisc.contDiffAt_stripMap (exp_pi_I_mul_add_I_ne_zero (by rw [re_coord]; exact hq.1.1.le)
      (by rw [re_coord]; exact hq.1.2.le))).comp q
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).contDiffAt
  have hueq : u = f ∘ fun q : ℝ × ℝ => stripMap (q.1 + q.2 * Complex.I) := by
    funext q
    simp [hu, cornerForm, discChart]
  have hum : ∀ q ∈ openStrip, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ u q := fun q hq => by
    rw [hueq]
    exact (hf.contMDiffAt (Metric.isOpen_ball.mem_nhds (hmap hq))).comp q
      (hsmap q hq).contMDiffAt
  -- the time derivative at the point
  have ht : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u p (0, 1) ≠ 0 := by
    intro h0
    have hw : (stripInv z).re ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hpS.1
    obtain ⟨c, hc0, hc⟩ := exists_hasDerivAt_discChart (r := 1) norm_one hw
    have hcd : HasDerivAt stripMap c (stripInv z) := by
      simpa [funext fun w => show discChart 1 w = stripMap w from one_mul _] using hc
    set L : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap with hL
    have hfun : u = (f ∘ stripMap) ∘ L := by
      funext q
      simp [hueq, hL, Complex.equivRealProdCLM_symm_apply]
    have hLp : L p = stripInv z := by simp [hL, hp, Complex.equivRealProdCLM_symm_apply]
    have hsm : HasFDerivAt stripMap ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ)
        (stripInv z) := hcd.hasFDerivAt.restrictScalars ℝ
    have hfd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (stripMap (stripInv z)) := by
      rw [stripMap_stripInv hz1]
      exact (hf.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
    have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u p (0, 1) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (c * Complex.I) := by
      rw [hfun, mfderiv_comp p (hLp ▸ hfd.comp _ hsm.differentiableAt.mdifferentiableAt)
        L.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, L.fderiv,
        hLp, mfderiv_comp _ hfd hsm.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
        hsm.fderiv, stripMap_stripInv hz1]
      show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (L (0, 1) • c) = _
      simp [hL, Complex.equivRealProdCLM_symm_apply, mul_comm]
    set D : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z with hD
    set A : E := D 1 with hA
    set Jz : E →L[ℝ] E := J z (f z) with hJz
    set v := c * Complex.I with hv
    have hDv : v.re • A + v.im • Jz A = 0 := by
      have : D v = v.re • A + v.im • D Complex.I := by
        conv_lhs => rw [← Complex.re_add_im v, show (v.re : ℂ) = v.re • (1 : ℂ) by simp,
          show (v.im : ℂ) * Complex.I = v.im • Complex.I by simp, map_add, map_smul, map_smul]
      rw [show Jz A = D Complex.I from (heq z hz).symm, ← this]
      exact hcomp.symm.trans h0
    have hJA : v.re • Jz A + v.im • -A = 0 := by
      have h := congrArg Jz hDv
      rwa [map_zero, map_add, map_smul, map_smul, show Jz (Jz A) = -A from hsq z hz (f z) A] at h
    have h2 : (v.re * v.re + v.im * v.im) • A = 0 := by
      have := congrArg₂ (fun a b : E => v.re • a - v.im • b) hDv hJA
      simp only [smul_zero, sub_zero] at this
      rw [← this]
      module
    refine hdz (show A = 0 from (smul_eq_zero.1 h2).resolve_left ?_)
    rw [← Complex.normSq_apply, Complex.normSq_eq_zero]
    exact mul_ne_zero hc0 Complex.I_ne_zero
  -- an open neighbourhood
  set φ := extChartAt 𝓘(ℝ, E) (u p) with hφ
  have hev : ∀ᶠ q in 𝓝 p, q ∈ openStrip ∧
      stripMap (q.1 + q.2 * Complex.I) ∈ O ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u q (0, 1) ≠ 0 := by
    have hS := isOpen_openStrip.eventually_mem hpS
    have h2 : ∀ᶠ q in 𝓝 p, stripMap (q.1 + q.2 * Complex.I) ∈ O :=
      (hsmap p hpS).continuousAt.eventually (hO.mem_nhds (by simpa [hpz] using hzO))
    have h4 : ∀ᶠ q in 𝓝 p, u q ∈ (chartAt E (u p)).source :=
      (hum p hpS).continuousAt.eventually
        ((chartAt E (u p)).open_source.mem_nhds (mem_chart_source E _))
    have hcd : ContDiffAt ℝ ∞ (fun q => φ (u q)) p :=
      contDiffAt_chart_comp (hum p hpS) (mem_chart_source E _)
    have hchain : ∀ q ∈ openStrip, u q ∈ (chartAt E (u p)).source →
        fderiv ℝ (fun q => φ (u q)) q (0, 1) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u q) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u q (0, 1)) := by
      intro q hq hqs
      rw [← mfderiv_eq_fderiv, show (fun q => φ (u q)) = φ ∘ u from rfl,
        mfderiv_comp q (mdifferentiableAt_extChartAt hqs)
          ((hum q hq).mdifferentiableAt (by simp))]
      rfl
    have hne0 : fderiv ℝ (fun q => φ (u q)) p (0, 1) ≠ 0 := by
      rw [hchain p hpS (mem_chart_source E _)]
      exact fun h => ht ((isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E))
        (mem_extChartAt_source (u p))).injective (h.trans (map_zero _).symm))
    have h5 : ∀ᶠ q in 𝓝 p, fderiv ℝ (fun q => φ (u q)) q (0, 1) ≠ 0 :=
      (((hcd.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 0)
        le_rfl).continuousAt.clm_apply continuousAt_const).eventually_ne hne0
    filter_upwards [hS, h2, h4, h5] with q hq hq2 hq4 hq5
    refine ⟨hq, hq2, fun h => hq5 ?_⟩
    rw [hchain q hq hq4, h]
    exact map_zero _
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hev
  exact ⟨U, hUo, ⟨p, hpU⟩, fun q hq => (hU q hq).1, fun q hq => (hU q hq).2⟩

/-- The part of the disc off the ends is open. -/
theorem isOpen_offEnds (T : ℝ) : IsOpen (offEnds T) := by
  rw [offEnds, Set.ofPred_and, Set.ofPred_and]
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
    ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))

/-- The part of the disc off the ends misses the three end neighbourhoods. -/
theorem notMem_ends_of_offEnds {T : ℝ} {z : ℂ} (h : z ∈ offEnds T) :
    ¬(z ∈ incomingEnd T ∨ Complex.I * z ∈ incomingEnd T ∨ z ∈ outgoingEnd T) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [incomingEnd, outgoingEnd, mem_ofPred_eq, not_or, not_lt]
  exact ⟨h1.le, h2.le, h3.le⟩

omit [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The coefficients of a family read through a continuous map of parameters are continuous. -/
theorem continuousOn_coefficients_comp {K : Set ℂ}
    {F : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {x₀ : X}
    (hF : ContinuousOn (fun q : ℂ × E => coefficients (fun _ => F q.1) x₀ (0, q.2))
      (K ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    {h : ℝ × ℝ → ℂ} {S : Set (ℝ × ℝ)} (hh : ContinuousOn h S) (hm : MapsTo h S K) :
    ContinuousOn (fun b : (ℝ × ℝ) × E => coefficients (fun _ => F (h b.1)) x₀ (0, b.2))
      (S ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := by
  have hg : ContinuousOn (fun b : (ℝ × ℝ) × E => (h b.1, b.2))
      (S ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) :=
    (hh.comp continuousOn_fst fun b hb => hb.1).prodMk continuousOn_snd
  have h2 := hF.comp hg fun b hb => mk_mem_prod (hm hb.1) hb.2
  simp only [Function.comp_def] at h2
  exact h2

/-- **Finitely many perturbations.**  Along a non-constant solution with values off the closed set
`C` on an open set `O` of the disc, a closed subspace `R` of finite codimension in the weighted
space of the punctured strip is completed by finitely many scaled perturbation terms, with cut off
functions supported in `O` and fields zero on `C`, when `R` contains the scaled values of an
operator `ξ_s + a ξ_t + B ξ` on the maps with compact support in the open strip. -/
theorem exists_finite_perturbations_on
    (hJ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : ℂ × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (Metric.ball 0 1 ×ˢ univ))
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      J z x (J z x v) = -v)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (Metric.ball 0 1))
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z Complex.I = J z (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (1 : ℂ)))
    (hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, ∃ z' ∈ Metric.ball (0 : ℂ) 1, f z ≠ f z')
    {O : Set ℂ} (hO : IsOpen O) (hOne : O.Nonempty) (hOb : O ⊆ Metric.ball 0 1) {C : Set X}
    (hC : IsClosed C) (hOC : ∀ z ∈ O, f z ∉ C)
    {Φ : (ℝ × ℝ) × E → X} {ξ₀ : ℝ × ℝ → E}
    (hΦ : ∀ p ∈ openStrip, ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) ∞ Φ (p, ξ₀ p))
    (hΦf : ∀ p ∈ openStrip, (fibreDeriv Φ (p, ξ₀ p)).IsInvertible)
    (hu : ∀ p ∈ openStrip, Φ (p, ξ₀ p) = cornerForm 1 f p) (hξ : ContinuousOn ξ₀ openStrip)
    {P : Finset ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (hq' : q ≠ (∞ : ℝ≥0∞))
    {R : Submodule ℝ (Lp E q (puncturedMeasure P))}
    (hR : IsClosed (R : Set (Lp E q (puncturedMeasure P)))) (hfin : R.CoFG)
    {a B : ℝ × ℝ → E →L[ℝ] E} (ha : ContDiffOn ℝ 1 a openStrip)
    (ha2 : ∀ x ∈ openStrip, ∀ v, a x (a x v) = -v) (hB : ContinuousOn B openStrip)
    (hrange : ∀ ξ : ℝ × ℝ → E, ContDiff ℝ 1 ξ → HasCompactSupport ξ → tsupport ξ ⊆ openStrip →
      ∀ hm : MemLp (fun x => Punctured.scale P x •
          (fderiv ℝ ξ x (1, 0) + a x (fderiv ℝ ξ x (0, 1)) + B x (ξ x))) q (puncturedMeasure P),
        hm.toLp _ ∈ R) :
    ∃ (m : ℕ) (ψ : Fin m → ℂ → ℝ) (Y : Fin m → EndomorphismPath 𝓘(ℝ, E) X),
      (∀ i x₁, ContDiffOn ℝ ∞ (coefficients (Y i) x₁)
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₁).target)) ∧
      (∀ i, ∀ x ∈ C, Y i 0 x = 0) ∧ (∀ i, ContDiff ℝ ∞ (ψ i)) ∧
      (∀ i z, ψ i z ∈ Icc (0 : ℝ) 1) ∧ (∀ i, HasCompactSupport (ψ i)) ∧
      (∀ i, tsupport (ψ i) ⊆ O) ∧
      ∃ hm : ∀ i, MemLp (fun x => Punctured.scale P x • chartPerturbation Φ
          (fun _ => J (stripMap (x.1 + x.2 * Complex.I)))
          (fun _ y => ψ i (stripMap (x.1 + x.2 * Complex.I)) • Y i 0 y) (cornerForm 1 f) ξ₀ x)
          q (puncturedMeasure P),
        ∀ η, ∃ r ∈ R, ∃ c : Fin m → ℝ, r + ∑ i, c i • (hm i).toLp _ = η := by
  obtain ⟨U, hUo, hUne, hUS, hUp⟩ := exists_free_open hJ hsq hf heq hne hO hOne hOb
  set u := cornerForm 1 f with hudef
  set h : ℝ × ℝ → ℂ := fun x => stripMap (x.1 + x.2 * Complex.I) with hh
  have hre : ∀ x ∈ openStrip, ((x.1 : ℂ) + x.2 * Complex.I).re ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    rw [re_coord]; exact hx.1
  have hmap : MapsTo h openStrip (Metric.ball 0 1) := fun x hx =>
    mem_ball_zero_iff.2 (norm_stripMap_lt (hre x hx).1 (hre x hx).2)
  have hsmap : ContDiffOn ℝ ∞ h openStrip := fun x hx =>
    ((StripDisc.contDiffAt_stripMap
      (exp_pi_I_mul_add_I_ne_zero (hre x hx).1.le (hre x hx).2.le)).comp x
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
          contDiff_const)).contDiffAt).contDiffWithinAt
  have hJc : ∀ x₀ : X, ContinuousOn
      (fun b : (ℝ × ℝ) × E => coefficients (fun _ => J (h b.1)) x₀ (0, b.2))
      (openStrip ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := fun x₀ =>
    continuousOn_coefficients_comp (contDiffOn_coefficients_family hJ x₀).continuousOn
      hsmap.continuousOn hmap
  have hus : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ u openStrip := by
    have hueq : u = f ∘ h := by funext x; simp [hudef, hh, cornerForm, discChart]
    rw [hueq]
    exact hf.comp hsmap.contMDiffOn hmap
  obtain ⟨M, hMd, hM⟩ :
      ∃ M : Lp E q (volume.restrict HeegaardFloer.strip) →L[ℝ] Lp E q (puncturedMeasure P),
        DenseRange M ∧ ∀ g, M g =ᵐ[puncturedMeasure P] fun x => Punctured.scale P x • g x :=
    exists_scaleMul (measurable_puncturedDensity P) (one_le_puncturedDensity P) hq hq'
  set term : (ℂ → ℝ) → EndomorphismPath 𝓘(ℝ, E) X → ℝ × ℝ → E := fun ψ Y x =>
    chartPerturbation Φ (fun _ => J (h x)) (fun _ y => ψ (h x) • Y 0 y) u ξ₀ x with hterm
  let ι := {b : (ℂ → ℝ) × EndomorphismPath 𝓘(ℝ, E) X //
    (∀ x₁, ContDiffOn ℝ ∞ (coefficients b.2 x₁)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₁).target)) ∧
    (∀ x ∈ C, b.2 0 x = 0) ∧ ContDiff ℝ ∞ b.1 ∧ (∀ z, b.1 z ∈ Icc (0 : ℝ) 1) ∧
    HasCompactSupport b.1 ∧ tsupport b.1 ⊆ O ∧
    MemLp (fun x => Punctured.scale P x • term b.1 b.2 x) q (puncturedMeasure P)}
  suffices key : ∀ l : Lp E q (puncturedMeasure P) →L[ℝ] ℝ, (∀ r ∈ R, l r = 0) →
      (∀ b : ι, l (b.2.2.2.2.2.2.2.toLp _) = 0) → l = 0 by
    obtain ⟨m, i, hi⟩ :=
      exists_finite_augmentation hR hfin (fun b : ι => b.2.2.2.2.2.2.2.toLp _) key
    exact ⟨m, fun k => (i k).1.1, fun k => (i k).1.2, fun k => (i k).2.1, fun k => (i k).2.2.1,
      fun k => (i k).2.2.2.1, fun k => (i k).2.2.2.2.1, fun k => (i k).2.2.2.2.2.1,
      fun k => (i k).2.2.2.2.2.2.1, fun k => (i k).2.2.2.2.2.2.2, hi⟩
  intro l hlR hlY
  set l' : Lp E q (volume.restrict HeegaardFloer.strip) →L[ℝ] ℝ := l.comp M with hl'
  suffices h0 : l' = 0 by
    refine ContinuousLinearMap.ext fun η => ?_
    exact hMd.induction_on η (isClosed_eq l.continuous continuous_zero)
      fun g => DFunLike.congr_fun h0 g
  refine eq_zero_of_cokernel hq hq' ha ha2 hB (fun ξ hξ1 hξc hξs hm => ?_)
    ⟨U, hUo, hUne, hUS, fun z hz v => ?_⟩
  · have hac : puncturedMeasure P ≪ volume.restrict HeegaardFloer.strip :=
      withDensity_absolutelyContinuous _ _
    have hae : (M (hm.toLp _) : ℝ × ℝ → E) =ᵐ[puncturedMeasure P] fun x =>
        Punctured.scale P x • (fderiv ℝ ξ x (1, 0) + a x (fderiv ℝ ξ x (0, 1)) + B x (ξ x)) := by
      filter_upwards [hM (hm.toLp _), hac.ae_le hm.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
    have hm' := (Lp.memLp (M (hm.toLp _))).ae_eq hae
    rw [hl', ContinuousLinearMap.comp_apply,
      show M (hm.toLp _) = hm'.toLp _ from Lp.ext (hae.trans hm'.coeFn_toLp.symm)]
    exact hlR _ (hrange ξ hξ1 hξc hξs hm')
  obtain ⟨hzO, hzt⟩ := hUp z hz
  have hzC : u z ∉ C := by
    rw [show u z = f (h z) by simp [hudef, hh, cornerForm, discChart]]
    exact hOC _ hzO
  obtain ⟨Y, N, hN, hNS, hYs, hY0, hcont, hval⟩ :=
    exists_familyPerturbationValue isOpen_openStrip hJc
      (fun x hx y v => hsq _ (hmap hx) y v) hus hΦ hΦf hu hξ hC (hUS hz) hzC hzt v
  refine ⟨fun x => chartPerturbation Φ (fun _ => J (h x)) (fun _ y => Y 0 y) u ξ₀ x,
    hcont.continuousAt hN, hval, fun W hW => ?_⟩
  have hWT : ∀ᶠ x in 𝓝 z, x ∈ W ∧ x ∈ N ∧ x ∈ U :=
    (Filter.eventually_mem_set.2 hW).and
      ((Filter.eventually_mem_set.2 hN).and (hUo.eventually_mem hz))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hWT
  let χ : ContDiffBump z := ⟨δ / 3, δ / 2, by linarith, by linarith⟩
  have hts : tsupport (χ : ℝ × ℝ → ℝ) ⊆ Metric.ball z δ := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (half_lt_self hδ)
  obtain ⟨ψ, hψs, hψc, hψI, hψt, hψh⟩ := exists_cutoff_on_disc χ.contDiff χ.hasCompactSupport
    (fun x hx => hUS (hball x (hts hx)).2.2) fun x => ⟨χ.nonneg, χ.le_one⟩
  set w := fun x => chartPerturbation Φ (fun _ => J (h x)) (fun _ y => Y 0 y) u ξ₀ x with hw
  have hρw : Continuous fun x => χ x • w x := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ Metric.ball z δ
    · exact χ.continuous.continuousAt.smul
        ((hcont.mono fun y hy => (hball y hy).2.1).continuousAt (Metric.isOpen_ball.mem_nhds hx))
    · refine (continuousAt_const (y := (0 : E))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h' => hx (hts h')] with y hy
      simp [hy]
  refine ⟨χ, fun x => χ.nonneg,
    (χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)).symm ▸ one_pos, hρw,
    χ.hasCompactSupport.smul_right,
    (tsupport_smul_subset_left _ _).trans fun x hx => (hball x (hts hx)).1, fun hm => ?_⟩
  have hψO : tsupport ψ ⊆ O := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hψt hy
    exact (hUp x (hball x (hts hx)).2.2).1
  have heqae : (fun x => Punctured.scale P x • term ψ Y x) =ᵐ[puncturedMeasure P]
      M (hm.toLp _) := by
    have hac : puncturedMeasure P ≪ volume.restrict HeegaardFloer.strip :=
      withDensity_absolutelyContinuous _ _
    filter_upwards [hM (hm.toLp _), hac.ae_le hm.coeFn_toLp, Punctured.ae_mem_interior P]
      with x hx1 hx2 hx3
    rw [hx1, hx2]
    refine congrArg (Punctured.scale P x • ·) ?_
    have hx4 : x ∈ openStrip := by
      rwa [HeegaardFloer.strip, interior_prod_eq, interior_Icc, interior_univ] at hx3
    simp only [hterm, hw]
    rw [show ψ (h x) = χ x from hψh x hx4]
    exact chartPerturbation_smul (Φ := Φ) (J := fun _ => J (h x)) (Y := fun _ y => Y 0 y)
      (u := u) (ξ₀ := ξ₀) (p := x) (χ x)
  have hmem : MemLp (fun x => Punctured.scale P x • term ψ Y x) q (puncturedMeasure P) :=
    (Lp.memLp (M (hm.toLp _))).ae_eq heqae.symm
  have := hlY ⟨(ψ, Y), hYs, hY0, hψs, hψI, hψc, hψO, hmem⟩
  rw [MemLp.toLp_congr hmem (Lp.memLp (M (hm.toLp _))) heqae, Lp.toLp_coeFn] at this
  exact this

end FreeOpen

end FloerAnalysis
