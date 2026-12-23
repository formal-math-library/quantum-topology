/-
The pair of pants between two translates in a band with the circle of a given disc as hole.
-/
import Canon.Lemmas.FloerAnalysis.BP.BandTranslate
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold3.Handlebody
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Pairs of pants in a band

Between the core of a band and its translate at a height the strip is an annulus, and any small
disc in it can be made the second hole of a smoothly embedded pair of pants whose other boundary
circles are the core and the translate.

## Main results

* `FloerAnalysis.BP.exists_band_pants`: the pair of pants.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.BP

open Isotopy (IsBand)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {G : ℝ × ℝ → S}

omit [RiemannSurface S] in
/-- The sign of the Jacobian determinant of a smooth immersion of an open plane set is locally
constant. -/
theorem eventually_det_pos [IsManifold 𝓘(ℂ) ω S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {f : ℂ → S} {U : Set ℂ}
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (s : ℝ)
    (h0 : 0 < s * (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z₀ : ℂ →L[ℝ] ℂ).det) :
    ∀ᶠ z in 𝓝 z₀, 0 < s * (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z : ℂ →L[ℝ] ℂ).det := by
  set κ := chartAt ℂ (f z₀)
  have hκ := mdifferentiable_chart (I := 𝓘(ℂ)) (f z₀)
  set V : Set ℂ := U ∩ f ⁻¹' κ.source
  have hV : IsOpen V := hf.continuousOn.isOpen_inter_preimage hU κ.open_source
  set g : ℂ → ℂ := κ ∘ f
  have hg : ContDiffOn ℝ ∞ g V := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ))).comp (hf.mono inter_subset_left) fun z hz => hz.2)
  have hcomp : ∀ z ∈ V, (fderiv ℝ g z).det =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ (f z) : ℂ →L[ℝ] ℂ).det *
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z : ℂ →L[ℝ] ℂ).det := fun z hz => by
    have hd1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z :=
      (hf.contMDiffAt (hU.mem_nhds hz.1)).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ (f z) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
        (κ.open_source.mem_nhds hz.2)).mdifferentiableAt (by simp)
    have h := mfderiv_comp z hd2 hd1
    rw [mfderiv_eq_fderiv] at h
    exact (congrArg ContinuousLinearMap.det h).trans (det_comp _ _)
  have hκpos : ∀ z ∈ V, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ (f z) : ℂ →L[ℝ] ℂ).det := fun z hz =>
    det_mfderiv_pos_of_complex (hκ.mdifferentiableAt hz.2) (hκ.mfderiv_injective hz.2)
  have hV0 : z₀ ∈ V := ⟨hz₀, mem_chart_source ℂ _⟩
  have hcont : ContinuousAt (fun z => s * (fderiv ℝ g z).det) z₀ :=
    continuousAt_const.mul (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hg.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt (hV.mem_nhds hV0)))
  have hpos : 0 < s * (fderiv ℝ g z₀).det := by
    rw [hcomp z₀ hV0, mul_left_comm]
    exact mul_pos (hκpos z₀ hV0) h0
  filter_upwards [hV.mem_nhds hV0, continuousAt_const.eventually_lt hcont hpos] with z hz hzp
  rw [hcomp z hz, mul_left_comm] at hzp
  exact pos_of_mul_pos_right hzp (hκpos z hz).le

omit [RiemannSurface S] in
/-- An injective immersion of a connected open plane set into a surface, or its composite with
the conjugation, is a disc. -/
theorem isDisc_or_isDisc_conj [IsManifold 𝓘(ℂ) ω S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {f : ℂ → S}
    {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f U)
    (hinj : InjOn f U)
    (hd : ∀ z ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)) :
    IsDisc f U ∨ IsDisc (f ∘ conj) (conj ⁻¹' U) := by
  set d : ℂ → ℝ := fun z => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z : ℂ →L[ℝ] ℂ).det
  have hne : ∀ z ∈ U, d z ≠ 0 := fun z hz => by
    let A : ℂ →ₗ[ℝ] ℂ := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z : ℂ →L[ℝ] ℂ).toLinearMap
    have hA : Injective A := hd z hz
    exact (LinearEquiv.isUnit_det'
      (LinearEquiv.ofBijective A ⟨hA, LinearMap.injective_iff_surjective.1 hA⟩)).ne_zero
  have hopen : ∀ s : ℝ, IsOpen {z ∈ U | 0 < s * d z} := fun s =>
    isOpen_iff_mem_nhds.2 fun z hz => by
      filter_upwards [hU.mem_nhds hz.1, eventually_det_pos hU hf hz.1 s hz.2] with y h1 h2
      exact ⟨h1, h2⟩
  have hcov : U ⊆ {z ∈ U | 0 < 1 * d z} ∪ {z ∈ U | 0 < (-1) * d z} := fun z hz => by
    rcases lt_or_gt_of_ne (hne z hz) with h | h
    · exact Or.inr ⟨hz, by simpa using h⟩
    · exact Or.inl ⟨hz, by simpa using h⟩
  have hdis : Disjoint {z ∈ U | 0 < 1 * d z} {z ∈ U | 0 < (-1) * d z} :=
    disjoint_left.2 fun z h1 h2 => by linarith [h1.2, h2.2]
  rcases isPreconnected_iff_subset_of_disjoint.1 hc _ _ (hopen 1) (hopen (-1)) hcov
      (by rw [hdis.inter_eq, inter_empty]) with h | h
  · exact Or.inl ⟨hU, hf, hinj, fun z hz => by simpa using (h hz).2⟩
  · have hconj : ContDiff ℝ ∞ (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
    refine Or.inr ⟨hU.preimage hconj.continuous, hf.comp hconj.contMDiff.contMDiffOn fun _ hz => hz,
      hinj.comp Complex.conjCLE.injective.injOn fun _ hz => hz, fun z hz => ?_⟩
    have h1 := (congrArg ContinuousLinearMap.det (mfderiv_comp z
      ((hf.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (n := ∞) (by simp))
      (hconj.contMDiff.mdifferentiableAt (by simp)))).trans (det_comp _ _)
    have h2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (conj : ℂ → ℂ) z : ℂ →L[ℝ] ℂ).det = -1 := by
      rw [mfderiv_eq_fderiv]
      show (fderiv ℝ (Complex.conjCLE : ℂ → ℂ) z).det = -1
      rw [Complex.conjCLE.fderiv]
      exact Complex.det_conjLIE
    refine lt_of_lt_of_eq ?_ (h1.trans (congrArg (d (conj z) * ·) h2)).symm
    linarith [(h hz).2]

/-- The height in the annular coordinates: zero at radius `1 / 4` and `σ` at radius three. -/
def annulusHeight (σ r : ℝ) : ℝ :=
  σ * (4 * r - 1) / 11

/-- The map of the annular coordinates into the band. -/
def annulusMap (G : ℝ × ℝ → S) (σ : ℝ) (ζ : ℂ) : S :=
  G (ζ.arg, annulusHeight σ ‖ζ‖)

/-- The points whose annular image lies in the strip of the band. -/
def annulusDomain (σ : ℝ) : Set ℂ :=
  {ζ | ζ ≠ 0 ∧ |annulusHeight σ ‖ζ‖| < 1}

omit [RiemannSurface S] in
/-- The annular coordinates are smooth, injective and regular. -/
theorem annulusMap_spec (hG : IsBand G) {σ : ℝ} (hσ : 0 < σ) :
    IsOpen (annulusDomain σ) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (annulusMap G σ) (annulusDomain σ) ∧
      InjOn (annulusMap G σ) (annulusDomain σ) ∧
      ∀ ζ ∈ annulusDomain σ,
        Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (annulusMap G σ) ζ) := by
  have hopen : IsOpen (annulusDomain σ) :=
    isOpen_ne.inter (isOpen_lt (continuous_abs.comp
      ((continuous_const.mul ((continuous_const.mul continuous_norm).sub continuous_const)).div_const
        _)) continuous_const)
  have hlocal : ∀ ζ₀ ∈ annulusDomain σ, ∃ A : ℂ → ℝ × ℝ, ContDiffAt ℝ ∞ A ζ₀ ∧
      annulusMap G σ =ᶠ[𝓝 ζ₀] G ∘ A ∧ |(A ζ₀).2| < 1 ∧ Injective (fderiv ℝ A ζ₀) := by
    intro z₀ hz₀
    set α := fun z : ℂ => Complex.arg (z * z₀⁻¹) + Complex.arg z₀
    have hα : ContDiffAt ℝ ∞ α z₀ := by
      have hmem : z₀ * z₀⁻¹ ∈ Complex.slitPlane := by
        rw [mul_inv_cancel₀ hz₀.1]; exact Complex.one_mem_slitPlane
      exact ((Manifold.contDiffAt_arg hmem).comp (g := Complex.arg) (f := fun z : ℂ => z * z₀⁻¹) z₀
        (contDiff_id.mul contDiff_const).contDiffAt).add contDiffAt_const
    have hexp : ∀ z : ℂ, z ≠ 0 → Circle.exp (α z) = Circle.exp z.arg := fun z hz => by
      apply Circle.ext
      have h1 : ∀ w : ℂ, w ≠ 0 → Complex.exp (Complex.arg w * Complex.I) = w / (‖w‖ : ℂ) :=
        fun w hw => (eq_div_iff (by simpa using hw)).2
          ((mul_comm _ _).trans (Complex.norm_mul_exp_arg_mul_I w))
      simp only [Circle.coe_exp, α]
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, h1 z hz, h1 z₀ hz₀.1,
        h1 _ (mul_ne_zero hz (inv_ne_zero hz₀.1)), norm_mul, norm_inv]
      push_cast
      have hz₀' : z₀ ≠ 0 := hz₀.1
      have : (‖z₀‖ : ℂ) ≠ 0 := by simpa using hz₀'
      field_simp
    set A : ℂ → ℝ × ℝ := fun z => (α z, annulusHeight σ ‖z‖)
    have hA : ContDiffAt ℝ ∞ A z₀ :=
      hα.prodMk ((contDiffAt_const.mul ((contDiffAt_const.mul (contDiffAt_norm ℝ hz₀.1)).sub
        contDiffAt_const)).div_const _)
    refine ⟨A, hA, ?_, hz₀.2, ?_⟩
    · filter_upwards [isOpen_ne.mem_nhds hz₀.1] with z hz
      show G (z.arg, _) = G (α z, _)
      exact Manifold.eq_of_circleExp_eq (γ := fun u => G (u, annulusHeight σ ‖z‖))
        (fun u => hG.periodic u _) (hexp z hz).symm
    · -- a smooth left inverse
      set q : ℝ × ℝ → ℂ := fun p =>
        (((p.2 * 11 / σ + 1) / 4 : ℝ) : ℂ) * Complex.exp (p.1 * Complex.I)
      have hq : ContDiff ℝ ∞ q :=
        (Complex.ofRealCLM.contDiff.comp
          (((((contDiff_snd.mul contDiff_const).div_const σ).add contDiff_const)).div_const _)).mul
          ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
      have hinv : q ∘ A =ᶠ[𝓝 z₀] id := by
        filter_upwards [isOpen_ne.mem_nhds hz₀.1] with z hz
        have h1 := congrArg (fun u : Circle => (u : ℂ)) (hexp z hz)
        simp only [Circle.coe_exp] at h1
        show (((annulusHeight σ ‖z‖ * 11 / σ + 1) / 4 : ℝ) : ℂ) * Complex.exp (α z * Complex.I) = z
        rw [h1, show (annulusHeight σ ‖z‖ * 11 / σ + 1) / 4 = ‖z‖ by
          rw [annulusHeight]; field_simp; ring]
        exact Complex.norm_mul_exp_arg_mul_I z
      have hd : (fderiv ℝ q (A z₀)).comp (fderiv ℝ A z₀) = ContinuousLinearMap.id ℝ ℂ := by
        rw [← fderiv_comp z₀ (hq.differentiable (by simp) _) (hA.differentiableAt (by simp)),
          hinv.fderiv_eq, fderiv_id]
      intro u v huv
      have h2 := fun w => DFunLike.congr_fun hd w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
      rw [← h2 u, ← h2 v, huv]
  refine ⟨hopen, fun ζ hζ => ?_, fun a ha b hb he => ?_, fun ζ hζ => ?_⟩
  · obtain ⟨A, hA, hev, -, -⟩ := hlocal ζ hζ
    exact (((hG.contMDiff _).comp ζ hA.contMDiffAt).congr_of_eventuallyEq hev).contMDiffWithinAt
  · obtain ⟨h1, k, hk⟩ := hG.injective (a.arg, _) (b.arg, _) ha.2 hb.2 he
    have hn : ‖a‖ = ‖b‖ := by
      replace h1 : σ * (4 * ‖a‖ - 1) / 11 = σ * (4 * ‖b‖ - 1) / 11 := h1
      field_simp at h1
      linarith
    have harg : Circle.exp a.arg = Circle.exp b.arg :=
      Circle.exp_eq_exp.2 ⟨k, by simp at hk; linarith⟩
    rw [← Complex.norm_mul_exp_arg_mul_I a, ← Complex.norm_mul_exp_arg_mul_I b, hn]
    have h2 := congrArg (fun u : Circle => (u : ℂ)) harg
    simp only [Circle.coe_exp] at h2
    rw [h2]
  · obtain ⟨A, hA, hev, hlt, hinj⟩ := hlocal ζ hζ
    rw [hev.mfderiv_eq, mfderiv_comp ζ (hG.contMDiff.mdifferentiableAt (by simp))
      (hA.differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv]
    exact (hG.bandDeriv_injective hlt).comp hinj

omit [RiemannSurface S] in
/-- The image of a round circle of the annular coordinates is a translate. -/
theorem image_annulusMap_sphere (hG : IsBand G) {σ r : ℝ} (hr : 0 < r) :
    annulusMap G σ '' sphere 0 r = range fun θ => G (θ, annulusHeight σ r) := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨z.arg, by simp [annulusMap, hz]⟩
  · rintro _ ⟨θ, rfl⟩
    refine ⟨(r : ℂ) * Complex.exp (θ * Complex.I), ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr.le]
    · show G (_, annulusHeight σ ‖_‖) = G (θ, _)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      exact Manifold.eq_of_circleExp_eq (γ := fun u => G (u, annulusHeight σ r))
        (fun u => hG.periodic u _) (by rw [Complex.arg_real_mul _ hr, ← Circle.coe_exp,
          Circle.exp_arg])

/-- **Pants in a band.**  A disc in the open strip between the core and the translate at the
height `σ` is the second hole of a pair of pants in the closed strip whose other boundary circles
are the translate and the core. -/
theorem exists_band_pants (hG : IsBand G) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {ψ : ℂ → S}
    {O : Set ℂ} (hψ : IsDisc ψ O) (hO : closedBall (0 : ℂ) 1 ⊆ O)
    (hsub : ψ '' closedBall (0 : ℂ) 1 ⊆ G '' (univ ×ˢ Ioo 0 σ)) :
    ∃ (U : Set ℂ) (P : ℂ → S), IsOpen U ∧ Manifold3.discWithHoles 2 ⊆ U ∧ InjOn P U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U ∧
      (∀ ζ ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ)) ∧
      P '' sphere 0 3 = (range fun θ => G (θ, σ)) ∧
      P '' sphere 0 (1 / 4) = (range fun θ => G (θ, 0)) ∧
      P '' sphere 1 (1 / 4) = ψ '' sphere 0 1 ∧
      P '' Manifold3.discWithHoles 2 ⊆ G '' (univ ×ˢ Icc 0 σ) \ ψ '' ball 0 1 := by
  obtain ⟨hV, hP, hinj, hreg⟩ := annulusMap_spec hG hσ
  set P₀ := annulusMap G σ
  have hht : ∀ r, 1 / 4 ≤ r → r ≤ 3 → annulusHeight σ r ∈ Icc 0 σ := fun r h1 h2 => by
    constructor <;> simp only [annulusHeight]
    · exact div_nonneg (mul_nonneg hσ.le (by linarith)) (by norm_num)
    · rw [div_le_iff₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_left (by linarith) hσ.le
  have hlt : ∀ t ∈ Icc (0 : ℝ) σ, |t| < 1 := fun t ht => by
    rw [abs_of_nonneg ht.1]; linarith [ht.2]
  have hdwh : ∀ ζ ∈ Manifold3.discWithHoles 2, ‖ζ‖ ∈ Icc (1 / 4 : ℝ) 3 ∧ 1 / 4 ≤ ‖ζ - 1‖ :=
    fun ζ hζ => ⟨⟨by simpa using hζ.2 0 (by norm_num), by have := hζ.1; push_cast at this; linarith⟩,
      by simpa using hζ.2 1 (by norm_num)⟩
  have hsubV : Manifold3.discWithHoles 2 ⊆ annulusDomain σ := fun ζ hζ =>
    ⟨norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (hdwh ζ hζ).1.1),
      hlt _ (hht _ (hdwh ζ hζ).1.1 (hdwh ζ hζ).1.2)⟩
  -- the round hole as a disc
  set hole : ℂ → ℂ := fun z => 1 + (1 / 4 : ℝ) • z
  have hhole : ContDiff ℝ ∞ hole := contDiff_const.add (contDiff_id.const_smul _)
  set B : Set ℂ := ball 0 (3 / 2)
  have hnorm : ∀ z ∈ B, ‖hole z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2) := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    have h1 : ‖(1 / 4 : ℝ) • z‖ < 1 / 2 := by
      rw [norm_smul]; norm_num; linarith
    have h2 := norm_add_le (1 : ℂ) ((1 / 4 : ℝ) • z)
    have h3 := norm_sub_norm_le (1 : ℂ) (-((1 / 4 : ℝ) • z))
    rw [sub_neg_eq_add, norm_neg, norm_one] at h3
    rw [norm_one] at h2
    constructor <;> simp only [hole] <;> linarith
  have hstrip : ∀ z ∈ B, annulusHeight σ ‖hole z‖ ∈ Ioo 0 σ := fun z hz => by
    obtain ⟨h1, h2⟩ := hnorm z hz
    constructor <;> simp only [annulusHeight]
    · exact div_pos (mul_pos hσ (by linarith)) (by norm_num)
    · rw [div_lt_iff₀ (by norm_num)]
      exact mul_lt_mul_of_pos_left (by linarith) hσ
  have hBV : MapsTo hole B (annulusDomain σ) := fun z hz =>
    ⟨norm_pos_iff.1 (by linarith [(hnorm z hz).1]), hlt _ (Ioo_subset_Icc_self (hstrip z hz))⟩
  set H : ℂ → S := P₀ ∘ hole
  have hHs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ H B := hP.comp hhole.contMDiff.contMDiffOn hBV
  have hHi : InjOn H B := hinj.comp (fun a _ b _ h => smul_right_injective ℂ
    (by norm_num : (1 / 4 : ℝ) ≠ 0) (add_left_cancel h)) hBV
  have hHd : ∀ z ∈ B, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H z) := fun z hz => by
    rw [mfderiv_comp z ((hP.contMDiffAt (hV.mem_nhds (hBV hz))).mdifferentiableAt (by simp))
      (hhole.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
      show fderiv ℝ hole z = (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℂ from
        (((hasFDerivAt_id z).const_smul (1 / 4 : ℝ)).const_add 1).fderiv]
    exact (hreg _ (hBV hz)).comp (smul_right_injective ℂ (by norm_num : (1 / 4 : ℝ) ≠ 0))
  obtain ⟨χ, hχB, hχS, hdisc⟩ : ∃ χ : ℂ → ℂ, χ '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 ∧
      χ '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) 1 ∧ IsDisc (H ∘ χ) B := by
    rcases isDisc_or_isDisc_conj isOpen_ball (convex_ball _ _).isPreconnected hHs hHi hHd with h | h
    · exact ⟨id, image_id _, image_id _, h⟩
    · have hB : conj ⁻¹' B = B := by ext z; simp [B]
      refine ⟨conj, ?_, ?_, hB ▸ h⟩ <;>
      · ext z
        exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hz => ⟨conj z, by simpa using hz, by simp⟩⟩
  have hχ : MapsTo χ (closedBall 0 1) B := fun z hz => by
    have : χ z ∈ closedBall (0 : ℂ) 1 := by
      rw [← ball_union_sphere, ← hχB, ← hχS, ← image_union, ball_union_sphere]
      exact mem_image_of_mem χ hz
    exact closedBall_subset_ball (by norm_num) this
  -- the diffeomorphism of the strip
  set T : Set S := G '' (univ ×ˢ Ioo 0 σ)
  have hTo : IsOpen T := Manifold.isOpen_image_of_isLocalDiffeomorphAt (isOpen_univ.prod isOpen_Ioo)
    fun p hp => hG.isLocalDiffeomorphAt p (hlt _ (Ioo_subset_Icc_self hp.2))
  have hTc : IsPreconnected T := (isPreconnected_univ.prod isPreconnected_Ioo).image _
    hG.contMDiff.continuous.continuousOn
  obtain ⟨e, -, hfix, heψ⟩ := exists_diffeomorph_carrying_disc hTo hTc hψ hdisc hO
    (closedBall_subset_ball (by norm_num)) hsub (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨(_, _), ⟨mem_univ _, hstrip _ (hχ hz)⟩, rfl⟩)
  have hfix' : ∀ x ∉ T, e.symm x = x := fun x hx => by
    conv_lhs => rw [← hfix x hx]
    exact e.symm_apply_apply x
  have hback : ∀ z ∈ closedBall (0 : ℂ) 1, e.symm (H (χ z)) = ψ z := fun z hz => by
    show e.symm ((H ∘ χ) z) = _
    rw [← heψ z hz]; exact e.symm_apply_apply _
  have hnotT : ∀ θ t, t ∈ Icc (0 : ℝ) σ → t ∉ Ioo 0 σ → G (θ, t) ∉ T := by
    rintro θ t ht ht' ⟨p, hp, he⟩
    have h1 : p.2 = t := (hG.injective p (θ, t) (hlt _ (Ioo_subset_Icc_self hp.2)) (hlt t ht) he).1
    exact ht' (h1 ▸ hp.2)
  have hedge : ∀ r, annulusHeight σ r ∈ Icc (0 : ℝ) σ → annulusHeight σ r ∉ Ioo 0 σ → 0 < r →
      (e.symm ∘ P₀) '' sphere 0 r = range fun θ => G (θ, annulusHeight σ r) := fun r h1 h2 h3 => by
    rw [image_comp, image_annulusMap_sphere hG h3]
    refine (EqOn.image_eq fun x hx => ?_).trans (image_id _)
    obtain ⟨θ, rfl⟩ := hx
    exact hfix' _ (hnotT θ _ h1 h2)
  have h3 : annulusHeight σ 3 = σ := by simp [annulusHeight]; ring
  have h4 : annulusHeight σ (1 / 4) = 0 := by simp [annulusHeight]
  refine ⟨annulusDomain σ, e.symm ∘ P₀, hV, hsubV, (e.symm.injective.injOn).comp hinj (mapsTo_univ _ _),
    e.symm.contMDiff.comp_contMDiffOn hP, fun ζ hζ => ?_, ?_, ?_, ?_, ?_⟩
  · rw [mfderiv_comp ζ (e.symm.contMDiff.mdifferentiableAt (by simp))
      ((hP.contMDiffAt (hV.mem_nhds hζ)).mdifferentiableAt (by simp))]
    exact (e.symm.mfderivToContinuousLinearEquiv (by simp) (P₀ ζ)).injective.comp (hreg ζ hζ)
  · rw [hedge 3 (by rw [h3]; exact ⟨hσ.le, le_rfl⟩) (by rw [h3]; simp) (by norm_num), h3]
  · rw [hedge (1 / 4) (by rw [h4]; exact ⟨le_rfl, hσ.le⟩) (by rw [h4]; simp) (by norm_num), h4]
  · have hs : sphere (1 : ℂ) (1 / 4) = hole '' sphere 0 1 := by
      apply Subset.antisymm
      · intro z hz
        refine ⟨(4 : ℝ) • (z - 1), ?_, ?_⟩
        · rw [mem_sphere_iff_norm] at hz
          rw [mem_sphere_zero_iff_norm, norm_smul, hz]; norm_num
        · simp [hole]
      · rintro _ ⟨z, hz, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hz
        rw [mem_sphere_iff_norm, show hole z - 1 = (1 / 4 : ℝ) • z by simp [hole], norm_smul, hz]
        norm_num
    rw [hs, image_comp, image_image (g := P₀) (f := hole), show (fun x => P₀ (hole x)) = H from rfl]
    conv_lhs => rw [← hχS]
    rw [image_image, image_image]
    exact EqOn.image_eq fun z hz => hback z (sphere_subset_closedBall hz)
  · rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨hζn, hζ1⟩ := hdwh ζ hζ
    have hmem : P₀ ζ ∈ G '' (univ ×ˢ Icc 0 σ) :=
      ⟨(_, _), ⟨mem_univ _, hht _ hζn.1 hζn.2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · by_cases hT : P₀ ζ ∈ T
      · have : e.symm (P₀ ζ) ∈ T := by
          by_contra hc
          have h5 := hfix _ hc
          rw [e.apply_symm_apply] at h5
          exact hc (h5 ▸ hT)
        obtain ⟨p, hp, he⟩ := this
        exact ⟨p, ⟨hp.1, Ioo_subset_Icc_self hp.2⟩, he⟩
      · rw [Function.comp_apply, hfix' _ hT]
        exact hmem
    · rintro ⟨z, hz, he⟩
      have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
      rw [← hback z hzc] at he
      have h5 : hole (χ z) = ζ := hinj (hBV (hχ hzc)) (hsubV hζ) (e.symm.injective he)
      have h6 : χ z ∈ ball (0 : ℂ) 1 := hχB ▸ mem_image_of_mem χ hz
      rw [mem_ball_zero_iff] at h6
      rw [← h5, show hole (χ z) - 1 = (1 / 4 : ℝ) • χ z by simp [hole], norm_smul] at hζ1
      norm_num at hζ1
      linarith

end FloerAnalysis.BP

end
