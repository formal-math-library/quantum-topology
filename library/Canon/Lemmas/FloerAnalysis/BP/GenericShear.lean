/-
A small shear makes a segment transverse to given circles.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleCollar
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.BP.SignedArea
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Skein.Wall.WallSard

/-!
# Generic shears of a segment

A disc `Φ` shows a segment of the real axis, finitely many smooth circles cross it, and `ρ` is a
function on the line.  For almost every `h` the graph of `h ρ` is transverse to the circles
where `ρ` does not vanish, and for small `h` it stays so where it vanishes, if it was so for
`h = 0` there.

## Main definitions

* `FloerAnalysis.BP.shear ρ h`: the map `z ↦ z + h ρ (Re z) I` of the plane.

## Main results

* `FloerAnalysis.BP.exists_transverse_shear`: the shear.
* `FloerAnalysis.BP.IsDisc.comp_shear`: a disc after a shear.
-/

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- The vertical shear of the plane by the function `h ρ`. -/
def shear (ρ : ℝ → ℝ) (h : ℝ) (z : ℂ) : ℂ :=
  z + (h * ρ z.re : ℝ) * Complex.I

variable (ρ : ℝ → ℝ) (h : ℝ) (z : ℂ)

/-- A shear keeps the first coordinate. -/
theorem shear_re : (shear ρ h z).re = z.re := by
  simp [shear]

/-- The second coordinate of a shear. -/
theorem shear_im : (shear ρ h z).im = z.im + h * ρ z.re := by
  simp [shear]

/-- Shears are injective. -/
theorem injective_shear : Injective (shear ρ h) := fun u v e => by
  have hre : u.re = v.re := by
    rw [← shear_re ρ h u, ← shear_re ρ h v, e]
  refine Complex.ext hre ?_
  have him := congrArg Complex.im e
  rw [shear_im, shear_im, hre] at him
  linarith

variable {ρ}

/-- Shears are smooth. -/
theorem contDiff_shear (hρ : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (shear ρ h) :=
  contDiff_id.add ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (hρ.comp Complex.reCLM.contDiff))).mul contDiff_const)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A disc after a shear. -/
theorem IsDisc.comp_shear {Φ : ℂ → S} {O : Set ℂ} (hΦ : IsDisc Φ O) (hρ : ContDiff ℝ ∞ ρ) :
    IsDisc (Φ ∘ shear ρ h) (shear ρ h ⁻¹' O) := by
  refine ⟨hΦ.isOpen.preimage (contDiff_shear h hρ).continuous,
    hΦ.contMDiffOn.comp (contDiff_shear h hρ).contMDiff.contMDiffOn (mapsTo_preimage _ _),
    fun u hu v hv e => injective_shear ρ h (hΦ.injOn hu hv e), fun z hz => ?_⟩
  refine det_mfderiv_comp_pos ((contDiff_shear h hρ).contMDiff.mdifferentiableAt (by simp))
    (hΦ.mdifferentiableAt hz) ?_ (hΦ.det_pos _ hz)
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ +
    ((h * deriv ρ z.re) • Complex.reCLM).smulRight Complex.I
  have hd : HasFDerivAt (shear ρ h) L z := by
    have h1 : HasFDerivAt (fun w : ℂ => h * ρ w.re) ((h * deriv ρ z.re) • Complex.reCLM) z :=
      (((hρ.differentiable (by simp)) z.re).hasDerivAt.const_mul h).comp_hasFDerivAt z
        Complex.reCLM.hasFDerivAt
    refine ((hasFDerivAt_id z).add (h1.smul_const Complex.I)).congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_)
    simp [shear]
  refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det
    (mfderiv_eq_fderiv.trans hd.fderiv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (shear ρ h) z = _)).symm
  show 0 < L.det
  rw [det_eq_im_conj_mul]
  simp [L]

/-- A linear map multiplies signed areas by its determinant. -/
theorem signedArea_map_eq (L : ℂ →L[ℝ] ℂ) (u v : ℂ) :
    signedArea (L u) (L v) = L.det * signedArea u v := by
  rw [signedArea_eq_im, signedArea_eq_im, im_conj_map_mul_map]

variable [RiemannSurface S]

/-- In a disc the crossing of a circle with a curve is transverse exactly when it is so in the
plane: here `q` is the circle read in the disc and `g` the curve. -/
theorem IsDisc.exists_lift {Φ : ℂ → S} {O : Set ℂ} (hΦ : IsDisc Φ O) {c : Circle → S}
    (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) :
    ∃ q : ℝ → ℂ, (∀ θ, c (Circle.exp θ) ∈ Φ '' O → ContDiffAt ℝ ∞ q θ) ∧
      (∀ θ, ∀ w ∈ O, c (Circle.exp θ) = Φ w → q θ = w) ∧
      ∀ θ, c (Circle.exp θ) ∈ Φ '' O → ∀ {g : ℝ → ℂ} {g' : ℂ} {x : ℝ}, HasDerivAt g g' x →
        g x = q θ → (signedArea (HeegaardFloer.velocity c (Circle.exp θ))
          (curveVelocity (Φ ∘ g) x) ≠ 0 ↔ signedArea (deriv q θ) g' ≠ 0) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  set q : ℝ → ℂ := fun θ => invFunOn Φ O (c (Circle.exp θ)) with hq
  have hexp : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ) :=
    hc.comp contMDiff_circleExp
  have hW : IsOpen ((fun θ : ℝ => c (Circle.exp θ)) ⁻¹' (Φ '' O)) :=
    (hΦ.isOpen_image hΦ.isOpen subset_rfl).preimage hexp.continuous
  have hsmooth : ∀ θ, c (Circle.exp θ) ∈ Φ '' O → ContDiffAt ℝ ∞ q θ := fun θ hθ => by
    obtain ⟨w, hw, hwθ⟩ := hθ
    have hinv : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (invFunOn Φ O) (c (Circle.exp θ)) := hwθ ▸
      (Manifold.isLocalDiffeomorphAt_invFunOn hΦ.isOpen hΦ.injOn hw
        (hΦ.isLocalDiffeomorphAt hw)).contMDiffAt
    exact contMDiffAt_iff_contDiffAt.1 (hinv.comp θ (hexp θ))
  refine ⟨q, hsmooth, fun θ w hw e => by
    show invFunOn Φ O (c (Circle.exp θ)) = w
    rw [e, hΦ.injOn.leftInvOn_invFunOn hw], fun θ hθ g g' x hg hgx => ?_⟩
  have hev : (fun θ => c (Circle.exp θ)) =ᶠ[𝓝 θ] Φ ∘ q := by
    filter_upwards [hW.mem_nhds hθ] with t ht using (invFunOn_eq ht).symm
  have hqO : q θ ∈ O := invFunOn_mem hθ
  have h1 : HeegaardFloer.velocity c (Circle.exp θ) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (q θ) : ℂ →L[ℝ] ℂ) (deriv q θ) := by
    rw [← RegionIndex.curveVelocity_comp_exp (hexp.of_le (by simp)), curveVelocity_congr hev]
    exact curveVelocity_comp (hΦ.mdifferentiableAt hqO)
      ((hsmooth θ hθ).differentiableAt (by simp)).hasDerivAt
  have h2 : curveVelocity (Φ ∘ g) x = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (q θ) : ℂ →L[ℝ] ℂ) g' := by
    rw [curveVelocity_comp (hgx ▸ hΦ.mdifferentiableAt hqO) hg, hgx]
  rw [h1, h2]
  refine (iff_of_eq (congrArg (· ≠ 0) (signedArea_map_eq _ _ _))).trans ?_
  rw [mul_ne_zero_iff]
  exact and_iff_right (hΦ.det_pos _ hqO).ne'

/-- **A small shear to general position.**  If at every crossing of the circles with the segment
either `ρ` is not zero or the crossing is transverse, then arbitrarily small shears make the
segment transverse to all the circles. -/
theorem exists_transverse_shear {ι : Type*} [Finite ι] {Φ : ℂ → S} {O : Set ℂ}
    (hΦ : IsDisc Φ O) {a b : ℝ} (hO : ∀ x ∈ Icc a b, (x : ℂ) ∈ O) {c : ι → Circle → S}
    (hc : ∀ l, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c l)) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (h0 : ∀ l s, ∀ x ∈ Icc a b, c l s = Φ x → ρ x ≠ 0 ∨
      signedArea (HeegaardFloer.velocity (c l) s) (curveVelocity (fun t : ℝ => Φ t) x) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ, |h| < ε ∧ (∀ x ∈ Icc a b, shear ρ h x ∈ O) ∧
      ∀ l s, ∀ x ∈ Icc a b, c l s = Φ (shear ρ h x) →
        signedArea (HeegaardFloer.velocity (c l) s)
          (curveVelocity (fun t : ℝ => Φ (shear ρ h t)) x) ≠ 0 := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  choose q hqd hqe hqv using fun l => hΦ.exists_lift (hc l)
  have hρd : ∀ x, HasDerivAt ρ (deriv ρ x) x :=
    fun x => ((hρ.differentiable (by simp)) x).hasDerivAt
  have hg : ∀ h x : ℝ, HasDerivAt (fun t : ℝ => shear ρ h t)
      (1 + (h * deriv ρ x : ℝ) * Complex.I) x := fun h x => by
    simp only [shear, Complex.ofReal_re]
    exact ((hasDerivAt_id x).ofReal_comp.congr_deriv (by simp)).add
      ((((hρd x).const_mul h).ofReal_comp).mul_const Complex.I)
  have harea : ∀ (v : ℂ) (t : ℝ), signedArea v (1 + (t : ℂ) * Complex.I) = v.re * t - v.im :=
    fun v t => by simp [signedArea]
  -- almost every shear is transverse where `ρ` is not zero
  have hgen : ∀ l, ∀ᵐ h : ℝ, ∀ θ ∈ {θ | c l (Circle.exp θ) ∈ Φ '' O ∧ ρ (q l θ).re ≠ 0},
      (q l θ).im - h * ρ (q l θ).re = 0 →
        (deriv (q l) θ).im - h * (deriv ρ (q l θ).re * (deriv (q l) θ).re) ≠ 0 := fun l => by
    have him : ∀ θ, c l (Circle.exp θ) ∈ Φ '' O →
        HasDerivAt (fun t => (q l t).im) (deriv (q l) θ).im θ := fun θ hθ =>
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ
        ((hqd l θ hθ).differentiableAt (by simp)).hasDerivAt
    have hre : ∀ θ, c l (Circle.exp θ) ∈ Φ '' O →
        HasDerivAt (fun t => -ρ (q l t).re) (-(deriv ρ (q l θ).re * (deriv (q l) θ).re)) θ :=
      fun θ hθ => ((hρd _).comp θ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ
        ((hqd l θ hθ).differentiableAt (by simp)).hasDerivAt)).neg
    filter_upwards [Skein.KRel.ae_forall_deriv_add_mul_ne_zero
      (x := fun t => (q l t).im) (f := fun t => -ρ (q l t).re)
      (O := {θ | c l (Circle.exp θ) ∈ Φ '' O ∧ ρ (q l θ).re ≠ 0})
      (fun θ hθ => (him θ hθ.1).differentiableAt) (fun θ hθ => (hre θ hθ.1).differentiableAt)
      fun θ hθ => neg_ne_zero.2 hθ.2] with h hh θ hθ he
    have h1 := hh θ hθ (by linarith)
    rw [((him θ hθ.1).fun_add ((hre θ hθ.1).const_mul h)).deriv] at h1
    intro h2
    exact h1 (by linarith)
  -- small shears stay transverse where `ρ` vanishes
  have hsmall : ∀ l, ∀ᶠ h : ℝ in 𝓝 0, ∀ p ∈ {p : ℝ × ℝ | p ∈ Icc (-Real.pi) Real.pi ×ˢ Icc a b ∧
      ρ p.2 = 0 ∧ c l (Circle.exp p.1) = Φ p.2},
      (deriv (q l) p.1).re * (h * deriv ρ p.2) - (deriv (q l) p.1).im ≠ 0 := fun l => by
    have hK : IsCompact {p : ℝ × ℝ | p ∈ Icc (-Real.pi) Real.pi ×ˢ Icc a b ∧
        ρ p.2 = 0 ∧ c l (Circle.exp p.1) = Φ p.2} := by
      refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ fun p hp => hp.1
      have hbox : IsClosed (Icc (-Real.pi) Real.pi ×ˢ Icc a b) := isClosed_Icc.prod isClosed_Icc
      have h1 : IsClosed {p : ℝ × ℝ | p ∈ Icc (-Real.pi) Real.pi ×ˢ Icc a b ∧
          c l (Circle.exp p.1) = Φ p.2} := by
        have hcl : ContinuousOn (fun p : ℝ × ℝ => (c l (Circle.exp p.1), Φ (p.2 : ℂ)))
            (Icc (-Real.pi) Real.pi ×ˢ Icc a b) :=
          ((hc l).continuous.comp (Circle.exp.continuous.comp continuous_fst)).continuousOn.prodMk
            (hΦ.contMDiffOn.continuousOn.comp (Complex.continuous_ofReal.comp
              continuous_snd).continuousOn fun p hp => hO _ hp.2)
        exact hcl.preimage_isClosed_of_isClosed hbox isClosed_diagonal
      convert h1.inter (isClosed_eq (hρ.continuous.comp continuous_snd)
        (continuous_const (y := (0 : ℝ)))) using 1
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, Function.comp_apply]
      tauto
    refine hK.eventually_forall_of_forall_eventually fun p hp => ?_
    obtain ⟨hp, hρp, hcp⟩ := hp
    have hmem : c l (Circle.exp p.1) ∈ Φ '' O := ⟨_, hO _ hp.2, hcp.symm⟩
    have hqp : q l p.1 = (p.2 : ℂ) := hqe l _ _ (hO _ hp.2) hcp
    have hd : ContinuousAt (deriv (q l)) p.1 := by
      have hW : IsOpen ((fun θ : ℝ => c l (Circle.exp θ)) ⁻¹' (Φ '' O)) :=
        (hΦ.isOpen_image hΦ.isOpen subset_rfl).preimage
          ((hc l).continuous.comp Circle.exp.continuous)
      have hq' : ContDiffOn ℝ ∞ (q l) ((fun θ : ℝ => c l (Circle.exp θ)) ⁻¹' (Φ '' O)) :=
        fun t ht => (hqd l t ht).contDiffWithinAt
      exact (hq'.continuousOn_deriv_of_isOpen hW (by simp)).continuousAt (hW.mem_nhds hmem)
    have h2 := ((h0 l _ p.2 hp.2 hcp).resolve_left (not_not.2 hρp))
    have h3 : signedArea (deriv (q l) p.1) 1 ≠ 0 :=
      (hqv l p.1 hmem (hasDerivAt_id p.2).ofReal_comp (by simp [hqp])).1 (by
        simpa [Function.comp_def] using h2)
    have h4 : ContinuousAt (fun z : ℝ × ℝ × ℝ =>
        (deriv (q l) z.2.1).re * (z.1 * deriv ρ z.2.2) - (deriv (q l) z.2.1).im) (0, p) := by
      have hd' : ContinuousAt (fun z : ℝ × ℝ × ℝ => deriv (q l) z.2.1) (0, p) :=
        ContinuousAt.comp (g := deriv (q l)) hd (continuous_fst.comp continuous_snd).continuousAt
      exact ((Complex.continuous_re.continuousAt.comp hd').mul
        (continuous_fst.mul ((hρ.continuous_deriv (by simp)).comp
          (continuous_snd.comp continuous_snd))).continuousAt).sub
        (Complex.continuous_im.continuousAt.comp hd')
    refine h4.eventually_ne ?_
    simpa [signedArea] using h3
  have hin : ∀ᶠ h : ℝ in 𝓝 0, ∀ x ∈ Icc a b, shear ρ h x ∈ O :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => by
      have hcont : Continuous fun z : ℝ × ℝ => shear ρ z.1 (z.2 : ℂ) := by
        unfold shear
        fun_prop (disch := exact hρ.continuous)
      exact hcont.continuousAt.preimage_mem_nhds
        (hΦ.isOpen.mem_nhds (by simpa [shear] using hO x hx))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    ((eventually_all.2 hsmall).and (hin.and (Metric.ball_mem_nhds (0 : ℝ) hε)))
  obtain ⟨h, hhδ, hh⟩ := nonempty_of_measure_ne_zero (μ := volume)
    (s := Metric.ball (0 : ℝ) δ ∩ {h | ∀ l, ∀ θ ∈ {θ | c l (Circle.exp θ) ∈ Φ '' O ∧
      ρ (q l θ).re ≠ 0}, (q l θ).im - h * ρ (q l θ).re = 0 →
        (deriv (q l) θ).im - h * (deriv ρ (q l θ).re * (deriv (q l) θ).re) ≠ 0}) (by
    rw [measure_inter_conull (eventually_countable_forall.2 hgen)]
    exact (Metric.measure_ball_pos volume 0 hδ).ne')
  obtain ⟨hP, hOh, hεh⟩ := hball hhδ
  refine ⟨h, by simpa using hεh, hOh, fun l s x hx e => ?_⟩
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Icc (-Real.pi) Real.pi, Circle.exp θ = s :=
    ⟨_, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, Circle.exp_arg s⟩
  have hmem : c l (Circle.exp θ) ∈ Φ '' O := ⟨_, hOh x hx, e.symm⟩
  have hqx : q l θ = shear ρ h x := hqe l _ _ (hOh x hx) e
  refine (hqv l θ hmem (hg h x) hqx.symm).2 ?_
  rw [harea]
  by_cases hρx : ρ x = 0
  · exact hP l (θ, x) ⟨⟨hθ, hx⟩, hρx, by simpa [shear, hρx] using e⟩
  · have hre : (q l θ).re = x := by simp [hqx, shear_re]
    have := hh l θ ⟨hmem, by rwa [hre]⟩ (by simp [hqx, shear_re, shear_im])
    rw [hre] at this
    intro h5
    exact this (by linarith)

end FloerAnalysis.BP
