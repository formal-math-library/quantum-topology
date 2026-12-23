/-
An annulus map about a circle in which given crossing curves are radii.
-/
import Canon.Lemmas.FloerAnalysis.BP.CurveField
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Collars of circles along crossing curves

About an embedded circle of a compact Riemann surface the plane without the origin maps smoothly
to the surface so that the circle of radius `1 / 4` goes to the circle as an embedding with
injective differential, and finitely many curves leaving the circle to its left run along radii.

## Main results

* `FloerAnalysis.BP.exists_collar`: the collar.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold Bundle

noncomputable section

namespace FloerAnalysis.BP

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The velocity of the image of a plane curve. -/
theorem curveVelocity_comp {Φ : ℂ → S} {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (g t)) (hg : HasDerivAt g g' t) :
    curveVelocity (Φ ∘ g) t = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (g t) : ℂ →L[ℝ] ℂ) g' := by
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (Φ ∘ g) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (g t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g t (1 : ℝ)) :=
    mfderiv_comp_apply t hΦ hg.differentiableAt.mdifferentiableAt _
  refine h.trans (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (g t) : ℂ →L[ℝ] ℂ) ?_)
  rw [mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
  exact one_smul ℝ g'

/-- Curves that agree near a parameter have one velocity there. -/
theorem curveVelocity_congr {f g : ℝ → S} {t : ℝ} (h : f =ᶠ[𝓝 t] g) :
    curveVelocity f t = curveVelocity g t :=
  DFunLike.congr_fun h.mfderiv_eq (1 : ℝ)

variable [RiemannSurface S]

/-- Near a point of an immersed curve a local diffeomorphism of the plane has the curve as the
image of the imaginary axis. -/
theorem exists_axisDiffeomorph {b : ℝ → S} (hb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ b)
    (hne : curveVelocity b 0 ≠ 0) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ S ∞, (0 : ℂ) ∈ e.source ∧
      ∀ᶠ t : ℝ in 𝓝 0, e (t • Complex.I) = b t := by
  set ψ := extChartAt 𝓘(ℝ, ℂ) (b 0) with hψ
  set a : ℂ := Complex.I * curveVelocity b 0 with ha
  set G : ℂ → ℂ := fun z => ψ (b z.im) + z.re • a with hG
  have hbψ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t => ψ (b t)) 0 :=
    contMDiffAt_extChartAt.comp 0 (hb 0)
  have hG0 : G 0 = ψ (b 0) := by simp [hG]
  have hd : HasDerivAt (fun t => ψ (b t)) (curveVelocity b 0) 0 := by
    refine (hbψ.contDiffAt.differentiableAt (by simp)).hasDerivAt.congr_deriv ?_
    symm
    show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) b 0 (1 : ℝ) = _
    rw [(hb.mdifferentiableAt (by simp)).mfderiv]
    simp [writtenInExtChartAt, hψ, comp_def, chartAt_self_eq]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := fun x => chartAt ℂ (b 0) (b x)) (x := 0)
  have hGd' : ∀ z : ℂ, b z.im ∈ (chartAt ℂ (b 0)).source → ContDiffAt ℝ ∞ G z := fun z hz => by
    refine ContDiffAt.add ?_ (Complex.reCLM.contDiff.contDiffAt.smul contDiffAt_const)
    exact ContDiffAt.comp (g := fun t => ψ (b t)) z
      ((contMDiffAt_extChartAt' hz).comp z.im (hb z.im)).contDiffAt
      Complex.imCLM.contDiff.contDiffAt
  have hGd : ContDiffAt ℝ ∞ G 0 := hGd' 0 (by simp)
  have hG' : HasFDerivAt G ((ContinuousLinearMap.toSpanSingleton ℝ
      (curveVelocity b 0)).comp Complex.imCLM + Complex.reCLM.smulRight a) 0 := by
    refine HasFDerivAt.add ?_ ((Complex.reCLM.hasFDerivAt).smul_const a)
    exact HasFDerivAt.comp (g := fun t => ψ (b t)) (0 : ℂ)
      (by simpa using hd.hasFDerivAt) Complex.imCLM.hasFDerivAt
  set H : ℂ → S := ψ.symm ∘ G with hH
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), G z ∈ ψ.target := by
    refine hGd.continuousAt.eventually_mem ?_
    rw [hG0]
    exact (isOpen_extChartAt_target _).mem_nhds (mem_extChartAt_target _)
  have hHd : ∀ᶠ z in 𝓝 (0 : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ H z := by
    have hsrc : ∀ᶠ z : ℂ in 𝓝 0, b z.im ∈ (chartAt ℂ (b 0)).source :=
      (hb.continuous.comp Complex.continuous_im).continuousAt.preimage_mem_nhds
        ((chartAt ℂ (b 0)).open_source.mem_nhds (by simp))
    filter_upwards [hev, hsrc.mono hGd'] with z hz hz'
    exact ((contMDiffOn_extChartAt_symm (b 0)).contMDiffAt
      ((isOpen_extChartAt_target _).mem_nhds hz)).comp z hz'.contMDiffAt
  have hcomp : ψ ∘ H =ᶠ[𝓝 0] G := hev.mono fun z hz => ψ.right_inv hz
  have hinj : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H 0) := by
    have hH0 : H 0 = b 0 := by
      rw [hH, comp_apply, hG0]; exact ψ.left_inv (mem_extChartAt_source _)
    have hc : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (H 0) := by
      rw [hH0]; exact mdifferentiableAt_extChartAt (mem_chart_source ℂ _)
    have h := mfderiv_comp (0 : ℂ) hc (hHd.self_of_nhds.mdifferentiableAt (by simp))
    rw [hcomp.mfderiv_eq, mfderiv_eq_fderiv, hG'.fderiv] at h
    refine Injective.of_comp (f := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (H 0)) ?_
    rw [← ContinuousLinearMap.coe_comp, ← h]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : v.im • curveVelocity b 0 + v.re • a = 0 := by
      have hv0 : ((ContinuousLinearMap.toSpanSingleton ℝ (curveVelocity b 0)).comp Complex.imCLM +
        Complex.reCLM.smulRight a) v = (0 : ℂ) := hv
      exact hv0
    have hv'' : ((v.im : ℂ) + v.re * Complex.I) * curveVelocity b 0 = 0 := by
      rw [← hv', ha, Complex.real_smul, Complex.real_smul]; ring
    have := (mul_eq_zero.1 hv'').resolve_right hne
    simp [Complex.ext_iff] at this
    exact Complex.ext this.2 this.1
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H 0 := ⟨_, rfl⟩
  have hsurj : Surjective L :=
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 (by rw [hL]; exact hinj)
  obtain ⟨e, he0, he⟩ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ H 0 :=
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      hHd ⟨hinj, by rw [hL] at hsurj; exact hsurj⟩
  refine ⟨e, he0, ?_⟩
  have hline : Continuous fun t : ℝ => t • Complex.I := continuous_id.smul continuous_const
  have h0 : Tendsto (fun t : ℝ => t • Complex.I) (𝓝 0) (𝓝 0) := by simpa using hline.tendsto 0
  filter_upwards [h0.eventually (e.open_source.mem_nhds he0),
    hb.continuous.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, ℂ)) (b 0))] with t ht hbt
  rw [← he ht, hH, comp_apply, hG]
  simp only [Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring_nf
  simpa using ψ.left_inv hbt

/-- **The collar.**  About a smooth closed curve with non-zero velocity, injective up to the
period, on a compact Riemann surface, the punctured plane maps smoothly so that the circle of
radius `1 / 4` covers the curve once with injective differential and given curves leaving it to
the left from distinct points run along radii. -/
theorem exists_collar [CompactSpace S] {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ)
    (hper : Periodic γ (2 * Real.pi)) (hne : ∀ s, curveVelocity γ s ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {ι : Type*} [Finite ι] {b : ι → ℝ → S} (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (b i))
    {r : ι → ℝ} (hb0 : ∀ i, b i 0 = γ (r i))
    (hcross : ∀ i, 0 < signedArea (curveVelocity γ (r i)) (curveVelocity (b i) 0))
    (hdis : Pairwise fun i j => b i 0 ≠ b j 0) :
    ∃ Φ : ℂ → S, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ {0}ᶜ ∧
      (∀ s : ℝ, Φ ((1 / 4 : ℝ) * Complex.exp (s * Complex.I)) = γ s) ∧
      InjOn Φ (Metric.sphere 0 (1 / 4)) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) (1 / 4), Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z)) ∧
      ∀ i, ∀ᶠ t : ℝ in 𝓝 0, Φ ((1 / 4 + t : ℝ) * Complex.exp (r i * Complex.I)) = b i t := by
  have hbne : ∀ i, curveVelocity (b i) 0 ≠ 0 := fun i h => by
    have := hcross i
    simp [h, signedArea] at this
  choose e he0 he using fun i => exists_axisDiffeomorph (hb i) (hbne i)
  have hτ : Periodic (curveVelocity γ) (2 * Real.pi) := periodic_curveVelocity hγ hper
  have hvel : ∀ s t, γ s = γ t → curveVelocity γ s = curveVelocity γ t := fun s t h => by
    obtain ⟨k, hk⟩ := hinj s t h
    rw [show s = t + k * (2 * Real.pi) by linarith]
    exact hτ.int_mul k t
  set P : Set ℝ := Icc (-Real.pi) Real.pi
  set Y := fun i => pushField (e i) Complex.I
  have hei : ∀ i, e i 0 = b i 0 := fun i => by simpa using (he i).self_of_nhds
  -- the push-forward is the velocity of the crossing curve
  have hY0 : ∀ i, (Y i (b i 0) : ℂ) = curveVelocity (b i) 0 := fun i => by
    have hline : HasDerivAt (fun t : ℝ => t • Complex.I) Complex.I 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const Complex.I
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e i) ((fun t : ℝ => t • Complex.I) 0) :=
      ((e i).contMDiffOn_toFun.contMDiffAt
        ((e i).open_source.mem_nhds (by simpa using he0 i))).mdifferentiableAt (by simp)
    have hc := curveVelocity_comp (g := fun t : ℝ => t • Complex.I) hd hline
    rw [← curveVelocity_congr (he i)]
    refine Eq.trans ?_ hc.symm
    show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e i) ((e i).symm (b i 0)) : ℂ →L[ℝ] ℂ) _ = _
    conv_lhs => rw [← hei i]
    exact congrArg (fun w => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e i) w : ℂ →L[ℝ] ℂ) Complex.I)
      (((e i).left_inv (he0 i)).trans (zero_smul ℝ Complex.I).symm)
  have hmem : ∀ i, b i 0 ∈ (e i).target := fun i => hei i ▸ (e i).map_source (he0 i)
  have hpos : ∀ i, ∀ᶠ p in 𝓝 (b i 0), ∀ s ∈ P, γ s = p →
      0 < signedArea (curveVelocity γ s) (Y i p) := fun i => by
    set B : Set ℝ := P \ interior {s | 0 < signedArea (curveVelocity γ s) (Y i (γ s))}
    have hB : b i 0 ∉ γ '' B := by
      rintro ⟨s, ⟨-, hs⟩, e'⟩
      refine hs (mem_interior_iff_mem_nhds.2 ?_)
      refine eventually_signedArea_pos hγ (e i).open_target (contMDiffOn_pushField _ _)
        (e' ▸ hmem i) ?_
      rw [hvel s (r i) (e'.trans (hb0 i))]
      obtain ⟨y, hy⟩ : ∃ y : ℂ, y = pushField (e i) Complex.I (γ s) := ⟨_, rfl⟩
      rw [← hy, show y = curveVelocity (b i) 0 by rw [hy, e']; exact hY0 i]
      exact hcross i
    filter_upwards [((isCompact_Icc.diff isOpen_interior).image
      hγ.continuous).isClosed.isOpen_compl.mem_nhds hB] with p hp s hs hsp
    subst hsp
    by_contra h
    exact hp ⟨s, ⟨hs, fun h' => h (interior_subset h' : _)⟩, rfl⟩
  -- disjoint small closed neighbourhoods of the crossings
  obtain ⟨V, hV, hVd⟩ := (finite_range fun i => b i 0).t2_separation
  have hinjb : Injective fun i => b i 0 := fun i j h => by_contra fun hij => hdis hij h
  choose K hKn hKc hKs using fun i => exists_mem_nhds_isClosed_subset
    (inter_mem (inter_mem ((hV (b i 0)).2.mem_nhds (hV (b i 0)).1)
      ((e i).open_target.mem_nhds (hmem i))) (hpos i))
  obtain ⟨X, hX, hXpos, hXK⟩ := exists_curveField hγ isCompact_Icc (fun s _ => hne s)
    (fun s _ t _ => hvel s t) hKc
    (fun i j hij => (hVd ⟨i, rfl⟩ ⟨j, rfl⟩ (hinjb.ne hij)).mono (fun p hp => (hKs i hp).1.1)
      fun p hp => (hKs j hp).1.1)
    (fun i => (e i).open_target) (fun i p hp => (hKs i hp).1.2)
    (fun i => contMDiffOn_pushField (e i) Complex.I)
    fun i s hs hsK => (hKs i hsK).2 s hs rfl
  obtain ⟨Θ, hΘ, hΘ0, hΘint, -, -, -, huniq⟩ := exists_contMDiff_flow hX isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℂ)))
    (fun p hp => absurd (mem_univ p) hp)
  set Φ : ℂ → S := fun z => Θ (‖z‖ - 1 / 4) (γ (Complex.arg z)) with hΦdef
  have hΦ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ {0}ᶜ := by
    intro z₀ hz₀
    set α := fun z : ℂ => Complex.arg (z * z₀⁻¹) + Complex.arg z₀
    have hα : ContDiffAt ℝ ∞ α z₀ := by
      have hmem : z₀ * z₀⁻¹ ∈ Complex.slitPlane := by
        rw [mul_inv_cancel₀ hz₀]; exact Complex.one_mem_slitPlane
      exact ((contDiffAt_arg hmem).comp (g := Complex.arg) (f := fun z : ℂ => z * z₀⁻¹) z₀
        (contDiff_id.mul contDiff_const).contDiffAt).add contDiffAt_const
    have hev : Φ =ᶠ[𝓝 z₀] fun z => Θ (‖z‖ - 1 / 4) (γ (α z)) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz₀] with z hz
      simp only [hΦdef]
      congr 1
      refine eq_of_circleExp_eq hper ?_
      apply Circle.ext
      have h1 : ∀ w : ℂ, w ≠ 0 → Complex.exp (Complex.arg w * Complex.I) = w / (‖w‖ : ℂ) :=
        fun w hw => (eq_div_iff (by simpa using hw)).2
          ((mul_comm _ _).trans (Complex.norm_mul_exp_arg_mul_I w))
      simp only [Circle.coe_exp, α]
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, h1 z hz, h1 z₀ hz₀,
        h1 _ (mul_ne_zero hz (inv_ne_zero hz₀)), norm_mul, norm_inv]
      push_cast
      have hz₀' : z₀ ≠ 0 := hz₀
      have : (‖z₀‖ : ℂ) ≠ 0 := by simpa using hz₀
      field_simp
    refine (ContMDiffAt.congr_of_eventuallyEq ?_ hev).contMDiffWithinAt
    exact (hΘ.contMDiffAt (x := (‖z₀‖ - 1 / 4, γ (α z₀)))).comp z₀
      (((contDiffAt_norm ℝ hz₀).sub contDiffAt_const).contMDiffAt.prodMk
        ((hγ (α z₀)).comp z₀ hα.contMDiffAt))
  have hnorm : ∀ (a s : ℝ), 0 ≤ a → ‖(a : ℂ) * Complex.exp (s * Complex.I)‖ = a := fun a s ha =>
    by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ha]
  have hγarg : ∀ (a s : ℝ), 0 < a → γ (Complex.arg ((a : ℂ) * Complex.exp (s * Complex.I))) = γ s :=
    fun a s ha => eq_of_circleExp_eq hper (by
      rw [Complex.arg_real_mul _ ha, ← Circle.coe_exp, Circle.exp_arg])
  have hval : ∀ s t : ℝ, -(1 / 4) < t →
      Φ ((1 / 4 + t : ℝ) * Complex.exp (s * Complex.I)) = Θ t (γ s) := fun s t ht => by
    simp only [hΦdef]
    rw [hnorm _ _ (by linarith), hγarg _ _ (by linarith), add_sub_cancel_left]
  have hcirc : ∀ s : ℝ, Φ ((1 / 4 : ℝ) * Complex.exp (s * Complex.I)) = γ s := fun s => by
    simpa [hΘ0] using hval s 0 (by norm_num)
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 4), ∃ s ∈ P,
      z = (1 / 4 : ℝ) * Complex.exp (s * Complex.I) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
    rw [← hz, Complex.norm_mul_exp_arg_mul_I]
  refine ⟨Φ, hΦ, hcirc, fun z hz z' hz' h => ?_, fun z hz => ?_, fun i => ?_⟩
  · obtain ⟨s, -, rfl⟩ := hsph z hz
    obtain ⟨s', -, rfl⟩ := hsph z' hz'
    rw [hcirc, hcirc] at h
    obtain ⟨k, hk⟩ := hinj s s' h
    rw [← Circle.coe_exp, ← Circle.coe_exp,
      (Circle.exp_eq_exp (x := s) (y := s')).2 ⟨k, by linarith⟩]
  · obtain ⟨s, hs, rfl⟩ := hsph z hz
    set w : ℂ := (1 / 4 : ℝ) * Complex.exp (s * Complex.I) with hw
    have hw0 : w ≠ 0 := mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w :=
      (hΦ.contMDiffAt (isOpen_compl_singleton.mem_nhds hw0)).mdifferentiableAt (by simp)
    set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w
    have hg1 : HasDerivAt (fun u : ℝ => ((1 / 4 : ℝ) : ℂ) * Complex.exp (u * Complex.I))
        (Complex.I * w) s := by
      refine ((((hasDerivAt_id s).ofReal_comp).mul_const Complex.I).cexp.const_mul _).congr_deriv ?_
      rw [hw]
      simp only [id_eq, Complex.ofReal_one, one_mul]
      ring
    have h1 : L (Complex.I * w) = curveVelocity γ s := by
      have h := curveVelocity_comp (g := fun u : ℝ => ((1 / 4 : ℝ) : ℂ) *
        Complex.exp (u * Complex.I)) hd hg1
      exact h.symm.trans (curveVelocity_congr (Eventually.of_forall hcirc))
    have hg2 : HasDerivAt (fun t : ℝ => ((1 / 4 + t : ℝ) : ℂ) * Complex.exp (s * Complex.I))
        (Complex.exp (s * Complex.I)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (1 / 4)).ofReal_comp.mul_const _).congr_deriv (by simp)
    obtain ⟨x, hx⟩ : ∃ x : ℂ, x = X (γ s) := ⟨_, rfl⟩
    have hwg : (fun t : ℝ => ((1 / 4 + t : ℝ) : ℂ) * Complex.exp (s * Complex.I)) 0 = w := by
      simp [hw]
    have h2 : L (Complex.exp (s * Complex.I)) = x := by
      have h := curveVelocity_comp (g := fun t : ℝ => ((1 / 4 + t : ℝ) : ℂ) *
        Complex.exp (s * Complex.I)) (hwg ▸ hd) hg2
      rw [show ((1 / 4 + (0 : ℝ) : ℝ) : ℂ) * Complex.exp (s * Complex.I) = w from hwg] at h
      refine h.symm.trans ?_
      refine (curveVelocity_congr (g := fun t => Θ t (γ s))
        (eventually_of_mem (Ioi_mem_nhds (by norm_num : (-(1 / 4) : ℝ) < 0))
          fun t ht => hval s t ht)).trans ?_
      rw [hx]
      obtain ⟨y, hy⟩ : ∃ y : ℂ, y = X (Θ 0 (γ s)) := ⟨_, rfl⟩
      have hm := (hΘint (γ s) 0).mfderiv
      show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => Θ t (γ s)) 0 (1 : ℝ) = _
      rw [hm]
      refine (one_smul ℝ _).trans ?_
      show X (Θ 0 (γ s)) = _
      rw [hΘ0]
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    -- coordinates along the two directions
    set u : ℂ := v * (Complex.exp (s * Complex.I))⁻¹ with hu
    have hv' : v = (4 * u.im) • (Complex.I * w) + u.re • Complex.exp (s * Complex.I) := by
      rw [Complex.real_smul, Complex.real_smul, hw]
      conv_lhs => rw [show v = u * Complex.exp (s * Complex.I) by
        rw [hu, mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one],
        ← Complex.re_add_im u]
      push_cast
      ring
    rw [hv', map_add, map_smul, map_smul, h1, h2] at hv
    have hpx : 0 < signedArea (curveVelocity γ s) x := hx ▸ hXpos s hs
    have hb' : u.re = 0 := by
      have h := congrArg (signedArea (curveVelocity γ s)) hv
      rw [signedArea_add_smul, signedArea_self] at h
      have h' : u.re * signedArea (curveVelocity γ s) x = 0 := by simpa [signedArea] using h
      exact (mul_eq_zero.1 h').resolve_right hpx.ne'
    rw [hb', zero_smul, add_zero, smul_eq_zero] at hv
    rw [hv', hb', (hv.resolve_right (hne s)), zero_smul, zero_smul, add_zero]
  · obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1 (inter_mem ((e i).open_source.mem_nhds (he0 i))
      (((e i).contMDiffOn_toFun.contMDiffAt ((e i).open_source.mem_nhds (he0 i))).continuousAt
        |>.preimage_mem_nhds (show K i ∈ 𝓝 (e i 0) by rw [hei]; exact hKn i)))
    have hflow := eventually_flow_eq_pushField huniq (e i) (Metric.ball_mem_nhds 0 hρ)
      (fun z hz => (hρs hz).1) (fun z hz => hXK i _ (hρs hz).2)
    have h0 : Tendsto (fun t : ℝ => ((0 : ℂ), t)) (𝓝 0) (𝓝 (0, 0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [h0.eventually hflow, he i,
      Ioi_mem_nhds (by norm_num : (-(1 / 4) : ℝ) < 0)] with t h1 h2 h3
    rw [hval _ _ h3, ← h2, ← hb0 i, ← hei i, h1, zero_add]

end FloerAnalysis.BP

end
