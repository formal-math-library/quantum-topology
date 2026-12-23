import Canon.Lemmas.FloerAnalysis.GLUB.ChartEquation
import Canon.Lemmas.FloerAnalysis.GLUB.StripDisk
import Canon.Lemmas.HeegaardFloer.CauchyRiemann

/-!
# Holomorphic discs as sections of a chart family

A disc is holomorphic exactly when its form on the open strip is smooth and satisfies
`∂u/∂s + J_s ∂u/∂t = 0`.  Read in a chart family `Φ` along the strip, a nearby holomorphic disc
is a section `ξ` solving the equation in the chart, and a solution with the edge conditions and
the limits at both ends is the section of a holomorphic disc.

## Main statements

* `FloerAnalysis.GLUB.flat_equation_of_isHolomorphicDisk`,
  `FloerAnalysis.GLUB.isHolomorphicDisk_of_flat_equation`: the disc against the strip.
* `FloerAnalysis.GLUB.exists_section_of_disc`: the section of a nearby disc.
* `FloerAnalysis.GLUB.exists_disc_of_section`: the disc of a solution.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Complex ContinuousLinearMap
open HeegaardFloer (diskExtension stripMap stripInv IsHolomorphicDisk)

noncomputable section

namespace FloerAnalysis.GLUB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {u : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- The derivative of the strip form through that of the disc read on the complex strip. -/
theorem flatDeriv_stripForm {p : ℝ × ℝ}
    (hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u ∘ stripMap)
      (Complex.equivRealProdCLM.symm p)) (v : ℝ × ℝ) :
    (flatDeriv (stripForm u) p v : E) =
      flatDeriv (diskExtension u ∘ stripMap) (Complex.equivRealProdCLM.symm p)
        (Complex.equivRealProdCLM.symm v) := by
  have hfun : stripForm u = (diskExtension u ∘ stripMap) ∘ Complex.equivRealProdCLM.symm :=
    funext fun q => StripDisc.stripForm_eq u q
  have hg : HasFDerivAt (Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ)
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) p :=
    Complex.equivRealProdCLM.symm.hasFDerivAt
  have h := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, E)) p hd
    hg.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hg.fderiv] at h
  rw [hfun]
  exact ContinuousLinearMap.ext_iff.1 h v

/-- A holomorphic disc satisfies the equation on the open strip. -/
theorem flat_equation_of_isHolomorphicDisk
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J s x (J s x v) = -v)
    (hu : IsHolomorphicDisk 𝓘(ℝ, E) J u) {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    flatDeriv (stripForm u) p (1, 0) +
      flatPath J p.1 (stripForm u p) (flatDeriv (stripForm u) p (0, 1)) = 0 := by
  set w : ℂ := Complex.equivRealProdCLM.symm p with hw
  have hre : w.re = p.1 := StripDisc.re_equivRealProdCLM_symm p
  have hwI : w.re ∈ Ioo (0 : ℝ) 1 := hre.symm ▸ hp
  have hE := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hwI.1.le hwI.2.le
  have hz := StripDisc.stripMap_mem_ball hwI
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (stripMap w) :=
    (hu.1.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have heq := hu.2 _ hz
  rw [StripDisc.stripCoordinate_stripMap hwI, hre] at heq
  have hhd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u ∘ stripMap) w :=
    hd.comp w ((StripDisc.contDiffAt_stripMap (n := 1) hE).differentiableAt
      one_ne_zero).mdifferentiableAt
  have hJp := hJ p.1 (Ioo_subset_Icc_self hp) (diskExtension u (stripMap w))
  have hL : flatDeriv (diskExtension u ∘ stripMap) w Complex.I =
      flatPath J p.1 (diskExtension u (stripMap w))
        (flatDeriv (diskExtension u ∘ stripMap) w (1 : ℂ)) :=
    HeegaardFloer.mfderiv_comp_I_eq hJp hd (HeegaardFloer.hasDerivAt_stripMap hE) heq
  have hx : stripForm u p = diskExtension u (stripMap w) := StripDisc.stripForm_eq u p
  rw [flatDeriv_stripForm hhd, flatDeriv_stripForm hhd, hx, ← hw]
  simp only [Complex.equivRealProdCLM_symm_apply, Complex.ofReal_one, Complex.ofReal_zero,
    zero_mul, add_zero, one_mul, zero_add]
  have h2 : ∀ v : E, flatPath J p.1 (diskExtension u (stripMap w))
      (flatPath J p.1 (diskExtension u (stripMap w)) v) = -v := hJp
  rw [hL, h2, add_neg_cancel]

/-- A disc whose form on the open strip is smooth and satisfies the equation is holomorphic. -/
theorem isHolomorphicDisk_of_flat_equation
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J s x (J s x v) = -v)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (stripForm u) (Ioo (0 : ℝ) 1 ×ˢ univ))
    (heq : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 → flatDeriv (stripForm u) p (1, 0) +
      flatPath J p.1 (stripForm u p) (flatDeriv (stripForm u) p (0, 1)) = 0) :
    IsHolomorphicDisk 𝓘(ℝ, E) J u := by
  set g : ℂ → ℝ × ℝ := fun z => Complex.equivRealProdCLM (stripInv z) with hg
  have hmem : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun z hz =>
    ⟨⟨HeegaardFloer.re_stripInv_pos (mem_ball_zero_iff.1 hz),
      HeegaardFloer.re_stripInv_lt_one (mem_ball_zero_iff.1 hz)⟩, mem_univ _⟩
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) (Metric.ball 0 1) := by
    refine (hsm.comp ?_ fun z hz => hmem z hz).congr (f := stripForm u ∘ g) fun z hz => ?_
    · refine (ContDiffOn.contMDiffOn fun z hz => ?_)
      have hn := mem_ball_zero_iff.1 hz
      exact (Complex.equivRealProdCLM.contDiff.contDiffAt.comp z
        (StripDisc.contDiffAt_stripInv (fun h => by simp [h] at hn)
          (Or.inr (HeegaardFloer.im_halfPlanePoint_pos hn).ne'))).contDiffWithinAt
    · simp only [hg, Function.comp_apply, StripDisc.stripForm_eq,
        ContinuousLinearEquiv.symm_apply_apply,
        HeegaardFloer.stripMap_stripInv (mem_ball_zero_iff.1 hz)]
  refine ⟨hsmooth, fun z hz => ?_⟩
  have hp := (hmem z hz).1
  have heq' := heq (g z) hp
  set w := stripInv z with hwdef
  have hwz : stripMap w = z := HeegaardFloer.stripMap_stripInv (mem_ball_zero_iff.1 hz)
  have hwI : w.re ∈ Ioo (0 : ℝ) 1 := by simpa [hg] using hp
  have hE := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hwI.1.le hwI.2.le
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (stripMap w) :=
    hwz.symm ▸ (hsmooth.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have hhd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u ∘ stripMap) w :=
    hd.comp w ((StripDisc.contDiffAt_stripMap (n := 1) hE).differentiableAt
      one_ne_zero).mdifferentiableAt
  have hsymm : Complex.equivRealProdCLM.symm (g z) = w :=
    Complex.equivRealProdCLM.symm_apply_apply w
  have hhd' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u ∘ stripMap)
      (Complex.equivRealProdCLM.symm (g z)) := hsymm.symm ▸ hhd
  rw [flatDeriv_stripForm hhd', flatDeriv_stripForm hhd',
    StripDisc.stripForm_eq, hsymm] at heq'
  simp only [Complex.equivRealProdCLM_symm_apply, Complex.ofReal_one, Complex.ofReal_zero,
    zero_mul, add_zero, one_mul, zero_add] at heq'
  have hre : (g z).1 = w.re := by simp [hg, hwdef]
  rw [hre] at heq'
  have hIcc : w.re ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hwI
  have hJw := hJ w.re hIcc (diskExtension u (stripMap w))
  set a : E := flatDeriv (diskExtension u ∘ stripMap) w (1 : ℂ)
  set b : E := flatDeriv (diskExtension u ∘ stripMap) w Complex.I
  have hb : b = flatPath J w.re (diskExtension u (stripMap w)) a := by
    have h1 : a = -flatPath J w.re (diskExtension u (stripMap w)) b := eq_neg_of_add_eq_zero_left heq'
    rw [h1, map_neg]
    exact ((congrArg Neg.neg (hJw b)).trans (neg_neg b)).symm
  have key := HeegaardFloer.mfderiv_I_eq_of_comp (I := 𝓘(ℝ, E)) hJw hd
    (HeegaardFloer.hasDerivAt_stripMap hE) (HeegaardFloer.deriv_stripMap_ne_zero hE) hb
  rw [← StripDisc.stripCoordinate_stripMap hwI, hwz] at key
  exact key

variable {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × E → X} {V : Set ((ℝ × ℝ) × E)}

/-- A holomorphic Whitney disc whose strip form lies in the range of a chart family with smooth
inverse `Ψ` is the image of a section that is continuous up to the edges, smooth inside and
solves the equation in the chart. -/
theorem exists_section_of_disc
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J s x (J s x v) = -v)
    (hV : IsOpen V) (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) ∞ Φ V)
    (hinv : ∀ q ∈ V, (fibreDeriv Φ q).IsInvertible)
    {Ψ : (ℝ × ℝ) × X → E} {W : Set ((ℝ × ℝ) × X)}
    (hΨ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ Ψ W)
    (hleft : ∀ q ∈ W, (q.1, Ψ q) ∈ V ∧ Φ (q.1, Ψ q) = q.2)
    (hu : IsHolomorphicDisk 𝓘(ℝ, E) J u)
    (hnear : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (p, stripForm u p) ∈ W) :
    let ξ : ℝ × ℝ → E := fun p => Ψ (p, stripForm u p)
    ContinuousOn ξ (Icc (0 : ℝ) 1 ×ˢ univ) ∧ ContDiffOn ℝ ∞ ξ (Ioo (0 : ℝ) 1 ×ˢ univ) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (p, ξ p) ∈ V ∧ stripForm u p = Φ (p, ξ p)) ∧
      ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 →
        fderiv ℝ ξ p (1, 0) + chartA Φ J (p, ξ p) (fderiv ℝ ξ p (0, 1)) + chartB Φ J (p, ξ p) =
          0 := by
  intro ξ
  have hsub : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ Icc (0 : ℝ) 1 ×ˢ univ :=
    prod_mono Ioo_subset_Icc_self subset_rfl
  have hsm : ContDiffOn ℝ ∞ ξ (Ioo (0 : ℝ) 1 ×ˢ univ) :=
    contMDiffOn_iff_contDiffOn.1 (hΨ.comp
      (contMDiffOn_id.prodMk (StripDisc.contMDiffOn_stripForm hu.1)) fun p hp => hnear p (hsub hp))
  refine ⟨hΨ.continuousOn.comp (continuousOn_id.prodMk (StripDisc.continuousOn_stripForm u))
    fun p hp => hnear p hp, hsm,
    fun p hp => ⟨(hleft _ (hnear p hp)).1, (hleft _ (hnear p hp)).2.symm⟩, fun p hp => ?_⟩
  have hpo : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩
  have hpV : (p, ξ p) ∈ V := (hleft _ (hnear p ⟨Ioo_subset_Icc_self hp, mem_univ _⟩)).1
  have hev : stripForm u =ᶠ[𝓝 p] fun p => Φ (p, ξ p) :=
    mem_of_superset hpo fun q hq => (hleft _ (hnear q (hsub hq))).2.symm
  refine (equation_iff_chart_equation (J := J)
    ((hΦ.contMDiffAt (hV.mem_nhds hpV)).mdifferentiableAt (by simp))
    ((hsm.contDiffAt hpo).differentiableAt (by simp)) (hinv _ hpV)).1 ?_
  have h := flat_equation_of_isHolomorphicDisk hJ hu hp
  simp only [flatDeriv] at h ⊢
  rw [hev.mfderiv_eq, hev.eq_of_nhds] at h
  exact h

/-- A section with the edge conditions and the limits at both ends, smooth inside and solving the
equation in the chart, is the section of a holomorphic Whitney disc. -/
theorem exists_disc_of_section
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J s x (J s x v) = -v)
    (hV : IsOpen V) (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) ∞ Φ V)
    (hinv : ∀ q ∈ V, (fibreDeriv Φ q).IsInvertible) {ξ : ℝ × ℝ → E}
    (hξ : ContinuousOn ξ (Icc (0 : ℝ) 1 ×ˢ univ))
    (hξV : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (p, ξ p) ∈ V)
    (hsm : ContDiffOn ℝ ∞ ξ (Ioo (0 : ℝ) 1 ×ˢ univ))
    (heq : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 →
      fderiv ℝ ξ p (1, 0) + chartA Φ J (p, ξ p) (fderiv ℝ ξ p (0, 1)) + chartB Φ J (p, ξ p) = 0)
    (hbot : Tendsto (fun p => Φ (p, ξ p)) stripBot (𝓝 x))
    (htop : Tendsto (fun p => Φ (p, ξ p)) stripTop (𝓝 y))
    (hβ : ∀ t : ℝ, Φ ((0, t), ξ (0, t)) ∈ Tβ) (hα : ∀ t : ℝ, Φ ((1, t), ξ (1, t)) ∈ Tα)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) :
    ∃ u : C(Metric.closedBall (0 : ℂ) 1, X), HeegaardFloer.IsWhitneyDisk Tα Tβ x y u ∧
      IsHolomorphicDisk 𝓘(ℝ, E) J u ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u p = Φ (p, ξ p) := by
  obtain ⟨u, hu, hform⟩ := exists_whitneyDisk_of_strip
    (hΦ.continuousOn.comp (continuousOn_id.prodMk hξ) fun p hp => hξV p hp) hbot htop hβ hα hx hy
  refine ⟨u, hu, ?_, hform⟩
  have hsub : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ Icc (0 : ℝ) 1 ×ˢ univ :=
    prod_mono Ioo_subset_Icc_self subset_rfl
  refine isHolomorphicDisk_of_flat_equation hJ ?_ fun p hp => ?_
  · exact (hΦ.comp (contMDiffOn_iff_contDiffOn.2 (contDiffOn_id.prodMk hsm))
      fun p hp => hξV p (hsub hp)).congr fun p hp => hform p (hsub hp)
  have hpo : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩
  have hpV := hξV p ⟨Ioo_subset_Icc_self hp, mem_univ _⟩
  have hev : stripForm u =ᶠ[𝓝 p] fun p => Φ (p, ξ p) :=
    mem_of_superset hpo fun q hq => hform q (hsub hq)
  have h := (equation_iff_chart_equation (J := J)
    ((hΦ.contMDiffAt (hV.mem_nhds hpV)).mdifferentiableAt (by simp))
    ((hsm.contDiffAt hpo).differentiableAt (by simp)) (hinv _ hpV)).2 (heq p hp)
  simp only [flatDeriv] at h ⊢
  rw [hev.mfderiv_eq, hev.eq_of_nhds]
  exact h

end FloerAnalysis.GLUB
