/-
Interior regularity of forms of finite order annihilated up to smooth functions by an elliptic
operator.
-/
import Canon.Lemmas.Analysis.DifferentialOperator.Leibniz
import Canon.Lemmas.Analysis.DifferentialOperator.PartialDeriv
import Canon.Lemmas.Analysis.EllipticTorus.Compact
import Canon.Lemmas.Analysis.EllipticTorus.CubeNorm
import Canon.Lemmas.Analysis.EllipticTorus.InteriorGain
import Canon.Lemmas.Analysis.EllipticTorus.JetForm
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Interior regularity of weak solutions of finite order

Let `P = ∑ a α ∂ ^ α` be a real system elliptic at a point of the cube, and `T` a real form of
finite order on the vector functions supported near the point, a distribution, which solves
`P T = k` weakly with `k` smooth: `T` takes a formal adjoint of `P` applied to a test function to
the integral against `k`.  Then `T` is the integral against a smooth function near the point.

## Main definitions

* `EllipticTorus.cplxForm`, `EllipticTorus.cplxCoeff`: complexifications.

## Main results

* `EllipticTorus.exists_smooth_of_weak`: the regularity.
-/

open MeasureTheory Filter Set DifferentialOperator
open scoped ENNReal ContDiff Topology Manifold

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]

/-! ### Complexification -/

/-- The complexification of a real form. -/
def cplxForm (T : ((ι → ℝ) → ℝ) → ℝ) (f : (ι → ℝ) → ℂ) : ℂ :=
  (T fun x => (f x).re) + Complex.I * (T fun x => (f x).im)

/-- The complexification of a real form of finite order is a form of finite order. -/
theorem isJetForm_cplxForm {T : ((ι → ℝ) → ℝ) → ℝ} {L : Set (ι → ℝ)} {N : ℕ} {K : ℝ}
    (hK : 0 ≤ K)
    (hadd : ∀ f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → T (f + g) = T f + T g)
    (hsmul : ∀ (a : ℝ) f, ContDiff ℝ ∞ f → T (a • f) = a * T f)
    (hbd : ∀ f, ContDiff ℝ ∞ f → ∀ c : ℝ, 0 ≤ c →
      (∀ i ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ i f x‖ ≤ c) → |T f| ≤ K * c) :
    IsJetForm L N (K + K) (cplxForm T) where
  map_add f g hf hg := by
    have hr := hadd _ _ (Complex.reCLM.contDiff.comp hf) (Complex.reCLM.contDiff.comp hg)
    have hi := hadd _ _ (Complex.imCLM.contDiff.comp hf) (Complex.imCLM.contDiff.comp hg)
    simp only [cplxForm, Pi.add_apply, Complex.add_re, Complex.add_im]
    erw [hr, hi]
    simp only [Complex.ofReal_add, Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  map_smul a f hf := by
    have hR : ContDiff ℝ ∞ fun x => (f x).re := Complex.reCLM.contDiff.comp hf
    have hI : ContDiff ℝ ∞ fun x => (f x).im := Complex.imCLM.contDiff.comp hf
    have h1 : ContDiff ℝ ∞ (a.re • fun x => (f x).re) := hR.const_smul a.re
    have h2 : ContDiff ℝ ∞ ((-a.im) • fun x => (f x).im) := hI.const_smul (-a.im)
    have h3 : ContDiff ℝ ∞ (a.re • fun x => (f x).im) := hI.const_smul a.re
    have h4 : ContDiff ℝ ∞ (a.im • fun x => (f x).re) := hR.const_smul a.im
    have er : (fun x => ((a • f) x).re) =
        a.re • (fun x => (f x).re) + (-a.im) • fun x => (f x).im := funext fun x => by
      simp [sub_eq_add_neg]
    have ei : (fun x => ((a • f) x).im) =
        a.re • (fun x => (f x).im) + a.im • fun x => (f x).re := funext fun x => by simp
    simp only [cplxForm]
    rw [er, ei, hadd _ _ h1 h2, hadd _ _ h3 h4, hsmul _ _ hR, hsmul _ _ hR, hsmul _ _ hI,
      hsmul _ _ hI]
    apply Complex.ext
    · simp
      ring
    · simp
  nonneg := add_nonneg hK hK
  norm_le f hf c hc hb := by
    have hle : ∀ R : ℂ →L[ℝ] ℝ, ‖R‖ ≤ 1 → |T fun x => R (f x)| ≤ K * c := fun R hR =>
      hbd _ (R.contDiff.comp hf) c hc fun i hi x hx => by
        refine (R.norm_iteratedFDeriv_comp_left hf.contDiffAt
          (WithTop.coe_le_coe.2 le_top)).trans ?_
        exact (mul_le_of_le_one_left (norm_nonneg _) hR).trans (hb i hi x hx)
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [add_mul]
    refine add_le_add ?_ ?_
    · simpa [cplxForm] using hle Complex.reCLM Complex.reCLM_norm.le
    · simpa [cplxForm] using hle Complex.imCLM Complex.imCLM_norm.le

omit [Fintype ι] in
/-- On real functions the complexification is the form, if the form kills zero. -/
theorem cplxForm_ofReal {T : ((ι → ℝ) → ℝ) → ℝ} (h0 : T (fun _ => 0) = 0) (f : (ι → ℝ) → ℝ) :
    cplxForm T (fun x => (f x : ℂ)) = T f := by
  simp [cplxForm, h0]

variable {J J' : Type*} [Fintype J] [Fintype J'] [DecidableEq J] [DecidableEq J']

/-- The complexification of a real linear map of coordinate spaces. -/
def cplxCoeff (B : (J → ℝ) →L[ℝ] (J' → ℝ)) : EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ J' :=
  ∑ j', ∑ j, (B (Pi.single j 1) j' : ℂ) •
    ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℂ) j) (EuclideanSpace.single j' 1)

/-- A component of the complexification. -/
theorem cplxCoeff_apply (B : (J → ℝ) →L[ℝ] (J' → ℝ)) (z : EuclideanSpace ℂ J) (j' : J') :
    cplxCoeff B z j' = ∑ j, (B (Pi.single j 1) j' : ℂ) * z j := by
  simp [cplxCoeff, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]

/-- A real part of the complexification is the map of the real parts. -/
theorem clm_cplxCoeff (R : ℂ →L[ℝ] ℝ) (B : (J → ℝ) →L[ℝ] (J' → ℝ)) (z : EuclideanSpace ℂ J)
    (j' : J') : R (cplxCoeff B z j') = B (fun j => R (z j)) j' := by
  have hB : B (fun j => R (z j)) = ∑ j, R (z j) • B (Pi.single j 1) := by
    rw [← Finset.univ_sum_single fun j => R (z j), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hB, cplxCoeff_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.real_smul, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The complexification depends smoothly on the map. -/
theorem contDiffOn_cplxCoeff {U : Set (ι → ℝ)} {B : (ι → ℝ) → (J → ℝ) →L[ℝ] (J' → ℝ)}
    (hB : ContDiffOn ℝ ∞ B U) : ContDiffOn ℝ ∞ (fun x => cplxCoeff (B x)) U := by
  refine ContDiffOn.sum fun j' _ => ContDiffOn.sum fun j _ => ?_
  exact ContDiffOn.smul (f := fun x => ((B x (Pi.single j 1) j' : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiff_apply ℝ ℝ j').comp_contDiffOn
      (hB.clm_apply contDiffOn_const))) contDiffOn_const

/-- The complexification of a symbol injective off the origin is elliptic. -/
theorem isEllipticSymbol_cplxCoeff {top : Finset (ι → ℕ)}
    {A : (ι → ℕ) → (J → ℝ) →L[ℝ] (J' → ℝ)}
    (h : ∀ ξ : ι → ℝ, ξ ≠ 0 → ∀ v : J → ℝ,
      ∑ α ∈ top, realMonomial α ξ • A α v = 0 → v = 0) :
    IsEllipticSymbol top fun α => cplxCoeff (A α) := by
  intro ξ hξ z hz
  have hpart : ∀ R : ℂ →L[ℝ] ℝ, (fun i => R (z i)) = 0 := fun R =>
    h ξ hξ _ (funext fun j' => by
      have hz' : ∑ α ∈ top, (realMonomial α ξ : ℂ) * cplxCoeff (A α) z j' = 0 := by
        simpa using congrArg (fun w : EuclideanSpace ℂ J' => w j') hz
      have hR := congrArg R hz'
      simp only [map_sum, map_zero, ← Complex.real_smul, map_smul, clm_cplxCoeff,
        smul_eq_mul] at hR
      simpa [Finset.sum_apply] using hR)
  exact PiLp.ext fun j =>
    Complex.ext (congrFun (hpart Complex.reCLM) j) (congrFun (hpart Complex.imCLM) j)

/-- A function with compact support in the cube times a continuous one is integrable. -/
theorem integrable_mul_of_tsupport {f g : (ι → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hgs : tsupport g ⊆ openCube ι) : Integrable fun x => f x * g x :=
  (hf.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.mul_left
    ((isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset (isClosed_tsupport g)
      fun _ hx => ⟨fun i => (hgs hx i (mem_univ i)).1.le, fun i => (hgs hx i (mem_univ i)).2.le⟩))

omit [Fintype J] [Fintype J'] [DecidableEq J] [DecidableEq J'] in
/-- The integrals of the finite parts of the series of a family of forms against a function tend
to the form at the function. -/
theorem tendsto_integral_partialSum {T : J → ((ι → ℝ) → ℂ) → ℂ} {L : Set (ι → ℝ)} {N : ℕ}
    {K : ℝ} (h : ∀ j, IsJetForm L N K (T j)) (hL : L ⊆ openCube ι) {G : (ι → ℝ) → ℂ}
    (hG : ContDiff ℝ ∞ G) (hGs : tsupport G ⊆ openCube ι) (j : J) :
    Tendsto (fun F : Finset (ι → ℤ) =>
      ∫ x, (∑ q ∈ F, character q x • formFamily T q : EuclideanSpace ℂ J) j * G x)
      atTop (𝓝 (T j G)) := by
  classical
  have hs := ((h j).hasSum (isPeriodic_periodize G) (contDiff_periodize hGs hG))
  rw [← (Equiv.neg (ι → ℤ)).hasSum_iff, (h j).apply_congr (contDiff_periodize hGs hG) hG
    fun x hx => (isOpen_openCube.eventually_mem (hL hx)).mono fun y hy =>
      periodize_of_mem_openCube G hy] at hs
  refine hs.congr fun F => ?_
  have hint : ∀ q, Integrable fun x => character q x * formFamily T q j * G x := fun q =>
    integrable_mul_of_tsupport ((contDiff_character q (k := 0)).continuous.mul continuous_const)
      hG.continuous hGs
  simp only [Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [integral_finsetSum _ fun q _ => hint q]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Function.comp_apply, Equiv.neg_apply, coeff_periodize_eq_integral hGs, neg_neg,
    smul_eq_mul, formFamily, ← integral_mul_const]
  exact integral_congr_ae (.of_forall fun x => by ring)

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- A smooth function supported in an open and equal to one near a closed part of it. -/
theorem exists_contDiff_eq_one_near {A V : Set (ι → ℝ)} (hA : IsClosed A) (hV : IsOpen V)
    (hAV : A ⊆ V) :
    ∃ χ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ V ∧ ∀ x ∈ A, χ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨U₁, hU₁, hAU₁, hU₁V⟩ := normal_exists_closure_subset hA hV hAV
  obtain ⟨U₂, hU₂, hAU₂, hU₂U₁⟩ := normal_exists_closure_subset hA hU₁ hAU₁
  obtain ⟨g, hg0, hg1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ι → ℝ) (n := ⊤)
    hU₁.isClosed_compl isClosed_closure (disjoint_compl_left_iff_subset.2 hU₂U₁)
  refine ⟨g, g.contMDiff.contDiff, (closure_mono fun x hx => ?_).trans hU₁V, fun x hx => ?_⟩
  · by_contra h
    exact hx (hg0 h)
  · exact (hU₂.eventually_mem (hAU₂ hx)).mono fun y hy => hg1 (subset_closure hy)

variable {U : Set (ι → ℝ)} {S : Finset (ι → ℕ)}
  {a : (ι → ℕ) → (ι → ℝ) → (J → ℝ) →L[ℝ] (J' → ℝ)}

/-- The complexified operator is continuous on maps supported in the open. -/
theorem continuous_sum_cplxCoeff (hU : IsOpen U) (ha : ∀ α ∈ S, ContDiffOn ℝ ∞ (a α) U)
    {v : (ι → ℝ) → EuclideanSpace ℂ J} (hv : ContDiff ℝ ∞ v) (hvU : tsupport v ⊆ U) :
    Continuous fun x => ∑ α ∈ S, cplxCoeff (a α x) (multiPartial α v x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact (ContDiffOn.sum fun α hα => contDiffOn_clm_apply_real (contDiffOn_cplxCoeff (ha α hα))
      (contDiffOn_multiPartial hU hv.contDiffOn α)).continuousOn.continuousAt (hU.mem_nhds hx)
  · refine continuousAt_const.congr (f := fun _ => (0 : EuclideanSpace ℂ J')) ?_
    filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds fun h => hx (hvU h)] with y hy
    exact (Finset.sum_eq_zero fun α _ => by
      rw [show multiPartial α v y = 0 from partialList_eq_zero_of_notMem_tsupport hy _,
        map_zero]).symm

/-- The weak equation of real test maps holds for complex ones. -/
theorem integral_sum_cplxCoeff (hU : IsOpen U) (ha : ∀ α ∈ S, ContDiffOn ℝ ∞ (a α) U)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ openCube ι) {j' : J'}
    {G : J → (ι → ℝ) → ℝ} (hG : ∀ j, ContDiff ℝ ∞ (G j) ∧ tsupport (G j) ⊆ tsupport f)
    (hdual : ∀ v : (ι → ℝ) → J → ℝ, ContDiff ℝ ∞ v → tsupport v ⊆ U ∩ openCube ι →
      ∫ x, (∑ α ∈ S, a α x (multiPartial α v x)) j' * f x = ∑ j, ∫ x, v x j * G j x)
    {v : (ι → ℝ) → EuclideanSpace ℂ J} (hv : ContDiff ℝ ∞ v)
    (hvU : tsupport v ⊆ U ∩ openCube ι) :
    ∫ x, (∑ α ∈ S, cplxCoeff (a α x) (multiPartial α v x)) j' * (f x : ℂ) =
      ∑ j, ∫ x, v x j * (G j x : ℂ) := by
  have hfc : tsupport (fun x => (f x : ℂ)) ⊆ openCube ι := tsupport_ofReal_comp_subset hfs
  have hQ : Integrable fun x =>
      (∑ α ∈ S, cplxCoeff (a α x) (multiPartial α v x)) j' * (f x : ℂ) :=
    integrable_mul_of_tsupport ((EuclideanSpace.proj (𝕜 := ℂ) j').continuous.comp
      (continuous_sum_cplxCoeff hU ha hv (hvU.trans inter_subset_left)))
      (Complex.continuous_ofReal.comp hf.continuous) hfc
  have hiv : ∀ j, Integrable fun x => v x j * (G j x : ℂ) := fun j =>
    integrable_mul_of_tsupport ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp hv.continuous)
      (Complex.continuous_ofReal.comp (hG j).1.continuous)
      (tsupport_ofReal_comp_subset ((hG j).2.trans hfs))
  have hre : ∀ R : ℂ →L[ℝ] ℝ,
      R (∫ x, (∑ α ∈ S, cplxCoeff (a α x) (multiPartial α v x)) j' * (f x : ℂ)) =
        R (∑ j, ∫ x, v x j * (G j x : ℂ)) := fun R => by
    rw [map_sum, ← R.integral_comp_comm hQ]
    simp only [← R.integral_comp_comm (hiv _)]
    let Rp : EuclideanSpace ℂ J →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi fun j =>
      R.comp ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ)
    have hw := hdual (fun x => Rp (v x)) (Rp.contDiff.comp hv)
      ((tsupport_comp_subset (map_zero Rp) v).trans hvU)
    have hR : ∀ (z : ℂ) (r : ℝ), R (z * (r : ℂ)) = R z * r := fun z r => by
      rw [mul_comm z, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (hw.trans ?_)
    · simp only [hR, WithLp.ofLp_sum, Finset.sum_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [multiPartial_clm_comp isOpen_univ α Rp hv.contDiffOn (mem_univ x), clm_cplxCoeff]
      rfl
    · exact Finset.sum_congr rfl fun j _ => integral_congr_ae (.of_forall fun x => by
        simp only [hR]; rfl)
  exact Complex.ext (hre Complex.reCLM) (hre Complex.imCLM)

omit [DecidableEq ι] [DecidableEq J] in
/-- A component of the coefficients of a cut-off map is an integral. -/
theorem conv_cutKer_coeff_apply {θ : (ι → ℝ) → ℝ} (hθ : tsupport θ ⊆ openCube ι)
    (hθd : ContDiff ℝ ∞ θ) {Q : (ι → ℝ) → EuclideanSpace ℂ J} (hQ : Continuous Q) (p : ι → ℤ)
    (j : J) :
    conv (scalarKer (EuclideanSpace ℂ J) (cutKer θ)) (coeff Q) p j =
      ∫ x, Q x j * ((θ x : ℂ) * character (-p) x) := by
  have hθc : HasCompactSupport θ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_tsupport θ) fun x hx =>
      ⟨fun i => (hθ hx i (mem_univ i)).1.le, fun i => (hθ hx i (mem_univ i)).2.le⟩
  have hs : tsupport (fun x => (θ x : ℂ) • Q x) ⊆ openCube ι :=
    (tsupport_smul_subset_left (fun x => (θ x : ℂ)) Q).trans (tsupport_ofReal_comp_subset hθ)
  rw [← coeff_cut_smul hθ hθd (integrableOn_unitCube hQ), ← coeff_periodize hs,
    coeff_periodize_eq_integral hs]
  have hint : Integrable fun x => character (-p) x • (θ x : ℂ) • Q x :=
    ((contDiff_character (-p) (k := 0)).continuous.smul
      ((Complex.continuous_ofReal.comp hθd.continuous).smul hQ)).integrable_of_hasCompactSupport
        (((hθc.comp_left Complex.ofReal_zero).smul_right).smul_left)
  show (EuclideanSpace.proj (𝕜 := ℂ) j) _ = _
  rw [← (EuclideanSpace.proj (𝕜 := ℂ) j).integral_comp_comm hint]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [PiLp.proj_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  ring

variable {L : Set (ι → ℝ)} {N : ℕ} {K : ℝ} {T : J → ((ι → ℝ) → ℝ) → ℝ}

omit [DecidableEq J] [DecidableEq ι] in
/-- A form whose cut-off family decreases rapidly is the integral against a smooth function where
the cut-off is one. -/
theorem exists_integral_eq_of_rapid (hTc : ∀ j, IsJetForm L N K (cplxForm (T j)))
    (h0 : ∀ j, T j (fun _ => 0) = 0) (hL : L ⊆ openCube ι) {ψ : (ι → ℝ) → ℝ}
    (hψ : tsupport ψ ⊆ openCube ι) (hψd : ContDiff ℝ ∞ ψ)
    (hd : ∀ r : ℤ, sobNorm r (conv (scalarKer (EuclideanSpace ℂ J) (cutKer ψ))
      (formFamily fun j => cplxForm (T j))) ≠ ⊤) :
    ∃ h : J → (ι → ℝ) → ℝ, (∀ j, ContDiff ℝ ∞ (h j)) ∧ ∀ j f, ContDiff ℝ ∞ f →
      tsupport f ⊆ openCube ι → (∀ x ∈ tsupport f, ψ x = 1) → T j f = ∫ x, h j x * f x := by
  classical
  set d := conv (scalarKer (EuclideanSpace ℂ J) (cutKer ψ))
    (formFamily fun j => cplxForm (T j)) with hddef
  set hh : (ι → ℝ) → EuclideanSpace ℂ J := fourierSeries d
  have hhd : ContDiff ℝ ∞ hh := contDiff_infty_fourierSeries_of_sobNorm hd
  have hdp : ∀ n j, d n j = cplxForm (T j) fun x => (ψ x : ℂ) * character (-n) x := fun n j => by
    rw [hddef, conv_cutKer_formFamily hTc hL hψ hψd]
    rfl
  refine ⟨fun j x => (hh x j).re, fun j => Complex.reCLM.contDiff.comp
    (((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).contDiff.comp hhd),
    fun j f hf hfs hone => ?_⟩
  have hψc : HasCompactSupport ψ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_tsupport ψ) fun x hx =>
      ⟨fun i => (hψ hx i (mem_univ i)).1.le, fun i => (hψ hx i (mem_univ i)).2.le⟩
  obtain ⟨K₁, hT₁⟩ := (hTc j).exists_mul hψd hψc
  set fc : (ι → ℝ) → ℂ := fun x => (f x : ℂ)
  have hfc : ContDiff ℝ ∞ fc := Complex.ofRealCLM.contDiff.comp hf
  have hfcube : tsupport fc ⊆ openCube ι := tsupport_ofReal_comp_subset hfs
  have hp := contDiff_periodize hfcube hfc
  have hs1 := hT₁.hasSum (isPeriodic_periodize fc) hp
  have hcj : Continuous fun x => hh x j :=
    (EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp hhd.continuous
  have hK₂ : ∃ K₂ : ℝ, IsJetForm univ 0 K₂ fun g => ∫ x in unitCube ι, hh x j * g x := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcj.continuousOn
    refine ⟨max M 0, fun g g' hg hg' => ?_, fun b g _ => ?_, le_max_right _ _,
      fun g _ c hc0 hb => ?_⟩
    · simp only [Pi.add_apply, mul_add]
      exact integral_add (integrableOn_unitCube (hcj.mul hg.continuous))
        (integrableOn_unitCube (hcj.mul hg'.continuous))
    · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ b, integral_const_mul]
    · refine (norm_setIntegral_le_of_norm_le_const (C := max M 0 * c) (by simp [volume_unitCube])
        fun x hx => ?_).trans (by simp [Measure.real, volume_unitCube])
      rw [norm_mul]
      refine mul_le_mul ((hM x (unitCube_subset_Icc hx)).trans (le_max_left _ _)) ?_
        (norm_nonneg _) (le_max_right _ _)
      simpa using hb 0 le_rfl x (mem_univ x)
  obtain ⟨K₂, hT₂⟩ := hK₂
  have hs2 := hT₂.hasSum (isPeriodic_periodize fc) hp
  have hsame : ∀ n, (∫ x in unitCube ι, hh x j * character n x) =
      cplxForm (T j) fun x => (ψ x : ℂ) * character n x := fun n => by
    have hc := coeff_clm_comp (EuclideanSpace.proj (𝕜 := ℂ) j)
      (integrableOn_unitCube hhd.continuous) (-n)
    rw [show coeff hh = d from coeff_fourierSeries (kerNorm_ne_top_of_sobNorm (hd _))] at hc
    have := hc.trans (hdp (-n) j)
    rw [neg_neg, coeff] at this
    simpa [mul_comm, neg_neg] using this
  simp only [hsame] at hs2
  have heq := hs1.unique hs2
  have hψf : (fun x => (ψ x : ℂ) * periodize fc x) = fc := funext fun x => by
    by_cases hx : x ∈ tsupport ψ
    · rw [periodize_of_mem_openCube fc (hψ hx)]
      by_cases hxf : x ∈ tsupport f
      · simp [hone x hxf]
      · simp [fc, image_eq_zero_of_notMem_tsupport hxf]
    · have hxf : x ∉ tsupport f := fun h => hx (subset_tsupport ψ (by simp [hone x h]))
      simp [fc, image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hxf]
  have hint : (∫ x in unitCube ι, hh x j * periodize fc x) = ∫ x, hh x j * fc x := by
    rw [setIntegral_congr_fun (g := fun x => hh x j * fc x) measurableSet_unitCube fun x hx => by
      simp only [periodize_of_mem_Icc hfcube (unitCube_subset_Icc hx)]]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport (f := fc) fun h => hx fun i _ =>
      ⟨(hfcube h i (mem_univ i)).1, (hfcube h i (mem_univ i)).2.le⟩, mul_zero]
  simp only [hψf, hint] at heq
  rw [show cplxForm (T j) fc = T j f from cplxForm_ofReal (h0 j) f] at heq
  have hre := congrArg Complex.reCLM heq
  rw [← Complex.reCLM.integral_comp_comm
    (integrable_mul_of_tsupport hcj hfc.continuous hfcube)] at hre
  simpa [fc] using hre

/-- **Interior regularity of weak solutions of finite order.** -/
theorem exists_smooth_of_weak (hU : IsOpen U) {m : ℕ} (hm : 0 < m) (hS : ∀ α ∈ S, degree α ≤ m)
    (ha : ∀ α ∈ S, ContDiffOn ℝ ∞ (a α) U) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ U ∩ openCube ι)
    (hell : ∀ ξ : ι → ℝ, ξ ≠ 0 → ∀ v : J → ℝ,
      ∑ α ∈ S.filter (fun α => degree α = m), realMonomial α ξ • a α x₀ v = 0 → v = 0)
    (hL : L ⊆ openCube ι) (hK : 0 ≤ K)
    (hadd : ∀ j f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → T j (f + g) = T j f + T j g)
    (hsmul : ∀ j (b : ℝ) f, ContDiff ℝ ∞ f → T j (b • f) = b * T j f)
    (hbd : ∀ j f, ContDiff ℝ ∞ f → ∀ c : ℝ, 0 ≤ c →
      (∀ i ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ i f x‖ ≤ c) → |T j f| ≤ K * c)
    {k : J' → (ι → ℝ) → ℝ} (hk : ∀ j', ContDiffOn ℝ ∞ (k j') U)
    (heq : ∀ j' f, ContDiff ℝ ∞ f → tsupport f ⊆ U ∩ openCube ι →
      ∃ G : J → (ι → ℝ) → ℝ, (∀ j, ContDiff ℝ ∞ (G j) ∧ tsupport (G j) ⊆ tsupport f) ∧
        (∀ v : (ι → ℝ) → J → ℝ, ContDiff ℝ ∞ v → tsupport v ⊆ U ∩ openCube ι →
          ∫ x, (∑ α ∈ S, a α x (multiPartial α v x)) j' * f x = ∑ j, ∫ x, v x j * G j x) ∧
        ∑ j, T j (G j) = ∫ x, k j' x * f x) :
    ∃ (O : Set (ι → ℝ)) (h : J → (ι → ℝ) → ℝ), IsOpen O ∧ x₀ ∈ O ∧ O ⊆ U ∩ openCube ι ∧
      (∀ j, ContDiff ℝ ∞ (h j)) ∧
      ∀ j f, ContDiff ℝ ∞ f → tsupport f ⊆ O → T j f = ∫ x, h j x * f x := by
  classical
  let V := EuclideanSpace ℂ J
  let V' := EuclideanSpace ℂ J'
  obtain ⟨N₀, hN₀, hxN₀, -, hN₀U, P, hPm, hP⟩ := exists_nearlyElliptic_freeze hU hm hS
    (fun α hα => contDiffOn_cplxCoeff (ha α hα)) hx₀ (isEllipticSymbol_cplxCoeff hell)
  have hNU : N₀ ⊆ U ∩ openCube ι := subset_closure.trans hN₀U
  have hNc : N₀ ⊆ openCube ι := hNU.trans inter_subset_right
  obtain ⟨ψ, θ, hψd, hθd, hψN, hθN, hψ1, hgain⟩ :=
    P.exists_cutoff_gain hN₀ isClosed_singleton (singleton_subset_iff.2 hxN₀) hNc
  obtain ⟨χ, hχd, hχN, hχ1⟩ := exists_contDiff_eq_one_near
    ((isClosed_tsupport θ).union (isClosed_tsupport ψ)) hN₀ (union_subset hθN hψN)
  set Tc : J → ((ι → ℝ) → ℂ) → ℂ := fun j => cplxForm (T j)
  have hTc : ∀ j, IsJetForm L N (K + K) (Tc j) := fun j =>
    isJetForm_cplxForm hK (hadd j) (hsmul j) (hbd j)
  have h0 : ∀ j, T j (fun _ => 0) = 0 := fun j => by
    have h := hsmul j 0 (fun _ => 0) contDiff_const
    rw [zero_smul, zero_mul] at h
    exact h
  set s : ℤ := -((N : ℤ) + Fintype.card ι)
  have hc : sobNorm s (formFamily Tc) ≠ ⊤ := sobNorm_formFamily_ne_top hTc
  have kχ : ∀ r, kerNorm r (scalarKer V (cutKer χ)) ≠ ⊤ := fun r =>
    kerNorm_scalarKer_ne_top (kerNorm_cutKer_ne_top (hχN.trans hNc) hχd r)
  have kθ : ∀ r, kerNorm r (scalarKer V' (cutKer θ)) ≠ ⊤ := fun r =>
    kerNorm_scalarKer_ne_top (kerNorm_cutKer_ne_top (hθN.trans hNc) hθd r)
  set c₁ : (ι → ℤ) → V := conv (scalarKer V (cutKer χ)) (formFamily Tc) with hc₁def
  have hc₁ : sobNorm s c₁ ≠ ⊤ := sobNorm_conv_ne_top (kχ _) hc
  -- the finite parts
  let fF : Finset (ι → ℤ) → (ι → ℝ) → V := fun F x => ∑ q ∈ F, character q x • formFamily Tc q
  let vF : Finset (ι → ℤ) → (ι → ℝ) → V := fun F x => χ x • fF F x
  have hfd : ∀ F, ContDiff ℝ ∞ (fF F) := fun F =>
    ContDiff.sum fun q _ => (contDiff_character q).smul contDiff_const
  have hvd : ∀ F, ContDiff ℝ ∞ (vF F) := fun F => hχd.smul (hfd F)
  have hvN : ∀ F, tsupport (vF F) ⊆ N₀ := fun F =>
    (tsupport_smul_subset_left χ (fF F)).trans hχN
  have hu : ∀ F, conv (scalarKer V (cutKer χ)) (∑ p ∈ F, Pi.single p (formFamily Tc p)) =
      coeff (vF F) := fun F => by
    have e : coeff (fF F) = ∑ p ∈ F, Pi.single p (formFamily Tc p) := by
      rw [show fF F = ∑ q ∈ F, fun x => character q x • formFamily Tc q from
        funext fun x => by simp [fF, Finset.sum_apply],
        coeff_sum F (f := fun q x => character q x • formFamily Tc q) fun q _ =>
          integrableOn_unitCube
            ((contDiff_character q (k := 0)).continuous.smul continuous_const)]
      exact Finset.sum_congr rfl fun q _ => funext fun n => by
        rw [coeff_character, Pi.single_apply]
    rw [← e, ← coeff_cut_smul (hχN.trans hNc) hχd (integrableOn_unitCube (hfd F).continuous)]
    exact congrArg coeff (funext fun x => Complex.coe_smul _ _)
  have hsingle : ∀ F : Finset (ι → ℤ), sobNorm s (∑ p ∈ F, Pi.single p (formFamily Tc p)) ≠ ⊤ :=
    fun F => ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun p _ => sobNorm_single_ne_top s p _)
      (sobNorm_sum_le _ _ _)
  have hufin : ∀ F, sobNorm s (coeff (vF F)) ≠ ⊤ := fun F =>
    hu F ▸ sobNorm_conv_ne_top (kχ _) (hsingle F)
  have hz : Tendsto (fun F : Finset (ι → ℤ) => kerNorm s.natAbs (scalarKer V (cutKer χ)) *
      sobNorm s (formFamily Tc - ∑ p ∈ F, Pi.single p (formFamily Tc p))) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (tendsto_sobNorm_sub_sum_single hc) (Or.inr (kχ s.natAbs))
  have hulim : Tendsto (fun F => sobNorm s (coeff (vF F) - c₁)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun F => bot_le)
      fun F => ?_
    rw [← hu F, hc₁def, ← conv_sub (kχ _) (hsingle F) hc,
      ← neg_sub (formFamily Tc) (∑ p ∈ F, Pi.single p (formFamily Tc p))]
    exact (sobNorm_conv_le _ _ _).trans (mul_le_mul' le_rfl (sobNorm_neg _ _).le)
  -- the equation for the cut-off family
  set kv : (ι → ℝ) → V' := fun x => WithLp.toLp 2 fun j' => (k j' x : ℂ)
  set Kθ : (ι → ℝ) → V' := fun x => θ x • kv x
  have hθU : tsupport θ ⊆ U := hθN.trans (hNU.trans inter_subset_left)
  have hKd : ContDiff ℝ ∞ Kθ := by
    refine contDiff_smul_cutoff hU hθd hθU ?_
    exact ((PiLp.continuousLinearEquiv 2 ℂ
      fun _ : J' => ℂ).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
        (contDiffOn_pi.2 fun j' =>
        Complex.ofRealCLM.contDiff.comp_contDiffOn (hk j'))
  have hKs : tsupport Kθ ⊆ openCube ι :=
    (tsupport_smul_subset_left θ kv).trans (hθN.trans hNc)
  have heqn : conv (scalarKer V' (cutKer θ)) (P.apply c₁) = coeff Kθ := by
    funext p
    have hord : s - (m : ℤ) + P.order = s := by rw [hPm]; ring
    have h1 := P.tendsto_sobNorm_apply_sub (s := s - m) (u := fun F => coeff (vF F))
      (fun F => by rw [hord]; exact hufin F) (by rwa [hord]) (by rwa [hord])
    have h2 : Tendsto (fun F => kerNorm (s - (m : ℤ)).natAbs (scalarKer V' (cutKer θ)) *
        sobNorm (s - m) (P.apply (coeff (vF F)) - P.apply c₁)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul h1 (Or.inr (kθ _))
    have h3 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2).div_const
      (weight p ^ (s - (m : ℤ)))
    rw [ENNReal.toReal_zero, zero_div] at h3
    have hlim : Tendsto (fun F => conv (scalarKer V' (cutKer θ)) (P.apply (coeff (vF F))) p)
        atTop (𝓝 (conv (scalarKer V' (cutKer θ)) (P.apply c₁) p)) := by
      refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm'
        ((ENNReal.tendsto_nhds_zero.1 h2 1 one_pos).mono fun F hF => ?_) h3)
      rw [← Pi.sub_apply, ← conv_sub (kθ _)
        (P.sobNorm_apply_ne_top (by rw [hord]; exact hufin F))
        (P.sobNorm_apply_ne_top (by rwa [hord]))]
      exact norm_le_of_sobNorm_le (ne_top_of_le_ne_top ENNReal.one_ne_top hF)
        (sobNorm_conv_le _ _ _) p
    refine PiLp.ext fun j' => tendsto_nhds_unique
      (((EuclideanSpace.proj (𝕜 := ℂ) j').continuous.tendsto _).comp hlim) ?_
    -- the test functions
    have hreal : ∀ g : (ι → ℝ) → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ tsupport θ →
        Tendsto (fun F => ∫ x,
          (∑ α ∈ S, cplxCoeff (a α x) (multiPartial α (vF F) x)) j' * (g x : ℂ)) atTop
          (𝓝 ((∫ x, k j' x * g x : ℝ) : ℂ)) := by
      intro g hg hgs
      obtain ⟨G, hG, hdual, hsum⟩ := heq j' g hg (hgs.trans (hθN.trans hNU))
      have hGs : ∀ j, tsupport (fun x => (G j x : ℂ)) ⊆ tsupport θ := fun j =>
        (tsupport_comp_subset Complex.ofReal_zero (G j)).trans ((hG j).2.trans hgs)
      simp only [integral_sum_cplxCoeff hU ha hg (hgs.trans (hθN.trans hNc)) hG hdual (hvd _)
        ((hvN _).trans hNU)]
      rw [← hsum, Complex.ofReal_sum]
      refine tendsto_finsetSum _ fun j _ => ?_
      rw [← cplxForm_ofReal (h0 j) (G j)]
      refine (tendsto_integral_partialSum hTc hL (Complex.ofRealCLM.contDiff.comp (hG j).1)
        ((hGs j).trans (hθN.trans hNc)) j).congr fun F => integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport θ
      · show (EuclideanSpace.proj (𝕜 := ℂ) j) (∑ q ∈ F, character q x • formFamily Tc q) *
          (G j x : ℂ) = (EuclideanSpace.proj (𝕜 := ℂ) j) (χ x • fF F x) * (G j x : ℂ)
        rw [(hχ1 x (Or.inl hx)).eq_of_nhds, one_smul]
      · simp [image_eq_zero_of_notMem_tsupport (f := fun x => (G j x : ℂ)) fun h => hx (hGs j h)]
    let φ : (ι → ℝ) → ℂ := fun x => (θ x : ℂ) * character (-p) x
    have hφd : ContDiff ℝ ∞ φ := (Complex.ofRealCLM.contDiff.comp hθd).mul (contDiff_character _)
    have hφs : tsupport φ ⊆ tsupport θ :=
      (tsupport_mul_subset_left (f := fun x => (θ x : ℂ))).trans
        (tsupport_comp_subset Complex.ofReal_zero θ)
    have hφr : tsupport (fun x => (φ x).re) ⊆ tsupport θ :=
      (tsupport_comp_subset Complex.zero_re φ).trans hφs
    have hφi : tsupport (fun x => (φ x).im) ⊆ tsupport θ :=
      (tsupport_comp_subset Complex.zero_im φ).trans hφs
    have hRd : ContDiff ℝ ∞ fun x => (φ x).re := Complex.reCLM.contDiff.comp hφd
    have hId : ContDiff ℝ ∞ fun x => (φ x).im := Complex.imCLM.contDiff.comp hφd
    have hθcube : tsupport θ ⊆ openCube ι := hθN.trans hNc
    have hRc : tsupport (fun x => ((φ x).re : ℂ)) ⊆ openCube ι :=
      tsupport_ofReal_comp_subset (hφr.trans hθcube)
    have hIc : tsupport (fun x => ((φ x).im : ℂ)) ⊆ openCube ι :=
      tsupport_ofReal_comp_subset (hφi.trans hθcube)
    have hsplit : ∀ Q : (ι → ℝ) → ℂ, Continuous Q → ∫ x, Q x * φ x =
        (∫ x, Q x * ((φ x).re : ℂ)) + Complex.I * ∫ x, Q x * ((φ x).im : ℂ) := fun Q hQ => by
      have i1 : Integrable fun x => Q x * ((φ x).re : ℂ) :=
        integrable_mul_of_tsupport hQ (Complex.continuous_ofReal.comp hRd.continuous) hRc
      have i2 : Integrable fun x => Q x * ((φ x).im : ℂ) :=
        integrable_mul_of_tsupport hQ (Complex.continuous_ofReal.comp hId.continuous) hIc
      rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      show Q x * φ x = Q x * ((φ x).re : ℂ) + Complex.I * (Q x * ((φ x).im : ℂ))
      conv_lhs => rw [← Complex.re_add_im (φ x)]
      ring
    have hlhs : ∀ F, conv (scalarKer V' (cutKer θ)) (P.apply (coeff (vF F))) p j' =
        ∫ x, (∑ α ∈ S, cplxCoeff (a α x) (multiPartial α (vF F) x)) j' * φ x := fun F => by
      rw [hP _ (hvd F) (hvN F)]
      exact conv_cutKer_coeff_apply hθcube hθd
        (continuous_sum_cplxCoeff hU ha (hvd F) ((hvN F).trans (hNU.trans inter_subset_left))) p j'
    have hQc : ∀ F, Continuous fun x =>
        (∑ α ∈ S, cplxCoeff (a α x) (multiPartial α (vF F) x)) j' := fun F =>
      (EuclideanSpace.proj (𝕜 := ℂ) j').continuous.comp
        (continuous_sum_cplxCoeff hU ha (hvd F) ((hvN F).trans (hNU.trans inter_subset_left)))
    refine (((hreal _ hRd hφr).add ((hreal _ hId hφi).const_mul Complex.I)).congr fun F =>
      ((hlhs F).trans (hsplit _ (hQc F))).symm).trans (le_of_eq (congrArg 𝓝 ?_))
    have hKc : coeff Kθ p j' = ∫ x, (k j' x : ℂ) * φ x := by
      rw [← coeff_periodize hKs, coeff_periodize_eq_integral hKs]
      have hint : Integrable fun x => character (-p) x • Kθ x :=
        ((contDiff_character (-p) (k := 0)).continuous.smul
          hKd.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.smul_left (f := character (-p)) (f' := Kθ)
              ((isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset
                (isClosed_tsupport Kθ) fun x hx => ⟨fun i => (hKs hx i (mem_univ i)).1.le,
                  fun i => (hKs hx i (mem_univ i)).2.le⟩))
      show (EuclideanSpace.proj (𝕜 := ℂ) j') _ = _
      rw [← (EuclideanSpace.proj (𝕜 := ℂ) j').integral_comp_comm hint]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp [Kθ, kv, φ]
      ring
    have hkr : ∀ g : (ι → ℝ) → ℝ, Continuous g → tsupport g ⊆ tsupport θ →
        Integrable fun x => (k j' x : ℂ) * (g x : ℂ) := fun g hg hgs => by
      have hgc : HasCompactSupport fun x => (k j' x : ℂ) * (g x : ℂ) := HasCompactSupport.mul_left
        ((isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset (isClosed_tsupport _)
          fun x hx => ⟨fun i => ((tsupport_ofReal_comp_subset (hgs.trans hθcube)) hx i
            (mem_univ i)).1.le, fun i => ((tsupport_ofReal_comp_subset (hgs.trans hθcube)) hx i
            (mem_univ i)).2.le⟩)
      refine (continuous_iff_continuousAt.2 fun x => ?_).integrable_of_hasCompactSupport hgc
      by_cases hx : x ∈ U
      · exact (Complex.continuous_ofReal.continuousAt.comp
          ((hk j').continuousOn.continuousAt (hU.mem_nhds hx))).mul
            (Complex.continuous_ofReal.comp hg).continuousAt
      · refine continuousAt_const.congr (f := fun _ => (0 : ℂ)) ?_
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds fun h => hx (hθU (hgs h))]
          with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
    rw [hKc, ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul]
    simp only [Complex.ofReal_mul]
    rw [← integral_add (hkr _ hRd.continuous hφr) ((hkr _ hId.continuous hφi).const_mul _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    show _ = (k j' x : ℂ) * φ x
    conv_rhs => rw [← Complex.re_add_im (φ x)]
    ring
  -- the gain
  have hdψ : ∀ r : ℤ, sobNorm r (conv (scalarKer V (cutKer ψ)) c₁) ≠ ⊤ := fun r => by
    have := hgain s (r - m) c₁ hc₁ (by
      rw [heqn]; exact sobNorm_coeff_ne_top_of_tsupport _ hKs hKd)
    rwa [hPm, sub_add_cancel] at this
  have hψc : conv (scalarKer V (cutKer ψ)) c₁ = conv (scalarKer V (cutKer ψ)) (formFamily Tc) := by
    have h := (localises_cutKer (V := V) (hψN.trans hNc) hψd (hχN.trans hNc) hχd
      fun x hx => hχ1 x (Or.inr hx)).conv_deriv (kerNorm_cutKer_ne_top (hψN.trans hNc) hψd)
        (kerNorm_cutKer_ne_top (hχN.trans hNc) hχd) 0 hc
    have hd0 : ∀ x : (ι → ℤ) → V, deriv 0 x = x := fun x => funext fun n => by
      simp [deriv, monomial]
    simpa only [hd0] using h
  obtain ⟨h, hhd, hh⟩ := exists_integral_eq_of_rapid hTc h0 hL (hψN.trans hNc) hψd
    fun r => hψc ▸ hdψ r
  -- where the cut-off is one
  obtain ⟨O₁, hO₁, hO₁o, hxO₁⟩ := eventually_nhds_iff.1 (hψ1 x₀ rfl)
  exact ⟨O₁ ∩ N₀, h, hO₁o.inter hN₀, ⟨hxO₁, hxN₀⟩, inter_subset_right.trans hNU, hhd,
    fun j f hf hfO => hh j f hf (hfO.trans (inter_subset_right.trans hNc))
      fun x hx => hO₁ x (hfO hx).1⟩

end EllipticTorus
