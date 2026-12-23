/-
Forms of finite order expanded in plane waves on a window.
-/
import Canon.Lemmas.Analysis.FourierJet
import Canon.Lemmas.Analysis.JetCutoff
import Canon.Lemmas.Analysis.JetDual
import Canon.Lemmas.MicrolocalSheaf.Geometry.Cutoff
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Plane waves against forms bounded by jets

An affine chart puts a compact set into the open unit cube, a cut-off equal to one near it
localises smooth functions there, and the Fourier series of the localisation computes every form
bounded by the derivatives on the compact set.

## Main results

* `JetWave.exists_window`: charts and cut-offs.
* `JetWave.exists_weight_pow_mul_norm_waveCoeff_le`: decay of the coefficients.
* `JetWave.hasSum_waveCoeff`: the expansion.
-/

open EllipticTorus Filter Set JetBoundedForm
open scoped ContDiff Topology

noncomputable section

namespace JetWave

variable {X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Composition with a continuous linear map of the values. -/
def postcomp (A : V →L[ℝ] W) : smoothMaps X V →ₗ[ℝ] smoothMaps X W where
  toFun f := ⟨fun x => A (f.1 x), A.contDiff.comp (show ContDiff ℝ ∞ f.1 from f.2)⟩
  map_add' f g := Subtype.ext <| funext fun x => map_add A (f.1 x) (g.1 x)
  map_smul' c f := Subtype.ext <| funext fun x => map_smul A c (f.1 x)

/-- A real linear map on real functions, extended to complex functions. -/
def complexify (Φ : smoothMaps X ℝ →ₗ[ℝ] ℂ) : smoothMaps X ℂ →ₗ[ℝ] ℂ :=
  Φ.comp (postcomp Complex.reCLM) + Complex.I • Φ.comp (postcomp Complex.imCLM)

/-- The extension on a function given by its two parts. -/
theorem complexify_apply (Φ : smoothMaps X ℝ →ₗ[ℝ] ℂ) (f : smoothMaps X ℂ) :
    complexify Φ f = Φ (postcomp Complex.reCLM f) + Complex.I * Φ (postcomp Complex.imCLM f) :=
  rfl

/-- The extension on a real function. -/
theorem complexify_ofReal (Φ : smoothMaps X ℝ →ₗ[ℝ] ℂ) (f : smoothMaps X ℝ) :
    complexify Φ (postcomp Complex.ofRealCLM f) = Φ f := by
  have h1 : postcomp Complex.reCLM (postcomp Complex.ofRealCLM f) = f :=
    Subtype.ext <| funext fun x => Complex.ofReal_re (f.1 x)
  have h2 : postcomp Complex.imCLM (postcomp Complex.ofRealCLM f) = 0 :=
    Subtype.ext <| funext fun x => Complex.ofReal_im (f.1 x)
  rw [complexify_apply, h1, h2, map_zero, mul_zero, add_zero]

/-- The extension commutes with complex scalars. -/
theorem complexify_const_mul (Φ : smoothMaps X ℝ →ₗ[ℝ] ℂ) (z : ℂ) (f g : smoothMaps X ℂ)
    (h : ∀ x, g.1 x = z * f.1 x) : complexify Φ g = z * complexify Φ f := by
  have h1 : postcomp Complex.reCLM g =
      z.re • postcomp Complex.reCLM f - z.im • postcomp Complex.imCLM f :=
    Subtype.ext <| funext fun x => by
      show (g.1 x).re = z.re * (f.1 x).re - z.im * (f.1 x).im
      rw [h, Complex.mul_re]
  have h2 : postcomp Complex.imCLM g =
      z.re • postcomp Complex.imCLM f + z.im • postcomp Complex.reCLM f :=
    Subtype.ext <| funext fun x => by
      show (g.1 x).im = z.re * (f.1 x).im + z.im * (f.1 x).re
      rw [h, Complex.mul_im]
  simp only [complexify_apply, h1, h2, map_add, map_sub, map_smul, Complex.real_smul]
  apply Complex.ext <;> simp <;> ring

variable {ι : Type*} [Fintype ι]

/-- The plane wave of frequency `μ` in an affine chart. -/
def wave (T : X ≃L[ℝ] (ι → ℝ)) (b : ι → ℝ) (μ : ι → ℤ) : smoothMaps X ℂ :=
  ⟨fun x => character μ (T x + b),
    show ContDiff ℝ ∞ fun x => character μ (T x + b) from
      (contDiff_character μ).comp (T.contDiff.add contDiff_const)⟩

/-- A function localised by a cut-off, read in an affine chart. -/
def localise (T : X ≃L[ℝ] (ι → ℝ)) (b : ι → ℝ) (χ : X → ℝ) (f : X → ℂ) (y : ι → ℝ) : ℂ :=
  χ (T.symm (y - b)) • f (T.symm (y - b))

/-- The coefficient of the plane wave of frequency `μ` in the localised function. -/
def waveCoeff (T : X ≃L[ℝ] (ι → ℝ)) (b : ι → ℝ) (χ : X → ℝ) (f : X → ℂ) (μ : ι → ℤ) : ℂ :=
  coeff (periodize (localise T b χ f)) μ

/-- A cut-off with chart: near `L` it is one, its support is compact, lies in `U` and is sent
into the open cube. -/
structure IsWindow (T : X ≃L[ℝ] (ι → ℝ)) (b : ι → ℝ) (χ : X → ℝ) (L U : Set X) : Prop where
  contDiff : ContDiff ℝ ∞ χ
  hasCompactSupport : HasCompactSupport χ
  tsupport_subset : tsupport χ ⊆ U
  mapsTo : ∀ x ∈ tsupport χ, T x + b ∈ openCube ι
  eventually_eq_one : ∀ᶠ x in 𝓝ˢ L, χ x = 1

omit [Fintype ι] in
/-- **Windows exist.** -/
theorem exists_window [FiniteDimensional ℝ X] {L U : Set X} (hL : IsCompact L) (hU : IsOpen U)
    (hLU : L ⊆ U) :
    ∃ (T : X ≃L[ℝ] (Fin (Module.finrank ℝ X) → ℝ)) (b : Fin (Module.finrank ℝ X) → ℝ)
      (χ : X → ℝ), IsWindow T b χ L U := by
  obtain ⟨χ, hχ, hc, hsub, h1, -⟩ :=
    MicrolocalSheaf.exists_cutoff_eq_one_nhdsSet hL hU hLU
  let T0 : X ≃L[ℝ] (Fin (Module.finrank ℝ X) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨R, hR, hb⟩ := (hc.image T0.continuous).isBounded.exists_pos_norm_le
  let u : ℝˣ := Units.mk0 (1 / (4 * R)) (by positivity)
  refine ⟨T0.trans (ContinuousLinearEquiv.smulLeft u), fun _ => 1 / 2, χ, hχ, hc, hsub,
    fun x hx j _ => ?_, h1⟩
  have hj : |T0 x j| ≤ R := (norm_le_pi_norm (T0 x) j).trans (hb _ ⟨x, hx, rfl⟩)
  have hlt : |1 / (4 * R) * T0 x j| < 1 / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * R))]
    calc 1 / (4 * R) * |T0 x j| ≤ 1 / (4 * R) * R :=
          mul_le_mul_of_nonneg_left hj (by positivity)
      _ < 1 / 2 := by field_simp; linarith
  have he : (T0.trans (ContinuousLinearEquiv.smulLeft u) x + fun _ => (1 : ℝ) / 2 :
      Fin (Module.finrank ℝ X) → ℝ) j = 1 / (4 * R) * T0 x j + 1 / 2 := rfl
  rw [he]
  constructor <;> linarith [abs_lt.1 hlt]

variable {T : X ≃L[ℝ] (ι → ℝ)} {b : ι → ℝ} {χ : X → ℝ} {L U : Set X}

/-- The derivatives of a plane wave grow like powers of its frequency. -/
theorem norm_iteratedFDeriv_wave_le (μ : ι → ℤ) (i : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ i (wave T b μ).1 x‖ ≤
      (2 * Real.pi * weight μ) ^ i * ‖(T : X →L[ℝ] (ι → ℝ))‖ ^ i := by
  have he : (wave T b μ).1 = (fun y => character μ y • (1 : ℂ)) ∘ (fun y => y + b) ∘
      (T : X →L[ℝ] (ι → ℝ)) := funext fun y => by simp [wave]
  have hd : ContDiff ℝ ∞ fun y : ι → ℝ => character μ (y + b) • (1 : ℂ) :=
    ((contDiff_character μ).comp (contDiff_id.add contDiff_const)).smul contDiff_const
  rw [he, show ((fun y => character μ y • (1 : ℂ)) ∘ (fun y => y + b) ∘
      (T : X →L[ℝ] (ι → ℝ))) = (fun y => character μ (y + b) • (1 : ℂ)) ∘
        (T : X →L[ℝ] (ι → ℝ)) from rfl,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hd _ (WithTop.coe_le_coe.2 le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_fin]
  gcongr
  rw [iteratedFDeriv_comp_add_right (f := fun y => character μ y • (1 : ℂ))]
  simpa using norm_iteratedFDeriv_character_smul_le i μ (1 : ℂ) (T x + b)

/-- The localisation is smooth. -/
theorem IsWindow.contDiff_localise (hw : IsWindow T b χ L U) {f : X → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (localise T b χ f) :=
  (hw.contDiff.smul hf).comp (T.symm.contDiff.comp (contDiff_id.sub contDiff_const))

omit [Fintype ι] in
/-- The localisation is supported in the open cube. -/
theorem IsWindow.tsupport_localise (hw : IsWindow T b χ L U) (f : X → ℂ) :
    tsupport (localise T b χ f) ⊆ openCube ι := by
  refine subset_trans (closure_minimal (fun y hy => ?_)
    ((isClosed_tsupport χ).preimage (T.symm.continuous.comp (continuous_sub_right b))))
    fun y hy => by
      have h := hw.mapsTo _ hy
      simpa using h
  by_contra hy'
  exact hy (by
    show χ (T.symm (y - b)) • f (T.symm (y - b)) = 0
    rw [show χ (T.symm (y - b)) = 0 from image_eq_zero_of_notMem_tsupport hy', zero_smul])

/-- The coefficients are additive. -/
theorem IsWindow.waveCoeff_add (hw : IsWindow T b χ L U) {f g : X → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (μ : ι → ℤ) :
    waveCoeff T b χ (f + g) μ = waveCoeff T b χ f μ + waveCoeff T b χ g μ := by
  have hi : ∀ {f : X → ℂ}, ContDiff ℝ ∞ f →
      MeasureTheory.IntegrableOn (periodize (localise T b χ f)) (unitCube ι) := fun hf =>
    integrableOn_unitCube
      (contDiff_periodize (hw.tsupport_localise _) (hw.contDiff_localise hf)).continuous
  have he : periodize (localise T b χ (f + g)) =
      periodize (localise T b χ f) + periodize (localise T b χ g) :=
    funext fun _ => smul_add _ _ _
  rw [waveCoeff, he, coeff_add (hi hf) (hi hg)]
  rfl

omit [Fintype ι] in
/-- The localisation commutes with complex scalars. -/
theorem localise_const_mul (z : ℂ) (f : X → ℂ) :
    localise T b χ (fun x => z * f x) = z • localise T b χ f :=
  funext fun _ => (mul_smul_comm _ _ _).symm

/-- The coefficients commute with complex scalars. -/
theorem waveCoeff_const_mul (z : ℂ) (f : X → ℂ) (μ : ι → ℤ) :
    waveCoeff T b χ (fun x => z * f x) μ = z * waveCoeff T b χ f μ := by
  rw [waveCoeff, localise_const_mul,
    show periodize (z • localise T b χ f) = z • periodize (localise T b χ f) from rfl,
    coeff_const_smul]
  rfl

/-- **The coefficients decay as fast as the jets on the window allow.** -/
theorem IsWindow.exists_weight_pow_mul_norm_waveCoeff_le (hw : IsWindow T b χ L U) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℂ, ContDiff ℝ ∞ f → ∀ c : ℝ, 0 ≤ c →
      (∀ i ≤ r, ∀ x ∈ tsupport χ, ‖iteratedFDeriv ℝ i f x‖ ≤ c) →
        ∀ μ, weight μ ^ r * ‖waveCoeff T b χ f μ‖ ≤ C * c := by
  obtain ⟨A, hA, hcut⟩ := exists_cutoff_jet_bound (V := ℂ) hw.contDiff hw.hasCompactSupport r
  obtain ⟨C, hC, hcoef⟩ := FourierJet.exists_weight_pow_mul_norm_coeff_le (ι := ι) (V := ℂ) r
  set t : ℝ := max 1 ‖(T.symm : (ι → ℝ) →L[ℝ] X)‖
  refine ⟨C * (A * t ^ r), mul_nonneg hC (by positivity), fun f hf c hc hb μ => ?_⟩
  refine (hcoef _ (isPeriodic_periodize _)
    (contDiff_periodize (hw.tsupport_localise f) (hw.contDiff_localise hf)) (A * t ^ r * c)
    (by positivity) (fun i hi x => ?_) μ).trans_eq (by ring)
  obtain ⟨y, hy⟩ :=
    FourierJet.exists_norm_iteratedFDeriv_periodize_le (hw.tsupport_localise f) i x
  refine hy.trans ?_
  have hd : ContDiff ℝ ∞ fun z => χ z • f z := hw.contDiff.smul hf
  rw [show localise T b χ f = fun y => ((fun z => χ z • f z) ∘ (T.symm : (ι → ℝ) →L[ℝ] X)) (y - b)
      from rfl, iteratedFDeriv_comp_sub,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hd _ (WithTop.coe_le_coe.2 le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_fin, mul_right_comm A]
  gcongr
  · exact hcut f hf c hc hb i hi _
  · exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) i).trans
      (pow_le_pow_right₀ (le_max_left _ _) hi)

open scoped Classical in
/-- **A form of finite order on `L` is computed by the plane waves.** -/
theorem IsWindow.hasSum_waveCoeff (hw : IsWindow T b χ L U) {N : ℕ} {K : ℝ}
    {Φ : smoothMaps X ℝ →ₗ[ℝ] ℂ}
    (hbd : ∀ g c, 0 ≤ c → (∀ i ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ i g.1 x‖ ≤ c) → ‖Φ g‖ ≤ K * c)
    (f : smoothMaps X ℂ) :
    HasSum (fun μ => waveCoeff T b χ f.1 μ * complexify Φ (wave T b μ)) (complexify Φ f) := by
  -- the extended form is bounded too
  have hbdC : ∀ (g : smoothMaps X ℂ) c, 0 ≤ c →
      (∀ i ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ i g.1 x‖ ≤ c) → ‖complexify Φ g‖ ≤ 2 * K * c := by
    intro g c hc hb
    have hpart : ∀ A : ℂ →L[ℝ] ℝ, ‖A‖ ≤ 1 → ‖Φ (postcomp A g)‖ ≤ K * c := fun A hA =>
      hbd _ c hc fun i hi x hx => by
        show ‖iteratedFDeriv ℝ i (A ∘ g.1) x‖ ≤ c
        refine (A.norm_iteratedFDeriv_comp_left (show ContDiff ℝ ∞ g.1 from g.2).contDiffAt
          (WithTop.coe_le_coe.2 le_top)).trans ?_
        exact (mul_le_of_le_one_left (norm_nonneg _) hA).trans (hb i hi x hx)
    rw [complexify_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    linarith [hpart _ (le_of_eq Complex.reCLM_norm), hpart _ (le_of_eq Complex.imCLM_norm)]
  let ψ : X → ι → ℝ := fun x => T x + b
  have hψ : ContDiff ℝ ∞ ψ := T.contDiff.add contDiff_const
  let Ψ : ((ι → ℝ) → ℂ) → ℂ := fun g =>
    if h : ContDiff ℝ ∞ g then complexify Φ ⟨g ∘ ψ, h.comp hψ⟩ else 0
  set t : ℝ := max 1 ‖(T : X →L[ℝ] (ι → ℝ))‖
  let P := periodize (localise T b χ f.1)
  have hP : ContDiff ℝ ∞ P :=
    contDiff_periodize (hw.tsupport_localise _) (hw.contDiff_localise f.2)
  have hsum := FourierJet.hasSum_apply_character (Φ := Ψ) (N := N) (K := 2 * K * t ^ N)
    (fun g g' hg hg' => by
      have hs : ContDiff ℝ ∞ (g + g') := hg.add hg'
      simp only [Ψ, dif_pos hg, dif_pos hg', dif_pos hs]
      exact map_add (complexify Φ) ⟨g ∘ ψ, hg.comp hψ⟩ ⟨g' ∘ ψ, hg'.comp hψ⟩)
    (fun g hg c hc hb => by
      simp only [Ψ, dif_pos hg]
      refine (hbdC _ (t ^ N * c) (by positivity) fun i hi x _ => ?_).trans_eq (by ring)
      show ‖iteratedFDeriv ℝ i ((fun y => g (y + b)) ∘ (T : X →L[ℝ] (ι → ℝ))) x‖ ≤ _
      rw [ContinuousLinearMap.iteratedFDeriv_comp_right _
        (show ContDiff ℝ ∞ fun y => g (y + b) from hg.comp (contDiff_id.add contDiff_const))
        _ (WithTop.coe_le_coe.2 le_top)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_fin, iteratedFDeriv_comp_add_right, mul_comm]
      refine mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) i).trans
        (pow_le_pow_right₀ (le_max_left _ _) hi)) (hb i hi _) (norm_nonneg _) (by positivity))
    (isPeriodic_periodize _) hP
  have hΨP : Ψ P = complexify Φ f := by
    simp only [Ψ, dif_pos hP]
    refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
    rw [← map_sub]
    refine (hbdC _ 0 le_rfl fun i _ x hx => ?_).trans_eq (mul_zero _)
    have hone : ∀ᶠ z in 𝓝 x, χ z = 1 := hw.eventually_eq_one.filter_mono (nhds_le_nhdsSet hx)
    have hxs : x ∈ tsupport χ := subset_tsupport _ (by
      rw [Function.mem_support, hone.self_of_nhds]; exact one_ne_zero)
    have hin : ∀ᶠ z in 𝓝 x, ψ z ∈ openCube ι :=
      hψ.continuous.continuousAt.eventually
        ((isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).mem_nhds (hw.mapsTo x hxs))
    have he : (fun z => P (ψ z) - f.1 z) =ᶠ[𝓝 x] fun _ => 0 :=
      (hone.and hin).mono fun z hz => by
        show periodize (localise T b χ f.1) (ψ z) - f.1 z = 0
        rw [periodize_of_mem_openCube _ hz.2]
        simp [localise, ψ, hz.1]
    show ‖iteratedFDeriv ℝ i (fun z => P (ψ z) - f.1 z) x‖ ≤ 0
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
  rw [hΨP] at hsum
  refine hsum.congr_fun fun μ => ?_
  have hs : ContDiff ℝ ∞ fun y => character μ y • coeff P μ :=
    (contDiff_character μ).smul contDiff_const
  show waveCoeff T b χ f.1 μ * complexify Φ (wave T b μ) = Ψ fun y => character μ y • coeff P μ
  simp only [Ψ, dif_pos hs]
  exact (complexify_const_mul Φ _ (wave T b μ) _ fun x => mul_comm _ _).symm

end JetWave
