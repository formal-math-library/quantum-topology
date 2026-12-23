/-
The potential and its derivative as operators on `L⁴`.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.Potential
import Canon.Lemmas.Analysis.HolomorphicDisc.WeakLimit
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Potentials of maps in `L⁴`

Convolution with the cut-off Cauchy kernel extends from test functions to maps in `L⁴`.

## Main results

* `HolomorphicDisc.potential`, `HolomorphicDisc.potentialDeriv`: the potential of a map in `L⁴` and
  its derivative in the direction of the real axis.
* `HolomorphicDisc.potential_translate`, `HolomorphicDisc.potentialDeriv_translate`: both commute
  with translations.
* `HolomorphicDisc.ae_eq_fderiv_potential`: a potential solves the Cauchy-Riemann equation wherever
  it is continuously differentiable.
-/

open MeasureTheory Set Filter Metric ContinuousLinearMap Complex
open scoped ENNReal NNReal Topology Convolution ContDiff BoundedContinuousFunction

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace HolomorphicDisc

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The smooth maps of the plane with compact support. -/
def testFunctions : Submodule ℝ (ℂ → W) where
  carrier := {σ | ContDiff ℝ ∞ σ ∧ HasCompactSupport σ}
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' _ _ hf := ⟨contDiff_const.smul hf.1, hf.2.smul_left⟩

variable {W}

theorem memLp_testFunctions (σ : testFunctions W) : MemLp (σ : ℂ → W) 4 volume :=
  σ.2.1.continuous.memLp_of_hasCompactSupport σ.2.2

/-- The class of a test function. -/
def toL4 : testFunctions W →ₗ[ℝ] Lp W 4 (volume : Measure ℂ) where
  toFun σ := (memLp_testFunctions σ).toLp _
  map_add' σ τ := (MemLp.toLp_add (memLp_testFunctions σ) (memLp_testFunctions τ))
  map_smul' c σ := MemLp.toLp_const_smul c (memLp_testFunctions σ)

theorem denseRange_toL4 : DenseRange (toL4 (W := W)) := by
  refine (Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure ℂ)) (F := W) (p := 4)
    (by norm_num)).mono ?_
  rintro f ⟨g, hfg, hgc, hg⟩
  exact ⟨⟨g, hg, hgc⟩, Lp.ext ((memLp_testFunctions ⟨g, hg, hgc⟩).coeFn_toLp.trans hfg.symm)⟩

variable [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]

/-- Finitely many complex coordinates control the norm. -/
theorem exists_coordinates (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] :
    ∃ (n : ℕ) (ℓ : Fin n → W →L[ℂ] ℂ) (M : ℝ≥0), ∀ w, ‖w‖ ≤ M * ∑ i, ‖ℓ i w‖ := by
  have : FiniteDimensional ℂ W := FiniteDimensional.right ℝ ℂ W
  let e := (Module.finBasis ℂ W).equivFunL
  let A : (Fin (Module.finrank ℂ W) → ℂ) →L[ℂ] W := e.symm
  let B : W →L[ℂ] Fin (Module.finrank ℂ W) → ℂ := e
  refine ⟨_, fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).comp B, ‖A‖₊,
    fun w => ?_⟩
  have h := A.le_opNorm (e w)
  rw [show A (e w) = w from e.symm_apply_apply w] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)).2 fun i => ?_
  exact Finset.single_le_sum (f := fun i => ‖e w i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)

/-- Coordinates of potentials. -/
theorem clm_convolution {σ : ℂ → W} (hσ : Continuous σ) (hc : HasCompactSupport σ)
    (ℓ : W →L[ℂ] ℂ) (z : ℂ) : ℓ ((kernel ⋆[lsmul ℝ ℂ, volume] σ) z) =
      (kernel ⋆[lsmul ℝ ℂ, volume] fun ζ => ℓ (σ ζ)) z := by
  have h : Integrable fun ζ => kernel ζ • σ (z - ζ) :=
    integrable_kernel.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (hσ.comp (continuous_const.sub continuous_id)) (hc.comp_homeomorph (Homeomorph.subLeft z))
  rw [convolution_def, convolution_def]
  exact (ℓ.integral_comp_comm h).symm.trans (integral_congr_ae (ae_of_all _ fun ζ => by simp))

/-- Coordinates of the derivatives of potentials. -/
theorem clm_fderiv_convolution {σ : ℂ → W} (hσ : ContDiff ℝ ∞ σ) (hc : HasCompactSupport σ)
    (ℓ : W →L[ℂ] ℂ) (z v : ℂ) : ℓ (fderiv ℝ (kernel ⋆[lsmul ℝ ℂ, volume] σ) z v) =
      fderiv ℝ (kernel ⋆[lsmul ℝ ℂ, volume] fun ζ => ℓ (σ ζ)) z v := by
  have h := (ℓ.restrictScalars ℝ).hasFDerivAt.comp z
    ((contDiff_convolution hσ hc).1.differentiable (by simp) z).hasFDerivAt
  rw [← show (fun z => ℓ ((kernel ⋆[lsmul ℝ ℂ, volume] σ) z)) =
    (kernel ⋆[lsmul ℝ ℂ, volume] fun ζ => ℓ (σ ζ)) from
      funext fun z => clm_convolution hσ.continuous hc ℓ z]
  exact (DFunLike.congr_fun h.fderiv v).symm

/-- Potentials of test functions and their derivatives are bounded by the norm in `L⁴`. -/
theorem exists_convolution_le (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] :
    ∃ C : ℝ≥0, ∀ σ : ℂ → W, ContDiff ℝ ∞ σ → HasCompactSupport σ →
      (∀ z, ‖(kernel ⋆[lsmul ℝ ℂ, volume] σ) z‖ₑ ≤ C * eLpNorm σ 4 volume) ∧
      eLpNorm (fun z => fderiv ℝ (kernel ⋆[lsmul ℝ ℂ, volume] σ) z 1) 4 volume ≤
        C * eLpNorm σ 4 volume := by
  obtain ⟨n, ℓ, M, hM⟩ := exists_coordinates W
  obtain ⟨C₁, hC₁⟩ := exists_enorm_convolution_le
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_fderiv_convolution_le
  have hMe : ∀ w : W, ‖w‖ₑ ≤ M * ∑ i, ‖ℓ i w‖ₑ := fun w => by
    have h : ‖w‖₊ ≤ M * ∑ i, ‖ℓ i w‖₊ := by
      rw [← NNReal.coe_le_coe]
      push_cast
      exact hM w
    simp only [enorm_eq_nnnorm]
    exact_mod_cast h
  refine ⟨M * ∑ i, (C₁ + C₂) * ‖ℓ i‖₊, fun σ hσ hc => ?_⟩
  have hℓ : ∀ i, eLpNorm (fun z => ℓ i (σ z)) 4 volume ≤ ‖ℓ i‖₊ * eLpNorm σ 4 volume := fun i =>
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (ae_of_all _ fun z => (ℓ i).le_opNNNorm (σ z)) 4
  have hs : ∀ i, ContDiff ℝ ∞ fun z => ℓ i (σ z) := fun i =>
    ((ℓ i).restrictScalars ℝ).contDiff.comp hσ
  have hsc : ∀ i, HasCompactSupport fun z => ℓ i (σ z) := fun i =>
    hc.comp_left (g := ℓ i) (map_zero _)
  have hsum : ∀ C' ≤ C₁ + C₂, (M : ℝ≥0∞) * ∑ i, C' * eLpNorm (fun z => ℓ i (σ z)) 4 volume ≤
      (M * ∑ i, (C₁ + C₂) * ‖ℓ i‖₊ : ℝ≥0) * eLpNorm σ 4 volume := fun C' hC' => by
    push_cast
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_right (Finset.sum_le_sum fun i _ => ?_) _
    rw [mul_assoc]
    exact mul_le_mul' (by exact_mod_cast hC') (hℓ i)
  constructor
  · intro z
    refine (hMe _).trans (le_trans (mul_le_mul_right (Finset.sum_le_sum fun i _ => ?_) _)
      (hsum C₁ le_self_add))
    rw [clm_convolution hσ.continuous hc]
    exact hC₁ _ (hs i) (hsc i) z
  · have hc1 : ∀ i, Continuous fun z =>
        fderiv ℝ (kernel ⋆[lsmul ℝ ℂ, volume] fun ζ => ℓ i (σ ζ)) z 1 := fun i =>
      ((contDiff_convolution (hs i) (hsc i)).1.continuous_fderiv (by simp)).clm_apply
        continuous_const
    refine le_trans ?_ (hsum C₂ le_add_self)
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := M) (g := ∑ i, fun z =>
      ‖fderiv ℝ (kernel ⋆[lsmul ℝ ℂ, volume] fun ζ => ℓ i (σ ζ)) z 1‖)
      (ae_of_all _ fun z => ?_) 4).trans (mul_le_mul_right ((eLpNorm_sum_le
        (fun i _ => (hc1 i).norm.aestronglyMeasurable) (by norm_num)).trans
          (Finset.sum_le_sum fun i _ => ?_)) _)
    · rw [← NNReal.coe_le_coe]
      push_cast
      refine (hM _).trans (mul_le_mul_of_nonneg_left ?_ M.2)
      simp only [clm_fderiv_convolution hσ hc, Finset.sum_apply]
      exact le_abs_self _
    · rw [eLpNorm_norm]
      refine (eLpNorm_mono fun z => ?_).trans (hC₂ _ (hs i) (hsc i))
      simpa using (fderiv ℝ (kernel ⋆[lsmul ℝ ℂ, volume] fun ζ => ℓ i (σ ζ)) z).le_opNorm 1

/-- The potential of a test function with support in the disc of radius two solves the
Cauchy-Riemann equation on the unit disc. -/
theorem fderiv_convolution_add {σ : ℂ → W} (hσ : ContDiff ℝ ∞ σ) (hc : HasCompactSupport σ)
    (hs : σ.support ⊆ closedBall 0 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    fderiv ℝ (kernel ⋆[lsmul ℝ ℂ, volume] σ) z 1 +
      I • fderiv ℝ (kernel ⋆[lsmul ℝ ℂ, volume] σ) z I = σ z := by
  obtain ⟨n, ℓ, M, hM⟩ := exists_coordinates W
  refine sub_eq_zero.1 (norm_le_zero_iff.1 ((hM _).trans_eq (mul_eq_zero_of_right _
    (Finset.sum_eq_zero fun i _ => norm_eq_zero.2 ?_))))
  have h := dbar_convolution (σ := fun z => ℓ i (σ z))
    ((((ℓ i).restrictScalars ℝ).contDiff.comp hσ).of_le (by simp))
    (hc.comp_left (g := ℓ i) (map_zero _)) z
  rw [map_sub, map_add, map_smul, clm_fderiv_convolution hσ hc, clm_fderiv_convolution hσ hc,
    smul_eq_mul, ← CauchyTransform.dbar, h, add_sub_cancel_left, convolution_def]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ζ => ?_)
  by_cases hζ : ζ ∈ ball (0 : ℂ) 4
  · simp [tail_eq_zero hζ]
  · have h0 : σ (z - ζ) = 0 := by_contra fun h' => hζ (by
      have h1 := hs h'
      rw [mem_ball_zero_iff] at hz ⊢
      rw [mem_closedBall_zero_iff] at h1
      linarith [norm_sub_norm_le ζ z, norm_sub_rev ζ z])
    simp [h0]

omit [FiniteDimensional ℝ W] in
theorem convolution_add (σ τ : testFunctions W) :
    (kernel ⋆[lsmul ℝ ℂ, volume] ((σ + τ : testFunctions W) : ℂ → W)) =
      (kernel ⋆[lsmul ℝ ℂ, volume] (σ : ℂ → W)) + (kernel ⋆[lsmul ℝ ℂ, volume] (τ : ℂ → W)) :=
  (σ.2.2.convolutionExists_right _ integrable_kernel.locallyIntegrable
    σ.2.1.continuous).distrib_add (τ.2.2.convolutionExists_right _
      integrable_kernel.locallyIntegrable τ.2.1.continuous)

omit [FiniteDimensional ℝ W] in
theorem convolution_smul (c : ℝ) (σ : testFunctions W) :
    (kernel ⋆[lsmul ℝ ℂ, volume] ((c • σ : testFunctions W) : ℂ → W)) =
      c • (kernel ⋆[lsmul ℝ ℂ, volume] (σ : ℂ → W)) :=
  MeasureTheory.convolution_smul

/-- The potential of a test function. -/
def testPotential : testFunctions W →ₗ[ℝ] ℂ →ᵇ W where
  toFun σ := .ofNormedAddCommGroup (kernel ⋆[lsmul ℝ ℂ, volume] (σ : ℂ → W))
    (contDiff_convolution σ.2.1 σ.2.2).1.continuous _
    ((contDiff_convolution σ.2.1 σ.2.2).1.continuous.bounded_above_of_compact_support
      (contDiff_convolution σ.2.1 σ.2.2).2).choose_spec
  map_add' σ τ := by
    ext z
    exact congrFun (convolution_add σ τ) z
  map_smul' c σ := by
    ext z
    exact congrFun (convolution_smul c σ) z

omit [FiniteDimensional ℝ W] in
theorem memLp_fderiv_convolution (σ : testFunctions W) :
    MemLp (fun z => fderiv ℝ (kernel ⋆[lsmul ℝ ℂ, volume] (σ : ℂ → W)) z 1) 4 volume := by
  have h := contDiff_convolution σ.2.1 σ.2.2
  exact ((h.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    ((h.2.fderiv ℝ).comp_left (g := fun T : ℂ →L[ℝ] W => T 1) rfl)

/-- The derivative of the potential of a test function, in the direction of the real axis. -/
def testPotentialDeriv : testFunctions W →ₗ[ℝ] Lp W 4 (volume : Measure ℂ) where
  toFun σ := (memLp_fderiv_convolution σ).toLp _
  map_add' σ τ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
    rw [convolution_add]
    exact DFunLike.congr_fun (fderiv_add
      ((contDiff_convolution σ.2.1 σ.2.2).1.differentiable (by simp) z)
      ((contDiff_convolution τ.2.1 τ.2.2).1.differentiable (by simp) z)) 1
  map_smul' c σ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
    rw [convolution_smul]
    exact DFunLike.congr_fun (fderiv_const_smul
      ((contDiff_convolution σ.2.1 σ.2.2).1.differentiable (by simp) z) c) 1

/-- **The potential** of a map in `L⁴`. -/
def potential : Lp W 4 (volume : Measure ℂ) →L[ℝ] ℂ →ᵇ W :=
  testPotential.extendOfNorm toL4

/-- The derivative of the potential of a map in `L⁴`, in the direction of the real axis. -/
def potentialDeriv : Lp W 4 (volume : Measure ℂ) →L[ℝ] Lp W 4 (volume : Measure ℂ) :=
  testPotentialDeriv.extendOfNorm toL4

theorem potential_toL4 (σ : testFunctions W) : potential (toL4 σ) = testPotential σ := by
  obtain ⟨C, hC⟩ := exists_convolution_le W
  have h : ∀ τ : testFunctions W, ‖testPotential τ‖ ≤ C * ‖toL4 τ‖ := fun τ => by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => ?_
    have h1 := (hC τ τ.2.1 τ.2.2).1 z
    have h2 := (memLp_testFunctions τ).eLpNorm_ne_top
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top h2) h1
    rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.coe_toReal] at h3
    refine h3.trans_eq ?_
    rw [toL4, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
  show (testPotential (W := W)).extendOfNorm toL4 (toL4 σ) = _
  apply LinearMap.extendOfNorm_eq
  · exact denseRange_toL4
  · exact ⟨C, h⟩

theorem potentialDeriv_toL4 (σ : testFunctions W) :
    potentialDeriv (toL4 σ) = testPotentialDeriv σ := by
  obtain ⟨C, hC⟩ := exists_convolution_le W
  have h : ∀ τ : testFunctions W, ‖testPotentialDeriv τ‖ ≤ C * ‖toL4 τ‖ := fun τ => by
    have h2 := (memLp_testFunctions τ).eLpNorm_ne_top
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top h2)
      (hC τ τ.2.1 τ.2.2).2
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h3
    rw [toL4, testPotentialDeriv, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Lp.norm_toLp, Lp.norm_toLp]
    exact h3
  show (testPotentialDeriv (W := W)).extendOfNorm toL4 (toL4 σ) = _
  apply LinearMap.extendOfNorm_eq
  · exact denseRange_toL4
  · exact ⟨C, h⟩

/-- Translation of a map in `L⁴`. -/
def translate (a : ℂ) : Lp W 4 (volume : Measure ℂ) →ₗᵢ[ℝ] Lp W 4 (volume : Measure ℂ) :=
  Lp.compMeasurePreservingₗᵢ ℝ (· + a) (measurePreserving_add_right volume a)

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] in
theorem coeFn_translate (a : ℂ) (f : Lp W 4 (volume : Measure ℂ)) :
    translate a f =ᵐ[volume] fun z => f (z + a) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume a)

/-- Translation of a test function. -/
def shift (a : ℂ) (σ : testFunctions W) : testFunctions W :=
  ⟨fun z => (σ : ℂ → W) (z + a), σ.2.1.comp (contDiff_id.add contDiff_const),
    σ.2.2.comp_homeomorph (Homeomorph.addRight a)⟩

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] in
theorem translate_toL4 (a : ℂ) (σ : testFunctions W) :
    translate a (toL4 σ) = toL4 (shift a σ) := rfl

omit [FiniteDimensional ℝ W] in
theorem convolution_shift (a : ℂ) (σ : testFunctions W) (z : ℂ) :
    (kernel ⋆[lsmul ℝ ℂ, volume] (shift a σ : ℂ → W)) z =
      (kernel ⋆[lsmul ℝ ℂ, volume] (σ : ℂ → W)) (z + a) := by
  simp only [convolution_def, shift, sub_add_eq_add_sub]

/-- The potential commutes with translations. -/
theorem potential_translate (a : ℂ) (f : Lp W 4 (volume : Measure ℂ)) (z : ℂ) :
    potential (translate a f) z = potential f (z + a) := by
  refine denseRange_toL4.induction_on f (isClosed_eq ?_ ?_) fun σ => ?_
  · exact (continuous_eval_const z).comp
      (potential.continuous.comp (translate a).continuous)
  · exact (continuous_eval_const (z + a)).comp potential.continuous
  · rw [translate_toL4, potential_toL4, potential_toL4]
    exact convolution_shift a σ z

/-- The derivative of the potential commutes with translations. -/
theorem potentialDeriv_translate (a : ℂ) (f : Lp W 4 (volume : Measure ℂ)) :
    potentialDeriv (translate a f) = translate a (potentialDeriv f) := by
  refine denseRange_toL4.induction_on f (isClosed_eq ?_ ?_) fun σ => ?_
  · exact potentialDeriv.continuous.comp (translate a).continuous
  · exact (translate a).continuous.comp potentialDeriv.continuous
  · rw [translate_toL4, potentialDeriv_toL4, potentialDeriv_toL4]
    refine MemLp.toLp_congr (memLp_fderiv_convolution (shift a σ))
      ((memLp_fderiv_convolution σ).comp_measurePreserving (measurePreserving_add_right volume a))
      (ae_of_all _ fun z => ?_)
    rw [show (kernel ⋆[lsmul ℝ ℂ, volume] (shift a σ : ℂ → W)) = fun z =>
      (kernel ⋆[lsmul ℝ ℂ, volume] (σ : ℂ → W)) (z + a) from funext (convolution_shift a σ)]
    exact DFunLike.congr_fun (fderiv_comp_add_right a) 1

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
/-- A map in `L⁴` that vanishes off the unit disc is a limit of test functions with support in the
disc of radius two. -/
theorem exists_tendsto_toL4 {f : Lp W 4 (volume : Measure ℂ)} (hf : ∀ᵐ z, 1 < ‖z‖ → f z = 0) :
    ∃ σ : ℕ → testFunctions W, (∀ n, (σ n : ℂ → W).support ⊆ closedBall 0 2) ∧
      Tendsto (fun n => toL4 (σ n)) atTop (𝓝 f) := by
  set f' : ℂ → W := (closedBall (0 : ℂ) 1).indicator f with hf'
  have he : f' =ᵐ[volume] f := hf.mono fun z hz => by
    by_cases h : z ∈ closedBall (0 : ℂ) 1
    · rw [hf', indicator_of_mem h]
    · rw [hf', indicator_of_notMem h, hz (not_le.1 fun h' => h (mem_closedBall_zero_iff.2 h'))]
  have hm : MemLp f' 4 volume := (memLp_congr_ae he).2 (Lp.memLp f)
  have hs : f'.support ⊆ closedBall 0 1 := support_indicator_subset
  have hc : HasCompactSupport f' :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) hs
  let σ : ℕ → testFunctions W := fun n =>
    ⟨(FloerAnalysis.planeMollifier n).normed volume ⋆[lsmul ℝ ℝ, volume] f',
      (FloerAnalysis.planeMollifier n).hasCompactSupport_normed.contDiff_convolution_left _
        (FloerAnalysis.planeMollifier n).contDiff_normed (hm.locallyIntegrable (by norm_num)),
      (FloerAnalysis.planeMollifier n).hasCompactSupport_normed.convolution _ hc⟩
  refine ⟨σ, fun n => ?_, ?_⟩
  · exact (FloerAnalysis.support_planeMollifier_convolution_subset hs n).trans_eq (by norm_num)
  · rw [show f = hm.toLp f' from Lp.ext (he.symm.trans hm.coeFn_toLp.symm)]
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (σ n : ℂ → W))
      (fun n => memLp_testFunctions (σ n)) f' hm).2
      (FloerAnalysis.LP.tendsto_eLpNorm_normed_convolution_sub
        FloerAnalysis.tendsto_planeMollifier_rOut (by norm_num) (by norm_num) hm)

/-- **The equation**: where the potential of a map `f` in `L⁴` is continuously differentiable, it
solves the Cauchy-Riemann equation with right side `f`. -/
theorem ae_eq_fderiv_potential {f : Lp W 4 (volume : Measure ℂ)} (hf : ∀ᵐ z, 1 < ‖z‖ → f z = 0)
    {U : Set ℂ} (hU : IsOpen U) (hU1 : U ⊆ ball 0 1) (h : ContDiffOn ℝ 1 (potential f) U) :
    ∀ᵐ z, z ∈ U → fderiv ℝ (potential f) z 1 = potentialDeriv f z ∧
      fderiv ℝ (potential f) z 1 + I • fderiv ℝ (potential f) z I = f z := by
  obtain ⟨σ, hσ, hlim⟩ := exists_tendsto_toL4 hf
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  set un : ℕ → ℂ → W := fun n => kernel ⋆[lsmul ℝ ℂ, volume] (σ n : ℂ → W)
  have hun : ∀ n, ContDiff ℝ 1 (un n) := fun n =>
    (contDiff_convolution (σ n).2.1 (σ n).2.2).1.of_le (by simp)
  have hu : TendstoUniformly un (potential f) atTop := by
    have h1 := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
      ((potential.continuous.tendsto f).comp hlim)
    simp only [Function.comp_apply, potential_toL4] at h1
    exact h1
  have hS : Tendsto (fun n => testPotentialDeriv (σ n)) atTop (𝓝 (potentialDeriv f)) := by
    simpa only [Function.comp_def, potentialDeriv_toL4] using
      (potentialDeriv.continuous.tendsto f).comp hlim
  have h1 := ae_fderiv_eq_of_tendsto hU h (v := 1) hun hu (G := fun n => testPotentialDeriv (σ n))
    (fun n => (memLp_fderiv_convolution (σ n)).coeFn_toLp.mono fun z hz _ => hz.symm) hS
  have h2 := ae_fderiv_eq_of_tendsto hU h (v := I) hun hu
    (G := fun n => I • (testPotentialDeriv (σ n) - toL4 (σ n))) (g := I • (potentialDeriv f - f))
    (fun n => ?_) ((hS.sub hlim).const_smul I)
  · filter_upwards [h1, h2, Lp.coeFn_smul I (potentialDeriv f - f),
      Lp.coeFn_sub (potentialDeriv f) f] with z e1 e2 e3 e4 hz
    refine ⟨e1 hz, ?_⟩
    rw [e1 hz, e2 hz, e3, Pi.smul_apply, e4, Pi.sub_apply, smul_smul, I_mul_I, neg_one_smul]
    abel
  · filter_upwards [(memLp_fderiv_convolution (σ n)).coeFn_toLp,
      (memLp_testFunctions (σ n)).coeFn_toLp,
      Lp.coeFn_smul I (testPotentialDeriv (σ n) - toL4 (σ n)),
      Lp.coeFn_sub (testPotentialDeriv (σ n)) (toL4 (σ n))] with z e1 e2 e3 e4 hz
    have h3 := fderiv_convolution_add (σ n).2.1 (σ n).2.2 (hσ n) (hU1 hz)
    have e1' : testPotentialDeriv (σ n) z = fderiv ℝ (un n) z 1 := e1
    have e2' : toL4 (σ n) z = (σ n : ℂ → W) z := e2
    rw [e3, Pi.smul_apply, e4, Pi.sub_apply, e1', e2', ← h3, sub_add_cancel_left, smul_neg,
      smul_smul, I_mul_I, neg_one_smul, neg_neg]

end HolomorphicDisc
