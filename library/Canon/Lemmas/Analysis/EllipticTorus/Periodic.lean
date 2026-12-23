/-
Fourier coefficients of functions on `ι → ℝ` over the unit cube.
-/
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral

/-!
# Periodic functions and their coefficients

The coefficient of index `n` of `f : (ι → ℝ) → E` is the integral over the unit cube of
`exp (-2 π i n · x) • f x`.  It depends on the values on the cube alone and is the coefficient on
`UnitAddTorus ι` of the function descended from the cube.  For a periodic `f` of class `C¹`
differentiation in the direction `v` multiplies it by `2 π i n · v`.

## Main definitions

* `EllipticTorus.IsPeriodic`, `EllipticTorus.unitCube`, `EllipticTorus.character`,
  `EllipticTorus.coeff`, `EllipticTorus.descend`.

## Main results

* `EllipticTorus.coeff_eq_mFourierCoeff`: the link with Mathlib's coefficients.
* `EllipticTorus.coeff_fderiv_apply`: coefficients of a derivative.
* `EllipticTorus.coeff_character`: coefficients of a trigonometric monomial.
-/

open MeasureTheory Set
open scoped Topology

attribute [local instance] instMeasureSpaceUnitAddCircle
  instIsAddHaarMeasureUnitAddCircleVolume instIsProbabilityMeasureUnitAddCircleVolume

noncomputable section

namespace EllipticTorus

variable {ι : Type*} {E F G : Type*}

/-- Invariance under translations by lattice points. -/
def IsPeriodic (f : (ι → ℝ) → E) : Prop := ∀ x (n : ι → ℤ), f (x + fun i => (n i : ℝ)) = f x

/-- The half-open unit cube. -/
def unitCube (ι : Type*) : Set (ι → ℝ) := univ.pi fun _ => Ioc 0 1

/-- The projection of `ι → ℝ` to the torus. -/
def proj (x : ι → ℝ) : UnitAddTorus ι := fun i => (x i : UnitAddCircle)

/-- The representative in the unit cube of a point of the torus. -/
def cubePoint (q : UnitAddTorus ι) : ι → ℝ := fun i => (AddCircle.equivIoc 1 0 (q i)).1

/-- The function on the torus taking the values of `f` on the unit cube. -/
def descend (f : (ι → ℝ) → E) (q : UnitAddTorus ι) : E := f (cubePoint q)

/-- A pointwise operation on a periodic function keeps periodicity. -/
theorem IsPeriodic.comp {f : (ι → ℝ) → E} (hf : IsPeriodic f) (g : E → F) :
    IsPeriodic fun x => g (f x) := fun x n => congrArg g (hf x n)

/-- A pointwise operation on two periodic functions keeps periodicity. -/
theorem IsPeriodic.comp₂ {f : (ι → ℝ) → E} {g : (ι → ℝ) → F} (hf : IsPeriodic f)
    (hg : IsPeriodic g) (op : E → F → G) : IsPeriodic fun x => op (f x) (g x) := fun x n =>
  congrArg₂ op (hf x n) (hg x n)

/-- A translate of a periodic function is periodic. -/
theorem IsPeriodic.translate {f : (ι → ℝ) → E} (hf : IsPeriodic f) (a : ι → ℝ) :
    IsPeriodic fun x => f (x + a) := fun x n => by
  simpa [add_assoc, add_comm, add_left_comm] using hf (x + a) n

/-- A periodic function takes one value over each point of the torus. -/
theorem IsPeriodic.eq_of_proj_eq {f : (ι → ℝ) → E} (hf : IsPeriodic f) {x y : ι → ℝ}
    (h : proj x = proj y) : f x = f y := by
  have hk : ∀ i, ∃ k : ℤ, x i = y i + k := fun i => by
    have h2 : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.2 (congrFun h i)
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h2
    exact ⟨k, by rw [zsmul_one] at hk; linarith⟩
  choose k hk using hk
  rw [show x = y + fun i => (k i : ℝ) from funext hk]
  exact hf y k

/-- The cube point projects to the point of the torus. -/
theorem proj_cubePoint (q : UnitAddTorus ι) : proj (cubePoint q) = q :=
  funext fun i => (AddCircle.equivIoc 1 0).symm_apply_apply (q i)

/-- The cube point of the projection of a point of the cube is that point. -/
theorem cubePoint_proj {x : ι → ℝ} (hx : x ∈ unitCube ι) : cubePoint (proj x) = x := by
  funext i
  have hxi : x i ∈ Ioc (0 : ℝ) (0 + 1) := by simpa using hx i (mem_univ i)
  show (AddCircle.equivIoc (1 : ℝ) 0 ((x i : ℝ) : UnitAddCircle) : ℝ) = x i
  rw [AddCircle.equivIoc_coe_of_mem hxi]

/-- On the cube the descended function is the function. -/
theorem descend_proj_of_mem (f : (ι → ℝ) → E) {x : ι → ℝ} (hx : x ∈ unitCube ι) :
    descend f (proj x) = f x := congrArg f (cubePoint_proj hx)

/-- The descent of a periodic function has its value over every point. -/
theorem descend_proj {f : (ι → ℝ) → E} (hf : IsPeriodic f) (x : ι → ℝ) :
    descend f (proj x) = f x := hf.eq_of_proj_eq (proj_cubePoint _)

/-- The projection to the torus is an open quotient map. -/
theorem isOpenQuotientMap_proj : IsOpenQuotientMap (proj : (ι → ℝ) → UnitAddTorus ι) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

/-- The projection is additive. -/
theorem proj_add (x y : ι → ℝ) : proj (x + y) = proj x + proj y :=
  funext fun i => by simp [proj]

/-- The descent of a continuous periodic function is continuous. -/
theorem continuous_descend [TopologicalSpace E] {f : (ι → ℝ) → E} (hf : IsPeriodic f)
    (hc : Continuous f) : Continuous (descend f) := by
  refine isOpenQuotientMap_proj.isQuotientMap.continuous_iff.2 ?_
  rwa [show descend f ∘ proj = f from funext (descend_proj hf)]

variable [Fintype ι]

/-- The cube is measurable. -/
theorem measurableSet_unitCube : MeasurableSet (unitCube ι) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

/-- The cube has measure one. -/
theorem volume_unitCube : volume (unitCube ι) = 1 := by
  simp [unitCube, volume_pi_pi]

omit [Fintype ι] in
/-- The cube lies in the closed cube. -/
theorem unitCube_subset_Icc : unitCube ι ⊆ Icc 0 1 := fun _ hx =>
  ⟨fun i => (hx i (mem_univ i)).1.le, fun i => (hx i (mem_univ i)).2⟩

/-- A continuous function is integrable on the cube. -/
theorem integrableOn_unitCube [NormedAddCommGroup E] {f : (ι → ℝ) → E} (hf : Continuous f) :
    IntegrableOn f (unitCube ι) :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set unitCube_subset_Icc

/-- The integral of a descended function over the torus is the integral over the cube. -/
theorem integral_descend [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (ι → ℝ) → E) :
    ∫ q, descend f q = ∫ x in unitCube ι, f x := by
  rw [UnitAddTorus.integral_preimage (descend f) 0]
  have e : {x : ι → ℝ | ∀ i, x i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} = unitCube ι := by
    ext x; simp [unitCube]
  rw [e]
  exact setIntegral_congr_fun measurableSet_unitCube fun x hx => descend_proj_of_mem f hx

/-- The integral over the cube of a periodic function is invariant under translations. -/
theorem integral_translate [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (ι → ℝ) → E}
    (hf : IsPeriodic f) (a : ι → ℝ) :
    ∫ x in unitCube ι, f (x + a) = ∫ x in unitCube ι, f x := by
  rw [← integral_descend f, ← integral_descend fun x => f (x + a),
    ← integral_add_right_eq_self (descend f) (proj a)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  show f (cubePoint q + a) = descend f (q + proj a)
  rw [← descend_proj hf, proj_add, proj_cubePoint]

/-- The exponential monomial `x ↦ exp (2 π i n · x)`. -/
def character (n : ι → ℤ) (x : ι → ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (x i : ℂ))

/-- The monomials are Mathlib's monomials read on `ι → ℝ`. -/
theorem mFourier_proj (n : ι → ℤ) (x : ι → ℝ) :
    UnitAddTorus.mFourier n (proj x) = character n x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, proj, fourier_coe_apply, character,
    Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => congrArg Complex.exp ?_
  push_cast
  ring

/-- The monomial of the sum of two indices. -/
theorem character_add (n m : ι → ℤ) (x : ι → ℝ) :
    character (n + m) x = character n x * character m x := by
  simp [← mFourier_proj, UnitAddTorus.mFourier_add]

/-- The monomial of index zero is one. -/
@[simp]
theorem character_zero (x : ι → ℝ) : character (0 : ι → ℤ) x = 1 := by simp [character]

/-- The monomials have modulus one. -/
@[simp]
theorem norm_character (n : ι → ℤ) (x : ι → ℝ) : ‖character n x‖ = 1 := by
  simp [character, Complex.norm_exp, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Complex.im_sum]

/-- The monomials are periodic. -/
theorem isPeriodic_character (n : ι → ℤ) : IsPeriodic (character n) := fun x k => by
  rw [← mFourier_proj, ← mFourier_proj]
  congr 1
  funext i
  simp [proj]

/-- The monomials are smooth. -/
theorem contDiff_character (n : ι → ℤ) {k : WithTop ℕ∞} : ContDiff ℝ k (character n) := by
  unfold character
  refine ((contDiff_const.mul (ContDiff.sum fun i _ => ?_))).cexp
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i))

/-- The derivative of a monomial. -/
theorem fderiv_character_apply (n : ι → ℤ) (x v : ι → ℝ) :
    fderiv ℝ (character n) x v =
      2 * Real.pi * Complex.I * (∑ i, (n i : ℂ) * (v i : ℂ)) * character n x := by
  set L : (ι → ℝ) →L[ℝ] ℂ :=
    ∑ i, (n i : ℂ) • Complex.ofRealCLM.comp (ContinuousLinearMap.proj i) with hL
  have hLv : ∀ y, L y = ∑ i, (n i : ℂ) * (y i : ℂ) := fun y => by simp [hL]
  have h : HasFDerivAt (character n)
      (Complex.exp (2 * Real.pi * Complex.I * L x) • ((2 * Real.pi * Complex.I) • L)) x := by
    have := ((L.hasFDerivAt (x := x)).const_mul (2 * Real.pi * Complex.I)).cexp
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp [character, hLv]
  rw [h.fderiv]
  simp only [smul_apply, hLv, smul_eq_mul, character]
  ring

variable [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The coefficient of index `n` over the unit cube. -/
def coeff (f : (ι → ℝ) → E) (n : ι → ℤ) : E := ∫ x in unitCube ι, character (-n) x • f x

/-- The coefficients are those of the descended function. -/
theorem coeff_eq_mFourierCoeff (f : (ι → ℝ) → E) (n : ι → ℤ) :
    coeff f n = UnitAddTorus.mFourierCoeff (descend f) n := by
  rw [coeff, ← integral_descend, UnitAddTorus.mFourierCoeff]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  show character (-n) (cubePoint q) • f (cubePoint q) = _
  rw [← mFourier_proj, proj_cubePoint]
  rfl

/-- Multiplication by a monomial keeps integrability. -/
theorem integrable_character_smul {μ : Measure (ι → ℝ)} {f : (ι → ℝ) → E} (hf : Integrable f μ)
    (n : ι → ℤ) : Integrable (fun x => character n x • f x) μ :=
  (hf.norm).mono'
    (((contDiff_character n (k := 0)).continuous.aestronglyMeasurable).smul hf.1)
    (Filter.Eventually.of_forall fun x => by simp [norm_smul])

/-- The coefficients depend on the values on the cube alone. -/
theorem coeff_congr {f g : (ι → ℝ) → E} (h : f =ᵐ[volume.restrict (unitCube ι)] g) :
    coeff f = coeff g :=
  funext fun _ => integral_congr_ae (h.mono fun x hx => by simp only [hx])

/-- The coefficients of a sum. -/
theorem coeff_add {f g : (ι → ℝ) → E} (hf : IntegrableOn f (unitCube ι))
    (hg : IntegrableOn g (unitCube ι)) : coeff (f + g) = coeff f + coeff g :=
  funext fun n => by
    simp only [coeff, Pi.add_apply, smul_add]
    exact integral_add (integrable_character_smul hf _) (integrable_character_smul hg _)

/-- The coefficients of a difference. -/
theorem coeff_sub {f g : (ι → ℝ) → E} (hf : IntegrableOn f (unitCube ι))
    (hg : IntegrableOn g (unitCube ι)) : coeff (f - g) = coeff f - coeff g :=
  funext fun n => by
    simp only [coeff, Pi.sub_apply, smul_sub]
    exact integral_sub (integrable_character_smul hf _) (integrable_character_smul hg _)

/-- The coefficients of a multiple. -/
theorem coeff_const_smul (c : ℂ) (f : (ι → ℝ) → E) : coeff (c • f) = c • coeff f :=
  funext fun n => by simp only [coeff, Pi.smul_apply, smul_comm _ c, integral_smul]

/-- The coefficients of zero. -/
@[simp]
theorem coeff_zero : coeff (0 : (ι → ℝ) → E) = 0 := funext fun n => by simp [coeff]

/-- The coefficients of a finite sum. -/
theorem coeff_sum {β : Type*} (t : Finset β) {f : β → (ι → ℝ) → E}
    (hf : ∀ b ∈ t, IntegrableOn (f b) (unitCube ι)) :
    coeff (∑ b ∈ t, f b) = ∑ b ∈ t, coeff (f b) :=
  funext fun n => by
    simp only [coeff, Finset.sum_apply, Finset.smul_sum]
    exact integral_finsetSum t fun b hb => integrable_character_smul (hf b hb) _

/-- Multiplication by a monomial shifts the coefficients. -/
theorem coeff_character_smul (m : ι → ℤ) (f : (ι → ℝ) → E) (n : ι → ℤ) :
    coeff (fun x => character m x • f x) n = coeff f (n - m) := by
  simp only [coeff, smul_smul, ← character_add]
  rw [show -n + m = -(n - m) by abel]

/-- A bound on the values bounds the coefficients. -/
theorem norm_coeff_le {f : (ι → ℝ) → E} {M : ℝ} (hM : ∀ x ∈ unitCube ι, ‖f x‖ ≤ M) (n : ι → ℤ) :
    ‖coeff f n‖ ≤ M := by
  refine (norm_setIntegral_le_of_norm_le_const (C := M) ?_ fun x hx => ?_).trans ?_
  · simp [volume_unitCube]
  · simpa [norm_smul] using hM x hx
  · simp [Measure.real, volume_unitCube]

variable [CompleteSpace E]

/-- A continuous linear map commutes with taking coefficients. -/
theorem coeff_clm_comp [CompleteSpace F] (L : E →L[ℂ] F) {f : (ι → ℝ) → E}
    (hf : IntegrableOn f (unitCube ι)) (n : ι → ℤ) :
    coeff (fun x => L (f x)) n = L (coeff f n) := by
  simp only [coeff, ← map_smul]
  exact L.integral_comp_comm (integrable_character_smul hf _)

omit [CompleteSpace E] in
/-- The integral over the cube of a directional derivative of a periodic function vanishes. -/
theorem integral_fderiv_apply_eq_zero {g : (ι → ℝ) → E} (hg : IsPeriodic g)
    (hd : ContDiff ℝ 1 g) (v : ι → ℝ) : ∫ x in unitCube ι, fderiv ℝ g x v = 0 := by
  have hd' : Continuous fun x => fderiv ℝ g x v :=
    (hd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hK : IsCompact ((fun p : ℝ × (ι → ℝ) => p.2 + p.1 • v) ''
      (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ι → ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hd'.continuousOn
  have hline : ∀ (x : ι → ℝ) (t : ℝ), HasDerivAt (fun s : ℝ => g (x + s • v))
      (fderiv ℝ g (x + t • v) v) t := fun x t => by
    have hl : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact ((hd.differentiable one_ne_zero) (x + t • v)).hasFDerivAt.comp_hasDerivAt t hl
  have hF_meas : ∀ᶠ t : ℝ in 𝓝 0, AEStronglyMeasurable (fun x => g (x + t • v))
      (volume.restrict (unitCube ι)) := Filter.Eventually.of_forall fun t =>
    (hd.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hF_int : IntegrableOn (fun x => g (x + (0 : ℝ) • v)) (unitCube ι) :=
    integrableOn_unitCube (hd.continuous.comp (continuous_id.add continuous_const))
  have hF'_meas : AEStronglyMeasurable (fun x => fderiv ℝ g (x + (0 : ℝ) • v) v)
      (volume.restrict (unitCube ι)) :=
    (hd'.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume.restrict (unitCube ι), ∀ t ∈ Ioo (-1 : ℝ) 1,
      ‖fderiv ℝ g (x + t • v) v‖ ≤ M :=
    (ae_restrict_mem measurableSet_unitCube).mono fun x hx t ht =>
      hM _ ⟨(t, x), ⟨Ioo_subset_Icc_self ht, unitCube_subset_Icc hx⟩, rfl⟩
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => M)
    (F' := fun t x => fderiv ℝ g (x + t • v) v) (Ioo_mem_nhds (by norm_num) zero_lt_one)
    hF_meas hF_int hF'_meas hbound (integrableOn_const (by simp [volume_unitCube]))
    (Filter.Eventually.of_forall fun x t _ => hline x t)).2
  have hconst : (fun t : ℝ => ∫ x in unitCube ι, g (x + t • v)) =
      fun _ => ∫ x in unitCube ι, g x := funext fun t => integral_translate hg _
  rw [hconst] at key
  simpa using key.unique (hasDerivAt_const 0 _)

omit [CompleteSpace E] in
/-- The coefficients of a directional derivative of a periodic function. -/
theorem coeff_fderiv_apply {f : (ι → ℝ) → E} (hf : IsPeriodic f) (hd : ContDiff ℝ 1 f)
    (v : ι → ℝ) (n : ι → ℤ) :
    coeff (fun x => fderiv ℝ f x v) n =
      (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (v i : ℂ)) • coeff f n := by
  have hc := contDiff_character (-n) (k := 1)
  have hg : IsPeriodic fun x => character (-n) x • f x :=
    (isPeriodic_character (-n)).comp₂ hf fun a b => a • b
  have h0 := integral_fderiv_apply_eq_zero hg (hc.smul hd) v
  have e : ∀ x, fderiv ℝ (fun x => character (-n) x • f x) x v =
      character (-n) x • fderiv ℝ f x v -
        (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (v i : ℂ)) • (character (-n) x • f x) := by
    intro x
    rw [fderiv_fun_smul (hc.differentiable one_ne_zero x) (hd.differentiable one_ne_zero x)]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, fderiv_character_apply, Pi.neg_apply, Int.cast_neg,
      neg_mul, Finset.sum_neg_distrib, mul_neg, neg_smul, smul_smul]
    abel
  simp only [e] at h0
  have i1 : Integrable (fun x => character (-n) x • fderiv ℝ f x v)
      (volume.restrict (unitCube ι)) := integrable_character_smul (integrableOn_unitCube
    ((hd.continuous_fderiv one_ne_zero).clm_apply continuous_const)) _
  have i2 : Integrable (fun x => (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (v i : ℂ)) •
      (character (-n) x • f x)) (volume.restrict (unitCube ι)) :=
    (integrable_character_smul (integrableOn_unitCube hd.continuous) _).smul _
  rw [integral_sub i1 i2, integral_smul, sub_eq_zero] at h0
  exact h0

/-- The coefficients of a constant. -/
theorem coeff_const (v : E) (n : ι → ℤ) :
    coeff (fun _ : ι → ℝ => v) n = if n = 0 then v else 0 := by
  classical
  split_ifs with hn
  · simp [coeff, hn, Measure.real, volume_unitCube]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hn
    have h := coeff_fderiv_apply (f := fun _ : ι → ℝ => v) (fun _ _ => rfl) contDiff_const
      (Pi.single j 1) n
    have hj' : (n j : ℂ) ≠ 0 := Int.cast_ne_zero.2 hj
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply,
      Pi.single_apply] at h
    rw [show (fun _ : ι → ℝ => (0 : E)) = 0 from rfl, coeff_zero, Pi.zero_apply] at h
    simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact (smul_eq_zero.1 h.symm).resolve_left (by simp [hj', Real.pi_ne_zero])

/-- The coefficients of a monomial with a vector coefficient. -/
theorem coeff_character (m : ι → ℤ) (v : E) (n : ι → ℤ) :
    coeff (fun x => character m x • v) n = if n = m then v else 0 := by
  rw [coeff_character_smul m (fun _ => v) n, coeff_const]
  exact if_congr sub_eq_zero rfl rfl

end EllipticTorus
