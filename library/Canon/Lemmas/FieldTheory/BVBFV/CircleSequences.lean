/-
Sequences of functions on the circle of the disc, and functionals that read a jet at a point.
-/
import Canon.FieldTheory.BVBFV.AbelianBF
import Mathlib.Topology.UniformSpace.UniformConvergence
import Canon.Lemmas.FieldTheory.BVBFV.DiscModel
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Test sequences on the circle

Functions `s (height)` of the height on the circle tend to zero smoothly when the functions `s`
do so on `[-1, 1]`.  The exponentials `exp (-2 m) exp (m t)` are linearly independent and tend to
zero, so some linear functional is one on all of them and is not continuous.  The jet of a field
at a point is a linear functional.

## Main definitions

* `BVBFV.jetValue P c k v`: the `k`-th derivative of a function field at the centre of a chart.
* `BVBFV.DiscModel.heightField`: the function field `s (height)`.
* `BVBFV.DiscModel.expProfile`, `BVBFV.DiscModel.waveProfile`: the two sequences.

## Main results

* `BVBFV.DiscModel.exists_unbounded_functional`: a discontinuous linear functional.
* `BVBFV.DiscModel.exists_slope_waveField`: a first derivative not small on small waves.
-/

open scoped Manifold ContDiff Topology
open Filter Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- The derivative of order `k` in the directions `v` of a function on the `A`-part, read in the
chart at `c`, at the centre. -/
def jetValue (P : PolarisedManifold n) (c : P.N) (k : ℕ) (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    formsOn P P.aPart 0 →ₗ[ℝ] ℂ where
  toFun α :=
    ((iteratedFDeriv ℝ k (Manifold.formInChartB (𝓡 n) c α.1) (extChartAt (𝓡 n) c c) v ![] : ℝ) : ℂ)
  map_add' α α' := by
    have h : ∀ η : formsOn P P.aPart 0, ContDiffAt ℝ k (Manifold.formInChartB (𝓡 n) c η.1)
        (extChartAt (𝓡 n) c c) := fun η =>
      ((η.2.1 c).contDiffAt ((isOpen_extChartAt_target c).mem_nhds
        (mem_extChartAt_target c))).of_le (by exact_mod_cast le_top)
    have hfun : Manifold.formInChartB (𝓡 n) c (α + α').1 =
        Manifold.formInChartB (𝓡 n) c α.1 + Manifold.formInChartB (𝓡 n) c α'.1 := rfl
    rw [hfun, iteratedFDeriv_add_apply (h α) (h α')]
    exact Complex.ofReal_add _ _
  map_smul' r α := by
    have h : ContDiffAt ℝ k (Manifold.formInChartB (𝓡 n) c α.1) (extChartAt (𝓡 n) c c) :=
      ((α.2.1 c).contDiffAt ((isOpen_extChartAt_target c).mem_nhds
        (mem_extChartAt_target c))).of_le (by exact_mod_cast le_top)
    have hfun : Manifold.formInChartB (𝓡 n) c (r • α).1 =
        r • Manifold.formInChartB (𝓡 n) c α.1 := rfl
    rw [hfun, iteratedFDeriv_const_smul_apply h]
    exact Complex.ofReal_mul _ _

namespace DiscModel

/-- The field given by a function of the height. -/
def heightField (s : ℝ → ℝ) (hs : ContDiff ℝ ∞ s) : formsOn disc disc.aPart 0 :=
  ⟨fun x : disc.N => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) x) (Fin 0)
      (s (height x)),
    (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 (hs.contMDiff.comp contMDiff_height),
    fun y hy => absurd (Set.mem_univ y) hy⟩

/-- The value of the field. -/
theorem heightField_apply (s : ℝ → ℝ) (hs : ContDiff ℝ ∞ s) (x : disc.N) :
    (heightField s hs).1 x ![] = s (height x) := by
  simp [heightField]

/-- The height read in the chart at `c`. -/
def chartHeight (c : disc.N) (z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  height ((extChartAt (𝓡 1) c).symm z)

/-- The height is smooth in every chart. -/
theorem contDiffOn_chartHeight (c : disc.N) :
    ContDiffOn ℝ ∞ (chartHeight c) (extChartAt (𝓡 1) c).target := by
  have h : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun x : disc.N => height x := contMDiff_height
  exact contMDiffOn_iff_contDiffOn.1 (h.comp_contMDiffOn (contMDiffOn_extChartAt_symm c))

/-- A number as a form of degree zero, linearly. -/
def scalarForm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) [⋀^Fin 0]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (EuclideanSpace ℝ (Fin 1)) ℝ
    (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap

/-- The field read in a chart. -/
theorem formInChartB_heightField (s : ℝ → ℝ) (hs : ContDiff ℝ ∞ s) (c : disc.N) :
    Manifold.formInChartB (𝓡 1) c (heightField s hs).1 = scalarForm ∘ s ∘ chartHeight c :=
  Manifold.formInChart_constOfIsEmpty c _

/-- The height lies in `[-1, 1]`. -/
theorem abs_height_le_one (x : Circle) : |height x| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans (Circle.norm_coe x).le

/-- Every number in `[-1, 1]` is a height. -/
theorem exists_height_eq {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : ∃ x, height x = y :=
  ⟨Circle.exp (Real.arcsin y), by rw [height_exp, Real.sin_arcsin hy.1 hy.2]⟩

/-- **Functions of the height tend to zero smoothly** when the functions do so with all
derivatives on `[-1, 1]`. -/
theorem tendstoUniformlyOn_heightField (s : ℕ → ℝ → ℝ) (hs : ∀ j, ContDiff ℝ ∞ (s j))
    (h : ∀ k : ℕ, ∃ C : ℕ → ℝ, Tendsto C atTop (𝓝 0) ∧
      ∀ j, ∀ i ≤ k, ∀ t, |t| ≤ 1 → |iteratedDeriv i (s j) t| ≤ C j) :
    ∀ (c : disc.N) (k : ℕ), ∀ K ⊆ (extChartAt (𝓡 1) c).target, IsCompact K →
      TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k
        (Manifold.formInChartB (𝓡 1) c (heightField (s j) (hs j)).1)) 0 atTop K := by
  intro c k K hKT hK
  obtain ⟨C, hC0, hC⟩ := h k
  have hopen : IsOpen (extChartAt (𝓡 1) c).target := isOpen_extChartAt_target c
  have hbound : ∀ i, ∃ B : ℝ, ∀ u ∈ K, ‖iteratedFDeriv ℝ i (chartHeight c) u‖ ≤ B := fun i =>
    hK.exists_bound_of_continuousOn <| ((((contDiffOn_chartHeight c).continuousOn_iteratedFDerivWithin
      (by exact_mod_cast le_top) hopen.uniqueDiffOn).congr fun u hu =>
        (iteratedFDerivWithin_of_isOpen i hopen hu).symm).mono hKT)
  choose B hB using hbound
  set D : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), |B i|
  have hD : ∀ i, 1 ≤ i → i ≤ k → ∀ u ∈ K, ‖iteratedFDeriv ℝ i (chartHeight c) u‖ ≤ D ^ i := by
    intro i h1 h2 u hu
    have h3 : ‖iteratedFDeriv ℝ i (chartHeight c) u‖ ≤ D :=
      ((hB i u hu).trans (le_abs_self _)).trans ((Finset.single_le_sum (f := fun i => |B i|)
        (fun i _ => abs_nonneg _) (Finset.mem_range.2 (by omega))).trans
          (le_add_of_nonneg_left zero_le_one))
    exact h3.trans (le_self_pow₀ (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => abs_nonneg _)) (by omega))
  have hle : ∀ j, ∀ u ∈ K,
      ‖iteratedFDeriv ℝ k (Manifold.formInChartB (𝓡 1) c (heightField (s j) (hs j)).1) u‖ ≤
        ‖scalarForm‖ * (k.factorial * C j * D ^ k) := by
    intro j u hu
    have hd : ContDiffOn ℝ ∞ (s j ∘ chartHeight c) (extChartAt (𝓡 1) c).target :=
      (hs j).comp_contDiffOn (contDiffOn_chartHeight c)
    rw [formInChartB_heightField, ContinuousLinearMap.iteratedFDeriv_comp_left _
      (hd.contDiffAt (hopen.mem_nhds (hKT hu))) (by exact_mod_cast le_top)]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← iteratedFDerivWithin_of_isOpen k hopen (hKT hu)]
    refine norm_iteratedFDerivWithin_comp_le ((hs j).contDiffOn) (contDiffOn_chartHeight c)
      (by exact_mod_cast le_top) uniqueDiffOn_univ hopen.uniqueDiffOn (Set.mapsTo_univ _ _)
      (hKT hu) (fun i hi => ?_) (fun i h1 h2 => ?_)
    · rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact hC j i hi _ (abs_height_le_one _)
    · rw [iteratedFDerivWithin_of_isOpen i hopen (hKT hu)]
      exact hD i h1 h2 u hu
  have hlim : Tendsto (fun j => ‖scalarForm‖ * (k.factorial * C j * D ^ k)) atTop (𝓝 0) := by
    simpa using ((hC0.const_mul (k.factorial : ℝ)).mul_const (D ^ k)).const_mul ‖scalarForm‖
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with j hj u hu
  rw [Pi.zero_apply, dist_zero_left]
  exact (hle j u hu).trans_lt hj

/-- The exponential `exp (-2 m) exp (m t)`, `m = j + 1`. -/
def expProfile (j : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-2 * (j + 1 : ℝ)) * Real.exp ((j + 1 : ℝ) * t)

/-- It is smooth. -/
theorem contDiff_expProfile (j : ℕ) : ContDiff ℝ ∞ (expProfile j) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- The field of the exponential. -/
def expField (j : ℕ) : formsOn disc disc.aPart 0 :=
  heightField (expProfile j) (contDiff_expProfile j)

/-- The exponentials tend to zero smoothly. -/
theorem tendstoUniformlyOn_expField :
    ∀ (c : disc.N) (k : ℕ), ∀ K ⊆ (extChartAt (𝓡 1) c).target, IsCompact K →
      TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k
        (Manifold.formInChartB (𝓡 1) c (expField j).1)) 0 atTop K := by
  refine tendstoUniformlyOn_heightField expProfile contDiff_expProfile fun k =>
    ⟨fun j => (j + 1 : ℝ) ^ k * Real.exp (-(j + 1 : ℝ)), ?_, fun j i hi t ht => ?_⟩
  · exact (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  · have hm : (1 : ℝ) ≤ j + 1 := by simp
    have hd : iteratedDeriv i (expProfile j) t =
        Real.exp (-2 * (j + 1 : ℝ)) * ((j + 1 : ℝ) ^ i * Real.exp ((j + 1 : ℝ) * t)) := by
      show iteratedDeriv i (fun t => Real.exp (-2 * (j + 1 : ℝ)) * Real.exp ((j + 1 : ℝ) * t)) t = _
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
    rw [hd, abs_of_nonneg (by positivity)]
    calc Real.exp (-2 * (j + 1 : ℝ)) * ((j + 1 : ℝ) ^ i * Real.exp ((j + 1 : ℝ) * t))
        = (j + 1 : ℝ) ^ i * Real.exp (-2 * (j + 1 : ℝ) + (j + 1 : ℝ) * t) := by
          rw [Real.exp_add]; ring
      _ ≤ (j + 1 : ℝ) ^ k * Real.exp (-(j + 1 : ℝ)) := by
          have := abs_le.1 ht
          refine mul_le_mul (pow_le_pow_right₀ hm hi) (Real.exp_le_exp.2 (by nlinarith))
            (Real.exp_nonneg _) (by positivity)

/-- The exponentials are linearly independent. -/
theorem linearIndependent_expField : LinearIndependent ℝ expField := by
  rw [linearIndependent_iff']
  intro S a ha j hj
  let p : Polynomial ℝ := ∑ i ∈ S, Polynomial.monomial (i + 1) (a i * Real.exp (-2 * (i + 1 : ℝ)))
  have hp : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p (Set.Infinite.mono ?_
      ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image Real.exp_injective.injOn))
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx⟩ := exists_height_eq hy
    let ev : formsOn disc disc.aPart 0 →ₗ[ℝ] ℝ :=
      { toFun := fun η => η.1 x ![], map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have h := congrArg ev ha
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h
    have hev : ∀ i, ev (expField i) = expProfile i y := fun i =>
      (heightField_apply _ (contDiff_expProfile i) x).trans (congrArg _ hx)
    simp only [hev] at h
    show p.eval (Real.exp y) = 0
    refine Eq.trans ?_ h
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial, expProfile]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.exp_nat_mul]
    push_cast
    ring
  have hc := congrArg (fun q : Polynomial ℝ => q.coeff (j + 1)) hp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero,
    add_left_inj, Finset.sum_ite_eq', hj, if_true] at hc
  exact (mul_eq_zero.1 hc).resolve_right (Real.exp_ne_zero _)

/-- A linearly independent family has a linear functional that is one on all of it. -/
theorem exists_functional_of_linearIndependent {W : Type*} [AddCommGroup W] [Module ℝ W]
    {w : ℕ → W} (hw : LinearIndependent ℝ w) : ∃ g : W →ₗ[ℝ] ℂ, ∀ j, g (w j) = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend
    ((Module.Basis.span hw).constr ℝ fun _ => (1 : ℂ))
  refine ⟨g, fun j => ?_⟩
  have h := LinearMap.congr_fun hg (Module.Basis.span hw j)
  rwa [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.constr_basis,
    Module.Basis.span_apply] at h

/-- **A linear functional that is not continuous**: one is on all the exponentials. -/
theorem exists_unbounded_functional :
    ∃ g : formsOn disc disc.aPart 0 →ₗ[ℝ] ℂ, ∀ j, g (expField j) = 1 :=
  exists_functional_of_linearIndependent linearIndependent_expField

/-- The wave `sin (m t) / m`, `m = j + 1`. -/
def waveProfile (j : ℕ) (t : ℝ) : ℝ :=
  Real.sin ((j + 1 : ℝ) * t) / (j + 1)

/-- It is smooth. -/
theorem contDiff_waveProfile (j : ℕ) : ContDiff ℝ ∞ (waveProfile j) :=
  (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _

/-- The field of the wave. -/
def waveField (j : ℕ) : formsOn disc disc.aPart 0 :=
  heightField (waveProfile j) (contDiff_waveProfile j)

/-- The waves are small. -/
theorem norm_waveField_le (j : ℕ) (c : disc.N) (z : EuclideanSpace ℝ (Fin 1)) :
    ‖Manifold.formInChartB (𝓡 1) c (waveField j).1 z‖ ≤ ‖scalarForm‖ * (1 / (j + 1)) := by
  rw [waveField, formInChartB_heightField]
  refine (scalarForm.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  show ‖waveProfile j _‖ ≤ _
  rw [waveProfile, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < j + 1)]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

/-- **A first derivative is the same, and not zero, on all waves.** -/
theorem exists_slope_waveField :
    ∃ (c : disc.N) (v : Fin 1 → EuclideanSpace ℝ (Fin 1)),
      ∀ j, jetValue disc c 1 v (waveField j) = 1 := by
  set c : disc.N := (1 : Circle) with hc
  set u₀ := extChartAt (𝓡 1) c c with hu₀
  have hsrc : Circle.exp 0 ∈ (extChartAt (𝓡 1) c).source := by
    rw [Circle.exp_zero]; exact mem_extChartAt_source c
  set γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => extChartAt (𝓡 1) c (Circle.exp t)
  have hγ : DifferentiableAt ℝ γ 0 := by
    have h := (contMDiffAt_extChartAt' (n := ∞) (by rwa [extChartAt_source] at hsrc)).comp (0 : ℝ)
      (contMDiff_circleExp (m := ∞) 0)
    exact (contMDiffAt_iff_contDiffAt.1 h).differentiableAt (by simp)
  have hγ0 : γ 0 = u₀ := by simp only [γ, Circle.exp_zero]; rfl
  have hh : HasFDerivAt (chartHeight c) (fderiv ℝ (chartHeight c) u₀) u₀ :=
    (((contDiffOn_chartHeight c).contDiffAt ((isOpen_extChartAt_target c).mem_nhds
      (mem_extChartAt_target c))).differentiableAt (by simp)).hasFDerivAt
  have hcurve : HasDerivAt (chartHeight c ∘ γ) (fderiv ℝ (chartHeight c) u₀ (deriv γ 0)) 0 := by
    have hh' : HasFDerivAt (chartHeight c) (fderiv ℝ (chartHeight c) u₀) (γ 0) := hγ0.symm ▸ hh
    exact hh'.comp_hasDerivAt 0 hγ.hasDerivAt
  have hsin : (chartHeight c ∘ γ) =ᶠ[𝓝 0] Real.sin := by
    filter_upwards [Circle.exp.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source c).mem_nhds hsrc)] with t ht
    simp only [Function.comp_apply, γ, chartHeight]
    rw [(extChartAt (𝓡 1) c).left_inv ht, height_exp]
  have hone : fderiv ℝ (chartHeight c) u₀ (deriv γ 0) = 1 := by
    simpa using (hcurve.congr_of_eventuallyEq hsin.symm).unique (Real.hasDerivAt_sin 0)
  refine ⟨c, fun _ => deriv γ 0, fun j => ?_⟩
  have hu : chartHeight c u₀ = 0 := by
    rw [chartHeight, hu₀, (extChartAt (𝓡 1) c).left_inv (mem_extChartAt_source c), hc,
      ← Circle.exp_zero, height_exp, Real.sin_zero]
  have hwave : HasDerivAt (waveProfile j) 1 (chartHeight c u₀) := by
    rw [hu]
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (j + 1 : ℝ)).sin.div_const (j + 1 : ℝ)
    simp [(by positivity : (j + 1 : ℝ) ≠ 0)] at h
    exact h
  have hF := scalarForm.hasFDerivAt.comp u₀ (hwave.hasFDerivAt.comp u₀ hh)
  show ((iteratedFDeriv ℝ 1 (Manifold.formInChartB (𝓡 1) c (waveField j).1) u₀
    (fun _ => deriv γ 0) ![] : ℝ) : ℂ) = 1
  rw [iteratedFDeriv_one_apply, waveField, formInChartB_heightField, hF.fderiv]
  simp [scalarForm, hone]

end DiscModel

end BVBFV

end
