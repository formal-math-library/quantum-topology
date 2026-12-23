/-
The square of the two-torus.
-/
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush
import Canon.Lemmas.Geometry.Manifold.ChainStokes
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk
import Canon.Lemmas.Manifold.TorusFundamentalCycle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The area of the square of the two-torus

The unit square, cut along its diagonal, is a smooth cycle of the torus which represents the
fundamental class and over which a constant multiple of the area form integrates to the constant.

## Main results

* `ChernSimons.CircleTorus.chainBoundary_squareChain`
* `ChernSimons.CircleTorus.chainIntegral_squareChain`
-/

open Set MeasureTheory
open scoped Manifold ContDiff
open Manifold (FlatTorus)

noncomputable section

namespace ChernSimons.CircleTorus

/-- The area form of the plane. -/
def area : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ :=
  AlternatingMap.mkContinuous ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det) 2 fun m => by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp only [Module.Basis.toMatrix_apply, Fin.prod_univ_two, Real.norm_eq_abs]
    have h : ∀ i j, |((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.repr (m j)) i| ≤ ‖m j‖ :=
      fun i j => by simpa using PiLp.norm_apply_le (m j) i
    have hm := mul_le_mul (h 0 0) (h 1 1) (abs_nonneg _) (norm_nonneg _)
    have hn := mul_le_mul (h 0 1) (h 1 0) (abs_nonneg _) (norm_nonneg _)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith

/-- The area form is the determinant. -/
theorem area_apply (m : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    area m = m 0 0 * m 1 1 - m 1 0 * m 0 1 := by
  show (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det m = _
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply]

/-- An affine triangle of the torus. -/
def torusTriangle (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    Manifold.SmoothSimplex (𝓡 2) (FlatTorus 2) 2 :=
  ⟨fun b => FlatTorus.proj (∑ i, b.1 i • p i), Set.univ, fun b => FlatTorus.proj (∑ i, b i • p i),
    isOpen_univ, Set.subset_univ _,
    ((FlatTorus.contMDiff_proj ∞).comp
      (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul contDiff_const).contMDiff).contMDiffOn,
    fun _ => rfl⟩

/-- The square cut along its diagonal, as a smooth chain. -/
def squareChain : Manifold.SmoothSimplex (𝓡 2) (FlatTorus 2) 2 →₀ ℤ :=
  Finsupp.single (torusTriangle ![FlatTorus.pt 0 0, FlatTorus.pt 1 0, FlatTorus.pt 1 1]) 1 -
    Finsupp.single (torusTriangle ![FlatTorus.pt 0 0, FlatTorus.pt 0 1, FlatTorus.pt 1 1]) 1

/-- The square is the singular square. -/
theorem toSingularChain_squareChain :
    Manifold.toSingularChain 2 squareChain = FlatTorus.fundamentalCycle := by
  rw [squareChain, map_sub, Manifold.toSingularChain_single, Manifold.toSingularChain_single]
  rfl

/-- The square is a fundamental cycle. -/
theorem isFundamentalCycle_squareChain :
    Manifold.IsFundamentalCycle (FlatTorus.orientation 2)
      (Manifold.toSingularChain 2 squareChain) := by
  rw [toSingularChain_squareChain]
  exact FlatTorus.isFundamentalCycle_fundamentalCycle

/-- The square has no boundary. -/
theorem chainBoundary_squareChain : Manifold.chainBoundary 1 squareChain = 0 := by
  have h : Function.Injective (Manifold.toSingularChain (I := 𝓡 2) (M := FlatTorus 2) 1) :=
    Finsupp.mapDomain_injective fun σ τ h => Subtype.ext (funext fun x => by
      rw [← σ.toSingular_apply, ← τ.toSingular_apply, h])
  apply h
  rw [← Manifold.singularChainBoundary_toSingularChain, toSingularChain_squareChain, map_zero]
  exact FlatTorus.singularChainBoundary_fundamentalCycle

/-- The integral of a constant multiple of the area over a triangle. -/
theorem integral_torusTriangle (c : ℝ) (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    (torusTriangle p).integral (𝓡 2) (fun x =>
      show TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ from c • area) =
      c * ((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 2 0 - p 0 0) * (p 1 1 - p 0 1)) *
        volume.real (Manifold.affineSimplex 2) := by
  let L : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.proj 0).smulRight (p 1 - p 0) +
      (ContinuousLinearMap.proj 1).smulRight (p 2 - p 0)
  let f : (Fin 2 → ℝ) → FlatTorus 2 := fun x => FlatTorus.proj (p 0 + L x)
  have hf : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) (𝓡 2) ∞ f :=
    (FlatTorus.contMDiff_proj ∞).comp (contDiff_const.add L.contDiff).contMDiff
  have hσ : ∀ x ∈ Manifold.affineSimplex 2, (torusTriangle p).affine (𝓡 2) x = f x := by
    intro x hx
    rw [Manifold.SmoothSimplex.affine_of_mem _ hx]
    show FlatTorus.proj _ = FlatTorus.proj _
    congr 1
    have h2 : (Fin.cons (1 - (x 0 + x 1)) x : Fin 3 → ℝ) 2 = x 1 := rfl
    simp [Fin.sum_univ_three, Manifold.affineSimplex.toStdSimplex, L, Fin.sum_univ_two, h2]
    module
  have hm : MeasurableSet (Manifold.affineSimplex 2) := (AffineSimplex.isClosed 2).measurableSet
  rw [Manifold.SmoothSimplex.integral, setIntegral_congr_fun
    (g := fun _ => c * ((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 2 0 - p 0 0) * (p 1 1 - p 0 1)))
    hm, setIntegral_const, smul_eq_mul, mul_comm]
  intro x hx
  refine ((torusTriangle p).integrand_eq (fun x =>
      show TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ from c • area) isOpen_univ (subset_univ _)
    hf.contMDiffOn hσ hx).trans ?_
  show ((show TangentSpace (𝓡 2) (f x) [⋀^Fin 2]→L[ℝ] ℝ from c • area)
    fun j => mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 2) f x (Pi.single j 1)) = _
  have hd : mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 2) f x = L := by
    have h := mfderiv_comp x
      ((FlatTorus.contMDiff_proj 1 (p 0 + L x)).mdifferentiableAt one_ne_zero)
      (f := fun x => p 0 + L x) ((contDiff_const.add L.contDiff).contMDiff.mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    rw [FlatTorus.mfderiv_proj, mfderiv_eq_fderiv] at h
    refine h.trans ?_
    rw [fderiv_const_add, L.fderiv]
    rfl
  rw [hd]
  have h0 : L (Pi.single 0 1) = p 1 - p 0 := by
    show (Pi.single 0 1 : Fin 2 → ℝ) 0 • (p 1 - p 0) +
      (Pi.single 0 1 : Fin 2 → ℝ) 1 • (p 2 - p 0) = _
    simp
  have h1 : L (Pi.single 1 1) = p 2 - p 0 := by
    show (Pi.single 1 1 : Fin 2 → ℝ) 0 • (p 1 - p 0) +
      (Pi.single 1 1 : Fin 2 → ℝ) 1 • (p 2 - p 0) = _
    simp
  show c * area _ = _
  erw [area_apply]
  erw [h0, h1]
  rfl

/-- The affine triangle has area one half. -/
theorem volume_affineSimplex_two : volume.real (Manifold.affineSimplex 2) = 1 / 2 := by
  have hm : MeasurableSet (Manifold.affineSimplex 2) := (AffineSimplex.isClosed 2).measurableSet
  let S : Set (ℝ × ℝ) := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm ⁻¹' Manifold.affineSimplex 2
  have hS : MeasurableSet S := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurable hm
  have hv : volume (Manifold.affineSimplex 2) = volume S :=
    (((volume_preserving_finTwoArrow ℝ).symm _).measure_preimage hm.nullMeasurableSet).symm
  have hs : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) =
      (Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x)) x := by
    intro x
    have e : Prod.mk x ⁻¹' S = {y | 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1} := by
      ext y
      show (∀ j : Fin 2, 0 ≤ ![x, y] j) ∧ ∑ j, ![x, y] j ≤ 1 ↔ _
      simp [Fin.forall_fin_two, and_assoc]
    rw [e]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx, show {y : ℝ | 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1} = Icc 0 (1 - x) from
        Set.ext fun y => ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩,
          fun h => ⟨hx.1, h.1, by linarith [h.2]⟩⟩, Real.volume_Icc, sub_zero]
    · rw [indicator_of_notMem hx, show {y : ℝ | 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1} = ∅ from
        Set.eq_empty_of_forall_notMem fun y h => hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩,
        measure_empty]
  rw [measureReal_def, hv, Measure.volume_eq_prod, Measure.prod_apply hS]
  simp only [hs]
  have hI : IntegrableOn (fun x : ℝ => (1 : ℝ) - x) (Icc 0 1) :=
    (continuous_const.sub continuous_id).integrableOn_Icc
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal hI
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx =>
        sub_nonneg.2 hx.2)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (by simp) intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id]
  rw [ENNReal.toReal_ofReal] <;> norm_num

/-- The integral of a form with constant coefficient over the square. -/
theorem chainIntegral_squareChain (c : ℝ) :
    Manifold.chainIntegral (𝓡 2) (fun x =>
      show TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ from c • area) squareChain = c := by
  rw [squareChain, map_sub, Manifold.chainIntegral_single, Manifold.chainIntegral_single,
    integral_torusTriangle, integral_torusTriangle, volume_affineSimplex_two]
  simp [FlatTorus.pt]
  ring

end ChernSimons.CircleTorus
