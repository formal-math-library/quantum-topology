import Canon.Geometry.Manifold.ChernSimons.Perturbative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Canon.Models.CrossProductRealisation
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.Instances.Matrix

open MeasureTheory Set
open scoped Manifold ContDiff Real

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace ChernSimons.PerturbativeWidening.WilsonLoop

open _root_.ChernSimons

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

theorem tangentCoordChange_eq (x y z : 𝔼) :
    tangentCoordChange (𝓡 3) x y z = ContinuousLinearMap.id ℝ 𝔼 := by
  rw [tangentCoordChange_def, extChartAt_model_space_eq_id, extChartAt_model_space_eq_id]
  simp

def stdOrientation : HQFT.ManifoldOrientation (𝓡 3) 𝔼 where
  sign _ := 1
  eventually_coherent x := Filter.Eventually.of_forall fun y ↦ by
    rw [tangentCoordChange_eq]
    simp

abbrev stdBasis : Module.Basis (Fin 3) ℝ 𝔼 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

def detForm : 𝔼 [⋀^Fin 3]→L[ℝ] ℝ where
  toMultilinearMap := stdBasis.det.toMultilinearMap
  cont := by
    change Continuous fun v ↦ stdBasis.det v
    simp only [Module.Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
    simp only [Module.Basis.toMatrix_apply]
    exact ((stdBasis.coord i).continuous_of_finiteDimensional).comp (continuous_apply j)
  map_eq_zero_of_eq' := stdBasis.det.map_eq_zero_of_eq

theorem detForm_single : (detForm fun i ↦ EuclideanSpace.single i 1) = 1 := by
  have h : (fun i : Fin 3 ↦ (EuclideanSpace.single i 1 : 𝔼)) = ⇑stdBasis := by
    funext i; simp
  change stdBasis.det (fun i ↦ EuclideanSpace.single i 1) = 1
  rw [h, Module.Basis.det_self]

def tangentDet (x : 𝔼) : TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ := detForm

theorem tangentDet_single (x : 𝔼) : (tangentDet x fun i ↦ EuclideanSpace.single i 1) = 1 :=
  detForm_single

def stdVolume : OrientedVolume 𝔼 stdOrientation where
  μ := volume
  ν := tangentDet
  pos x := by
    rw [tangentDet_single]
    simp [stdOrientation]
  map_chart x := by
    have h (y : 𝔼) : (tangentDet y fun i ↦ tangentCoordChange (𝓡 3) x y y
        (EuclideanSpace.single i 1)) = 1 := by
      simp only [tangentCoordChange_eq, ContinuousLinearMap.id_apply]
      exact tangentDet_single y
    simp only [h, abs_one, ENNReal.ofReal_one]
    rw [chartAt_self_eq, extChartAt_model_space_eq_id]
    simp
  continuousOn_chart x := by
    have h (y : 𝔼) : (tangentDet y fun i ↦ tangentCoordChange (𝓡 3) x y y
        (EuclideanSpace.single i 1)) = 1 := by
      simp only [tangentCoordChange_eq, ContinuousLinearMap.id_apply]
      exact tangentDet_single y
    exact (continuousOn_const (c := (1 : ℝ))).congr fun y _ ↦ h _

def circleFun (c : ℝ) (t : ℝ) : 𝔼 :=
  Real.cos (2 * π * t) • EuclideanSpace.single 0 1 + Real.sin (2 * π * t) •
    EuclideanSpace.single 1 1 + c • EuclideanSpace.single 2 1

theorem circleFun_apply (c t : ℝ) :
    circleFun c t 0 = Real.cos (2 * π * t) ∧ circleFun c t 1 = Real.sin (2 * π * t) ∧
      circleFun c t 2 = c := by
  simp [circleFun]

theorem hasDerivAt_circleFun (c t : ℝ) :
    HasDerivAt (circleFun c) ((-Real.sin (2 * π * t) * (2 * π)) • EuclideanSpace.single 0 1 +
      (Real.cos (2 * π * t) * (2 * π)) • EuclideanSpace.single 1 1) t := by
  have hl : HasDerivAt (fun t : ℝ ↦ 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h := (((Real.hasDerivAt_cos _).comp t hl).smul_const (EuclideanSpace.single 0 1 : 𝔼)).add
    (((Real.hasDerivAt_sin _).comp t hl).smul_const (EuclideanSpace.single 1 1 : 𝔼))
  exact (h.add_const (c • EuclideanSpace.single 2 1 : 𝔼)).congr_of_eventuallyEq
    (.of_forall fun _ ↦ rfl)

def circleLoop (c : ℝ) : SmoothLoop 𝔼 where
  toFun := circleFun c
  periodic t := by
    simp only [circleFun, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  contMDiff := by
    rw [contMDiff_iff_contDiff]
    unfold circleFun
    fun_prop

def unlink (r : ℕ) : Link 𝔼 r where
  component i := circleLoop i
  injOn i s hs t ht hst := by
    have h0 := congrArg (· 0) hst
    have h1 := congrArg (· 1) hst
    simp only [circleLoop, (circleFun_apply _ _).1, (circleFun_apply _ _).2.1] at h0 h1
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h0 h1)
    have hk' : s - t = k := by
      have : (2 * π) * (s - t) = 2 * π * k := by rw [← hk]; ring
      exact mul_left_cancel₀ (by positivity) this
    have hlt : (k : ℝ) < 1 := by rw [← hk']; linarith [hs.1, hs.2, ht.1, ht.2]
    have hgt : (-1 : ℝ) < k := by rw [← hk']; linarith [hs.1, hs.2, ht.1, ht.2]
    have : k = 0 := by
      have := Int.cast_lt.1 (hlt.trans_eq Int.cast_one.symm)
      have := Int.cast_lt.1 (hgt.trans_eq' (by simp) : ((-1 : ℤ) : ℝ) < k)
      omega
    rw [this, Int.cast_zero, sub_eq_zero] at hk'
    exact hk'
  mfderiv_ne_zero i t h := by
    rw [mfderiv_eq_fderiv] at h
    change deriv (circleFun i) t = 0 at h
    rw [(hasDerivAt_circleFun _ t).deriv] at h
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    simp at h0 h1
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * t), Real.pi_pos]
  disjoint i j hij := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    have h2 := congrArg (· 2) ht
    simp only [circleLoop, (circleFun_apply _ _).2.2, Nat.cast_inj] at h2
    exact hij (Fin.ext h2.symm)

def unknot : Link 𝔼 1 := unlink 1

def Cross3 : Type := Fin 3 → ℝ

instance : AddCommGroup Cross3 := inferInstanceAs (AddCommGroup (Fin 3 → ℝ))
instance : Module ℝ Cross3 := inferInstanceAs (Module ℝ (Fin 3 → ℝ))
instance : LieRing Cross3 := Cross.lieRing
instance : LieAlgebra ℝ Cross3 :=
  { (inferInstance : Module ℝ Cross3) with
    lie_smul := fun t x y ↦ (crossProduct (R := ℝ) x).map_smul t y }

/-- The matrix realisation `CrossProductRealisation.crossMatrix` of `Cross3`. -/
def crossRep : Cross3 →ₗ⁅ℝ⁆ Matrix (Fin 4) (Fin 4) ℂ where
  toFun u := CrossProductRealisation.crossMatrix u
  map_add' u v := CrossProductRealisation.crossMatrix_add u v
  map_smul' r u := CrossProductRealisation.crossMatrix_smul r u
  map_lie' {u v} := CrossProductRealisation.crossMatrix_cross u v

def crossTrace : GaugeTrace Cross3 (Fin 3) where
  form := -LinearMap.mk₂ ℝ (fun x y : Cross3 ↦ (x : Fin 3 → ℝ) ⬝ᵥ y) add_dotProduct
    smul_dotProduct dotProduct_add dotProduct_smul
  basis := Pi.basisFun ℝ (Fin 3)
  exists_realisation := by
    refine ⟨4, crossRep, ?_, fun x y ↦ CrossProductRealisation.trace_crossMatrix_mul x y⟩
    have h : (fun a ↦ crossRep (Pi.basisFun ℝ (Fin 3) a)) =
        fun a ↦ CrossProductRealisation.crossMatrix (Pi.single a 1) :=
      funext fun a ↦ congrArg CrossProductRealisation.crossMatrix (Pi.basisFun_apply ℝ (Fin 3) a)
    exact h ▸ CrossProductRealisation.linearIndependent_crossMatrix
  isOrthonormal := by
    have h : ∀ a b : Fin 3, (Pi.single a (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single b 1 =
        if a = b then 1 else 0 := fun a b ↦ by simp [Pi.single_apply, eq_comm]
    refine ⟨fun a ↦ Or.inr ?_, fun a b hab ↦ ?_⟩
    · show -((Pi.basisFun ℝ (Fin 3) a : Fin 3 → ℝ) ⬝ᵥ Pi.basisFun ℝ (Fin 3) a) = -1
      rw [Pi.basisFun_apply, h, if_pos rfl]
    · show -((Pi.basisFun ℝ (Fin 3) a : Fin 3 → ℝ) ⬝ᵥ Pi.basisFun ℝ (Fin 3) b) = 0
      rw [Pi.basisFun_apply, Pi.basisFun_apply, h, if_neg hab, neg_zero]

local instance formsMeasurableSpace :
    MeasurableSpace (∀ x : 𝔼, TangentSpace (𝓡 3) x →L[ℝ] (Fin 3 → ℝ)) := ⊤

local instance : MeasurableSingletonClass (∀ x : 𝔼, TangentSpace (𝓡 3) x →L[ℝ] (Fin 3 → ℝ)) :=
  ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩

theorem epsilon_transport_zero {R : Type*} [NormedAddCommGroup R] [NormedSpace ℂ R] :
    (Classical.epsilon fun U : ℝ → R →L[ℂ] R ↦ U 0 = 1 ∧ ∀ t, HasDerivAt U 0 t) 1 = 1 := by
  have hex : ∃ U : ℝ → R →L[ℂ] R, U 0 = 1 ∧ ∀ t, HasDerivAt U 0 t :=
    ⟨fun _ ↦ 1, rfl, fun t ↦ hasDerivAt_const t 1⟩
  obtain ⟨h0, hd⟩ := Classical.epsilon_spec hex
  exact (is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) 1
    0).trans h0

theorem wilsonLine_zero_colour (A : GaugeField (Fin 3) 𝔼) (γ : SmoothLoop 𝔼) (N : ℕ) :
    wilsonLine crossTrace.basis A γ (0 : Cross3 →ₗ⁅ℝ⁆ ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ))) = N := by
  simp only [wilsonLine, LieHom.coe_zero, Pi.zero_apply, smul_zero, Finset.sum_const_zero,
    mul_zero, epsilon_transport_zero, ContinuousLinearMap.toLinearMap_one, LinearMap.trace_one,
    Module.finrank_fin_fun]

theorem wilsonLoopExpectation_unknot_eq_two (k : ℤ) :
    wilsonLoopExpectation crossTrace stdVolume (Measure.dirac 0) k unknot
      (0 : Cross3 →ₗ⁅ℝ⁆ ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))) = 2 := by
  simp only [wilsonLoopExpectation, integral_dirac, wilsonLine_zero_colour]
  rw [mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  norm_num

theorem isEmpty_homeomorph_sphere :
    IsEmpty (𝔼 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine ⟨fun e ↦ ?_⟩
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have : CompactSpace 𝔼 := e.symm.compactSpace
  exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace 𝔼) this

theorem not_irreducible_zero_colour :
    ¬ ∀ W : Submodule ℂ (Fin 2 → ℂ),
      (∀ X : Cross3, ∀ v ∈ W, (0 : Cross3 →ₗ⁅ℝ⁆ ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))) X v ∈ W) →
        W = ⊥ ∨ W = ⊤ := by
  intro h
  have hstab : ∀ X : Cross3, ∀ v ∈ ℂ ∙ (Pi.single 0 1 : Fin 2 → ℂ),
      (0 : Cross3 →ₗ⁅ℝ⁆ ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))) X v ∈
        ℂ ∙ (Pi.single 0 1 : Fin 2 → ℂ) :=
    fun X v _ ↦ by simp
  rcases h _ hstab with hb | ht
  · have hmem : (Pi.single 0 1 : Fin 2 → ℂ) ∈ ℂ ∙ (Pi.single 0 1 : Fin 2 → ℂ) :=
      Submodule.mem_span_singleton_self _
    rw [hb, Submodule.mem_bot] at hmem
    have := congrFun hmem 0
    simp at this
  · have hmem : (Pi.single 1 1 : Fin 2 → ℂ) ∈ ℂ ∙ (Pi.single 0 1 : Fin 2 → ℂ) := by
      rw [ht]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    have := congrFun hc 1
    simp at this

end ChernSimons.PerturbativeWidening.WilsonLoop
