/-
The derivative of a field at a linear zero, read in any chart.
-/
import Canon.Lemmas.EulerStructure.BallChange
import Canon.Lemmas.FloerAnalysis.SpinClass.GradientFlow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Determinant

/-!
# The derivative at a linear zero

Where a field is linear and diagonal in one chart, its coordinates in any other chart of the
smooth structure are differentiable at the zero, and the determinant of the derivative there is
the product of the exponents: the change of chart enters once directly and once inversely.

## Main results

* `FloerAnalysis.SpinClass.IsLinearIn.exists_hasFDerivAt_coordinates`
-/

open scoped Manifold ContDiff Topology
open Set Filter SmoothEulerStructure.BallChange

noncomputable section

namespace FloerAnalysis.SpinClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M]
  {w : ∀ q : M, TangentSpace (𝓡 3) q} {e ψ : OpenPartialHomeomorph M R3} {ε : Fin 3 → ℝ}

/-- **The derivative at a linear zero.** -/
theorem IsLinearIn.exists_hasFDerivAt_coordinates [IsManifold (𝓡 3) ∞ M] (he : IsLinearIn w e ε)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {p : M} (hp : p ∈ e.source) (h0 : e p = 0)
    (hpψ : p ∈ ψ.source) :
    ∃ A : R3 →L[ℝ] R3, HasFDerivAt (coordinates ψ w) A (ψ p) ∧ A.det = ∏ i, ε i := by
  obtain ⟨he0, hlin⟩ := he
  have hmd : ∀ {f : OpenPartialHomeomorph M R3}, f ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M →
      f.MDifferentiable (𝓡 3) (𝓡 3) := fun hf =>
    ⟨(contMDiffOn_of_mem_maximalAtlas hf).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hf).mdifferentiableOn (by simp)⟩
  let D : R3 →L[ℝ] R3 :=
    (Matrix.toEuclideanLin (Matrix.diagonal ε)).toContinuousLinearMap
  have hD : ∀ v : R3, D v = WithLp.toLp 2 fun i => ε i * v i := fun v => by
    ext i
    simp [D, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
  have hDdet : LinearMap.det (D : R3 →ₗ[ℝ] R3) = ∏ i, ε i := by
    show LinearMap.det (Matrix.toEuclideanLin (Matrix.diagonal ε)) = _
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_diagonal]
  -- the two changes of chart
  set χ : R3 → R3 := fun x => ψ (e.symm x)
  set χ' : R3 → R3 := fun x => e (ψ.symm x)
  set U := e.target ∩ e.symm ⁻¹' ψ.source
  set U' := ψ.target ∩ ψ.symm ⁻¹' e.source
  have hU : IsOpen U := e.isOpen_inter_preimage_symm ψ.open_source
  have hU' : IsOpen U' := ψ.isOpen_inter_preimage_symm e.open_source
  have hχ : ContDiffOn ℝ ∞ χ U := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_of_mem_maximalAtlas hψ).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas he0).mono inter_subset_left) fun x hx => hx.2)
  have hχ' : ContDiffOn ℝ ∞ χ' U' := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_of_mem_maximalAtlas he0).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hψ).mono inter_subset_left) fun x hx => hx.2)
  set y := ψ p
  have hy : y ∈ U' := ⟨ψ.map_source hpψ, by
    show ψ.symm (ψ p) ∈ e.source
    rwa [ψ.left_inv hpψ]⟩
  have hy' : χ' y = 0 := by
    show e (ψ.symm (ψ p)) = 0
    rw [ψ.left_inv hpψ, h0]
  have h0U : (0 : R3) ∈ U := by
    refine ⟨h0 ▸ e.map_source hp, ?_⟩
    show e.symm 0 ∈ ψ.source
    rw [← h0, e.left_inv hp]
    exact hpψ
  have hread : ∀ x ∈ U', coordinates ψ w x = fderiv ℝ χ (χ' x) (D (χ' x)) := by
    intro x hx
    have hq : ψ.symm x ∈ e.source := hx.2
    have hqψ : ψ.symm x ∈ ψ.source := ψ.map_target hx.1
    have hs : e.symm (χ' x) = ψ.symm x := e.left_inv hq
    have hc := mfderiv_comp (χ' x) (g := ψ) (f := e.symm)
      ((hmd hψ).mdifferentiableAt (by rwa [hs])) ((hmd he0).mdifferentiableAt_symm (e.map_source hq))
    rw [mfderiv_eq_fderiv] at hc
    rw [show fderiv ℝ χ (χ' x) = _ from hc, hD, ← hlin _ hq]
    have h2 : mfderiv (𝓡 3) (𝓡 3) e.symm (χ' x) (mfderiv (𝓡 3) (𝓡 3) e (ψ.symm x) (w (ψ.symm x))) =
        w (ψ.symm x) := congrArg (fun T => T (w (ψ.symm x))) ((hmd he0).symm_comp_deriv hq)
    show mfderiv (𝓡 3) (𝓡 3) ψ (ψ.symm x) (w (ψ.symm x)) = _
    refine Eq.trans ?_ (congrArg (mfderiv (𝓡 3) (𝓡 3) ψ (e.symm (χ' x))) h2).symm
    exact (congrArg (fun q => mfderiv (𝓡 3) (𝓡 3) ψ q (w (ψ.symm x) : R3)) hs).symm
  have hdχ' : HasFDerivAt χ' (fderiv ℝ χ' y) y :=
    ((hχ'.contDiffAt (hU'.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hdχ : HasFDerivAt χ (fderiv ℝ χ 0) (χ' y) := hy'.symm ▸
    ((hχ.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).hasFDerivAt
  have hA : DifferentiableAt ℝ (fun x => fderiv ℝ χ (χ' x)) y := by
    refine DifferentiableAt.comp y ?_ hdχ'.differentiableAt
    rw [hy']
    exact ((hχ.contDiffAt (hU.mem_nhds h0U)).fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero
  have hinv : (fderiv ℝ χ 0).comp (fderiv ℝ χ' y) = ContinuousLinearMap.id ℝ R3 := by
    refine (hdχ.comp y hdχ').unique ((hasFDerivAt_id y).congr_of_eventuallyEq ?_)
    filter_upwards [hU'.mem_nhds hy] with x hx
    show ψ (e.symm (e (ψ.symm x))) = x
    rw [e.left_inv hx.2, ψ.right_inv hx.1]
  refine ⟨_, (hA.hasFDerivAt.clm_apply (D.hasFDerivAt.comp y hdχ')).congr_of_eventuallyEq
    (eventually_of_mem (hU'.mem_nhds hy) hread), ?_⟩
  show LinearMap.det (_ : R3 →ₗ[ℝ] R3) = _
  simp only [hy', Function.comp_apply, map_zero, add_zero]
  have hd := congrArg (fun T : R3 →L[ℝ] R3 => LinearMap.det (T : R3 →ₗ[ℝ] R3)) hinv
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ContinuousLinearMap.coe_id,
    LinearMap.det_id] at hd
  rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, LinearMap.det_comp, hDdet, mul_left_comm, hd, mul_one]

end FloerAnalysis.SpinClass
