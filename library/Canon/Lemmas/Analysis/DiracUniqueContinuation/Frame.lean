/-
Unique continuation for systems of Dirac type in a frame of a manifold.
-/
import Canon.Lemmas.Analysis.DiracUniqueContinuation.Continuation
import Canon.Lemmas.Manifold.Divergence.ChartDensity
import Mathlib.Analysis.Convex.PathConnected

/-!
# Unique continuation in a frame

On a connected manifold with a frame, a smooth function whose contraction of the derivatives along
the frame with the coefficients of a system of Dirac type is bounded by the function vanishes if it
vanishes near one point.

## Main result

* `DiracUniqueContinuation.eq_zero_of_norm_frameDeriv_le`.
-/

open Set Filter Module Manifold Metric
open scoped Topology Manifold ContDiff

noncomputable section

namespace DiracUniqueContinuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Unique continuation in a frame.**  Let `z` be a smooth function on a connected manifold with
`‖∑ c i (e i z)‖ ≤ f ‖z‖`, where the symbol of the coefficients `c` multiplies all norms by one
positive number at each covector other than zero.  If `z` vanishes near one point, it vanishes. -/
theorem eq_zero_of_norm_frameDeriv_le [PreconnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    {c : ι → V →L[ℝ] V} (hc : ∀ ξ : ι → ℝ, ξ ≠ 0 → ∃ r > 0, ∀ v, ‖∑ i, ξ i • c i v‖ = r * ‖v‖)
    {z : M → V} (hz : ContMDiff I 𝓘(ℝ, V) ∞ z) {f : M → ℝ} (hf : Continuous f)
    (h : ∀ x, ‖∑ i, c i (frameDeriv e i z x)‖ ≤ f x * ‖z x‖) {x₀ : M}
    (h0 : ∀ᶠ x in 𝓝 x₀, z x = 0) (x : M) : z x = 0 := by
  set U : Set M := {x | ∀ᶠ y in 𝓝 x, z y = 0}
  suffices hU : IsClosed U by
    have h1 := IsClopen.eq_univ ⟨hU, isOpen_setOfPred_eventually_nhds⟩ ⟨x₀, h0⟩
    exact (h1.symm ▸ mem_univ x : x ∈ U).self_of_nhds
  refine isClosed_of_closure_subset fun p hp => ?_
  set φ := extChartAt I p
  have hT := isOpen_extChartAt_target_of_boundaryless (I := I) p
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 (hT.preimage L.symm.continuous) (L (φ p)) (by
    rw [mem_preimage, L.symm_apply_apply]
    exact φ.map_source (mem_extChartAt_source p))
  set B := ball (L (φ p)) r
  -- the frame and the coefficients in the chart
  let b (j : ι) (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    L (chartVectorField (e j) p (L.symm y))
  have hb (j : ι) : ContDiffOn ℝ ∞ (b j) B :=
    L.contDiff.comp_contDiffOn ((contDiffOn_chartVectorField
      (contMDiff_totalSpace_of_isLocalFrameOn he j) p).comp L.symm.contDiff.contDiffOn hB)
  let κ (i : Fin (finrank ℝ E)) (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) : V →L[ℝ] V :=
    ∑ j, b j y i • c j
  have hκ : IsDiracType κ B := by
    refine ⟨fun i => ContDiffOn.sum fun j _ => ?_, fun y hy ξ hξ => ?_⟩
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (hb j)).smul
        contDiffOn_const).of_le (by simp)
    · obtain ⟨β, hβ, -⟩ := exists_basis_chartVectorField he p (hB hy)
      obtain ⟨r, hr, h1⟩ := hc (fun j => ∑ i, ξ i * b j y i) fun h1 => hξ <| by
        have h2 : (∑ i, ξ i • (EuclideanSpace.proj (𝕜 := ℝ) i).comp
            (L : E →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))).toLinearMap = 0 :=
          β.ext fun j => by simpa [hβ, b] using congrFun h1 j
        funext i
        simpa [Pi.single_apply] using LinearMap.congr_fun h2 (L.symm (EuclideanSpace.single i 1))
      refine ⟨r, hr, fun v => ?_⟩
      rw [← h1, symbol_apply]
      simp only [κ, _root_.sum_apply, _root_.smul_apply, Finset.smul_sum, Finset.sum_smul,
        smul_smul]
      rw [Finset.sum_comm]
  set w : EuclideanSpace ℝ (Fin (finrank ℝ E)) → V := (z ∘ φ.symm) ∘ L.symm
  have hw : ContDiffOn ℝ ∞ w B := (contMDiffOn_iff_contDiffOn.1 (hz.comp_contMDiffOn
    (contMDiffOn_extChartAt_symm p))).comp L.symm.contDiff.contDiffOn hB
  have hwz (y) (hy : y ∈ B) : ∑ i, κ i y (dirDeriv (fun i => EuclideanSpace.basisFun _ ℝ i) w i y) =
      ∑ j, c j (frameDeriv e j z (φ.symm (L.symm y))) := by
    have h1 (j : ι) : fderiv ℝ w y (b j y) = frameDeriv e j z (φ.symm (L.symm y)) := by
      simp only [w, L.symm.comp_right_fderiv, ContinuousLinearMap.comp_apply, b,
        ContinuousLinearEquiv.coe_coe, L.symm_apply_apply]
      exact fderiv_comp_extChartAt_symm_chartVectorField (e j) p (hB hy)
        (hz.mdifferentiable (by simp) _)
    have h2 (j : ι) : b j y = ∑ i, b j y i • EuclideanSpace.basisFun _ ℝ i := by
      conv_lhs => rw [← (EuclideanSpace.basisFun _ ℝ).sum_repr (b j y)]
      simp
    simp only [← h1, κ, _root_.sum_apply, _root_.smul_apply, dirDeriv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [h2 j]
    simp only [map_sum, map_smul]
  have hN : φ.source ∩ (fun x => L (φ x)) ⁻¹' B ∈ 𝓝 p :=
    inter_mem (extChartAt_source_mem_nhds p)
      ((L.continuous.continuousAt.comp (continuousAt_extChartAt (I := I) p)).preimage_mem_nhds
        (ball_mem_nhds _ hr))
  obtain ⟨q, ⟨hqs, hqB⟩, hqU⟩ := mem_closure_iff_nhds.1 hp _ hN
  have hzero := eqOn_zero hκ (by
      rw [← OrthonormalBasis.coe_toBasis]
      exact (EuclideanSpace.basisFun _ ℝ).toBasis.span_eq) isOpen_ball
    (convex_ball _ _).isPreconnected (hw.of_le (WithTop.coe_le_coe.2 le_top))
    (f := fun y => f (φ.symm (L.symm y)))
    (hf.comp_continuousOn ((continuousOn_extChartAt_symm p).comp L.symm.continuous.continuousOn hB))
    (fun y hy => (congrArg norm (hwz y hy)).trans_le (h _)) hqB (by
      have h1 : ContinuousAt (fun y => φ.symm (L.symm y)) (L (φ q)) :=
        ((continuousOn_extChartAt_symm p).continuousAt
          (hT.mem_nhds (φ.map_source hqs))).comp_of_eq L.symm.continuous.continuousAt (by simp)
      exact h1.eventually (p := fun x => z x = 0)
        (by simpa [φ.left_inv hqs] using (show ∀ᶠ y in 𝓝 q, z y = 0 from hqU)))
  filter_upwards [hN] with x hx
  simpa [w, φ.left_inv hx.1] using hzero hx.2

end DiracUniqueContinuation
