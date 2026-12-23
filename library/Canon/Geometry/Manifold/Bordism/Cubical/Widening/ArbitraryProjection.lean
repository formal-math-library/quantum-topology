import Canon.Geometry.Manifold.Bordism.Cubical
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant

namespace ArbitraryProjection

open Set

/-- At `p = Prod.fst`, which is not the source's fixed projection, there are standard coordinates
(kernel condition at `q`) at every point `q`: the quarter turn `y = (-x₁, x₀)` of `ℝ²`, for which
`∂/∂y₀ = (0, -1)` spans the kernel `⟨(0, 1)⟩` of `dp`; it preserves the orientation of `ℝ²`, and
`dp(∂/∂y₁) = 1 > 0`. -/
theorem exists_kernelCoordinates_fst (q : ℝ × ℝ) :
    ∃ c : KernelCoordinates Prod.fst q,
      (∀ x ∈ c.chart.source, c.chart x = (-x.2, x.1)) ∧ c.IsPlaneOriented ∧ c.IsLineOriented := by
  obtain ⟨L, hL, hLs⟩ : ∃ L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ,
      (∀ x, L x = (-x.2, x.1)) ∧ ∀ y, L.symm y = (y.2, -y.1) :=
    ⟨(ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
      ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)),
      fun _ => rfl, fun _ => rfl⟩
  have hker : LinearMap.ker ((ContinuousLinearMap.fst ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] ℝ) :
      (ℝ × ℝ) →ₗ[ℝ] ℝ) = Submodule.span ℝ {L.symm ((1 : ℝ), (0 : ℝ))} := by
    rw [hLs]
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h' : x.1 = 0 := h
      exact ⟨-x.2, Prod.ext (by simp [h']) (by simp)⟩
    · rintro ⟨a, rfl⟩
      simp
  refine ⟨⟨L.toHomeomorph.toOpenPartialHomeomorph, mem_univ _, L.contDiff.contDiffOn,
    L.symm.contDiff.contDiffOn, ?_⟩, fun x _ => hL x, ?_, ?_⟩
  · show _ = Submodule.span ℝ {fderiv ℝ L.symm (L q) (1, 0)}
    rw [fderiv_fst, L.symm.fderiv, ContinuousLinearEquiv.coe_coe]
    exact hker
  · show 0 < LinearMap.det (fderiv ℝ L q : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)
    rw [L.fderiv, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    norm_num [LinearMap.toMatrix_apply, hL]
  · show 0 < fderiv ℝ Prod.fst q (fderiv ℝ L.symm (L q) (0, 1))
    rw [fderiv_fst, L.symm.fderiv]
    norm_num [hLs]

/-- At `p = Prod.fst` there are also coordinates compatible with `p` at every point `q`: the
quarter turn `y = (-x₁, x₀)` of `ℝ²` with the identity chart `ψ` of `ℝ`, so `ψ ∘ p = y₁`; both
orientations are preserved. -/
theorem exists_standardCoordinates_fst (q : ℝ × ℝ) :
    ∃ c : StandardCoordinates Prod.fst q,
      (∀ x ∈ c.chart.source, c.chart x = (-x.2, x.1)) ∧
        (∀ t ∈ c.lineChart.source, c.lineChart t = t) ∧
          c.PreservesPlaneOrientation ∧ c.PreservesLineOrientation := by
  obtain ⟨L, hL, hLs⟩ : ∃ L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ,
      (∀ x, L x = (-x.2, x.1)) ∧ ∀ y, L.symm y = (y.2, -y.1) :=
    ⟨(ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
      ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)),
      fun _ => rfl, fun _ => rfl⟩
  refine ⟨⟨L.toHomeomorph.toOpenPartialHomeomorph, OpenPartialHomeomorph.refl ℝ, mem_univ _,
    fun _ _ => mem_univ _, L.contDiff.contDiffOn, L.symm.contDiff.contDiffOn, contDiffOn_id,
    contDiffOn_id, ?_⟩, fun x _ => hL x, fun _ _ => rfl, ?_, ?_⟩
  · intro x _
    show (L x).2 = x.1
    rw [hL]
  · show 0 < LinearMap.det (fderiv ℝ L q : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)
    rw [L.fderiv, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    norm_num [LinearMap.toMatrix_apply, hL]
  · show 0 < fderiv ℝ Prod.fst q (fderiv ℝ L.symm (L q) (0, 1))
    rw [fderiv_fst, L.symm.fderiv]
    norm_num [hLs]

/-- The dropped assumption fails at this instance: `Prod.fst` is not the source's fixed projection
`Prod.snd`, and not even a function of it (it takes the values `0` and `1` where `Prod.snd` is
`0`). -/
theorem fst_ne_snd :
    (Prod.fst : ℝ × ℝ → ℝ) ≠ Prod.snd ∧ ¬∃ ψ : ℝ → ℝ, ∀ x : ℝ × ℝ, x.1 = ψ x.2 := by
  refine ⟨fun h => one_ne_zero (congrFun h ((1 : ℝ), (0 : ℝ))), ?_⟩
  rintro ⟨ψ, hψ⟩
  have h0 := hψ ((0 : ℝ), (0 : ℝ))
  have h1 := hψ ((1 : ℝ), (0 : ℝ))
  exact one_ne_zero (h1.trans h0.symm)

/-- The two facts together: the declaration holds at `p = Prod.fst`, at every point, with both
orientation flags, and `Prod.fst` is not the source's fixed projection `Prod.snd`. -/
theorem kernelCoordinates_beyond_fixed_projection (q : ℝ × ℝ) :
    (∃ c : KernelCoordinates Prod.fst q, c.IsPlaneOriented ∧ c.IsLineOriented) ∧
      (Prod.fst : ℝ × ℝ → ℝ) ≠ Prod.snd := by
  obtain ⟨c, -, hc⟩ := exists_kernelCoordinates_fst q
  exact ⟨⟨c, hc⟩, fst_ne_snd.1⟩

/-- The printed case back: at the fixed projection `p = Prod.snd`, the identity chart of `ℝ²` gives
standard coordinates at every point `q`, with both orientation flags. -/
theorem exists_kernelCoordinates_snd (q : ℝ × ℝ) :
    ∃ c : KernelCoordinates Prod.snd q,
      (∀ x ∈ c.chart.source, c.chart x = x) ∧ c.IsPlaneOriented ∧ c.IsLineOriented := by
  obtain ⟨L, hL⟩ : ∃ L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, ∀ x, L x = x :=
    ⟨ContinuousLinearEquiv.refl ℝ (ℝ × ℝ), fun _ => rfl⟩
  have hLs : ∀ y, L.symm y = y := fun y => by
    rw [← hL (L.symm y), L.apply_symm_apply]
  have hker : LinearMap.ker ((ContinuousLinearMap.snd ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] ℝ) :
      (ℝ × ℝ) →ₗ[ℝ] ℝ) = Submodule.span ℝ {L.symm ((1 : ℝ), (0 : ℝ))} := by
    rw [hLs]
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h' : x.2 = 0 := h
      exact ⟨x.1, Prod.ext (by simp) (by simp [h'])⟩
    · rintro ⟨a, rfl⟩
      simp
  refine ⟨⟨L.toHomeomorph.toOpenPartialHomeomorph, mem_univ _, L.contDiff.contDiffOn,
    L.symm.contDiff.contDiffOn, ?_⟩, fun x _ => hL x, ?_, ?_⟩
  · show _ = Submodule.span ℝ {fderiv ℝ L.symm (L q) (1, 0)}
    rw [fderiv_snd, L.symm.fderiv, ContinuousLinearEquiv.coe_coe]
    exact hker
  · show 0 < LinearMap.det (fderiv ℝ L q : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)
    rw [L.fderiv, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    norm_num [LinearMap.toMatrix_apply, hL]
  · show 0 < fderiv ℝ Prod.snd q (fderiv ℝ L.symm (L q) (0, 1))
    rw [fderiv_snd, L.symm.fderiv]
    norm_num [hLs]

end ArbitraryProjection
