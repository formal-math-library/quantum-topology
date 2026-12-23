import Canon.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller

noncomputable section

namespace WirthmullerWidening.TangentTransitivity

/-- The two inclusions `ℝ → ℝ × ℝ` give a bijection `ℝ × ℝ → ℝ × ℝ` (the identity). -/
theorem inlInrBijective :
    Function.Bijective ((LinearMap.inl ℝ ℝ ℝ).coprod (LinearMap.inr ℝ ℝ ℝ)) := by
  rw [LinearMap.coprod_inl_inr]; exact Function.bijective_id

/-- The value of the transitivity isomorphism at `(3, 5)`: `(3, 5) ↦ σ 3 + ι 5 = (3, 5)`. -/
theorem tangentTransitivity_inl_inr :
    LinearEquiv.tangentTransitivity (LinearMap.inl ℝ ℝ ℝ) (LinearMap.inr ℝ ℝ ℝ) inlInrBijective
      ((3 : ℝ), (5 : ℝ)) = ((3 : ℝ), (5 : ℝ)) := by
  show LinearEquiv.ofBijective _ _ _ = _
  simp

/-- The value of its one-point compactification at `(3, 5)` and at `∞`. -/
theorem tangentTransitivitySphere_inl_inr :
    Homeomorph.tangentTransitivity (LinearMap.inl ℝ ℝ ℝ) (LinearMap.inr ℝ ℝ ℝ) inlInrBijective
      (((3 : ℝ), (5 : ℝ)) : OnePoint (ℝ × ℝ)) = (((3 : ℝ), (5 : ℝ)) : OnePoint (ℝ × ℝ)) ∧
    Homeomorph.tangentTransitivity (LinearMap.inl ℝ ℝ ℝ) (LinearMap.inr ℝ ℝ ℝ) inlInrBijective
      OnePoint.infty = OnePoint.infty :=
  ⟨congrArg ((↑) : ℝ × ℝ → OnePoint (ℝ × ℝ)) tangentTransitivity_inl_inr, rfl⟩

/-- The source's assumption fails at this `M`: no inner product on `ℝ × ℝ` induces its product
norm, since the parallelogram law `‖x + y‖² + ‖x - y‖² = 2 (‖x‖² + ‖y‖²)` of every inner
product space fails at `x = (1, 0)`, `y = (0, 1)` (`1 + 1 ≠ 2 · 2`). -/
theorem prod_no_innerProductSpace : ¬ Nonempty (InnerProductSpace ℝ (ℝ × ℝ)) := by
  rintro ⟨i⟩
  have h := parallelogram_law_with_norm ℝ ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  norm_num [Prod.norm_def] at h

end WirthmullerWidening.TangentTransitivity
