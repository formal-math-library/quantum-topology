import Canon.Geometry.Manifold.Instances.Grassmannian.Sanity

/-- The declaration at the excluded instance: the row
`Grassmannian.continuous_proj_tautological_zmod` of the file of checks, which states: `theorem
continuous_proj_tautological_zmod : Continuous (TotalSpace.proj : TotalSpace (ZMod 2)
(Tautological (ZMod 2) (ZMod 2 × ZMod 2) 1) → Grassmannian (ZMod 2) (ZMod 2 × ZMod 2) 1)`. -/
example := @Grassmannian.continuous_proj_tautological_zmod

/-- The source's assumption K = ℝ fails at the instance
K = ZMod 2: there is not even a bijection ZMod 2 ≃ ℝ, for ZMod 2 is finite and ℝ is not. -/
example : ¬ Nonempty (ZMod 2 ≃ ℝ) := by
  rintro ⟨e⟩
  have : Finite ℝ := Finite.of_equiv _ e
  exact not_finite ℝ
