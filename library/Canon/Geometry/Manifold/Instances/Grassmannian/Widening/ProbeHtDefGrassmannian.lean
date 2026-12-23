import Canon.Geometry.Manifold.Instances.Grassmannian.Sanity

/-- The declaration `Grassmannian` at the excluded instance (its topology entering by instance
under `Continuous`; `StiefelManifold.span` not named), as the codomain in the statement
`Grassmannian.continuous_proj_tautological_zmod`, which forms `Grassmannian (ZMod 2) (ZMod 2 × ZMod
2) 1` with its topology and states: `theorem continuous_proj_tautological_zmod : Continuous
(TotalSpace.proj : TotalSpace (ZMod 2) (Tautological (ZMod 2) (ZMod 2 × ZMod 2) 1) → Grassmannian
(ZMod 2) (ZMod 2 × ZMod 2) 1)`. -/
example := @Grassmannian.continuous_proj_tautological_zmod

/-- The source's assumption, as read (the scalar field is ℝ), fails at the row's own instance K =
ZMod 2: there is no bijection ZMod 2 ≃ ℝ, so ZMod 2 is not ℝ. -/
example : ¬ Nonempty (ZMod 2 ≃ ℝ) := by
  rintro ⟨e⟩
  haveI : Infinite ℝ := Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective
  haveI : Finite ℝ := Finite.of_equiv _ e
  exact not_finite ℝ
