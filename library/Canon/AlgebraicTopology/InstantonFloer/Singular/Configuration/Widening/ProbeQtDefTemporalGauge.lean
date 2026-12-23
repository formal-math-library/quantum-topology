import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration.Sanity

/-- The declaration at the excluded instance: the row
`InstantonFloer.Sanity.not_isTemporalGauge_t_dt` of the file of checks, which states: `theorem
not_isTemporalGauge_t_dt : ¬ IsTemporalGauge 𝓘(ℝ, ℝ) (𝔤 := fun _ => ℝ) (fun t (y : ℝ) => t •
ContinuousLinearMap.fst ℝ ℝ (TangentSpace 𝓘(ℝ, ℝ) y))`. -/
example := @InstantonFloer.Sanity.not_isTemporalGauge_t_dt

/-- The source's assumption that the manifold is closed fails
for the instance `Y = ℝ`, which is not compact. -/
example : ¬ CompactSpace ℝ := not_compactSpace_iff.mpr inferInstance
