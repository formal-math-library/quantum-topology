import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration.Sanity

/-- The declaration at the excluded instance: the row
`InstantonFloer.Sanity.nonempty_singularBundleData_line` of the file of checks, which states:
`theorem nonempty_singularBundleData_line : Nonempty (SingularBundleData (ℝ × ℂ) {q | q.2 = 0})`.
-/
example := @InstantonFloer.Sanity.nonempty_singularBundleData_line

/-- The source's assumption that Y is closed (compact) fails at the row's own Y = ℝ × ℂ: ℝ × ℂ is
not compact. -/
example : ¬ CompactSpace (ℝ × ℂ) := by
  intro h
  exact (inferInstance : NoncompactSpace (ℝ × ℂ)).noncompact_univ isCompact_univ
