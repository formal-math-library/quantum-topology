import Canon.AlgebraicGeometry.IndCoh.FormalCompletionRan.FlatVectorBundle

noncomputable section

namespace FlatVectorBundleRegime

/-- A real line bundle core over the two-point discrete space `Bool`, with two charts, each the
whole base. The coordinate change between the two distinct charts is `-1` over `true` and `1`
over `false`.
See more: Goldman, Invariant functions on Lie groups and Hamiltonian flows of surface group
representations, §2.1, unnumbered, p. 274.
Catalogue: rt-def-flat-vector-bundle. -/
def signBoolCore : VectorBundleCore ℝ Bool ℝ Bool where
  baseSet _ := Set.univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := true
  mem_baseSet_at _ := Set.mem_univ _
  coordChange i j x := (if i = j ∨ x = false then 1 else -1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  coordChange_self i x _ v := by simp
  continuousOn_coordChange _ _ := continuous_of_discreteTopology.continuousOn
  coordChange_comp i j k x _ v := by
    cases i <;> cases j <;> cases k <;> cases x <;> simp

/-- The first fact: the sign bundle core over the disconnected base `Bool` is flat.
See more: Goldman, Invariant functions on Lie groups and Hamiltonian flows of surface group
representations, §2.1, unnumbered, p. 274.
Catalogue: rt-def-flat-vector-bundle. -/
theorem signBoolCore_isFlat : signBoolCore.IsFlat :=
  fun _ _ => IsLocallyConstant.of_discrete _

/-- The second fact: the base `Bool` of the sign bundle core is not connected, which Goldman's
standing hypothesis excludes.
See more: Goldman, Invariant functions on Lie groups and Hamiltonian flows of surface group
representations, §2.1, unnumbered, p. 274.
Catalogue: rt-def-flat-vector-bundle. -/
theorem not_preconnectedSpace_bool : ¬ PreconnectedSpace Bool := by
  intro h
  have hs := h.isPreconnected_univ.subsingleton
  exact absurd (hs (Set.mem_univ true) (Set.mem_univ false)) (by decide)

/-- The sign bundle core is not degenerate: its coordinate change from chart `false` to chart
`true` is `-1` over `true` and `1` over `false`; the statement says only that the two differ.
See more: Goldman, Invariant functions on Lie groups and Hamiltonian flows of surface group
representations, §2.1, unnumbered, p. 274.
Catalogue: rt-def-flat-vector-bundle. -/
theorem signBoolCore_coordChange_true_ne_false :
    signBoolCore.coordChange false true true ≠ signBoolCore.coordChange false true false := by
  intro h
  have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h
  norm_num [signBoolCore] at h1

/-- The two-point set, to be given the indiscrete topology.
See more: Frenkel, Langlands correspondence for loop groups, §1.2.2, unnumbered, pdf p. 25.
Catalogue: rt-def-flat-vector-bundle. -/
def IndiscreteBool : Type := Bool

/-- The indiscrete topology on the two-point set `IndiscreteBool`.
See more: Frenkel, Langlands correspondence for loop groups, §1.2.2, unnumbered, pdf p. 25.
Catalogue: rt-def-flat-vector-bundle. -/
scoped instance : TopologicalSpace IndiscreteBool := ⊤

/-- The first fact: the trivial real line bundle core over the two-point indiscrete space is
flat. This instance is degenerate (its one transition function is the identity); its point is
the base.
See more: Frenkel, Langlands correspondence for loop groups, §1.2.2, unnumbered, pdf p. 25.
Catalogue: rt-def-flat-vector-bundle. -/
theorem trivialIndiscreteCore_isFlat :
    (trivialVectorBundleCore (R := ℝ) (B := IndiscreteBool) (F := ℝ) Unit).IsFlat :=
  fun _ _ => IsLocallyConstant.const _

/-- The second fact: the two-point indiscrete space is not Hausdorff, so it is no manifold in
the source's sense (a real manifold, smooth and oriented in Goldman's setting).
See more: Frenkel, Langlands correspondence for loop groups, §1.2.2, unnumbered, pdf p. 25.
Catalogue: rt-def-flat-vector-bundle. -/
theorem not_t2Space_indiscreteBool : ¬ T2Space IndiscreteBool := by
  intro h
  have hne : @Ne IndiscreteBool true false := fun e => Bool.false_ne_true e.symm
  obtain ⟨U, V, hU, hV, htU, hfV, hUV⟩ := @t2_separation IndiscreteBool _ h _ _ hne
  rcases (TopologicalSpace.isOpen_top_iff U).1 hU with rfl | rfl
  · exact Set.notMem_empty _ htU
  · rcases (TopologicalSpace.isOpen_top_iff V).1 hV with rfl | rfl
    · exact Set.notMem_empty _ hfV
    · exact Set.disjoint_left.1 hUV (Set.mem_univ (true : IndiscreteBool)) (Set.mem_univ _)

end FlatVectorBundleRegime
