import Canon.AlgebraicTopology.TQFT.ModularFunctor.StateSum.Boundary

open Set Topology

namespace StateSum

/-- Inside (`b = false`) the caltrop at a `0`-cell is the whole caltrop.
Catalogue: qt-con-caltrop. -/
theorem caltropAt_false : caltropAt false = caltrop := by
  ext y
  simp [caltropAt]

/-- Inside (`b = false`) the frontier part is the whole four-punctured sphere. -/
theorem caltropFrontierAt_false : caltropFrontierAt false = caltropSphere := by
  ext y
  simp [caltropFrontierAt]

/-- Each cap lies in the caltrop. -/
theorem caltropCap_subset_caltrop (i : Fin 4) : caltropCap i ⊆ caltrop := fun _ h => h.1

/-- Each rim lies in the caltrop. -/
theorem capRim_subset_caltrop (i : Fin 4) : capRim i ⊆ caltrop := fun _ h => h.1.1

/-- On `∂X` the caltrop at a `0`-cell is the caltrop minus the removed chamber. -/
theorem caltropAt_true : caltropAt true = caltrop \ removedChamber := by
  ext y
  simp only [caltropAt, halfModel, removedChamber, mem_ofPred_eq, mem_sdiff, forall_const]
  constructor
  · rintro ⟨hy, -, j, hj, hle⟩
    exact ⟨hy, fun h => absurd (h.2 j hj) (not_lt.2 hle)⟩
  · rintro ⟨hy, hn⟩
    refine ⟨hy, hy.1, ?_⟩
    by_contra h
    push Not at h
    exact hn ⟨hy.1, h⟩

/-- On `∂X` the frontier part is the set of caltrop points with a coordinate `y_j = 0`,
`j ≠ 0`. -/
theorem caltropFrontierAt_true :
    caltropFrontierAt true = {y ∈ caltrop | ∃ j ≠ 0, y j = 0} := by
  ext y
  simp only [caltropFrontierAt, caltropSphere, mem_ofPred_eq, forall_const]
  constructor
  · rintro ⟨⟨hy, -⟩, h⟩
    exact ⟨hy, h⟩
  · rintro ⟨hy, j, hj, h0⟩
    exact ⟨⟨hy, j, h0⟩, j, hj, h0⟩

/-- Cap `0` (the interior edge) is whole in the caltrop at a boundary `0`-cell. -/
theorem caltropCap_zero_subset_caltropAt_true : caltropCap 0 ⊆ caltropAt true := by
  rintro y ⟨hy, h0⟩
  refine ⟨hy, fun _ => ⟨hy.1, 1, by decide, ?_⟩⟩
  rw [h0]
  exact (hy.2 1).2

/-- A point of cap `1` kept at a boundary `0`-cell: `y₂ = y₀`, so `y₀` is no unique minimum. -/
theorem caltropAt_true_test :
    ![1 / 9, 2 / 3, 1 / 9, 1 / 9] ∈ caltropCap 1 ∩ caltropAt true := by
  have hc : (![1 / 9, 2 / 3, 1 / 9, 1 / 9] : Fin 4 → ℝ) ∈ caltrop := by
    refine ⟨by simp [Fin.sum_univ_four]; norm_num, ?_⟩
    intro i
    fin_cases i <;> norm_num
  refine ⟨⟨hc, by simp⟩, hc, fun _ => ⟨hc.1, 2, by decide, by simp⟩⟩

/-- A point of cap `1` removed at a boundary `0`-cell: `y₀ = 1/12` is the unique minimum. -/
theorem not_mem_caltropAt_true :
    ![1 / 12, 2 / 3, 1 / 8, 1 / 8] ∈ caltropCap 1 \ caltropAt true := by
  have hc : (![1 / 12, 2 / 3, 1 / 8, 1 / 8] : Fin 4 → ℝ) ∈ caltrop := by
    refine ⟨by simp [Fin.sum_univ_four]; norm_num, ?_⟩
    intro i
    fin_cases i <;> norm_num
  refine ⟨⟨hc, by simp⟩, ?_⟩
  rintro ⟨-, h⟩
  obtain ⟨-, j, hj, hle⟩ := h rfl
  fin_cases j <;> simp at hj hle <;> norm_num at hle

/-- The limit point `(0, 0, 1/2, 1/2)` of the hexagon `y₁ = 0` lies in the frontier part at a
boundary `0`-cell. -/
theorem caltropFrontierAt_test : ![0, 0, 1 / 2, 1 / 2] ∈ caltropFrontierAt true := by
  rw [caltropFrontierAt_true]
  refine ⟨⟨by simp [Fin.sum_univ_four]; norm_num, ?_⟩, 1, by decide, by simp⟩
  intro i
  fin_cases i <;> norm_num

/-- The barycentre's neighbour `(0, 1/3, 1/3, 1/3)` lies in the removed chamber. -/
theorem removedChamber_test : ![0, 1 / 3, 1 / 3, 1 / 3] ∈ removedChamber := by
  refine ⟨by simp [Fin.sum_univ_four]; norm_num, ?_⟩
  intro j hj
  fin_cases j <;> simp at hj ⊢

/-- The flag matters: the caltrop point `(0, 1/3, 1/3, 1/3)` is kept inside, removed on `∂X`.
Catalogue: qt-con-caltrop. -/
theorem caltropAt_ne : caltropAt true ≠ caltropAt false := by
  intro h
  have hc : (![0, 1 / 3, 1 / 3, 1 / 3] : Fin 4 → ℝ) ∈ caltropAt false := by
    rw [caltropAt_false]
    refine ⟨by simp [Fin.sum_univ_four]; norm_num, ?_⟩
    intro i
    fin_cases i <;> norm_num
  rw [← h, caltropAt_true] at hc
  exact hc.2 removedChamber_test

end StateSum

namespace Topology.CWComplex

open StateSum

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)]

/-- A closed-case caltrop decomposition, as a decomposition with boundary whose flags are all
false. -/
def CaltropDecomposition.toBoundary (C : CaltropDecomposition X) :
    BoundaryCaltropDecomposition X where
  embed := C.embed
  ends := C.ends
  atBoundary := fun _ => false
  continuousOn_embed v := by
    rw [caltropAt_false]
    exact C.continuousOn_embed v
  injOn_embed v := by
    rw [caltropAt_false]
    exact C.injOn_embed v
  embed_eq_embed v w y hy y' hy' := by
    rw [caltropAt_false] at hy hy'
    exact C.embed_eq_embed v w y hy y' hy'
  embed_stratum v y hy := by
    rw [caltropAt_false] at hy
    exact C.embed_stratum v y hy
  embed_vertex := C.embed_vertex
  embed_edge v i y hy := C.embed_edge v i y hy.1
  glue v i w j h := by
    simp only [caltropAt_false, inter_eq_left.2 (caltropCap_subset_caltrop _),
      inter_eq_left.2 (capRim_subset_caltrop _)]
    exact C.glue v i w j h
  oneSkeleton_subset := by
    simp only [caltropAt_false]
    exact C.oneSkeleton_subset
  frontier_neighborhood := by
    simp only [caltropAt_false, caltropFrontierAt_false]
    exact C.frontier_neighborhood

/-- A decomposition with boundary whose flags are all false, as a closed-case caltrop
decomposition. -/
def BoundaryCaltropDecomposition.toClosed (B : BoundaryCaltropDecomposition X)
    (h : ∀ v, B.atBoundary v = false) : CaltropDecomposition X where
  embed := B.embed
  ends := B.ends
  continuousOn_embed v := by
    have := B.continuousOn_embed v
    rwa [h v, caltropAt_false] at this
  injOn_embed v := by
    have := B.injOn_embed v
    rwa [h v, caltropAt_false] at this
  embed_eq_embed v w y hy y' hy' := by
    refine B.embed_eq_embed v w y ?_ y' ?_
    · rwa [h v, caltropAt_false]
    · rwa [h w, caltropAt_false]
  embed_stratum v y hy := by
    refine B.embed_stratum v y ?_
    rwa [h v, caltropAt_false]
  embed_vertex := B.embed_vertex
  embed_edge v i y hy := by
    refine B.embed_edge v i y ⟨hy, ?_⟩
    rw [h v, caltropAt_false]
    exact hy.1
  glue v i w j hij := by
    have := B.glue v i w j hij
    simpa only [h, caltropAt_false, inter_eq_left.2 (caltropCap_subset_caltrop _),
      inter_eq_left.2 (capRim_subset_caltrop _)] using this
  oneSkeleton_subset := by
    have := B.oneSkeleton_subset
    simpa only [h, caltropAt_false] using this
  frontier_neighborhood := by
    have := B.frontier_neighborhood
    simpa only [h, caltropAt_false, caltropFrontierAt_false] using this

/-- A closed-case decomposition, read with boundary, has every flag false. -/
theorem CaltropDecomposition.toBoundary_atBoundary (C : CaltropDecomposition X) :
    C.toBoundary.atBoundary = fun _ => false :=
  rfl

/-- A closed-case decomposition, read with boundary, keeps its caltrop embeddings. -/
theorem CaltropDecomposition.toBoundary_embed (C : CaltropDecomposition X) :
    C.toBoundary.embed = C.embed :=
  rfl

/-- Reading a closed-case decomposition with boundary and back gives it again. -/
theorem CaltropDecomposition.toClosed_toBoundary (C : CaltropDecomposition X) :
    C.toBoundary.toClosed (fun _ => rfl) = C :=
  rfl

/-- With every flag false, the frontier of `M₁` is the union of the four-punctured spheres. -/
theorem BoundaryCaltropDecomposition.frontier_of_forall_false (B : BoundaryCaltropDecomposition X)
    (h : ∀ v, B.atBoundary v = false) :
    frontier (⋃ v, B.embed v '' caltrop) = ⋃ v, B.embed v '' caltropSphere :=
  (B.toClosed h).frontier_neighborhood

end Topology.CWComplex
