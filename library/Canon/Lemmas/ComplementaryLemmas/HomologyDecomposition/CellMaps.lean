import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.CWComplex

/-!
# CW complexes from characteristic maps

In a Hausdorff space the characteristic maps alone give a CW structure: their inverses on the open
cells are continuous, since the closed balls are compact.

## Main definitions

* `ComplementaryLemmas.CellMaps.cwComplex`: the CW structure.
-/

open Metric Set Topology

universe u

namespace ComplementaryLemmas

/-- Characteristic maps of cells that cover a space as those of a CW complex do. -/
structure CellMaps (X : Type u) [TopologicalSpace X] where
  /-- The cells. -/
  cell : ℕ → Type u
  /-- The characteristic maps, on the closed balls of the maximum norm. -/
  map {n : ℕ} : cell n → (Fin n → ℝ) → X
  continuousOn {n : ℕ} (i : cell n) : ContinuousOn (map i) (closedBall 0 1)
  eq_of_map_eq {n m : ℕ} {i : cell n} {j : cell m} {y : Fin n → ℝ} {z : Fin m → ℝ}
    (hy : y ∈ ball 0 1) (hz : z ∈ ball 0 1) (h : map i y = map j z) :
    (⟨n, i, y⟩ : Σ k, cell k × (Fin k → ℝ)) = ⟨m, j, z⟩
  mapsTo {n : ℕ} (i : cell n) : ∃ I : ∀ m, Finset (cell m),
    MapsTo (map i) (sphere 0 1) (⋃ (m < n) (j ∈ I m), map j '' closedBall 0 1)
  isClosed (A : Set X) (h : ∀ n (i : cell n), IsClosed (A ∩ map i '' closedBall 0 1)) : IsClosed A
  exists_mem (x : X) : ∃ n, ∃ i : cell n, x ∈ map i '' closedBall 0 1

namespace CellMaps

variable {X : Type u} [TopologicalSpace X] (K : CellMaps X)

/-- A point of a closed cell lies in an open cell of the same or a lower dimension. -/
theorem exists_mem_ball {n : ℕ} (i : K.cell n) {y : Fin n → ℝ} (hy : y ∈ closedBall 0 1) :
    ∃ m ≤ n, ∃ j : K.cell m, K.map i y ∈ K.map j '' ball 0 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hb : y ∈ ball 0 1
    · exact ⟨n, le_rfl, i, y, hb, rfl⟩
    obtain ⟨I, hI⟩ := K.mapsTo i
    have h := hI ((mem_closedBall.1 hy).eq_of_not_lt hb)
    simp only [mem_iUnion] at h
    obtain ⟨m, hm, j, -, z, hz, hzy⟩ := h
    obtain ⟨l, hl, k, hk⟩ := ih m hm j hz
    exact ⟨l, hl.trans hm.le, k, hzy ▸ hk⟩

/-- The boundary of a cell does not meet its interior. -/
theorem mem_ball {n : ℕ} {i : K.cell n} {y z : Fin n → ℝ} (hy : y ∈ ball 0 1)
    (hz : z ∈ closedBall 0 1) (h : K.map i y = K.map i z) : z ∈ ball 0 1 := by
  by_contra hb
  obtain ⟨I, hI⟩ := K.mapsTo i
  have h' := hI ((mem_closedBall.1 hz).eq_of_not_lt hb)
  simp only [mem_iUnion] at h'
  obtain ⟨m, hm, j, -, w, hw, hwz⟩ := h'
  obtain ⟨l, hl, k, v, hv, hvw⟩ := K.exists_mem_ball j hw
  exact (hl.trans_lt hm).ne
    (congrArg Sigma.fst (K.eq_of_map_eq hv hy (hvw.trans (hwz.trans h.symm))))

theorem injOn {n : ℕ} (i : K.cell n) : InjOn (K.map i) (ball 0 1) := fun y hy z hz h => by
  simpa using K.eq_of_map_eq hy hz h

/-- The CW structure with given characteristic maps. -/
@[instance_reducible]
noncomputable def cwComplex [T2Space X] : CWComplex (univ : Set X) where
  cell := K.cell
  map _ i := (K.injOn i).toPartialEquiv (K.map i) (ball 0 1)
  source_eq _ _ := rfl
  continuousOn _ i := K.continuousOn i
  continuousOn_symm _ i := StatementNotions.KhovanovFlow.continuousOn_invFunOn
    (isCompact_closedBall 0 1) ball_subset_closedBall (K.continuousOn i) (K.injOn i)
    fun _ hy _ hz h => K.mem_ball hy hz h
  pairwiseDisjoint' := by
    rintro ⟨n, i⟩ - ⟨m, j⟩ - hij
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, h⟩
    exact hij (congrArg (fun p : Σ k, K.cell k × (Fin k → ℝ) => (⟨p.1, p.2.1⟩ : Σ k, K.cell k))
      (K.eq_of_map_eq hz hy h)).symm
  mapsTo' _ i := K.mapsTo i
  closed' A _ h := K.isClosed A h
  union' := eq_univ_of_forall fun x => by
    obtain ⟨n, i, h⟩ := K.exists_mem x
    exact mem_iUnion₂.2 ⟨n, i, h⟩

end CellMaps

end ComplementaryLemmas
