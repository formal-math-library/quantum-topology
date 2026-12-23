/-
The open cells of a CW structure whose closed cells are the simplices of a triangulation.
-/
import Canon.EulerStructure.Combinatorial
import Canon.Lemmas.Triangulation.CellBarycentre
import Canon.Other.Proofs.Manifold.Triangulation.Smooth

/-!
# Open cells and open simplices

When the closed cells of a CW structure are the closed simplices of a triangulation, its open
cells are the open simplices.  In particular two such structures subdivide each other.

## Main results

* `TriangulationB.openCell_eq_of_closedCell`: open cells are open simplices.
* `TriangulationB.cellFun_zero`: the centre of a cell of `TriangulationB.cwComplex` is the
  barycentre of the simplex.
* `TriangulationB.isSubdivision_cwComplex`: that structure subdivides every such structure.
-/

noncomputable section

universe u

open Set Metric Topology

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X] [T2Space X] {T : TriangulationB X}

/-- If the closed cells of a CW structure are the closed simplices, with the dimensions, then
its open cells are the open simplices. -/
theorem openCell_eq_of_closedCell [cw : CWComplex (univ : Set X)]
    (h₁ : ∀ n (i : RelCWComplex.cell (univ : Set X) n), ∃ t ∈ T.faces,
      t.card = n.succ ∧ CWComplex.closedCell n i = T.simplex t)
    (h₂ : ∀ t ∈ T.faces, ∃ (n : ℕ) (i : RelCWComplex.cell (univ : Set X) n),
      t.card = n.succ ∧ CWComplex.closedCell n i = T.simplex t)
    {n : ℕ} (i : RelCWComplex.cell (univ : Set X) n) {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.faces) (hsn : s.card = n.succ) (hi : CWComplex.closedCell n i = T.simplex s) :
    CWComplex.openCell n i =
      T.toHomeomorph '' (Subtype.val ⁻¹' Canon.openSimplex s) := by
  classical
  have key : ∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s →
      ((∀ v ∈ s, 0 < (y : Fin T.numVertices → ℝ) v) ↔
        T.toHomeomorph y ∉ (CWComplex.skeletonLT (univ : Set X) (n : ℕ∞) : Set X)) := by
    intro y hy
    constructor
    · intro hpos hmem
      obtain ⟨m, hm, j, hj⟩ := CWComplex.mem_skeletonLT_iff.1 hmem
      obtain ⟨t, ht, htm, hjt⟩ := h₁ m j
      obtain ⟨y', hy', hyy⟩ := hjt ▸ CWComplex.openCell_subset_closedCell m j hj
      obtain rfl : y' = y := T.toHomeomorph.injective hyy
      have hsub : s ⊆ t := fun v hv => by
        by_contra hvt
        exact (hpos v hv).ne' (hy'.2 v hvt)
      have := Finset.card_le_card hsub
      have : m < n := by exact_mod_cast hm
      omega
    · intro hnot v hv
      by_contra hv0
      have hv0' : (y : Fin T.numVertices → ℝ) v = 0 := le_antisymm (not_lt.1 hv0) (hy.1.1 v)
      let t := s.filter fun w => (y : Fin T.numVertices → ℝ) w ≠ 0
      have hyt : (y : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace t :=
        ⟨hy.1, fun w hw => by
          by_cases hws : w ∈ s
          · simpa [t, hws] using hw
          · exact hy.2 w hws⟩
      have htne : t.Nonempty := by
        by_contra hte
        rw [Finset.not_nonempty_iff_eq_empty] at hte
        have h0 : ∀ w, (y : Fin T.numVertices → ℝ) w = 0 := fun w =>
          hyt.2 w (by rw [hte]; exact Finset.notMem_empty w)
        exact zero_ne_one ((Finset.sum_eq_zero fun w _ => h0 w).symm.trans hy.1.2)
      have hts : t ⊆ s := Finset.filter_subset _ _
      obtain ⟨m, j, htm, hjt⟩ := h₂ t (T.down_closed s hs t hts htne)
      have hlt : t.card < s.card := Finset.card_lt_card
        ⟨hts, fun h => (Finset.mem_filter.1 (h hv)).2 hv0'⟩
      refine hnot (CWComplex.skeletonLT_mono ?_
        (CWComplex.closedCell_subset_skeletonLT m j (hjt ▸ ⟨y, hyt, rfl⟩)))
      exact_mod_cast (show m + 1 ≤ n by omega)
  refine Subset.antisymm (fun p hp => ?_) ?_
  · obtain ⟨y, hy, rfl⟩ := hi ▸ CWComplex.openCell_subset_closedCell n i hp
    exact ⟨y, ⟨hy, (key y hy).2 fun h =>
      (CWComplex.disjoint_skeletonLT_openCell le_rfl).le_bot ⟨h, hp⟩⟩, rfl⟩
  · rintro _ ⟨y, ⟨hy, hpos⟩, rfl⟩
    have hmem : T.toHomeomorph y ∈ CWComplex.closedCell n i := hi ▸ ⟨y, hy, rfl⟩
    rw [← CWComplex.cellFrontier_union_openCell_eq_closedCell] at hmem
    exact hmem.resolve_left fun h => (key y hy).1 hpos
      (CWComplex.cellFrontier_subset_skeletonLT n i h)

/-- The open cells of `TriangulationB.cwComplex` are the open simplices. -/
theorem openCell_cwComplex {n : ℕ} (s : T.Simplex n) :
    letI := T.cwComplex
    CWComplex.openCell (C := (univ : Set X)) n (ULift.up s) =
      T.toHomeomorph '' (Subtype.val ⁻¹' Canon.openSimplex s.1) := by
  let := T.cwComplex
  exact openCell_eq_of_closedCell (T := T) (cw := T.cwComplex)
    (fun _ (t : ULift (T.Simplex _)) => ⟨t.down.1, t.down.2.1, t.down.2.2, closedCell_cwComplex t.down⟩)
    (fun t ht => ⟨t.card - 1, ULift.up ⟨t, ht,
      (Nat.sub_add_cancel (Finset.card_pos.2 (T.nonempty_of_mem t ht))).symm⟩,
      (Nat.sub_add_cancel (Finset.card_pos.2 (T.nonempty_of_mem t ht))).symm,
      closedCell_cwComplex _⟩)
    (ULift.up s) s.2.1 s.2.2 (closedCell_cwComplex s)

omit [T2Space X] in
/-- The centre of a cell of `TriangulationB.cwComplex` is the barycentre of its simplex. -/
theorem cellFun_zero {n : ℕ} (s : T.Simplex n) : s.cellFun 0 = T.barycentre s.1 s.2.1 := by
  have h : (stdSimplex.toClosedBall n stdSimplex.barycenter : Fin n → ℝ) = 0 := by
    rw [stdSimplex.coe_toClosedBall, show stdSimplex.barycentricChart n stdSimplex.barycenter = 0
      from funext fun i => by simp [stdSimplex.barycentricChart, stdSimplex.barycenter],
      gaugeRescale_zero]
  rw [← h, s.cellFun_coe, s.ballMap_toClosedBall, s.toSingular_barycenter]

/-- The CW structure of a triangulation subdivides every structure whose closed cells are the
closed simplices. -/
theorem isSubdivision_cwComplex [cw : CWComplex (univ : Set X)]
    (h₁ : ∀ n (i : RelCWComplex.cell (univ : Set X) n), ∃ t ∈ T.faces,
      t.card = n.succ ∧ CWComplex.closedCell n i = T.simplex t)
    (h₂ : ∀ t ∈ T.faces, ∃ (n : ℕ) (i : RelCWComplex.cell (univ : Set X) n),
      t.card = n.succ ∧ CWComplex.closedCell n i = T.simplex t) :
    CWComplex.IsSubdivision T.cwComplex cw := by
  intro n t
  obtain ⟨m, i, htm, hit⟩ := h₂ t.down.1 t.down.2.1
  exact ⟨m, i, ((openCell_cwComplex t.down).trans
    (openCell_eq_of_closedCell h₁ h₂ i t.down.2.1 htm hit).symm).subset⟩

end TriangulationB
