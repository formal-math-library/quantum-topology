/-
The interior as a piece of a marked surface, and a criterion for cells.
-/
import Canon.Lemmas.Combinatorics.WalkHomotopy.Calculus
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.MarkingComplex

/-!
# The interior as a piece

The interior of a connected surface is adapted to every marking, and any two markings agree
outside it.  A closed path of classes with representatives agreeing outside one place of
relations is a cell.

## Main statements

* `BordismPresentation.agreeOutside_interior`: any two markings agree outside the interior.
* `BordismPresentation.mem_moveCells_of_agreeOutside`: the criterion for cells.
-/

open scoped Manifold ContDiff
open Set

namespace BordismPresentation

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S}

omit [IsManifold I ∞ S] in
/-- A connected nonempty interior is the only component of the surface cut along no curves. -/
theorem isCutComponent_interior (h : IsConnected (I.interior S)) :
    IsCutComponent I (∅ : Set (Set S)) (I.interior S) := by
  have hc : (I.boundary S ∪ ⋃₀ (∅ : Set (Set S)))ᶜ = I.interior S := by
    rw [sUnion_empty, union_empty, ModelWithCorners.compl_boundary]
  obtain ⟨x, hx⟩ := h.nonempty
  refine ⟨x, hc ▸ hx, ?_⟩
  rw [hc, h.isPreconnected.connectedComponentIn hx]

/-- Every seam of a marking meets the interior. -/
theorem seamsIn_interior (M : Marking X) : seamsIn M.seams (I.interior S) = M.seams :=
  Subset.antisymm (fun _ hA => hA.1) fun A hA => ⟨hA, by
    obtain ⟨q, hqA, hq⟩ := M.seam_meets A hA
    refine ⟨q, hqA, ?_⟩
    rw [← ModelWithCorners.compl_boundary]
    exact fun hb => hq (Or.inl hb)⟩

/-- The curves of a marking lie in the interior. -/
theorem curve_subset_interior (M : Marking X) {c : Set S} (hc : c ∈ M.curves) :
    c ⊆ I.interior S := by
  rw [← ModelWithCorners.compl_boundary]
  exact (M.disjoint_boundary c hc).subset_compl_right

/-- A connected interior is adapted to every marking. -/
theorem isAdapted_interior (h : IsConnected (I.interior S)) (M : Marking X) :
    M.IsAdapted (I.interior S) :=
  ⟨∅, empty_subset _, isCutComponent_interior h⟩

/-- Any two markings agree outside a connected interior: all curves, points and seams lie in
it. -/
theorem agreeOutside_interior (h : IsConnected (I.interior S)) (M M' : Marking X) :
    Marking.AgreeOutside (I.interior S) M M' := by
  have hout : ∀ N : Marking X, {c ∈ N.curves | ¬ c ⊆ I.interior S} = ∅ ∧
      N.points \ I.interior S = ∅ ∧ N.seams \ seamsIn N.seams (I.interior S) = ∅ := fun N =>
    ⟨eq_empty_of_forall_notMem fun c hc => hc.2 (curve_subset_interior N hc.1),
      sdiff_eq_empty.2 (N.points_subset.trans (sUnion_subset fun c => curve_subset_interior N)),
      by rw [seamsIn_interior, sdiff_self]⟩
  obtain ⟨a₁, a₂, a₃⟩ := hout M
  obtain ⟨b₁, b₂, b₃⟩ := hout M'
  exact ⟨isAdapted_interior h M, isAdapted_interior h M', a₁.trans b₁.symm, a₂.trans b₂.symm,
    a₃.trans b₃.symm⟩

/-- The interior of a surface of type `(g, n)` with `n` boundary circles is connected. -/
theorem isConnected_interior (X : ESurface I S) {g n : ℕ} (hS : IsOfType S g n 0) :
    IsConnected (I.interior S) :=
  isConnected_iff_connectedSpace.2 (hS.interior I X.finrank_eq_two).connectedSpace

/-- A closed path whose vertices have representatives which pairwise agree outside one place of
relations is a cell. -/
theorem mem_moveCells_of_agreeOutside {U : Set S} (hU : Marking.IsRelationPiece U)
    {a : MarkingClass X} {p : (moveGraph X).Walk a a} (R : MarkingClass X → Marking X)
    (hR : ∀ b ∈ p.support, (R b).toClass = b)
    (h : ∀ b ∈ p.support, ∀ c ∈ p.support, Marking.AgreeOutside U (R b) (R c)) :
    p ∈ moveCells X a := by
  refine Or.inr ⟨U, p.support.map R, hU, ?_, ?_⟩
  · rw [List.map_map]
    exact ((List.map_congr_left fun b hb => hR b hb).trans (List.map_id _)).symm
  · intro M hM M' hM'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hM
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hM'
    exact h b hb c hc

end BordismPresentation
