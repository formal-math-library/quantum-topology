/-
The literal complex of a small piece, and the inclusion of the complex of a part of a piece.
-/
import Canon.Lemmas.BordismPresentation.Markings.Pieces
import Canon.Lemmas.Combinatorics.WalkHomotopy.Calculus

/-!
# Small pieces and parts of pieces

A place of moves has a complete graph of steps and in a place of relations every closed path is a
cell.  The complex of a part `W` of a piece `U` maps to that of `U`.

## Main results

* `BordismPresentation.Markings.inner`, `IsPieceCount`: the curves inside a piece, and what
  their number says about it.
* `BordismPresentation.Markings.connected_relGraph_of_isMovePiece`,
  `walkHomotopic_nil_of_isRelationPiece`
* `BordismPresentation.Markings.relIncl`, `inclWalk`: the map of complexes.
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M M' M'' : Marking X} {U V W : Set S}

/-- The curves of a marking inside a set. -/
def inner (M : Marking X) (U : Set S) : Set (Set S) :=
  {c ∈ M.curves | c ⊆ U}

/-- There are finitely many curves inside a set. -/
theorem finite_inner (M : Marking X) (U : Set S) : (inner M U).Finite :=
  M.finite_curves.subset fun _ hc => hc.1

/-- What the number of curves inside a piece says about its type: the pieces of moves have at
most one, the pieces of relations at most two, and it is the same for all markings which agree
outside the piece. -/
structure IsPieceCount (X : ESurface I S) : Prop where
  /-- The places of moves have at most one curve inside. -/
  movePiece_iff : ∀ (M : Marking X) (U : Set S), M.IsAdapted U →
    (Marking.IsMovePiece U ↔ (inner M U).ncard ≤ 1)
  /-- A piece with at most two curves inside is a place of relations. -/
  relationPiece : ∀ (M : Marking X) (U : Set S), M.IsAdapted U → (inner M U).ncard ≤ 2 →
    Marking.IsRelationPiece U
  /-- The number of curves inside does not depend on the marking. -/
  ncard_eq : ∀ (M N : Marking X) (U : Set S), Marking.AgreeOutside U M N →
    (inner M U).ncard = (inner N U).ncard

/-- In a place of moves all markings are joined by steps. -/
theorem connected_relGraph_of_isMovePiece (hM : M.IsAdapted U) (hU : Marking.IsMovePiece U) :
    (relGraph U M).Connected := by
  have : Nonempty (Rel U M) := ⟨⟨M, agreeOutside_refl hM⟩⟩
  refine ⟨fun a b => ?_⟩
  rcases eq_or_ne a b with rfl | hne
  · exact .rfl
  · exact Adj.reachable (G := relGraph U M)
      ⟨hne, U, Subset.rfl, hU, agreeOutside_trans (agreeOutside_symm a.2) b.2⟩

/-- In a place of relations every closed path is a cell. -/
theorem walkHomotopic_nil_of_isRelationPiece (hU : Marking.IsRelationPiece U) {a : Rel U M}
    (p : (relGraph U M).Walk a a) : WalkHomotopic (relCells U M) p .nil := by
  refine .of_mem (.inr ⟨U, Subset.rfl, hU, fun N hN N' hN' => ?_⟩)
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hN
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hN'
  exact agreeOutside_trans (agreeOutside_symm x.2) y.2

section Incl

variable {N : Rel U M}

/-- A marking agreeing with `N` outside a part of `U`, as one agreeing with `M` outside `U`. -/
def relIncl (hW : W ⊆ U) (N : Rel U M) (x : Rel W N.1) : Rel U M :=
  ⟨x.1, agreeOutside_trans N.2 (agreeOutside_mono N.2.2.1 hW x.2)⟩

/-- The inclusion is injective. -/
theorem relIncl_injective (hW : W ⊆ U) (N : Rel U M) : Function.Injective (relIncl hW N) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : Rel U M => z.1) h)

/-- The inclusion keeps steps. -/
theorem relIncl_adj (hW : W ⊆ U) {x y : Rel W N.1} (h : (relGraph W N.1).Adj x y) :
    (relGraph U M).Adj (relIncl hW N x) (relIncl hW N y) :=
  ⟨(relIncl_injective hW N).ne h.1, h.2.mono hW⟩

/-- The inclusion on walks. -/
def inclWalk (hW : W ⊆ U) {x y : Rel W N.1} (p : (relGraph W N.1).Walk x y) :
    (relGraph U M).Walk (relIncl hW N x) (relIncl hW N y) :=
  mapWalk (relIncl hW N) (fun _ _ h => .cons (relIncl_adj hW h) .nil) p

/-- The inclusion keeps the markings along a walk. -/
theorem support_inclWalk (hW : W ⊆ U) {x y : Rel W N.1} (p : (relGraph W N.1).Walk x y) :
    (inclWalk hW p).support.map Subtype.val = p.support.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons h p ih => exact congrArg (List.cons _) ih

/-- The inclusion keeps homotopy. -/
theorem inclWalk_homotopic (hW : W ⊆ U) {x y : Rel W N.1}
    {p q : (relGraph W N.1).Walk x y} (h : WalkHomotopic (relCells W N.1) p q) :
    WalkHomotopic (relCells U M) (inclWalk hW p) (inclWalk hW q) :=
  h.mapWalk (K := relCells U M) _ _ (fun _ _ _ => .step_back _) fun _ c hc =>
    .of_mem (show IsLiteralCell U ((inclWalk hW c).support.map Subtype.val) from
      (support_inclWalk hW c).symm ▸ IsLiteralCell.mono hW hc)

end Incl

end BordismPresentation.Markings
