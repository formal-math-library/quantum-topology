/-
The Y-graphs over star charts at the nodes of a clasper cut at all edges between nodes.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.Split
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.StarFamily
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.CutModels

/-!
# The pieces of a cut clasper over star charts

## Main definitions

* `FiniteTypeFoundations.Cutting.pieceClasper`: the Y-graph at a node, with its leaves numbered by
  the slots of the node.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Cutting

open Clasper Canon.Clasper

/-- The constituents of a star with three leaves, numbered by their kinds: the leaves in the order
of the slots of the node. -/
def starNumbering : Fin 3 ⊕ Fin 0 ⊕ Fin 1 ≃ Fin 4 where
  toFun := Sum.elim Fin.succ (Sum.elim Fin.elim0 fun _ => 0)
  invFun := Fin.cons (.inr (.inr 0)) .inl
  left_inv := by
    rintro (l | d | v)
    · rfl
    · exact d.elim0
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subsingleton.elim 0 v)
  right_inv v := by
    cases v using Fin.cases <;> rfl

/-- The numbering respects the kinds. -/
theorem starKind_starNumbering (c : Fin 3 ⊕ Fin 0 ⊕ Fin 1) :
    Canon.ClasperModels.starKind (fun _ => .leaf) (starNumbering c) = kindOf c := by
  rcases c with l | d | v
  · rfl
  · exact d.elim0
  · rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {Q : Canon.GraphClasper o.toOther}
  {K : Bool → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The Y-graph at the node `v` of a clasper that is cut at all edges between nodes. -/
def pieceClasper (hK : IsEdgeCut K) (ha : Q.IsAllowable) (v : {v // Q.kind v = .node}) :
    GraphClasper o (∅ : Set M) :=
  ModelBridge.backModel.clasper
    (Q.splitPiece hK v.2 _ (FurtherTheorems.LMOFunctor.isPieceKind_of_isAllowable ha v.2))
    starNumbering starKind_starNumbering

end FiniteTypeFoundations.Cutting

end
