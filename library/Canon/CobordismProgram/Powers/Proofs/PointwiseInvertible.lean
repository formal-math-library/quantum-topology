import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.PowerVertices
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.InvertibleVertices
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointwiseCore

/-!
# Pointwise invertible edges of powers

In a power of a discretely fibrant Segal space by a simplicial set an edge is invertible as soon
as its values at the vertices of the shape are.  The vertices of the power are the maps into the
quasicategory of vertices, and there an edge with equivalences as values is an equivalence.

## Main results

* `CobordismProgram.Powers.isInvertibleEdge_power`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

namespace CobordismProgram.Powers

open Canon Canon.SimplicialSpace

attribute [local instance] Functor.functorCategoryMonoidalClosed

universe u

/-- An equivalence among the vertices of a simplicial space is an invertible edge. -/
theorem isInvertibleEdge_of_isEquivalenceEdge {X : SimplicialSpace.{u}} {f : (X _⦋1⦌) _⦋0⦌}
    (h : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (X := X.levelVertices) f)) :
    X.IsInvertibleEdge f := by
  obtain ⟨I⟩ := h
  exact ⟨⟨I.homInvId.simplex, X.levelVertices.δ 1 f, congrArg _ I.homInvId.d₂,
      congrArg _ I.homInvId.d₁⟩,
    I.invHomId.simplex, X.levelVertices.δ 0 f, congrArg _ I.invHomId.d₀,
      congrArg _ I.invHomId.d₁⟩

/-- An edge of a power of a discretely fibrant Segal space with invertible values at the vertices
of the shape is invertible. -/
theorem isInvertibleEdge_power {X : SimplicialSpace.{u}} (hF : X.IsDiscretelyFibrant)
    (hS : X.IsSegalSpace) (P : SSet.{u}) (f : ((X.power P) _⦋1⦌) _⦋0⦌)
    (h : ∀ p : P _⦋0⦌, X.IsInvertibleEdge
      ((((ihom.ev (discreteSpace P)).app X).app (op ⦋1⦌)).app (op ⦋0⦌)
        ((P.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op p, f) :
          P.obj (op ⦋1⦌) × ((X.power P) _⦋1⦌) _⦋0⦌))) :
    (X.power P).IsInvertibleEdge f := by
  have := hF.quasicategory_levelVertices hS
  refine isInvertibleEdge_of_isEquivalenceEdge ?_
  have he : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((powerVertices P X).app (op ⦋1⦌) f)) := by
    refine (SSet.isEquivalenceEdge_iff_evalVertex _).2 fun k => ?_
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
      (hF.isEquivalenceEdge_of_isInvertibleEdge hS (h k))
    have key : powerVertices P X ≫ Canon.evalVertex k X.levelVertices =
        CartesianMonoidalCategory.lift (SSet.const k) (𝟙 _) ≫ discreteTensorVertices P _ ≫
          levelVerticesMap ((ihom.ev (discreteSpace P)).app X) :=
      by rw [comp_evalVertex]; unfold powerVertices; rw [uncurry_curry]
    simp only [SSet.Edge.mk'_edge]
    rw [← NatTrans.comp_app_apply, key]
    rfl
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
    (SSet.isEquivalenceEdge_mk'_app he (inv (powerVertices P X)))
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (IsIso.hom_inv_id (powerVertices P X)) (op ⦋1⦌)) f

end CobordismProgram.Powers
