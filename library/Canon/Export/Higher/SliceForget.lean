import Canon.AlgebraicTopology.Quasicategory.JoinSlice

/-!
# The projection from the slice over a vertex

The slice `C/x` maps to `C` by restricting a map `Δ[n] ⋆ Δ[0] ⟶ C` to `Δ[n]`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion)

namespace Export

/-- The projection `C/x ⟶ C` from the slice over a vertex `x`: a simplex, given by a map
`Δ[n] ⋆ Δ[0] ⟶ C` sending the cone point to `x`, goes to its restriction to `Δ[n]`, which is its
component at the empty simplex of `Δ[0]`.

See more: lurie-htt p.60 ; lurie-htt p.78 -/
noncomputable def sliceOverVertexForget {C : SSet.{u}} (x : C _⦋0⦌) :
    SSet.sliceOverVertex x ⟶ C where
  app n := ↾fun η ↦
    (equivAugmentedSimplicialObject.inverse.obj
      ((SimplicialObject.trivAugmentation _).obj C)).map (ρ_ (inclusion.obj n.unop)).inv.op
        (η.1.app (op WithInitial.star) (Limits.Types.terminalIso.inv PUnit.unit))
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun η ↦ ?_
    let C' := equivAugmentedSimplicialObject.inverse.obj
      ((SimplicialObject.trivAugmentation _).obj C)
    let y : C'.obj (op (inclusion.obj n.unop ⊗ WithInitial.star)) :=
      η.1.app (op WithInitial.star) (Limits.Types.terminalIso.inv PUnit.unit)
    change C'.map (ρ_ (inclusion.obj m.unop)).inv.op
        (C'.map (inclusion.map θ.unop ▷ WithInitial.star).op y) =
      C'.map (inclusion.map θ.unop).op (C'.map (ρ_ (inclusion.obj n.unop)).inv.op y)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    exact congrArg (fun g ↦ C'.map g.op y)
      (MonoidalCategory.rightUnitor_inv_naturality (inclusion.map θ.unop)).symm

end Export
