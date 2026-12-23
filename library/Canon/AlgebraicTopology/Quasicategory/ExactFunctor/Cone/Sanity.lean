import Canon.AlgebraicTopology.Quasicategory.ExactFunctor.Cone

universe u

open CategoryTheory Simplicial

namespace SSet

/-- Computed value: the reversal `Δ[1]ᵒᵖ ≅ Δ[1]` sends the vertex `0` to the vertex `1`. -/
theorem stdSimplexOpIso_one_vertex_zero :
    (stdSimplexOpIso.{u} 1).hom.app _ (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) =
      stdSimplex.obj₀Equiv.symm 1 :=
  stdSimplexOpIso_hom_vertex 1 0

/-- Non-example: the reversal `Δ[1]ᵒᵖ ≅ Δ[1]` does not fix the vertex `0`. -/
theorem stdSimplexOpIso_one_vertex_zero_ne :
    (stdSimplexOpIso.{u} 1).hom.app _ (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) ≠
      stdSimplex.obj₀Equiv.symm 0 := by
  rw [stdSimplexOpIso_one_vertex_zero]
  intro h
  exact absurd (stdSimplex.obj₀Equiv.symm.injective h) (by decide)

/-- The identity of a simplicial set is left exact. -/
theorem isLeftExact_id' (X : SSet.{u}) : IsLeftExact (𝟙 X) := by
  unfold IsLeftExact
  rw [CategoryTheory.Functor.map_id]
  intro K _ p c hc
  rw [MapsToColimit, Category.comp_id]
  exact ⟨c, by simp, rfl, hc⟩

/-- Characterisation: the identity sends limit cones over finite diagrams to limit cones, through
`SSet.coneSpaceMap`. -/
theorem isLimitCone_coneSpaceMap_id (X K : SSet.{u}) [K.Finite] (p : K ⟶ X)
    (c : (coneSpace p) _⦋0⦌) (hc : IsLimitCone c) :
    IsLimitCone ((coneSpaceMap (𝟙 X) p).app _ c) :=
  (isLeftExact_id' X).isLimitCone_coneSpaceMap K p c hc

/-- Characterisation: a terminal vertex of `Q` is an initial vertex of `Qᵒᵖ`, and back. -/
theorem isHomTerminal_iff_op (Q : SSet.{u}) (v : Q _⦋0⦌) :
    IsHomTerminal Q v ↔ IsHomInitial Q.op (opObjEquiv.symm v) :=
  isHomTerminal_iff_isHomInitial_op Q v

end SSet
