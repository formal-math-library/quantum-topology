import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.ZeroSphere

namespace SSet

namespace ZeroSphereSanity

open CategoryTheory Simplicial CartesianMonoidalCategory Opposite

universe u

/-- Evaluating the diagram vertex of an edge `E` of `S` at a vertex `k` of `Δ¹` gives the end `k`
of `E`. -/
theorem evalAt_diagramVertex (E : Spc.{u} _⦋1⦌) (k : Δ[1] _⦋0⦌) :
    (evalAt Spc.{u} k).app _ (diagramVertex (yonedaEquiv.symm E)) =
      (yonedaEquiv.symm E).app _ k := by
  unfold diagramVertex
  rw [← yonedaEquiv_comp]
  unfold evalAt
  rw [curry_evAt, lift_fst_assoc, yonedaEquiv_comp, yonedaEquiv_const]

/-- `S⁰` has exactly two simplices in every degree: it is the discrete two-point space. -/
theorem card_zeroSphereKan (n : SimplexCategoryᵒᵖ) :
    Nat.card (zeroSphereKan.{u}.obj.obj n) = 2 := by
  change Nat.card (ULift.{u} Bool) = 2
  rw [Nat.card_ulift, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- `S⁰` is not the point `Δ⁰`. -/
theorem zeroSphereKan_ne_ptK : zeroSphereKan.{u} ≠ ptK.{u} := by
  intro h
  have hT : ULift.{u} Bool = (Δ[0] : SSet.{u}).obj (op ⦋0⦌) :=
    congrArg (fun X : Kan.{u} => X.obj.obj (op ⦋0⦌)) h
  have hs := FinalPoint.stdSimplex_zero_subsingleton.{u} (op ⦋0⦌)
  rw [← hT] at hs
  exact Bool.false_ne_true (congrArg ULift.down (hs.elim (ULift.up false) (ULift.up true)))

/-- The `0`-end of the edge `Δ⁰ ⟶ S⁰` is the final vertex `Δ⁰` of `S`. -/
theorem zeroSphereEdge_source :
    (yonedaEquiv.symm zeroSphereEdge.{u}).app _ (stdSimplex.obj₀Equiv.symm 0) = pt.{u} :=
  vertex_ext _ _ rfl

/-- The `1`-end of the edge `Δ⁰ ⟶ S⁰` is not `Δ⁰`: its Kan complex is `S⁰`. -/
theorem zeroSphereEdge_target_ne_pt :
    (yonedaEquiv.symm zeroSphereEdge.{u}).app _ (stdSimplex.obj₀Equiv.symm 1) ≠ pt.{u} := by
  intro h
  exact zeroSphereKan_ne_ptK (congrArg (fun A : Spc.{u} _⦋0⦌ => A.obj ⟨⟨0⟩⟩) h)

/-- The map `Δ⁰ ⟶ S⁰` of the edge misses the point `true`: the basepoint `false` is adjoined
disjointly to the other point. -/
theorem zeroSphereEdge_map_ne_true (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (kanComplexNerve.edgeMap zeroSphereEdge.{u}).app _ v ≠ (ULift.up true : ULift.{u} Bool) := by
  intro h
  have hv : (kanComplexNerve.edgeMap zeroSphereEdge.{u}).app _ v =
      (ULift.up false : ULift.{u} Bool) := by
    change (yonedaEquiv.symm (ULift.up false : ULift.{u} Bool) :
      Δ[0] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)).app _ v = _
    rfl
  exact Bool.false_ne_true (congrArg ULift.down (hv.symm.trans h))

/-- `S⁰ ∈ S_*` is pointed at the final vertex `Δ⁰`: its source is `Δ⁰`. -/
theorem zeroSphere_source :
    (evalAt Spc.{u} (stdSimplex.obj₀Equiv.symm 0)).app _ zeroSphere.{u}.1 = pt.{u} :=
  (evalAt_diagramVertex _ _).trans zeroSphereEdge_source

/-- The forgetful functor `S_* ⟶ S` does not send `S⁰` to the point. -/
theorem forget_zeroSphere_ne_pt :
    (pointedObjectCategory.forget Spc.{u}).app _ zeroSphere.{u} ≠ pt.{u} := by
  intro h
  apply zeroSphereEdge_target_ne_pt
  exact (evalAt_diagramVertex _ _).symm.trans h

/-- `S⁰` is not the basepoint `id_{Δ⁰}` of `S_*`, for any proof that the basepoint lies in
`S_*`. -/
theorem zeroSphere_ne_basepoint (hm : BasepointMem.{u}) : zeroSphere.{u} ≠ basepoint hm := by
  intro h
  apply zeroSphereEdge_target_ne_pt
  have e := congrArg (fun v : infinityCategoryOfPointedSpaces.{u} _⦋0⦌ =>
    (evalAt Spc.{u} (stdSimplex.obj₀Equiv.symm 1)).app _ v.1) h
  refine (evalAt_diagramVertex _ _).symm.trans (e.trans ?_)
  exact evalAt_idPt _

end ZeroSphereSanity

end SSet
