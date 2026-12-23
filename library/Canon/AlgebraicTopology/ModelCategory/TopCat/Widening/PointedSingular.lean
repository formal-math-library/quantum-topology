import Canon.AlgebraicTopology.ModelCategory.TopCat

namespace ModelCategoryTopCat.PointedSingularWidening

open CategoryTheory

/-- The indiscrete two-point space `{false, true}` (every subset of it other than `∅` and the
whole space fails to be open), pointed at `true`, as an object of `Top*`. -/
def indiscreteTwo : Under (TopCat.of PUnit.{1}) :=
  Under.mk (@TopCat.ofHom PUnit Bool _ ⊤ (@ContinuousMap.const PUnit Bool _ ⊤ true))

/-- The pointed singular complex of the indiscrete two-point space: its basepoint `n`-simplex is
the constant map `Δⁿ → {false, true}` at the basepoint `true`.
Catalogue: ht-def-pointed-geometric-realization-and-singular-complex-adjunctio. -/
theorem toPointedSSet_indiscreteTwo_basepoint (n : SimplexCategoryᵒᵖ) :
    TopCat.toSSetObjEquiv indiscreteTwo.right n
        ((TopCat.toPointedSSet.{0}.obj indiscreteTwo).hom.app n PUnit.unit) =
      @ContinuousMap.const _ Bool _ ⊤ true :=
  ContinuousMap.ext fun _ => rfl

/-- The realization–singular adjunction holds at the indiscrete two-point space: pointed maps
`|X| → Y` correspond bijectively to pointed maps `X → Sing Y`, for every pointed simplicial set
`X`.
Catalogue: ht-def-pointed-geometric-realization-and-singular-complex-adjunctio. -/
theorem pointedSSetTopAdj_indiscreteTwo (X : PointedSSet.{0}) :
    Nonempty ((PointedSSet.toTop.obj X ⟶ indiscreteTwo) ≃
      (X ⟶ TopCat.toPointedSSet.obj indiscreteTwo)) :=
  ⟨pointedSSetTopAdj.homEquiv X indiscreteTwo⟩

/-- The indiscrete two-point space is not weak Hausdorff: the image `{true}` of the one-point
compact Hausdorff space is not closed. So it is no object of `T*`, whose objects are weak
Hausdorff.
Catalogue: ht-def-pointed-geometric-realization-and-singular-complex-adjunctio. -/
theorem not_weakHausdorffSpace_indiscreteTwo :
    ¬ WeakHausdorffSpace.{0} indiscreteTwo.right := by
  intro h
  have hc := @WeakHausdorffSpace.isClosed_range Bool ⊤ h (CompHaus.of PUnit)
    (@ContinuousMap.const _ Bool _ ⊤ true)
  have ho := @IsClosed.isOpen_compl Bool ⊤ _ hc
  have hfalse : false ∈ (Set.range (@ContinuousMap.const (CompHaus.of PUnit) Bool _ ⊤ true))ᶜ :=
    fun ⟨_, hx⟩ => Bool.noConfusion (show true = false from hx)
  have htrue : true ∈ Set.range (@ContinuousMap.const (CompHaus.of PUnit) Bool _ ⊤ true) :=
    ⟨PUnit.unit, rfl⟩
  rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h0 | h1
  · rw [h0] at hfalse
    exact hfalse
  · have ht : true ∈ (Set.range (@ContinuousMap.const (CompHaus.of PUnit) Bool _ ⊤ true))ᶜ := by
      rw [h1]
      exact Set.mem_univ true
    exact ht htrue

/-- The printed case: on `T*` the module's singular functor is the source's, `Sing` of the
underlying pointed space.
Catalogue: ht-def-pointed-geometric-realization-and-singular-complex-adjunctio. -/
theorem toPointedSSet_printed :
    PointedCGWHTop.toPointedSSet.{0, 0} =
      PointedCGWHTop.toPointedTop.{0, 0} ⋙ TopCat.toPointedSSet.{0} :=
  rfl

end ModelCategoryTopCat.PointedSingularWidening
