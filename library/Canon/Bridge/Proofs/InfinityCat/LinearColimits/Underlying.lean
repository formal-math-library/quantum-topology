import Canon.Lemmas.InfinityCat.ConservativeReflection
import Canon.Lemmas.InfinityCat.LinearConservative
import Canon.Lemmas.InfinityCat.SectionFibreRestriction

/-!
# Linear functors on the underlying infinity-categories

The linear functors with a property map to the functors of the underlying infinity-categories,
the fibres over `[0]`, by restriction.  This map carries a linear functor to its underlying
functor and reflects invertible edges.

## Main definitions and results

* `InfinityCat.linearFunctorsUnderlying`: the restriction.
* `InfinityCat.cocontinuousLinearFunctorsUnderlying`: its case of colimit-preserving functors.
* `InfinityCat.homOfVertex_linearFunctorsUnderlying`: its values are the underlying functors.
* `InfinityCat.isInvertibleEdge_of_map_linearFunctorsUnderlying`: it reflects invertibility.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : N ⟶ A}
  {P : (M ⟶ N) → Prop}

/-- A family of linear functors lies over `N(Δᵒᵖ)`. -/
theorem uncurry_linearFunctorsOn_comp :
    MonoidalClosed.uncurry (linearFunctorsOn p r r' P).ι ≫ r' ≫ p = fst _ _ ≫ r ≫ p := by
  have hle : linearFunctorsOn p r r' P ≤ sections r' r := inf_le_left.trans inf_le_left
  have h := uncurry_sections_comp (Subcomplex.homOfLE hle)
  rw [Subcomplex.homOfLE_ι] at h
  rw [← Category.assoc, h, Category.assoc]

variable (p r r' P) in
/-- The linear functors with a property, restricted to the underlying infinity-categories. -/
noncomputable abbrev linearFunctorsUnderlying :
    (linearFunctorsOn p r r' P : SSet.{u}) ⟶
      (ihom (tensoredUnderlying p r : SSet.{u})).obj (tensoredUnderlying p r' : SSet.{u}) :=
  restrictToFibre (linearFunctorsOn p r r' P) uncurry_linearFunctorsOn_comp
    (NDelta.pt fun _ => ⦋0⦌)

variable (p r r') in
/-- The colimit-preserving linear functors, restricted to the underlying infinity-categories. -/
noncomputable abbrev cocontinuousLinearFunctorsUnderlying :
    (cocontinuousLinearFunctors.{w} p r r' : SSet.{u}) ⟶
      (ihom (tensoredUnderlying p r : SSet.{u})).obj (tensoredUnderlying p r' : SSet.{u}) :=
  linearFunctorsUnderlying p r r' fun F =>
    ∃ h : IsLinearFunctor p r r' F, SSet.PreservesSmallColimits.{w} h.underlying

/-- The restriction of a linear functor is its underlying functor. -/
theorem homOfVertex_linearFunctorsUnderlying (x : (linearFunctorsOn p r r' P : SSet.{u}) _⦋0⦌)
    (h : IsLinearFunctor p r r' ((homVertexEquiv M N).symm x.1)) :
    homOfVertex ((linearFunctorsUnderlying p r r' P).app _ x) = h.underlying :=
  (cancel_mono (tensoredUnderlying p r').ι).1 (homOfVertex_restrictToFibre x)

/-- An edge of linear functors with invertible image among the functors of the underlying
infinity-categories is invertible. -/
theorem isInvertibleEdge_of_map_linearFunctorsUnderlying [InnerFibration r']
    (hN : IsLeftTensored p r') (hM : IsCoCartesianFibration (r ≫ p))
    {x y : (linearFunctorsOn p r r' P : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (he : IsInvertibleEdge (e.map (linearFunctorsUnderlying p r r' P))) : IsInvertibleEdge e := by
  refine isInvertibleEdge_linearFunctorsOn_of_underlying hN hM e fun m => ?_
  have h₁ := (he.map (SSet.evalAt (tensoredUnderlying p r' : SSet.{u}) m)).map
    (tensoredUnderlying p r').ι
  refine isInvertibleEdge_of_edge_eq ?_ h₁
  refine (congrArg (fun φ : (linearFunctorsOn p r r' P : SSet.{u}) ⟶ N => φ.app _ e.edge)
    (restrictToFibre_evalAt (hZ := uncurry_linearFunctorsOn_comp (P := P)) m)).trans ?_
  rw [MonoidalClosed.uncurry_natural_left, lift_whiskerLeft_assoc]
  conv_lhs => rw [← SSet.yonedaEquiv.apply_symm_apply e.edge]
  rw [← SSet.yonedaEquiv_comp]
  congr 1

end InfinityCat
