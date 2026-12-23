import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelRigidity

/-!
# The images of the classes of a homotopy

The classes of the components of a homotopy upstairs lie over the images of the homotopy below in
the nerve of any category.

## Main results

* `InfinityCat.mk₁_indexFunctor_map_componentClassTransformation`: the images of the classes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MapEdge (component)

noncomputable section

namespace InfinityCat

variable {J : Type (u + 1)} [SmallCategory J] {K B : SSet.{u + 1}} [Quasicategory K]
  {D : Type (u + 1)} [Category.{u} D] (π : B ⟶ nerve D) {q : K ⟶ B}

/-- The image of the class of a component is that of the component. -/
theorem mk₁_indexFunctor_map_componentClassTransformation {F G : nerve J ⟶ K}
    (H : nerve J ⊗ Δ[1] ⟶ K) (h₀ : ι₀ ≫ H = F) (h₁ : ι₁ ≫ H = G) (j : J) :
    ComposableArrows.mk₁
        ((indexFunctor (q ≫ π)).map ((componentClassTransformation H h₀ h₁).app j)) =
      π.app _ (SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫ H ≫ q)) := by
  refine ((congrArg ComposableArrows.mk₁ (indexFunctor_map _ _)).trans
    (mk₁_arrowBelow _ _)).trans ?_
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

/-- Over a known homotopy the image of the class is that of its component. -/
theorem mk₁_indexFunctor_map_of_lift {F G : nerve J ⟶ K} (H : nerve J ⊗ Δ[1] ⟶ K)
    (h₀ : ι₀ ≫ H = F) (h₁ : ι₁ ≫ H = G) {η : nerve J ⊗ Δ[1] ⟶ B} (hH : H ≫ q = η) (j : J)
    {d : B _⦋1⦌}
    (hd : SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫ η) = d) :
    ComposableArrows.mk₁
        ((indexFunctor (q ≫ π)).map ((componentClassTransformation H h₀ h₁).app j)) =
      π.app _ d := by
  subst hH hd
  exact mk₁_indexFunctor_map_componentClassTransformation π H h₀ h₁ j

end InfinityCat
