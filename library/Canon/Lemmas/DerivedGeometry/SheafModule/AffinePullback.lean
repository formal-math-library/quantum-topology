import Canon.Lemmas.FurtherNotions.WeaklyAffine.DGCategory

/-!
# Pullback of sheaves between affine prestacks

Let the prestack `Y` have a strongly initial dg point, as an affine prestack has.  Then a sheaf on
`Y` is its value there, a module over the algebra of the point, and the pullback of sheaves along a
map to `Y` is the base change of this module.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.1.

## Main results

* `DerivedGeometry.Prestack.exists_pullback_evaluation_baseChange`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace DerivedGeometry.Prestack

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [CommRing k]

/-- **Pullback is base change.**  Let `f : X ⟶ Y` be a map of prestacks and let the dg point `y` of
`Y` be strongly initial.  At every dg point `x` of `X` the pullback of a sheaf on `Y` is the base
change of its value at `y` along a map from the algebra of `y` to that of `x`; this identification
is one of symmetric monoidal functors. -/
theorem exists_pullback_evaluation_baseChange [Algebra ℚ k] {X Y : Prestack k} (f : X ⟶ Y)
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    (x : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    ∃ (e : SSet.Edge ((dgPoints.algebra Y).app _ y) ((dgPoints.algebra X).app _ x))
      (F : (fibre (moduleFamilyToAlgebra k) ((dgPoints.algebra Y).app _ y) : SSet.{u + 1}) ⟶
        fibre (moduleFamilyToAlgebra k) ((dgPoints.algebra X).app _ x)),
      IsAssociatedFunctor (moduleFamilyToAlgebra k) e F ∧
      IsSymMonFunctor (modProj ((dgPoints.algebra Y).app _ y))
        (modProj ((dgPoints.algebra X).app _ x)) F ∧
      AreNaturallyEquivalentOver (modProj ((dgPoints.algebra X).app _ x))
        (evaluation Y y ≫ F) (Prestack.pullback f ≫ evaluation X x) := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  obtain ⟨ε⟩ := hy.nonempty_edge ((dgPointsMap f).app _ x)
  let e : SSet.Edge ((dgPoints.algebra Y).app _ y) ((dgPoints.algebra X).app _ x) :=
    ε.map (dgPoints.algebra Y)
  obtain ⟨_, F, h₁, h₂, h₀, hF, hc⟩ := hM.exists_fibre_transport e
  obtain ⟨hFa, hFm⟩ := IsCoCartesianFibration.isAssociatedFunctor_isSymMonFunctor_of_transport
    hM h₁ h₂ h₀ hF hc
  have hPE := hM.areNaturallyEquivalentOver_eval_edge ε (f := e) rfl hFa hFm
    (E := evaluation Y y) (E' := Prestack.pullback f ≫ evaluation X x) (Subcomplex.lift_ι _ _)
    ((Category.assoc _ _ _).trans ((pullback_evaluation_ι f x).trans (Subcomplex.lift_ι _ _)))
  exact ⟨e, F, hFa, hFm, hPE⟩

end DerivedGeometry.Prestack
