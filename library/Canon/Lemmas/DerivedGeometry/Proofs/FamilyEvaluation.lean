import Canon.Lemmas.DerivedGeometry.PointEvaluationEquiv
import Canon.Lemmas.DerivedGeometry.Proofs.DGPointsSurjective

/-!
# Dg points over points with values in ordinary algebras

A family of points indexed by the nerve of a category lying over constant simplicial algebras has
at each object a dg point isomorphic to its value, and along every such isomorphism evaluation
identifies `H₀` of the dg algebra with the algebra of the object.

## Main results

* `DerivedGeometry.Prestack.exists_dgPoints_evaluation`
-/

universe v u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {C : Type (u + 1)} [Category.{u} C] {P : ObjectProperty (CommAlgCat.{u} k)}
  (F : C ⥤ P.FullSubcategory)

/-- **Evaluation at points over ordinary algebras.**  For a family `e` of points over constant
algebras, every value is isomorphic to the point under a dg point, and along every isomorphism
evaluation identifies `H₀` with the algebra. -/
theorem exists_dgPoints_evaluation
    (e : (nerve C : SSet.{u + 1}) ⟶ Limits.pullback Y.proj
      (nerveMap (P.ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
        animatedAlgebras.ofSimplicialAlgebraFunctor k))
    (he : e ≫ Limits.pullback.snd _ _ = nerveMap F) :
    (∀ A : C, ∃ w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
      Nonempty (SSet.hoObj w.1.1 ≅
        SSet.hoObj ((e ≫ Limits.pullback.fst _ _).app (op ⦋0⦌) (ComposableArrows.mk₀ A)))) ∧
    ∃ ι : ∀ (A : C) (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌),
        (SSet.hoObj w.1.1 ≅
          SSet.hoObj ((e ≫ Limits.pullback.fst _ _).app (op ⦋0⦌) (ComposableArrows.mk₀ A))) →
        (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 ≃ₐ[k] (F.obj A).1),
      ∀ A w a, dgPoints.IsEvaluationAlong a.hom (ι A w a).toAlgHom := by
  have h : ∀ A : C, Y.proj.app _
      ((e ≫ Limits.pullback.fst _ _).app (op ⦋0⦌) (ComposableArrows.mk₀ A)) =
      (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ ((Functor.const SimplexCategoryᵒᵖ).obj (F.obj A).1)) := fun A => by
    have h1 := congrArg (fun φ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ A))
      ((congrArg (e ≫ ·) Limits.pullback.condition).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) he)))
    refine h1.trans ?_
    exact congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)
  exact ⟨fun A => exists_dgPoint_iso Y _, fun A _ a => dgPoints.evaluationEquiv (h A) a,
    fun A _ a => dgPoints.isEvaluationAlong_evaluationEquiv (h A) a⟩

end DerivedGeometry.Prestack

end
