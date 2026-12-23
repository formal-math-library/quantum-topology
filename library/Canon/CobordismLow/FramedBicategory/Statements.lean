import Canon.CobordismLow.Framed.Examples
import Canon.CobordismLow.Framed.SymmetricMonoidal
import Canon.CobordismLow.FramedBicategory.Evaluation

/-!
# The framed cobordism hypothesis in dimension two, for bicategories

* `CobordismLow.framedBord_cobordismHypothesis`: two-dimensional framed field theories with
  values in a symmetric monoidal bicategory are classified by its fully dualizable objects.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory

namespace CobordismLow

/-- The framed cobordism hypothesis in dimension two. Let `M` be any symmetric monoidal
bicategory and let `pt₊` be the standard positively framed point `FramedPoints.positive` of the
framed bordism bicategory `framedBord`. Then `pt₊` is fully dualizable, and evaluation at it takes
each symmetric monoidal homomorphism `framedBord → M` to a fully dualizable object, each symmetric
monoidal transformation to an equivalence and each symmetric monoidal modification to an
invertible 2-cell. The homomorphism that it induces from the bicategory of these homomorphisms,
transformations and modifications to the core `K` of the fully dualizable objects of `M` is an
equivalence of bicategories. The manifolds of `framedBord` carry collars and frames of their
stabilised tangent bundles in place of halos.

Catalogue: qt-thm-w-framed-cobordism-hypothesis-for-bicategories -/
theorem framedBord_cobordismHypothesis (M : SymMonBicat.{w, v, u}) :
    ∃ hx : framedBord.monoidal.IsFullyDualizableObject FramedPoints.positive,
      (∀ Z : SymmetricMonoidalHomomorphism framedBord M,
        M.monoidal.IsFullyDualizableObject
          ((evaluation framedBord M FramedPoints.positive).obj Z)) ∧
      (∀ ⦃Z Z' : SymmetricMonoidalHomomorphism framedBord M⦄ (θ : Z ⟶ Z'),
        ∃ e : Bicategory.Equivalence _ _,
          e.hom = (evaluation framedBord M FramedPoints.positive).map θ) ∧
      (∀ ⦃Z Z' : SymmetricMonoidalHomomorphism framedBord M⦄ ⦃θ θ' : Z ⟶ Z'⦄ (m : θ ⟶ θ'),
        IsIso ((evaluation framedBord M FramedPoints.positive).map₂ m)) ∧
      (evaluationToCore framedBord M FramedPoints.positive hx).IsEquivalence :=
  sorry

end CobordismLow
