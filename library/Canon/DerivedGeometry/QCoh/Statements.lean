import Canon.DerivedGeometry.QCohFunctor
import Canon.InfinityCat.ClassifyingFibration
import Canon.InfinityCat.ConeLeg
import Canon.InfinityCat.PreservesLimits
import Canon.InfinityCat.StronglyInitial
import Canon.InfinityCat.SymmetricMonoidalFamily
import Canon.InfinityCat.TensorColimits
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.AlgebraicTopology.Quasicategory.Stable

/-!
# Quasi-coherent sheaves are the limit of modules over points

The step of geometric Langlands that fixes quasi-coherent sheaves on prestacks.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace DerivedGeometry

/-- Quasi-coherent sheaves are the limit of modules over points.  Let `k` be a field of
characteristic zero, the dg algebras being a model of the animated algebras; the module family
transports along this model to one over animated algebras.  For a prestack `Y`:
`QCoh Y` is the limit of the module categories over the points, for any diagram that classifies
the module family pulled back to the points, with evaluations as projections; it agrees with the
coCartesian sections over the left fibration of `Y` of the module family over animated algebras;
it is stable, has the colimits small in the lower universe, detected by the evaluations, and is
symmetric monoidal, pointwise and with a tensor product preserving these colimits in each
variable.  Pullback is symmetric monoidal and preserves them.  For `Spec A` evaluation at a dg point over its
identity point, that is, over a point initial among all, is a symmetric monoidal equivalence
with the modules, and such dg points exist.  The
functor `QCoh` carries colimits of prestacks to limits of infinity-categories.

Catalogue: qt-thm-w-gl-quasi-coherent-sheaves-are-the-limit
First proved or stated (we believe): Lurie (2004), Derived Algebraic Geometry (PhD thesis); Lurie (2011), Derived Algebraic Geometry VIII: Quasi-Coherent Sheaves and Tannaka Duality Theorems. -/
theorem qcoh_is_limit_over_points (k : Type u) [Field k] [CharZero k] :
    IsEquivalence (toAnimated k) ∧
    (∃ (X : SSet.{u + 1}) (q : X ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1})
        (j : moduleFamily k ⟶ X), IsCoCartesianFamily q ∧ IsEquivalence j ∧
          j ≫ q = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1}) ∧
    (∀ Y : Prestack k,
      (∃ (p : SSet.uliftFunctor.{u + 2, u + 1}.obj (Prestack.dgPoints Y : SSet.{u + 1}) ⟶
          CatInfty.{u + 1}) (e : catElements p ⟶ Prestack.modulesOverPoints Y),
        IsClassifyingEquivalence p (Prestack.modulesOverPoints.proj Y) e) ∧
      (∀ (p : SSet.uliftFunctor.{u + 2, u + 1}.obj (Prestack.dgPoints Y : SSet.{u + 1}) ⟶
          CatInfty.{u + 1}) (e : catElements p ⟶ Prestack.modulesOverPoints Y),
        IsClassifyingEquivalence p (Prestack.modulesOverPoints.proj Y) e →
          Nonempty (DiagramLimit p) ∧
          ∀ c : DiagramLimit p,
            ∃ θ : (CatInfty.obj c.apex).obj ⟶ (Prestack.QCoh Y : SSet.{u + 1}),
              IsEquivalence θ ∧ ∀ y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌,
                AreNaturallyEquivalentOver (moduleFamilyProj k)
                  (θ ≫ (Prestack.QCoh Y).ι ≫ Prestack.evaluation Y y ≫ (Mod _).ι)
                  ((CatInfty.functor (c.leg ⟨y⟩)).hom ≫ catElements.inclusion p y ≫ e ≫
                    Prestack.modulesOverPoints.module Y)) ∧
      (∀ (X : SSet.{u + 1}) (q : X ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1})
        (j : moduleFamily k ⟶ X), IsCoCartesianFamily q → IsEquivalence j →
          j ≫ q = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1} →
        ∃ Φ : (Prestack.QCohTensor Y : SSet.{u + 1}) ⟶
            (coCartesianSections q (Y.proj ▷ NFin.{u + 1}) : SSet.{u + 1}),
          IsEquivalence Φ ∧
          IsSymMonFunctor (Prestack.qcohProj Y)
            (coCartesianSectionsProj q (Y.proj ▷ NFin.{u + 1})) Φ ∧
          ∀ y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌,
            AreNaturallyEquivalentOver q (Prestack.evaluation Y y ≫ (Mod _).ι ≫ j)
              (Φ ≫ coCartesianSectionsEval q (Y.proj ▷ NFin.{u + 1}) y.1.1)) ∧
      IsStableCategory (Prestack.QCoh Y : SSet.{u + 1}) ∧
      HasSmallColimits.{u} (Prestack.QCoh Y : SSet.{u + 1}) ∧
      (∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
        (d : K ⊗ Δ[1] ⟶ (Prestack.QCoh Y : SSet.{u + 1}))
        (x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌), ι₁ ≫ d = const x →
          (InfinityCat.IsColimitCocone d x ↔
            ∀ y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌,
              InfinityCat.IsColimitCocone (d ≫ Prestack.underlyingEvaluation Y y)
                ((Prestack.underlyingEvaluation Y y).app _ x))) ∧
      IsSymmetricMonoidal (Prestack.qcohProj Y) ∧
      (∀ y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌,
        IsSymMonFunctor (Prestack.qcohProj Y) (modProj _) (Prestack.evaluation Y y)) ∧
      ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) →
        IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (Prestack.qcohProj Y)) ∧
    (∀ (X Y : Prestack k) (f : X ⟶ Y),
      IsSymMonFunctor (Prestack.qcohProj Y) (Prestack.qcohProj X) (Prestack.pullback f) ∧
        PreservesSmallColimits.{u} (Prestack.underlyingPullback f)) ∧
    (∀ A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌,
      (∃ y : (Prestack.dgPoints (Prestack.Spec A) : SSet.{u + 1}) _⦋0⦌,
        IsStronglyInitial y.1.1) ∧
      ∀ y : (Prestack.dgPoints (Prestack.Spec A) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y.1.1 →
        IsSymMonFunctor (Prestack.qcohProj (Prestack.Spec A)) (modProj _)
            (Prestack.evaluation (Prestack.Spec A) y) ∧
          IsEquivalence (Prestack.evaluation (Prestack.Spec A) y)) ∧
    ∃ h : ∀ Y : Prestack k, Quasicategory (Prestack.QCoh Y : SSet.{u + 1}),
      InfinityCat.PreservesSmallLimits.{u + 1} (qcohFunctor h) := sorry

end DerivedGeometry
