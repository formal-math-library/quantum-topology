/-
Values of derived push-forwards at objects with freely presented morphisms.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Exactness
import Canon.Lemmas.ChainFactorization.ClosedSector.GradedHomology
import Canon.Lemmas.ChainFactorization.DerivedExtension.Pushforward

/-!
# Values of derived push-forwards

At an object `b` for which the functor `a ↦ B(f a, b)` is freely presented, every derived
push-forward of a module `Φ` has the homology of the tensor product of that functor with `Φ`
itself: no resolution is needed there.

* `ClosedSector.hasHomology_derivedPushforward`: the theorem.
-/

universe u

noncomputable section

namespace ChainFactorization.ClosedSector

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory DerivedExtension AnnulusFreeness

variable {K : Type u} [Field K] {A : Type u} [Category.{u} A] [Preadditive A] [Linear K A]
  [ChainDGCategory K A] [DGSymmetricMonoidalCategory K A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear K B] [ChainDGCategory K B] [DGSymmetricMonoidalCategory K B]
  {f : DGSymmetricMonoidalFunctor K A B} (s : Splitting f)

/-- At a freely presented object the push-forward keeps all quasi-isomorphisms. -/
theorem isHomologyIso_pushforwardMap_app {M M' : LeftModule.{u, u, u, u} K A} {φ : M ⟶ M'}
    (hφ : quasiIso φ) {b : B} (F : FreePresentation (homFunctor f b)) :
    IsHomologyIso ((inducedModule s (RelMorphisms.top K A) M).d b)
      ((inducedModule s (RelMorphisms.top K A) M').d b)
      (LeftModule.Hom.app (pushforwardMap s φ) b) := by
  have hT : ∀ N : LeftModule.{u, u, u, u} K A, IsHomologyIso (coendD (homFunctor f b) N)
      ((inducedModule s (RelMorphisms.top K A) N).d b) (coendToInduced f N b) := fun N =>
    IsHomologyIso.of_bijective (LinearMap.ext (coendToInduced_coendD N b))
      (bijective_coendToInduced N b)
  refine IsHomologyIso.of_comp_right (LinearMap.ext fun z => (pushforwardMap s φ).d_app z) (hT M) ?_
  convert (F.isHomologyIso_coendMapRight hφ).comp (hT M') using 1
  refine coend_hom_ext fun a p g _ x => ?_
  show LeftModule.Hom.app (pushforwardMap s φ) b
      (coendToInduced f M b (coendClass (homFunctor f b) M a g x)) =
    coendToInduced f M' b (coendMapRight (homFunctor f b) φ (coendClass (homFunctor f b) M a g x))
  refine (congrArg (LeftModule.Hom.app (pushforwardMap s φ) b)
    (coendToInduced_class M b a g x)).trans ((pushforwardMap_class s φ b a g x).trans ?_)
  rw [coendMapRight_coendClass, coendToInduced_class]

/-- **The value of a derived push-forward** at a freely presented object has the homology of the
push-forward of the module itself. -/
theorem hasHomology_derivedPushforward {Φ P : LeftModule.{u, u, u, u} K A} {p : P ⟶ Φ}
    {E : LeftModule.{u, u, u, u} K B} {η : P ⟶ (restrict f).obj E}
    (h : IsDerivedPushforward f p E η) {b : B} (F : FreePresentation (homFunctor f b))
    {H : ℤ → ModuleCat.{u} K}
    (hH : HasHomology (inducedModule s (RelMorphisms.top K A) Φ).toComplexFamily b H) :
    HasHomology E.toComplexFamily b H :=
  (hH.comap (g := LeftModule.Hom.app (pushforwardMap s p) b)
      (fun hx => (pushforwardMap s p).app_mem hx)
      (isHomologyIso_pushforwardMap_app s h.2.1 F)).map
    (g := LeftModule.Hom.app (pushforwardIso s h.2.2).hom b)
    (fun hx => (pushforwardIso s h.2.2).hom.app_mem hx)
    (quasiIso_of_isIso (pushforwardIso s h.2.2).hom b)

end ChainFactorization.ClosedSector
