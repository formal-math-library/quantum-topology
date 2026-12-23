import Canon.AlgebraicTopology.Quasicategory.Shape
import Canon.Topology.Sheaves.LocalSystem.Monodromy


universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite

namespace TopCat.Sheaf

variable {X : TopCat.{u}}

def IsConstantOn (F : X.Sheaf (Type u)) (U : Opens X) : Prop :=
  ∃ (A : Type u) (η : A → F.presheaf.obj (op U)), ∀ (x : X) (hx : x ∈ U),
    Function.Bijective fun a => F.presheaf.germ U x hx (η a)

def IsLocallyConstantOfSets (F : X.Sheaf (Type u)) : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ F.IsConstantOn U

end TopCat.Sheaf

namespace CategoryTheory.EnrichedFunctor

variable {X : Type v} [EnrichedCategory SSet.{w} X] (π : EnrichedFunctor SSet.{w} SSet.{w} X)

noncomputable def shape (t : X) : SSet.{w} ⥤ SSet.{w} :=
  ForgetEnrichment.equivInverse SSet.{w} SSet.{w} ⋙ π.forget ⋙
    eCoyoneda SSet.{w} (ForgetEnrichment.of SSet.{w} t)

def HasConstantShape : Prop :=
  ∃ t : X, (∀ d : X, SSet.IsWeakEquivalence (toUnit (d ⟶[SSet.{w}] t))) ∧ IsOfConstantShape π t

def IsLocallyOfConstantShape : Prop :=
  ∀ U : X, IsOfConstantShape π U

def IsConstantObject (F : X) : Prop :=
  ∃ (K : SSet.{w}) (_ : SSet.KanComplex K)
    (e : ForgetEnrichment.of SSet.{w} (π.obj K) ⟶ ForgetEnrichment.of SSet.{w} F),
    ∀ d : X, SSet.IsWeakEquivalence (eHomWhiskerLeft SSet.{w} (ForgetEnrichment.of SSet.{w} d) e)

structure LocalTrivialization (t F : X) where
  ι : Type w
  U : ι → X
  covers : ∀ z : X, (∀ d : X, SSet.IsTruncatedKan (-1) (d ⟶[SSet.{w}] z)) →
    (∀ i, Nonempty (𝟙_ SSet.{w} ⟶ (U i ⟶[SSet.{w}] z))) →
      Nonempty (𝟙_ SSet.{w} ⟶ (t ⟶[SSet.{w}] z))
  K : ι → SSet.{w}
  kan : ∀ i, SSet.KanComplex (K i)
  P : ι → X
  toF : ∀ i, ForgetEnrichment.of SSet.{w} (P i) ⟶ ForgetEnrichment.of SSet.{w} F
  toU : ∀ i, ForgetEnrichment.of SSet.{w} (P i) ⟶ ForgetEnrichment.of SSet.{w} (U i)
  toK : ∀ i, ForgetEnrichment.of SSet.{w} (P i) ⟶ ForgetEnrichment.of SSet.{w} (π.obj (K i))
  isProduct_F : ∀ i (d : X), SSet.IsWeakEquivalence
    (lift (eHomWhiskerLeft SSet.{w} (ForgetEnrichment.of SSet.{w} d) (toF i))
      (eHomWhiskerLeft SSet.{w} (ForgetEnrichment.of SSet.{w} d) (toU i)))
  isProduct_K : ∀ i (d : X), SSet.IsWeakEquivalence
    (lift (eHomWhiskerLeft SSet.{w} (ForgetEnrichment.of SSet.{w} d) (toK i))
      (eHomWhiskerLeft SSet.{w} (ForgetEnrichment.of SSet.{w} d) (toU i)))

def IsLocallyConstantObject {t : X}
    (_ht : ∀ d : X, SSet.IsWeakEquivalence (toUnit (d ⟶[SSet.{w}] t))) (F : X) : Prop :=
  Nonempty (π.LocalTrivialization t F)

open SSet.modelCategoryQuillen HomotopicalAlgebra in
structure CanonicalGeometricMorphism (t : X) where
  shriek : EnrichedFunctor SSet.{w} X SSet.{w}
  shriek_kan : ∀ U, SSet.KanComplex (shriek.obj U)
  unit : ∀ U : X, 𝟙_ SSet.{w} ⟶ (U ⟶[SSet.{w}] π.obj (shriek.obj U))
  isLeftAdjoint : ∀ (U : X) (L : SSet.{w}) [SSet.KanComplex L], SSet.IsWeakEquivalence
    (π.map (shriek.obj U) L ≫ (λ_ _).inv ≫ unit U ▷ _ ≫
      eComp SSet.{w} U (π.obj (shriek.obj U)) (π.obj L))
  unit_natural : ∀ U V : X, (ρ_ _).inv ≫ _ ◁ unit V ≫
      eComp SSet.{w} U V (π.obj (shriek.obj V)) =
    shriek.map U V ≫ π.map (shriek.obj U) (shriek.obj V) ≫ (λ_ _).inv ≫ unit U ▷ _ ≫
      eComp SSet.{w} U (π.obj (shriek.obj U)) (π.obj (shriek.obj V))
  isTerminal : ∀ U : X, IsTerminal (U ⟶[SSet.{w}] t)
  psiStar : ∀ {K : SSet.{w}}, (K ⟶ shriek.obj t) → X
  counit : ∀ {K : SSet.{w}} (p : K ⟶ shriek.obj t), shriek.obj (psiStar p) ⟶ K
  counit_comp : ∀ {K : SSet.{w}} (p : K ⟶ shriek.obj t), counit p ≫ p =
    (eHomEquiv SSet.{w}).symm ((isTerminal (psiStar p)).from _ ≫ shriek.map (psiStar p) t)
  compare : ∀ (U : X) {K : SSet.{w}} (p : K ⟶ shriek.obj t), (U ⟶[SSet.{w}] psiStar p) ⟶
    pullback (eHomWhiskerLeft SSet.{w} (shriek.obj U) p)
      ((isTerminal U).from (𝟙_ SSet.{w}) ≫ shriek.map U t)
  compare_fst : ∀ (U : X) {K : SSet.{w}} (p : K ⟶ shriek.obj t), compare U p ≫ pullback.fst _ _ =
    shriek.map U (psiStar p) ≫ eHomWhiskerLeft SSet.{w} (shriek.obj U) (counit p)
  isRightAdjoint : ∀ (U : X) {K : SSet.{w}} (p : K ⟶ shriek.obj t) [Fibration p],
    SSet.IsWeakEquivalence (compare U p)

noncomputable def CanonicalGeometricMorphism.psiShriek {π} {t : X}
    (ψ : CanonicalGeometricMorphism π t) (U : X) : Over (ψ.shriek.obj t) :=
  Over.mk ((eHomEquiv SSet.{w}).symm ((ψ.isTerminal U).from _ ≫ ψ.shriek.map U t))

end CategoryTheory.EnrichedFunctor
