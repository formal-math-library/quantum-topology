import Canon.Lemmas.ComplementaryLemmas.BettiAction.Coherence
import Canon.Lemmas.ComplementaryLemmas.BettiAction.HomotopyEndofunctor
import Canon.Lemmas.ComplementaryLemmas.BettiAction.HomotopyTensor
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# The action of representations on complexes along a local system

An action of modules on a category `C` and a local system with group `G` on `X` give an action of
`Rep(G)` on `C`. Over a field vector spaces act on the homotopy category of complexes by the tensor
product, so `Rep(G)` acts on it along every local system.

## Main definitions

* `ComplementaryLemmas.monodromyAction`: the action along a local system.
* `ComplementaryLemmas.complexEndofunctor`: the monoidal functor `M ↦ − ⊗ M`, linear and cocontinuous.
* `ComplementaryLemmas.complexAction`: the action on complexes.
-/

universe w u₁ u₂ u₃ u₄ v₄

noncomputable section

open CategoryTheory GeometricLanglands Limits

namespace ComplementaryLemmas

section General

variable {k : Type u₁} [CommRing k] {G : Type u₂} [Group G] {X : Type u₃} [TopologicalSpace X]
  {C : Type u₄} [Category.{v₄} C] [Preadditive C] [Linear k C]
  (Φ : ModuleCat.{u₁} k ⥤ LinearCocontinuousEndofunctor k C) [Φ.Additive] [Φ.Linear k]
  [PreservesColimitsOfSize.{u₁, u₁} Φ] [Φ.Monoidal]

/-- The action of `Rep(G)` along a local system `σ` with group `G` on `X`, for an action of modules
on `C`. -/
def monodromyAction (σ : FundamentalGroupoid X ⥤ SingleObj G) : BettiAction.{w} k G X C where
  app := monodromyApp Φ σ
  additive I := inferInstanceAs (monodromyFunctor (powerLocalSystem σ I.as) Φ).Additive
  linear I := inferInstanceAs ((monodromyFunctor (powerLocalSystem σ I.as) Φ).Linear k)
  preservesColimits I := inferInstanceAs (PreservesColimitsOfSize.{u₁, u₁}
    (monodromyFunctor (powerLocalSystem σ I.as) Φ))
  naturality := monodromyAppNaturality Φ σ
  naturality_id := monodromyApp_naturality_id Φ σ
  naturality_comp := monodromyApp_naturality_comp Φ σ
  monoidal I := monodromyFunctorMonoidal (powerLocalSystem σ I.as) Φ
  naturality_isMonoidal f := isMonoidal_monodromyNaturality Φ σ f.as.hom

end General

section Complexes

attribute [local instance] endofunctorMonoidalCategory

variable (k : Type u₁) [CommRing k]
  (P : ObjectProperty (HomotopyCategory (ModuleCat.{u₁} k) (ComplexShape.up ℤ))) (hP : ∀ K, P K)

/-- The functor `M ↦ − ⊗ M` to the endofunctors of the homotopy category of complexes. -/
def complexTensor : ModuleCat.{u₁} k ⥤ P.FullSubcategory ⥤ P.FullSubcategory :=
  tensorEndofunctor (linearEndofunctor k (ModuleCat.{u₁} k)) linearEndofunctor_tensorRight ⋙
    homotopyEndofunctor k _ _ ⋙ restrictEndofunctor P hP

instance : (complexTensor k P hP).Monoidal := by
  unfold complexTensor
  infer_instance

/-- The functor `− ⊗ M` on the homotopy category preserves colimits. -/
theorem preservesColimits_mapHomotopyCategory (M : ModuleCat.{u₁} k) : PreservesColimits
    ((MonoidalCategory.tensorRight M).mapHomotopyCategory (ComplexShape.up ℤ)) := by
  let adj : MonoidalCategory.tensorRight M ⊣ ihom M :=
    (ihom.adjunction M).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight M)
  have : (ihom M).Additive := adj.right_adjoint_additive
  exact (homotopyAdjunction adj (ComplexShape.up ℤ)).leftAdjoint_preservesColimits

include hP in
/-- The full subcategory of all objects is the category. -/
theorem isEquivalence_ι : P.ι.IsEquivalence where
  essSurj := ⟨fun K => ⟨⟨K, hP K⟩, ⟨Iso.refl _⟩⟩⟩

/-- The functor `− ⊗ M` on complexes is linear and preserves colimits. -/
theorem prop_complexTensor (M : ModuleCat.{u₁} k) :
    linearCocontinuousEndofunctors k P.FullSubcategory ((complexTensor k P hP).obj M) := by
  let T := (MonoidalCategory.tensorRight M).mapHomotopyCategory (ComplexShape.up ℤ)
  refine ⟨⟨⟨fun {K L f g} => ObjectProperty.hom_ext _ (T.map_add (f := f.hom) (g := g.hom))⟩,
    ⟨fun f r => ObjectProperty.hom_ext _ (T.map_smul r f.hom)⟩⟩, ?_⟩
  have := isEquivalence_ι k P hP
  have := preservesColimits_mapHomotopyCategory k M
  have : PreservesColimits ((complexTensor k P hP).obj M ⋙ P.ι) :=
    inferInstanceAs (PreservesColimits (P.ι ⋙ T))
  exact preservesColimits_of_reflects_of_preserves _ P.ι

/-- **Modules as endofunctors of complexes**: the functor `M ↦ − ⊗ M`. -/
def complexEndofunctor :
    ModuleCat.{u₁} k ⥤ LinearCocontinuousEndofunctor k P.FullSubcategory :=
  (linearCocontinuousEndofunctors k P.FullSubcategory).lift (complexTensor k P hP)
    (prop_complexTensor k P hP)

instance complexEndofunctorMonoidal : (complexEndofunctor k P hP).Monoidal :=
  liftMonoidal _ _ _

variable {k} in
/-- The map `K ⊗ M ⟶ K ⊗ N` of complexes for a linear map `M ⟶ N`. -/
abbrev complexMap {M N : ModuleCat.{u₁} k} (f : M ⟶ N) (K : CochainComplex (ModuleCat.{u₁} k) ℤ) :
    HomotopyTensor.tensor M K ⟶ HomotopyTensor.tensor N K :=
  (NatTrans.mapHomologicalComplex ((MonoidalCategory.tensoringRight _).map f) _).app K

instance complexEndofunctor_additive : (complexEndofunctor k P hP).Additive where
  map_add {M N f g} := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun K => ObjectProperty.hom_ext _ ?_))
    have h : complexMap (f + g) K.obj.as = complexMap f K.obj.as + complexMap g K.obj.as :=
      HomologicalComplex.hom_ext _ _ fun i => MonoidalPreadditive.whiskerLeft_add f g
    exact (congrArg (HomotopyCategory.quotient _ _).map h).trans
      ((HomotopyCategory.quotient _ _).map_add)

instance complexEndofunctor_linear : (complexEndofunctor k P hP).Linear k where
  map_smul {M N} f r := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun K => ObjectProperty.hom_ext _ ?_))
    have h : complexMap (r • f) K.obj.as = r • complexMap f K.obj.as :=
      HomologicalComplex.hom_ext _ _ fun i => MonoidalLinear.whiskerLeft_smul (K.obj.as.X i) r f
    exact (congrArg (HomotopyCategory.quotient _ _).map h).trans
      ((HomotopyCategory.quotient _ _).map_smul r (complexMap f K.obj.as))

end Complexes

section Field

variable (k : Type u₁) [Field k]
  (P : ObjectProperty (HomotopyCategory (ModuleCat.{u₁} k) (ComplexShape.up ℤ))) (hP : ∀ K, P K)

instance complexEndofunctor_preservesColimits :
    PreservesColimitsOfSize.{u₁, u₁} (complexEndofunctor k P hP) where
  preservesColimitsOfShape {J} _ := by
    have (K : P.FullSubcategory) :
        PreservesColimitsOfShape J (complexTensor k P hP ⋙ (evaluation _ _).obj K) := by
      have := (HomotopyTensor.tensorAdjunction k K.obj.as).leftAdjoint_preservesColimits
      have : PreservesColimitsOfShape J
          ((complexTensor k P hP ⋙ (evaluation _ _).obj K) ⋙ P.ι) :=
        inferInstanceAs (PreservesColimitsOfShape J (HomotopyTensor.tensorFunctor K.obj.as))
      exact preservesColimitsOfShape_of_reflects_of_preserves _ P.ι
    have : PreservesColimitsOfShape J (complexEndofunctor k P hP ⋙
        (linearCocontinuousEndofunctors k P.FullSubcategory).ι) :=
      preservesColimitsOfShape_of_evaluation (complexTensor k P hP) J this
    exact preservesColimitsOfShape_of_reflects_of_preserves _
      (linearCocontinuousEndofunctors k P.FullSubcategory).ι

/-- **The action of `Rep(G)` on complexes of vector spaces** along a local system `σ` with group `G`
on `X`: a representation `V` acts by `− ⊗ V`. -/
def complexAction {G : Type u₂} [Group G] {X : Type u₃} [TopologicalSpace X]
    (σ : FundamentalGroupoid X ⥤ SingleObj G) : BettiAction.{w} k G X P.FullSubcategory :=
  monodromyAction (complexEndofunctor k P hP) σ

end Field

end ComplementaryLemmas
