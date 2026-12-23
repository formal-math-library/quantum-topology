import Canon.Lemmas.Algebra.Homology.MapTotal
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Augmentation
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Composite
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TensorHomSheaf

/-!
# Associativity of the derived tensor product with relative bimodules

For relative bimodules `T` along `f` and `T'` along `g` there is a natural map
`T ⊗^L (T' ⊗^L K) ⟶ (T ⊗ T') ⊗^L K` of complexes: the augmentation of the outer product, followed
by the associativity of the underived products.

## Main results

* `ClassicalLanglands.RelativeBimodule.compSheafTensorIso`
* `ClassicalLanglands.RelativeBimodule.tensorComplexAssociator`
* `ClassicalLanglands.RelativeBimodule.quasiIso_tensorComplexAssociator_app`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex₂

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y Z : TopCat.{u}} {k : Type u} [CommRing k] {f : X ⟶ Y} {g : Y ⟶ Z}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {Q : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  (α : constRing Y k ⟶ R.obj) (β : constRing Z k ⟶ Q.obj)
  (T : RelativeBimodule f S.obj R.obj) (T' : RelativeBimodule g R.obj Q.obj)

/-- Associativity of the underived products, on sheaves. -/
def compSheafTensorIso :
    T'.sheafTensor ⋙ T.sheafTensorOnSheaves ≅ (T.comp T').sheafTensor :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft T'.tensor T.tensorSheafifyIso ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (T.compTensorIso T') (PresheafOfModules.sheafification (𝟙 S.obj))

instance : T.sheafTensorOnSheaves.IsLeftAdjoint := T.sheafTensorAdjunction.isLeftAdjoint

instance (J : Type) : PreservesColimitsOfShape (Discrete J) T.sheafTensorOnSheaves :=
  inferInstance

/-- An isomorphism at the last two of five functors. -/
def whiskerTailIso {A₁ A₂ A₃ A₄ A₅ A₆ : Type*} [Category A₁] [Category A₂] [Category A₃]
    [Category A₄] [Category A₅] [Category A₆] (F₁ : A₁ ⥤ A₂) (F₂ : A₂ ⥤ A₃) (F₃ : A₃ ⥤ A₄)
    {M : A₄ ⥤ A₅} {G : A₅ ⥤ A₆} {N : A₄ ⥤ A₆} (e : M ⋙ G ≅ N) :
    (F₁ ⋙ F₂ ⋙ F₃ ⋙ M) ⋙ G ≅ F₁ ⋙ F₂ ⋙ F₃ ⋙ N :=
  Functor.isoWhiskerLeft (F₁ ⋙ F₂ ⋙ F₃) e

/-- Associativity on the resolutions. -/
def compResolutionIso :
    tensorResolution β T' ⋙ T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      tensorResolution β (T.comp T') :=
  whiskerTailIso _ _ _
    (Functor.mapHomologicalComplexCompIso (compSheafTensorIso T T') (ComplexShape.up ℤ))

/-- `T ⊗ -` applied termwise to `T' ⊗^L K` is `(T ⊗ T') ⊗^L K`. -/
def tensorAssociatorIso :
    tensorComplex β T' ⋙ T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      tensorComplex β (T.comp T') :=
  (totalisationMapIso T.sheafTensorOnSheaves (tensorResolution β T')).symm ≪≫
    totalisationIso (compResolutionIso β T T')

/-- The map `T ⊗^L (T' ⊗^L K) ⟶ (T ⊗ T') ⊗^L K`. -/
def tensorComplexAssociator :
    tensorComplex β T' ⋙ tensorComplex α T ⟶ tensorComplex β (T.comp T') :=
  Functor.whiskerLeft (tensorComplex β T') (tensorComplexAugmentation α T) ≫
    (tensorAssociatorIso β T T').hom

/-- A transformation followed by an isomorphism is a quasi-isomorphism where the transformation
is. -/
theorem quasiIso_whiskerLeft_comp_app {A B : Type*} [Category A] [Category B] {C : Type*}
    [Category C] [Abelian C] (F : A ⥤ B) {G G' : B ⥤ CochainComplex C ℤ} (τ : G ⟶ G')
    {H : A ⥤ CochainComplex C ℤ} (e : F ⋙ G' ≅ H) (K : A) (h : QuasiIso (τ.app (F.obj K))) :
    QuasiIso ((Functor.whiskerLeft F τ ≫ e.hom).app K) := by
  rw [NatTrans.comp_app, Functor.whiskerLeft_app]
  infer_instance

/-- The associativity map is a quasi-isomorphism at a complex `K` as soon as `T' ⊗^L K` lies in
degrees `≤ b` with terms acyclic for `T`. -/
theorem quasiIso_tensorComplexAssociator_app (K : CochainComplex (SheafOfModules.{u} Q) ℤ)
    {b : ℤ} (hK : ∀ p, b < p → IsZero (((tensorComplex β T').obj K).X p))
    (h : ∀ p, QuasiIso ((tensorResolutionAugmentation α T).app
      (((tensorComplex β T').obj K).X p))) :
    QuasiIso ((tensorComplexAssociator α β T T').app K) :=
  have e : (tensorComplexAssociator α β T T').app K =
      (Functor.whiskerLeft (tensorComplex β T') (tensorComplexAugmentation α T) ≫
        (tensorAssociatorIso β T T').hom).app K :=
    congrArg (fun τ => NatTrans.app τ K) (tensorComplexAssociator.eq_1 α β T T')
  (congrArg (fun φ => QuasiIso φ) e).mpr <|
    quasiIso_whiskerLeft_comp_app (tensorComplex β T') (tensorComplexAugmentation α T)
    (tensorAssociatorIso β T T') K
    (quasiIso_tensorComplexAugmentation_app α T ((tensorComplex β T').obj K) hK h)

end ClassicalLanglands.RelativeBimodule
