import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Associativity
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Descent

/-!
# Resolutions of complexes of sheaves of modules by induced modules

Totalising the sheafified induced resolutions of the terms gives a functorial resolution `K' ⟶ K`
of every complex bounded above, by sums of sheafified induced modules; applying `T ⊗ -` to it
termwise gives `T ⊗^L K`. So a functor on modules that is well behaved on induced modules is
compared with a derived tensor product through `K'`.

## Main results

* `ClassicalLanglands.sheafResolution`, `ClassicalLanglands.sheafResolutionAugmentation`,
  `ClassicalLanglands.quasiIso_sheafResolutionAugmentation_app`
* `ClassicalLanglands.RelativeBimodule.sheafResolutionTensorIso`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex₂

universe u

namespace CategoryTheory.Abelian.LeftResolution

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Preadditive B]
  [HasZeroObject B] (Λ : LeftResolution (𝟭 A)) (F : B ⥤ A) {H : A ⥤ B} [H.Additive]
  (e : F ⋙ H ≅ 𝟭 B)

/-- `H` of the augmented resolutions of the objects `F M`, where `H (F M)` is `M`. -/
def columnAugmentation :
    F ⋙ Λ.chainComplexFunctor ⋙ ComplexShape.embeddingDownNat.extendFunctor _ ⋙
        H.mapHomologicalComplex _ ⟶ 𝟭 B ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0 :=
  Functor.whiskerLeft F (Functor.whiskerRight Λ.extendAugmentation (H.mapHomologicalComplex _) ≫
      (HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.up ℤ) 0).hom) ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight e.hom _

/-- It is a quasi-isomorphism if `H` preserves homology. -/
theorem quasiIso_columnAugmentation_app [CategoryWithHomology B] [H.PreservesHomology] (M : B) :
    QuasiIso ((Λ.columnAugmentation F e).app M) := by
  have := Λ.quasiIso_extendAugmentation_app (F.obj M)
  have h : QuasiIso ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (Λ.extendAugmentation.app (F.obj M))) := inferInstance
  rw [← HomologicalComplex.mem_quasiIso_iff]
  simp only [columnAugmentation, NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc]
  exact (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).comp_mem _ _
    ((HomologicalComplex.mem_quasiIso_iff _).2 h)
    ((HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).of_isIso _)

end CategoryTheory.Abelian.LeftResolution

namespace ClassicalLanglands

variable {X Y : TopCat.{u}} {k : Type u} [CommRing k]
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)

/-- The sheafified induced resolution of a sheaf of modules, in degrees `≤ 0`. -/
abbrev sheafResolutionColumn : SheafOfModules.{u} R ⥤ CochainComplex (SheafOfModules.{u} R) ℤ :=
  SheafOfModules.forget R ⋙ (inducedResolution α).chainComplexFunctor ⋙
    ComplexShape.embeddingDownNat.extendFunctor _ ⋙
      (PresheafOfModules.sheafification (𝟙 R.obj)).mapHomologicalComplex _

/-- The sheafified augmented resolution of a sheaf of modules. -/
def sheafResolutionColumnAugmentation :
    sheafResolutionColumn α ⟶
      (𝟭 (SheafOfModules.{u} R)) ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0 :=
  (inducedResolution α).columnAugmentation (SheafOfModules.forget R)
    DerivedTensor.forgetSheafificationIso

/-- The sheafified augmented resolution of a sheaf of modules is exact. -/
theorem quasiIso_sheafResolutionColumnAugmentation_app (M : SheafOfModules.{u} R) :
    QuasiIso ((sheafResolutionColumnAugmentation α).app M) :=
  (inducedResolution α).quasiIso_columnAugmentation_app (SheafOfModules.forget R)
    DerivedTensor.forgetSheafificationIso M

/-- The resolution `K ↦ K'` of complexes of sheaves of modules by sums of induced modules. -/
abbrev sheafResolution :
    CochainComplex (SheafOfModules.{u} R) ℤ ⥤ CochainComplex (SheafOfModules.{u} R) ℤ :=
  totalisation (sheafResolutionColumn α)

/-- The augmentation `K' ⟶ K`. -/
def sheafResolutionAugmentation :
    sheafResolution α ⟶ (𝟭 (SheafOfModules.{u} R)).mapHomologicalComplex (ComplexShape.up ℤ) :=
  totalisationMap (sheafResolutionColumnAugmentation α) ≫ (totalisationSingleIso (𝟭 _)).hom

/-- `K' ⟶ K` is a quasi-isomorphism for every complex bounded above. -/
theorem quasiIso_sheafResolutionAugmentation_app (K : CochainComplex (SheafOfModules.{u} R) ℤ)
    {b : ℤ} (hK : ∀ p, b < p → IsZero (K.X p)) :
    QuasiIso ((sheafResolutionAugmentation α).app K) := by
  have := SheafOfModules.isGrothendieckAbelian R
  exact quasiIso_app_of_totalisationMap (sheafResolutionColumnAugmentation α)
    (Ψ := sheafResolution α) rfl (sheafResolutionAugmentation α) HEq.rfl K hK
    fun p => quasiIso_sheafResolutionColumnAugmentation_app α (K.X p)

/-- Reassociating three functors in front of the comparison `S ⋙ G ≅ H` on complexes. -/
def mapComplexCompIsoAfter {A B C D E F : Type*} [Category A] [Category B] [Category C] [Category D]
    [Category E] [Category F] [Preadditive D] [Preadditive E] [Preadditive F] (P₁ : A ⥤ B)
    (P₂ : B ⥤ C) (P₃ : C ⥤ CochainComplex D ℤ) {S : D ⥤ E} {G : E ⥤ F} {H : D ⥤ F}
    [S.Additive] [G.Additive] [H.Additive] (e : S ⋙ G ≅ H) :
    (P₁ ⋙ P₂ ⋙ P₃ ⋙ S.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
        G.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      P₁ ⋙ P₂ ⋙ P₃ ⋙ H.mapHomologicalComplex (ComplexShape.up ℤ) :=
  Functor.isoWhiskerLeft (P₁ ⋙ P₂ ⋙ P₃)
    (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ))

namespace RelativeBimodule

variable {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule f S.obj R.obj)

/-- `T ⊗ -` applied termwise to the resolution `K'` is `T ⊗^L K`. -/
def sheafResolutionTensorIso :
    sheafResolution α ⋙ T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      tensorComplex α T :=
  (totalisationMapIso T.sheafTensorOnSheaves (sheafResolutionColumn α)).symm ≪≫
    totalisationIso (mapComplexCompIsoAfter (SheafOfModules.forget R)
      (inducedResolution α).chainComplexFunctor (ComplexShape.embeddingDownNat.extendFunctor _)
      T.tensorSheafifyIso)

end RelativeBimodule

end ClassicalLanglands
