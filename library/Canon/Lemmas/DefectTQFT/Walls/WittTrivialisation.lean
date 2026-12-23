/-
Components of the bimodules trivialise the Witt class of the local modules.
-/
import Canon.DefectTQFT.Walls.WittEquivalence
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Pivotal
import Canon.Lemmas.DefectTQFT.Walls.BimodulesMultifusion
import Canon.Lemmas.DefectTQFT.Walls.ComponentSpherical
import Canon.Lemmas.DefectTQFT.Walls.LocalModular
import Canon.Lemmas.DefectTQFT.Walls.WittTwist
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.TensorCat.ComponentPivotal

/-!
# A component of the bimodules as ribbon Witt trivialisation

* `DefectTQFT.Walls.exists_isRibbonWittTrivialisation`: for phase algebras `A`, `B` of a modular
  category, the component of a simple summand of the unit of the bimodules, with the duals and
  pivotal structure of the bimodules, is a ribbon Witt trivialisation of the local modules over
  `A` and over `B`.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open CategoryTheory.PivotalCategoryB (pivotalIso)
open scoped MonObj ComonObj
open TensorCat

noncomputable section

namespace DefectTQFT.Walls

open TensorCat.ComponentPivotalModels (componentPivotal evaluation_comp_r_i)

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {E : Type u} [Category.{v} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
  [BraidedCategory E] [IsIdempotentComplete E] [RightRigidCategory E] [HasCoequalizers E]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {θ : 𝟭 E ≅ 𝟭 E} (hE : IsModular k θ) {A B : E} [FrobeniusObj A] [FrobeniusObj B]
  [IsCommMonObj A] [IsCommMonObj B] (hA : IsPhaseAlgebra k θ hE.1.2.1 A)
  (hB : IsPhaseAlgebra k θ hE.1.2.1 B)
  {θA : 𝟭 (LocalMod A) ≅ 𝟭 (LocalMod A)} {θB : 𝟭 (LocalMod B) ≅ 𝟭 (LocalMod B)}
  (hθA : ∀ N : LocalMod A, (θA.hom.app N).1 = θ.hom.app N.X)
  (hθB : ∀ N : LocalMod B, (θB.hom.app N).1 = θ.hom.app N.X)

include hθA hθB in
/-- **A component is a ribbon Witt trivialisation.** -/
theorem exists_isRibbonWittTrivialisation (hA₁ : Δ[A] ≫ μ[A] = 𝟙 A) (hB₁ : Δ[B] ≫ μ[B] = 𝟙 B)
    {U : BimodulesOverPair hA₁ hB₁}
    (R : Retract U (𝟙_ (BimodulesOverPair hA₁ hB₁))) (hU : Simple U) :
    letI : PivotalCategoryB E := twistPivotal θ hE.1.2.1
    letI : PivotalCategoryB (BimodulesOverPair hA₁ hB₁) :=
      BimodulesOverPair.pivotalCategory hA₁ hB₁ hA.2 hB.2
    ∃ (_ : RigidCategory (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
      (_ : PivotalCategoryB (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory),
      IsRestrictedPivotal R ∧ IsRibbonWittTrivialisation k θA θB
        (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory := by
  have := hE.1.1
  have hmf := isMultifusion_bimodulesOverPair hA₁ hB₁ k
  obtain ⟨rM⟩ := hmf.rigid
  let lE : LeftRigidCategory E := (IsMultitensor.rigidCategory k E).toLeftRigidCategory
  let _ : RigidCategory E := { ‹RightRigidCategory E›, lE with }
  let _ : RigidCategory (BimodulesOverPair hA₁ hB₁) :=
    { BimodulesOverPair.rightRigidCategory hA₁ hB₁, rM.toLeftRigidCategory with }
  let _ : PivotalCategoryB E := twistPivotal θ hE.1.2.1
  let _ : PivotalCategoryB (BimodulesOverPair hA₁ hB₁) :=
    BimodulesOverPair.pivotalCategory hA₁ hB₁ hA.2 hB.2
  have : IsSpherical E := isSpherical_twistPivotal hE.1.2
  have hM := hasTrivialMugerCenter_of_isModular hE
  obtain ⟨hcA, -⟩ := isCondensable_and_twist_app_eq_id hE.1.2 A hA.2 hA.1
  obtain ⟨hcB, -⟩ := isCondensable_and_twist_app_eq_id hE.1.2 B hB.2 hB.1
  let c : (under hA₁ hB₁).obj (𝟙_ (BimodulesOverPair hA₁ hB₁)) ⟶ 𝟙_ E :=
    (ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ E)).hom
  let e : ∀ X : BimodulesOverPair hA₁ hB₁,
      (under hA₁ hB₁).obj (Xᘁ : BimodulesOverPair hA₁ hB₁) ≅
        (((under hA₁ hB₁).obj X)ᘁ : E) := fun X => Iso.refl _
  have hev (X : BimodulesOverPair hA₁ hB₁) :
      proj hA₁ hB₁ (Xᘁ : BimodulesOverPair hA₁ hB₁) X ≫
          (under hA₁ hB₁).map (ε_ X (Xᘁ : BimodulesOverPair hA₁ hB₁)) ≫ c =
        (e X).hom ▷ (under hA₁ hB₁).obj X ≫
          ε_ ((under hA₁ hB₁).obj X) (((under hA₁ hB₁).obj X)ᘁ : E) := by
    refine (BimodulesOverPair.proj_evalHom_counit hA₁ hB₁ X).trans ?_
    exact ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm
  have hcoev (X : BimodulesOverPair hA₁ hB₁) :
      Functor.LaxMonoidal.ε (under hA₁ hB₁) ≫
          (under hA₁ hB₁).map (η_ X (Xᘁ : BimodulesOverPair hA₁ hB₁)) =
        η_ ((under hA₁ hB₁).obj X) (((under hA₁ hB₁).obj X)ᘁ : E) ≫
          (under hA₁ hB₁).obj X ◁ (e X).inv ≫
            proj hA₁ hB₁ X (Xᘁ : BimodulesOverPair hA₁ hB₁) := by
    refine (BimodulesOverPair.pairUnitElement_coevalHom hA₁ hB₁ X).trans ?_
    exact congrArg (_ ≫ ·)
      ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)).symm
  have hpiv (X : BimodulesOverPair hA₁ hB₁) :
      (under hA₁ hB₁).map (pivotalIso X).hom ▷
            (under hA₁ hB₁).obj (Xᘁ : BimodulesOverPair hA₁ hB₁) ≫
          proj hA₁ hB₁ ((Xᘁ : BimodulesOverPair hA₁ hB₁)ᘁ : BimodulesOverPair hA₁ hB₁)
            (Xᘁ : BimodulesOverPair hA₁ hB₁) ≫
          (under hA₁ hB₁).map (ε_ (Xᘁ : BimodulesOverPair hA₁ hB₁)
            ((Xᘁ : BimodulesOverPair hA₁ hB₁)ᘁ : BimodulesOverPair hA₁ hB₁)) ≫ c =
        (pivotalIso ((under hA₁ hB₁).obj X)).hom ▷
            (under hA₁ hB₁).obj (Xᘁ : BimodulesOverPair hA₁ hB₁) ≫
          _ ◁ (e X).hom ≫
            ε_ (((under hA₁ hB₁).obj X)ᘁ : E) ((((under hA₁ hB₁).obj X)ᘁ : E)ᘁ : E) := by
    refine (congrArg (_ ≫ ·) (hev (Xᘁ : BimodulesOverPair hA₁ hB₁))).trans ?_
    exact congrArg (_ ≫ ·)
      (((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).trans
        ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)).symm)
  let _ : RigidCategory (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
    componentRigidCategory R
  let _ : PivotalCategoryB (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
    componentPivotal R
  refine ⟨inferInstance, inferInstance, fun X => ⟨Iso.refl _, ?_, ?_⟩, ?_⟩
  · refine ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).trans ?_
    exact (evaluation_comp_r_i R X).symm.trans (Category.assoc _ _ _).symm
  · refine ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans
      (Category.id_comp _)).trans ?_
    refine (congrArg (_ ≫ ·) (evaluation_comp_r_i R (Xᘁ)).symm).trans ?_
    change _ = ((pivotalIso X.obj).hom ▷ (X.objᘁ : BimodulesOverPair hA₁ hB₁) ≫
      ε_ (X.objᘁ : BimodulesOverPair hA₁ hB₁) _ ≫ R.r) ≫ R.i
    rw [Category.assoc, Category.assoc]
    rfl
  · have := isFusion_component k R hU
    have := isSpherical_component c e k hev hcoev hpiv R
    exact ⟨{ toIsFusion := ‹_›, toIsSpherical := ‹_› }, inferInstance, inferInstance,
      wittFunctor hA₁ hB₁ R, inferInstance, DrinfeldCenter.isInherited k _,
      isDeligneProduct_wittFunctor hA₁ hB₁ k hM hcA hcB R
        (FPdimCat_component_mul hA₁ hB₁ k hM hA.1 hB.1 R),
      isProdBraided_wittFunctor hA₁ hB₁ R,
      isProdTwist_wittFunctor hA₁ hB₁ hE.1.2 c e hev hpiv hθA hθB R⟩

end DefectTQFT.Walls

end
