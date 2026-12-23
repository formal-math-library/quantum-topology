import Canon.CategoryTheory.Monoidal.Graphical.Pivotal.Widening.Agreement


namespace CategoryTheory

namespace PivotalFunctorExample

open MonoidalCategory PivotalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

section Doubling

local instance discreteGroupLeftRigid (G : Type) [Group G] : LeftRigidCategory (Discrete G) where
  leftDual g :=
    { leftDual := ⟨g.as⁻¹⟩
      exact :=
        { coevaluation' := Discrete.eqToHom (show (1 : G) = g.as⁻¹ * g.as by simp)
          evaluation' := Discrete.eqToHom (show g.as * g.as⁻¹ = 1 by simp)
          coevaluation_evaluation' := Subsingleton.elim _ _
          evaluation_coevaluation' := Subsingleton.elim _ _ } }

local instance discreteGroupPivotal (G : Type) [Group G] : PivotalCategory (Discrete G) where
  pivot g := Discrete.eqToIso (show g.as = (g.as⁻¹)⁻¹ by simp)
  pivot_naturality _ := Subsingleton.elim _ _
  pivot_tensor _ _ := Subsingleton.elim _ _

abbrev doubling : Discrete (Multiplicative ℤ) ⥤ Discrete (Multiplicative ℤ) :=
  Discrete.monoidalFunctor (zpowGroupHom 2)

theorem doubling_obj_one :
    doubling.obj ⟨Multiplicative.ofAdd 1⟩ = ⟨Multiplicative.ofAdd 2⟩ ∧
      doubling.obj ⟨Multiplicative.ofAdd 1⟩ ≠ ⟨Multiplicative.ofAdd 1⟩ := by
  refine ⟨Discrete.ext ?_, fun h => ?_⟩
  · rfl
  · have h' := congrArg (fun x => Multiplicative.toAdd x.as) h
    simp at h'

theorem doubling_isPivotal : doubling.IsPivotal :=
  fun _ => Subsingleton.elim _ _

end Doubling

section Unit

universe v₁ v₂ u₁ u₂

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D]

abbrev unitFunctor : C ⥤ D := (Functor.const C).obj (𝟙_ D)

instance unitFunctor.monoidal : (unitFunctor C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ D)
      μIso_hom_natural_left := fun _ _ => by simp
      μIso_hom_natural_right := fun _ _ => by simp
      associativity := fun _ _ _ => by simp [unitors_equal]
      left_unitality := fun _ => by simp
      right_unitality := fun _ => by simp [unitors_equal] }

variable {C D} [LeftRigidCategory C] [PivotalCategory C] [LeftRigidCategory D]
  [PivotalCategory D]

theorem unitFunctor_isPivotal : (unitFunctor C D).IsPivotal := by
  intro A
  refine Eq.trans ?_ (PivotalAgreement.pivot_tensorUnit_hom_eq_canonical (C := D)).symm
  apply PivotalAgreement.pairing_hom_ext (@HasLeftDual.exact D _ _ _ (LeftRigidCategory.leftDual
    (@HasLeftDual.leftDual D _ _ (𝟙_ D) (LeftRigidCategory.leftDual (𝟙_ D)))))
  rw [PivotalAgreement.leftDualIso_hom_spec]
  simp only [Functor.const_obj_map, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftAdjointMate_comp_evaluation, whisker_exchange_assoc]
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [PivotalAgreement.mapLeftDualIso_evaluation]
  have hm : ((unitFunctor C D).mapLeftDualIso A).inv =
      (leftDualIso (@HasLeftDual.exact D _ _ (𝟙_ D) (LeftRigidCategory.leftDual (𝟙_ D)))
        exactPairingUnit).hom := by
    apply PivotalAgreement.pairing_hom_ext (exactPairingUnit (C := D))
    rw [PivotalAgreement.leftDualIso_hom_spec]
    refine Eq.trans ?_ (PivotalAgreement.leftDualIso_inv_spec
      ((unitFunctor C D).mapExactPairing (ᘁA) A)
      (@HasLeftDual.exact D _ _ (𝟙_ D) (LeftRigidCategory.leftDual (𝟙_ D))))
    change _ ≫ (ρ_ (𝟙_ D)).hom = _ ≫ (λ_ (𝟙_ D)).hom ≫ 𝟙 _ ≫ 𝟙 _
    rw [unitors_equal]
    erw [Category.comp_id, Category.comp_id]
    rfl
  rw [hm]
  change _ ≫ (λ_ (𝟙_ D)).hom ≫ 𝟙 _ ≫ 𝟙 _ = (leftDualIso _ _).hom ▷ _ ≫ (ρ_ (𝟙_ D)).hom
  rw [unitors_equal]
  erw [Category.comp_id, Category.comp_id]
  rfl

end Unit

section Vec

attribute [local instance] PivotalAgreement.vecLeftRigid PivotalAgreement.vecPivotal

theorem vec_unitFunctor_isPivotal :
    (unitFunctor (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).IsPivotal :=
  unitFunctor_isPivotal

theorem vec_unitFunctor_obj_plane_ne :
    (unitFunctor (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).obj PivotalAgreement.plane ≠
      PivotalAgreement.plane := by
  intro h
  have h' := congrArg (fun V : FGModuleCat.{0} ℚ => (Module.finrank ℚ V : ℚ)) h
  simp only [PivotalAgreement.finrank_plane] at h'
  change (Module.finrank ℚ ℚ : ℚ) = 2 at h'
  simp at h'

theorem vec_unitFunctor_pivot_apply :
    (show Module.Dual ℚ (Module.Dual ℚ ℚ) from
      (pivot ((unitFunctor (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).obj
        PivotalAgreement.plane)).hom.hom.hom (show _ from (1 : ℚ))) LinearMap.id = 1 :=
  rfl

end Vec

end PivotalFunctorExample

end CategoryTheory
