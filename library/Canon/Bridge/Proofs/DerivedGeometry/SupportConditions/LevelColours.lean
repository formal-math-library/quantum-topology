import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.LevelPart
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelValues
import Canon.Lemmas.DerivedGeometry.SupportConditions.TwistMembership
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.Operators.ExteriorFactor
import Canon.Lemmas.InfinityCat.UnitVertexObject

/-!
# The unit and the values of sheaves along the levels

Along a map into the smooth points the pulled structure sheaf is the family of unit modules, a
unit of the sections, and a sheaf of a family pulls to the values of the family.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main results

* `DerivedGeometry.Prestack.exists_levelUnit`: the unit.
* `DerivedGeometry.Prestack.sectionMap_pulled_valuesOver`: values of families.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open InfinityCat.DerivedRectification (nerveMapOfSmallHom)

noncomputable section

namespace InfinityCat.Operators

open InfinityCat.SegalFibration (mapHo)

/-- The map of colours of a symmetric monoidal functor on maps between underlying objects. -/
theorem colourFunctor_map_underlyingToColours {C D : SymmetricMonoidalInfinityCategory.{u}}
    {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f)
    {X X' : UnderlyingHo C} (g : X ⟶ X') :
    (colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
        (ofSymMon hf)).map ((underlyingToColours C).map g) =
      (underlyingToColours D).map ((mapHo (InfinityCat.underlyingMap f hf.1)).map g) :=
  ((Category.comp_id _).symm.trans ((underlyingToColoursIso hf).hom.naturality g)).trans
    (Category.id_comp _)

end InfinityCat.Operators

namespace DerivedGeometry.Prestack

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
  {B : Type (u + 1)} [Category.{0} B] (ψ : nerve B ⟶ (smoothPoints Y : SSet.{u + 1}))
  [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  {ρ : (QCohTensor Y : SSet.{u + 1}) ⟶
    (familyOver.sectionsCategory hq (levelBase ψ) (𝟙 (nerve B))).total}
  (hρ : ρ ≫ (familyOver.sectionsCategory hq (levelBase ψ) (𝟙 (nerve B))).proj = qcohProj Y)
  (hfam : nerve B ◁ ρ ≫ familiesMap (moduleFamilyProj k)
      ((𝟙 (nerve B)) ▷ NFin.{u + 1} ≫ levelBase ψ ▷ NFin.{u + 1}) =
    (ψ ≫ (smoothPoints Y).ι) ▷ _ ≫
      familiesMap (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}))

include hfam in
/-- The values of a pulled sheaf. -/
theorem sectionMap_pulled_toTotal (b : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    familyOver.sectionMap (moduleFamilyProj k) (levelBase ψ) (NFin.pt 1) (𝟙 _)
        ((InfinityCat.underlyingMap ρ hρ).app _ b) ≫ familyOver.toTotal _ _ _ =
      (ψ ≫ (smoothPoints Y).ι) ≫ lift (𝟙 _) (SSet.const b) ≫ qcohEvaluation Y := by
  refine (familyOver.sectionMap_toTotal_pulled (f := dgPoints.algebra Y)
    (g := ψ ≫ (smoothPoints Y).ι) hρ hfam b).trans (congrArg ((ψ ≫ _) ≫ ·) ?_)
  refine Eq.trans ?_ (congrArg (lift (𝟙 _) (SSet.const b) ≫ ·)
    (uncurry_eq_familiesMap (QCoh Y).ι).symm)
  refine Eq.trans ?_ (lift_whiskerLeft_assoc (𝟙 (dgPoints Y : SSet.{u + 1}))
    (SSet.const b) (QCoh Y).ι _).symm
  rw [show (SSet.const b : (dgPoints Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})) ≫ (QCoh Y).ι =
    SSet.const b.1 from const_comp _ _]
  rfl

include hfam in
/-- The pulled structure sheaf is the family of unit modules. -/
theorem sectionMap_pulled_structureSheaf :
    familyOver.sectionMap (moduleFamilyProj k) (levelBase ψ) (NFin.pt 1) (𝟙 _)
        ((InfinityCat.underlyingMap ρ hρ).app _ (structureSheaf Y)) =
      levelUnitSection (levelBase ψ) := by
  refine Limits.pullback.hom_ext ?_ ?_
  · refine (sectionMap_pulled_toTotal ψ hρ hfam (structureSheaf Y)).trans ?_
    refine Eq.trans ?_ (levelUnitSection_toTotal (levelBase ψ)).symm
    refine (congrArg ((ψ ≫ _) ≫ ·) ?_).trans (Category.assoc _ _ _).symm
    exact (homVertexEquiv_symm_app_eq_lift_comp_uncurry
      ((QCoh Y).ι ≫ (QCohTensor Y).ι ≫ fst _ _) (structureSheaf Y)).symm.trans
        (Equiv.symm_apply_apply _ _)
  · exact (familyOver.sectionMap_proj _ _).trans (levelUnitSection_proj _).symm

include hρ hfam in
/-- **The unit of the sections along the levels**, with the unit modules as values. -/
theorem exists_levelUnit
    (hρs : IsSymMonFunctor (qcohProj Y)
      (familyOver.sectionsCategory hq (levelBase ψ) (𝟙 (nerve B))).proj ρ) :
    ∃ s, Nonempty (colourAt (familyOver.sectionsCategory hq (levelBase ψ) (𝟙 (nerve B))) s ≅
        𝟙_ (Colours (isOperatorCategory_homotopyIndex
          (familyOver.sectionsCategory hq (levelBase ψ) (𝟙 (nerve B)))))) ∧
      familyOver.sectionMap (moduleFamilyProj k) (levelBase ψ) (NFin.pt 1) (𝟙 _) s =
        levelUnitSection (levelBase ψ) :=
  ⟨(InfinityCat.underlyingMap ρ hρ).app _ (structureSheaf Y),
    nonempty_iso_unit_map (C := sheafTensorCategory hq Y) hρs
      ((isUnitVertex_structureSheaf Y).isUnitObject (sheafTensorCategory hq Y).isSymmetricMonoidal),
    sectionMap_pulled_structureSheaf ψ hρ hfam⟩

variable {J : Type (u + 1)} [SmallCategory J] (L : nerve J ⟶ (smoothPoints Y : SSet.{u + 1}))
  (e : B ⥤ J) {ι : Type (u + 1)} [SmallCategory ι]
  {D : nerve ι ⟶ (QCoh Y : SSet.{u + 1})} {Φ : nerve J ⊗ (nerve ι ⊗ Δ[1]) ⟶ moduleFamily k}
  (hΦ : Φ ≫ moduleFamilyProj k =
    fst _ _ ≫ lift ((L ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y)
      (SSet.const (NFin.pt.{u + 1} 1)))
  (hΦ₀ : nerve J ◁ ι₀ ≫ Φ = (L ≫ (smoothPoints Y).ι) ▷ nerve ι ≫
    (dgPoints Y : SSet.{u + 1}) ◁ D ≫
      MarkedPair.sectionFamily (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1))

omit hfam in
include hΦ₀ in
/-- The start of a family at a system is the sheaf of the system. -/
theorem lift_const_levelValues_toTotal (a : ι) :
    lift (𝟙 (nerve B)) (SSet.const (nerveEquiv.symm a)) ≫ levelValues e hΦ ≫
        familyOver.toTotal _ _ _ =
      nerveMapOfSmallHom.{u + 1, u + 1} e ≫ (L ≫ (smoothPoints Y).ι) ≫
        lift (𝟙 _) (SSet.const (D.app _ (nerveEquiv.symm a))) ≫ qcohEvaluation Y := by
  rw [levelValues_toTotal, hΦ₀]
  simp only [lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc,
    Category.comp_id, SSet.comp_const, Category.assoc]
  refine (lift_whiskerLeft_assoc _ _ _ _).trans ?_
  exact congrArg (fun z => lift _ z ≫ _) (SSet.const_comp _ D)

include hfam hΦ₀ in
/-- **The pulled sheaf of a system has the values of the family.** -/
theorem sectionMap_pulled_valuesOver (hψ : nerveMapOfSmallHom.{u + 1, u + 1} e ≫ L = ψ) (a : ι) :
    familyOver.sectionMap (moduleFamilyProj k) (levelBase ψ) (NFin.pt 1) (𝟙 _)
        ((InfinityCat.underlyingMap ρ hρ).app _ (D.app _ (nerveEquiv.symm a))) ≫
          familyOver.toTotal _ _ _ =
      valuesOver e hΦ a ≫ familyOver.toTotal _ _ _ := by
  subst hψ
  refine (sectionMap_pulled_toTotal _ hρ hfam _).trans (Eq.trans ?_
    ((Category.assoc _ _ _).trans (lift_const_levelValues_toTotal L e hΦ hΦ₀ a)).symm)
  simp only [Category.assoc]

include hfam in
/-- The modules of the values of all pulled sheaves at an index. -/
theorem pulled_evalSection_toTotal (c : B) :
    InfinityCat.underlyingMap ρ hρ ≫ familyOver.evalSection (moduleFamilyProj k) (levelBase ψ)
        (NFin.pt 1) (𝟙 (nerve B)) (nerveEquiv.symm c) ≫ familyOver.toTotal _ _ _ =
      lift (SSet.const (ψ.app (op ⦋0⦌) (nerveEquiv.symm c)).1) (QCoh Y).ι ≫
        familiesMap (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) := by
  simp only [Category.assoc, familyOver.evalSection, familyOver.sectionFamily_toTotal,
    sectionsAt.family]
  rw [lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc]
  refine (congrArg (fun z => lift z _ ≫ _) (comp_const _ _)).trans ?_
  refine (congrArg (fun z => lift _ z ≫ _) (InfinityCat.underlyingMap_ι ρ hρ)).trans ?_
  refine (lift_whiskerLeft_assoc _ _ _ _).symm.trans ?_
  rw [hfam]
  refine (lift_whiskerRight_assoc _ _ _ _).trans (congrArg (fun z => lift z _ ≫ _) ?_)
  exact const_comp _ _

section

variable {ρ' : (QCohTensor Y : SSet.{u + 1}) ⟶ (familyOver.sectionsCategory hq
    (levelBase (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ L)) (𝟙 (nerve B))).total}
  (hρ' : ρ' ≫ (familyOver.sectionsCategory hq
    (levelBase (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ L)) (𝟙 (nerve B))).proj = qcohProj Y)
  (hfam' : nerve B ◁ ρ' ≫ familiesMap (moduleFamilyProj k)
      ((𝟙 (nerve B)) ▷ NFin.{u + 1} ≫
        levelBase (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ L) ▷ NFin.{u + 1}) =
    ((nerveMapOfSmallHom.{u + 1, u + 1} e ≫ L) ≫ (smoothPoints Y).ι) ▷ _ ≫
      familiesMap (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}))

include hfam' in
/-- **The pulled sheaf of a system is the family.** -/
theorem sectionMap_pulled_eq_valuesOver (a : ι)
    (hΦ₀ : nerve J ◁ ι₀ ≫ Φ = (L ≫ (smoothPoints Y).ι) ▷ nerve ι ≫
      (dgPoints Y : SSet.{u + 1}) ◁ D ≫
        MarkedPair.sectionFamily (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1)) :
    familyOver.sectionMap (moduleFamilyProj k) (levelBase (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ L)) (NFin.pt 1) (𝟙 _)
        ((InfinityCat.underlyingMap ρ' hρ').app _ (D.app _ (nerveEquiv.symm a))) =
      valuesOver e hΦ a := by
  refine Limits.pullback.hom_ext ?_ ?_
  · exact sectionMap_pulled_valuesOver _ hρ' hfam' L e hΦ hΦ₀ rfl a
  · exact (familyOver.sectionMap_proj _ _).trans (valuesOver_proj e hΦ a).symm

include hfam' in
/-- **The values of all pulled sheaves at an index**, on a family the values of the family. -/
theorem exists_pulledValues 
    (hΦ₀ : nerve J ◁ ι₀ ≫ Φ = (L ≫ (smoothPoints Y).ι) ▷ nerve ι ≫
      (dgPoints Y : SSet.{u + 1}) ◁ D ≫
        MarkedPair.sectionFamily (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1)) (c : B) :
    ∃ E : (QCoh Y : SSet.{u + 1}) ⟶ (InfinityCat.fibre (familyOver.proj (moduleFamilyProj k)
        (levelBase (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ L)) (NFin.pt 1)) (nerveEquiv.symm c) : SSet.{u + 1}),
      E ≫ (InfinityCat.fibre (familyOver.proj (moduleFamilyProj k) (levelBase (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ L)) (NFin.pt 1))
          (nerveEquiv.symm c)).ι =
        InfinityCat.underlyingMap ρ' hρ' ≫ familyOver.evalSection (moduleFamilyProj k) (levelBase (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ L))
          (NFin.pt 1) (𝟙 (nerve B)) (nerveEquiv.symm c) ∧
      D ≫ E = valuesFibre e hΦ c := by
  let ev := InfinityCat.underlyingMap ρ' hρ' ≫ familyOver.evalSection (moduleFamilyProj k)
    (levelBase (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ L)) (NFin.pt 1) (𝟙 (nerve B)) (nerveEquiv.symm c)
  have hev : ev ≫ familyOver.proj _ _ _ = SSet.const (nerveEquiv.symm c) := by
    refine (Category.assoc _ _ _).trans ((congrArg (InfinityCat.underlyingMap ρ' hρ' ≫ ·)
      (familyOver.evalSection_proj (q := moduleFamilyProj k) (f := levelBase (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ L))
        (v := NFin.pt.{u + 1} 1) (𝟙 (nerve B)) (nerveEquiv.symm c))).trans ?_)
    rw [comp_const]
    rfl
  refine ⟨Subcomplex.lift ev (InfinityCat.range_le_fibre _ _ _ hev), Subcomplex.lift_ι _ _, ?_⟩
  refine (cancel_mono (InfinityCat.fibre (familyOver.proj (moduleFamilyProj k) (levelBase (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ L))
    (NFin.pt.{u + 1} 1)) (nerveEquiv.symm c)).ι).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (D ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_)
  refine Eq.trans ?_ (Subcomplex.lift_ι _ _).symm
  refine Limits.pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (D ≫ ·) ((Category.assoc _ _ _).trans
      (pulled_evalSection_toTotal _ hρ' hfam' c))).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (lift _ (𝟙 (nerve ι)) ≫ ·)
      ((levelValues_toTotal e hΦ).trans (congrArg (nerveMapOfSmallHom.{u + 1, u + 1} e ▷ nerve ι ≫ ·)
        hΦ₀)))).symm
    rw [lift_whiskerRight_assoc, lift_whiskerRight_assoc]
    refine Eq.trans ?_ (lift_whiskerLeft_assoc _ _ _ _).symm
    refine Eq.trans ?_ (congrArg (fun z => lift _ _ ≫ z) (uncurry_eq_familiesMap (QCoh Y).ι)).symm
    refine Eq.trans ?_ (lift_whiskerLeft_assoc _ _ _ _).symm
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine Eq.trans ?_ (lift_fst _ _).symm
      refine (Category.assoc _ _ _).trans ((congrArg (D ≫ ·) (lift_fst _ _)).trans ?_)
      refine (comp_const _ _).trans ?_
      simp only [Category.assoc]
      exact (const_comp (nerveEquiv.symm c : (nerve B) _⦋0⦌)
        (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ L ≫ (smoothPoints Y).ι)).symm
    · refine Eq.trans ?_ (lift_snd _ _).symm
      refine (Category.assoc _ _ _).trans ((congrArg (D ≫ ·) (lift_snd _ _)).trans ?_)
      rw [Category.id_comp]
      rfl
  · refine (Category.assoc _ _ _).trans ((congrArg (D ≫ ·) hev).trans ?_)
    refine (comp_const _ _).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (lift _ (𝟙 (nerve ι)) ≫ ·)
      (levelValues_proj e hΦ)).trans (lift_fst _ _))).symm

end

end DerivedGeometry.Prestack

end
