/-
The inclusion of a component on algebras and bimodules.
-/
import Canon.DefectTQFT.Bicategory.Equivalence
import Canon.DefectTQFT.ComponentInclusion
import Canon.Lemmas.DefectTQFT.Walls.ColumnPairing
import Canon.Lemmas.Bimod.Component
import Canon.Lemmas.DefectTQFT.Walls.SandwichAlgebra

/-!
# Including a component is an equivalence on algebras and bimodules

* `DefectTQFT.Walls.includedAlgebras_mapFunctor_isEquivalence`: for any direct summand of the
  unit, including algebras is an equivalence on the categories of bimodules.
* `DefectTQFT.Walls.exists_included_equivalence`: in an indecomposable multifusion category every
  algebra is Morita equivalent to an included algebra of the component of a simple summand.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj
open TensorCat (componentSubcategory componentSubcategory_iff_unitor)

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] {U : C} (R : Retract U (𝟙_ C))

/-- An object with an action of an algebra whose unit absorbs `p` has `p` acting trivially. -/
theorem leftUnitor_conj_of_action {X B : C} {p : 𝟙_ C ⟶ 𝟙_ C} {e : 𝟙_ C ⟶ B}
    (hp : p ≫ e = e) (a : B ⊗ X ⟶ X) (ha : e ▷ X ≫ a = (λ_ X).hom) :
    (λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom = 𝟙 X := by
  rw [← ha, ← comp_whiskerRight_assoc, hp, ha, Iso.inv_hom_id]

/-- An object with a right action of an algebra whose unit absorbs `p` has `p` acting
trivially. -/
theorem rightUnitor_conj_of_action {X B : C} {p : 𝟙_ C ⟶ 𝟙_ C} {e : 𝟙_ C ⟶ B}
    (hp : p ≫ e = e) (a : X ⊗ B ⟶ X) (ha : X ◁ e ≫ a = (ρ_ X).hom) :
    (ρ_ X).inv ≫ X ◁ p ≫ (ρ_ X).hom = 𝟙 X := by
  rw [← ha, ← MonoidalCategory.whiskerLeft_comp_assoc, hp, ha, Iso.inv_hom_id]

/-- The unit of an included algebra absorbs the idempotent of the summand. -/
theorem idem_comp_included_one
    (A : Mon (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    (R.r ≫ R.i) ≫ η[((componentInclusion R).mapMon.obj A).X] =
      η[((componentInclusion R).mapMon.obj A).X] := by
  change (R.r ≫ R.i) ≫ R.r ≫ η[A.X].hom = R.r ≫ η[A.X].hom
  rw [Category.assoc, R.retract_assoc]

/-- A bimodule over two included algebras lies in the component. -/
theorem componentSubcategory_bimod
    {A B : Mon (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory}
    (N : Bimod ((componentInclusion R).mapMon.obj A) ((componentInclusion R).mapMon.obj B)) :
    componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) N.X :=
  (componentSubcategory_iff_unitor _).2
    ⟨leftUnitor_conj_of_action (idem_comp_included_one R A) N.actLeft N.one_actLeft,
      rightUnitor_conj_of_action (idem_comp_included_one R B) N.actRight N.actRight_one⟩

/-- A bimodule over two included algebras, as a bimodule of the component. -/
def restrictBimod {A B : Mon (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory}
    (N : Bimod ((componentInclusion R).mapMon.obj A) ((componentInclusion R).mapMon.obj B)) :
    Bimod A B where
  X := ⟨N.X, componentSubcategory_bimod R N⟩
  actLeft := ObjectProperty.homMk N.actLeft
  actRight := ObjectProperty.homMk N.actRight
  one_actLeft := by
    refine ObjectProperty.hom_ext _ ?_
    change η[A.X].hom ▷ N.X ≫ N.actLeft = R.i ▷ N.X ≫ (λ_ N.X).hom
    let a : A.X.obj ⊗ N.X ⟶ N.X := N.actLeft
    have h : (R.r ≫ η[A.X].hom) ▷ N.X ≫ a = (λ_ N.X).hom := N.one_actLeft
    change η[A.X].hom ▷ N.X ≫ a = _
    rw [← h, ← comp_whiskerRight_assoc, R.retract_assoc]
  left_assoc := by
    refine ObjectProperty.hom_ext _ ?_
    have h := N.left_assoc
    change (𝟙 _ ≫ μ[A.X].hom) ▷ N.X ≫ N.actLeft = _ at h
    rwa [Category.id_comp] at h
  actRight_one := by
    refine ObjectProperty.hom_ext _ ?_
    change N.X ◁ η[B.X].hom ≫ N.actRight = N.X ◁ R.i ≫ (ρ_ N.X).hom
    let a : N.X ⊗ B.X.obj ⟶ N.X := N.actRight
    have h : N.X ◁ (R.r ≫ η[B.X].hom) ≫ a = (ρ_ N.X).hom := N.actRight_one
    change N.X ◁ η[B.X].hom ≫ a = _
    rw [← h, ← MonoidalCategory.whiskerLeft_comp_assoc, R.retract_assoc]
  right_assoc := by
    refine ObjectProperty.hom_ext _ ?_
    have h := N.right_assoc
    change N.X ◁ (𝟙 _ ≫ μ[B.X].hom) ≫ N.actRight = _ at h
    rwa [Category.id_comp] at h
  middle_assoc := ObjectProperty.hom_ext _ N.middle_assoc

/-- An algebra lying in the component is an included algebra. -/
theorem mapMon_componentMon (X : Mon C)
    (hX : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) X.X) :
    (componentInclusion R).mapMon.obj (TensorCat.componentMon R X hX) = X := by
  refine congrArg (@Mon.mk C _ _ X.X) (MonObj.ext _ _ ?_)
  exact Category.id_comp _

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [HasCoequalizers (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory]
  [∀ X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory,
    PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory,
    PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Including algebras of a component is an equivalence on the categories of bimodules. -/
theorem includedAlgebras_mapFunctor_isEquivalence
    (A B : AlgebraBicat (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    ((includedAlgebras R).mapFunctor A B).IsEquivalence := by
  have : ((includedAlgebras R).mapFunctor A B).Faithful :=
    ⟨fun h => Bimod.hom_ext _ _ (ObjectProperty.hom_ext _ (congrArg Bimod.Hom.hom h))⟩
  have : ((includedAlgebras R).mapFunctor A B).Full := ⟨fun {M N} g =>
    ⟨{ hom := ObjectProperty.homMk g.hom
       left_act_hom := by
        refine ObjectProperty.hom_ext _ ?_
        let f : M.X.obj ⟶ N.X.obj := g.hom
        have h : (𝟙 _ ≫ M.actLeft.hom) ≫ f = A.toMon.X.obj ◁ f ≫ 𝟙 _ ≫ N.actLeft.hom :=
          g.left_act_hom
        change M.actLeft.hom ≫ f = A.toMon.X.obj ◁ f ≫ N.actLeft.hom
        simpa using h
       right_act_hom := by
        refine ObjectProperty.hom_ext _ ?_
        let f : M.X.obj ⟶ N.X.obj := g.hom
        have h : (𝟙 _ ≫ M.actRight.hom) ≫ f = f ▷ B.toMon.X.obj ≫ 𝟙 _ ≫ N.actRight.hom :=
          g.right_act_hom
        change M.actRight.hom ≫ f = f ▷ B.toMon.X.obj ≫ N.actRight.hom
        simpa using h },
      Bimod.hom_ext _ _ rfl⟩⟩
  have : ((includedAlgebras R).mapFunctor A B).EssSurj := ⟨fun N =>
    ⟨restrictBimod R N, ⟨Bimod.isoOfIso (Iso.refl _)
      (by
        change (𝟙 _ ≫ N.actLeft) ≫ 𝟙 N.X = _ ◁ 𝟙 N.X ≫ N.actLeft
        simp)
      (by
        change (𝟙 _ ≫ N.actRight) ≫ 𝟙 N.X = 𝟙 N.X ▷ _ ≫ N.actRight
        simp)⟩⟩⟩
  exact { }

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [TensorCat.IsMultifusion k C]

include k in
/-- In an indecomposable multifusion category every algebra is Morita equivalent to an included
algebra of the component of a simple summand of the unit. -/
theorem exists_included_equivalence [Simple U] (hC : MonoidalCategory.IsIndecomposable C)
    (Y : AlgebraBicat C) :
    ∃ A : AlgebraBicat (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory,
      Nonempty (Bicategory.Equivalence ((includedAlgebras R).obj A) Y) := by
  let _ : RigidCategory C := TensorCat.IsMultitensor.rigidCategory k C
  obtain ⟨V, V', hVV', hV, hV', s, hs⟩ := exists_pairing_column k R hC
  have hX : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) (Sandwich.mon Y.toMon V V').X :=
    TensorCat.componentSubcategory_tensor hV
      (TensorCat.componentSubcategory_tensor (componentSubcategory_id _) hV')
  obtain ⟨i₁⟩ := Sandwich.nonempty_iso_regular Y.toMon V V'
  obtain ⟨i₂⟩ := Sandwich.nonempty_iso_regular_right Y.toMon V V' s hs
  let e₂ : Bicategory.Equivalence (⟨Sandwich.mon Y.toMon V V'⟩ : AlgebraBicat C) Y :=
    Bicategory.Equivalence.mkOfAdjointifyCounit
      (f := Sandwich.left Y.toMon V V') (g := Sandwich.right Y.toMon V V') i₁.symm i₂
  refine ⟨⟨TensorCat.componentMon R _ hX⟩, ?_⟩
  change Nonempty (Bicategory.Equivalence
    (⟨(componentInclusion R).mapMon.obj (TensorCat.componentMon R _ hX)⟩ : AlgebraBicat C) Y)
  rw [mapMon_componentMon]
  exact ⟨e₂⟩

end DefectTQFT.Walls
