/-
Symmetric Frobenius algebras of a component and of the whole category.
-/
import Canon.DefectTQFT.ComponentInclusion
import Canon.Lemmas.DefectTQFT.Walls.IncludedFrobenius
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.Biequivalence
import Canon.Lemmas.DefectTQFT.Walls.SandwichForm
import Canon.Lemmas.DefectTQFT.Walls.SemisimpleInclusion
import Canon.Lemmas.DefectTQFT.Walls.TraceOfForm
import Canon.Lemmas.Bicategory.SimpleClassCount
import Canon.TensorCat.ComponentPivotal

/-!
# Symmetric Frobenius algebras under the inclusion of a component

For a summand of the unit of a pivotal category whose component has the restricted pivotal
structure:

* `DefectTQFT.Walls.isMatchedPair_restricted_iff`: a form in the component is matched with itself
  exactly when its composite with `U ⟶ 𝟙` is.
* `DefectTQFT.Walls.isDeltaSeparableSymmetric_includedFrobenius`: included Δ-separable symmetric
  Frobenius algebras are Δ-separable symmetric.
* `DefectTQFT.Walls.exists_frobenius_included_equivalence`: in an indecomposable multifusion
  category with spherical fusion component, every Δ-separable symmetric Frobenius algebra is
  Morita equivalent to an included one.
* `DefectTQFT.Walls.includedFrobeniusBicat`: including them, an equivalence of bicategories over
  the inclusion of algebras.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj ComonObj PivotalCategoryB
open TensorCat (componentSubcategory componentSubcategory_iff_unitor IsSemisimple IsSeparableAlgebra
  RightMod IsMultifusion IsRestrictedPivotal IsDeltaSeparableSymmetric)
open StringNet (IsMatchedPair pivotalEvaluation)

attribute [local instance 2000] RightRigidCategory.rightDual

namespace DefectTQFT.Walls

section Component

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U : C} (R : Retract U (𝟙_ C))

/-- A morphism from an object of the component to the unit absorbs the idempotent. -/
theorem comp_idem_of_component {p q : 𝟙_ C ⟶ 𝟙_ C} {X : C} (h : componentSubcategory p q X)
    (f : X ⟶ 𝟙_ C) : f ≫ p = f := by
  have hl := ((componentSubcategory_iff_unitor _).1 h).1
  have hp : (λ_ (𝟙_ C)).inv ≫ p ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = p := by
    simp [unitors_equal, unitors_inv_equal]
  conv_lhs => rw [← hp, ← TensorCat.leftUnitor_conj_naturality, hl, Category.id_comp]

variable [RightRigidCategory C] [PivotalCategoryB C]
  [RightRigidCategory (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory]
  [PivotalCategoryB (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory]

/-- With the restricted pivotal structure, a form of the component is matched with itself exactly
when its composite with the inclusion of the summand is. -/
theorem isMatchedPair_restricted_iff (hR : IsRestrictedPivotal R)
    {X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory}
    (b : X ⊗ X ⟶ 𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    IsMatchedPair (C := C) (A := X.obj) (B := X.obj) (b.hom ≫ R.i) (b.hom ≫ R.i) ↔
      IsMatchedPair b b := by
  obtain ⟨φ, h1, h2⟩ := hR X
  constructor
  · rintro ⟨θ, e1, e2⟩
    let t : X ≅ (Xᘁ : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :=
      ObjectProperty.isoMk _ (θ ≪≫ φ.symm)
    refine ⟨t, ObjectProperty.hom_ext _ ((cancel_mono R.i).1 ?_),
      ObjectProperty.hom_ext _ ((cancel_mono R.i).1 ?_)⟩
    · change b.hom ≫ R.i = ((θ.hom ≫ φ.inv) ▷ X.obj ≫ _) ≫ R.i
      rw [Category.assoc, ← h1, ← comp_whiskerRight_assoc, Category.assoc, φ.inv_hom_id,
        Category.comp_id]
      exact e1
    · change b.hom ≫ R.i = (X.obj ◁ (θ.hom ≫ φ.inv) ≫ _) ≫ R.i
      rw [Category.assoc]
      change b.hom ≫ R.i = X.obj ◁ (θ.hom ≫ φ.inv) ≫
        ((pivotalIso X).hom ▷ (Xᘁ : (componentSubcategory (R.r ≫ R.i)
              (R.r ≫ R.i)).FullSubcategory) ≫
            ε_ (Xᘁ : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) _).hom ≫ R.i
      rw [← h2, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, φ.inv_hom_id,
        Category.comp_id]
      exact e2
  · rintro ⟨θ, e1, e2⟩
    let t : X.obj ≅ (X.objᘁ : C) :=
      { hom := θ.hom.hom ≫ φ.hom
        inv := φ.inv ≫ θ.inv.hom
        hom_inv_id := by
          rw [Category.assoc, φ.hom_inv_id_assoc]
          exact congrArg InducedCategory.Hom.hom θ.hom_inv_id
        inv_hom_id := by
          have : θ.inv.hom ≫ θ.hom.hom = 𝟙 _ := congrArg InducedCategory.Hom.hom θ.inv_hom_id
          rw [Category.assoc, reassoc_of% this, φ.inv_hom_id] }
    refine ⟨t, ?_, ?_⟩
    · rw [congrArg InducedCategory.Hom.hom e1]
      change (θ.hom.hom ▷ X.obj ≫ _) ≫ R.i = (θ.hom.hom ≫ φ.hom) ▷ X.obj ≫ _
      rw [Category.assoc, ← h1, comp_whiskerRight, Category.assoc]
    · rw [congrArg InducedCategory.Hom.hom e2]
      change (X.obj ◁ θ.hom.hom ≫ _) ≫ R.i = X.obj ◁ (θ.hom.hom ≫ φ.hom) ≫ _
      rw [Category.assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      exact congrArg _ h2.symm

/-- An included Δ-separable symmetric Frobenius algebra is Δ-separable symmetric. -/
theorem isDeltaSeparableSymmetric_includedFrobenius (hR : IsRestrictedPivotal R)
    (X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) [FrobeniusObj X]
    (h : IsDeltaSeparableSymmetric X) :
    @IsDeltaSeparableSymmetric C _ _ _ _ ((componentInclusion R).obj X)
      (includedFrobenius R X) := by
  let _ : FrobeniusObj ((componentInclusion R).obj X) := includedFrobenius R X
  have hc := formCopairing_counit X
  have hm := isMatchedPair_of_formSymmetric hc.zigzag_right hc.zigzag_left
    ((formSymmetric_counit_iff X).2 h.symmetric)
  refine ⟨?_, (formSymmetric_counit_iff _).1 (formSymmetric_of_isMatchedPair ?_)⟩
  · change Δ[X].hom ≫ 𝟙 _ ≫ μ[X].hom = 𝟙 X.obj
    rw [Category.id_comp]
    exact congrArg InducedCategory.Hom.hom h.comul_mul
  · have hb := (isMatchedPair_restricted_iff R hR _).2 hm
    have e : (μ[(componentInclusion R).obj X] ≫ ε[(componentInclusion R).obj X]) =
        (μ[X] ≫ ε[X]).hom ≫ R.i := by
      change (𝟙 _ ≫ μ[X].hom) ≫ ε[X].hom ≫ R.i = (μ[X].hom ≫ ε[X].hom) ≫ R.i
      simp
    rw [e]
    exact hb

end Component

section Morita

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [Preadditive C]
  [MonoidalPreadditive C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- An algebra Morita equivalent to a zero algebra is zero. -/
theorem isZero_of_equivalence {X Y : AlgebraBicat C} (e : Bicategory.Equivalence X Y)
    (h : IsZero X.toMon.X) : IsZero Y.toMon.X := by
  let M : Bimod Y.toMon X.toMon := e.inv
  let N : Bimod X.toMon Y.toMon := e.hom
  have hM : 𝟙 M.X = 0 := by
    have hu : 𝟙 M.X = (ρ_ M.X).inv ≫ M.X ◁ η[X.toMon.X] ≫ M.actRight := by
      rw [M.actRight_one, Iso.inv_hom_id]
    rw [hu, h.eq_of_tgt η[X.toMon.X] 0]
    simp
  have hP : 𝟙 (M.tensorBimod N).X = 0 := by
    have : M.X ◁ 𝟙 N.X = 0 ∧ 𝟙 (M.X ⊗ N.X) = 0 := by
      have h0 : 𝟙 (M.X ⊗ N.X) = 0 := by rw [← id_whiskerRight, hM]; simp
      exact ⟨by rw [MonoidalCategory.whiskerLeft_id, h0], h0⟩
    rw [← cancel_epi (Bimod.tensorπ M N), Category.comp_id, comp_zero,
      ← Category.id_comp (Bimod.tensorπ M N), this.2, zero_comp]
  have i : (M.tensorBimod N).X ≅ Y.toMon.X :=
    { hom := e.counit.hom.hom
      inv := e.counit.inv.hom
      hom_inv_id := congrArg Bimod.Hom.hom e.counit.hom_inv_id
      inv_hom_id := congrArg Bimod.Hom.hom e.counit.inv_hom_id }
  exact ((IsZero.iff_id_eq_zero _).2 hP).of_iso i.symm

end Morita

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory.{v} C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsMultifusion k C]
  [RightRigidCategory C] [PivotalCategoryB C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {U : C} (R : Retract U (𝟙_ C))
  [RightRigidCategory (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory]
  [PivotalCategoryB (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory]
  [HasCoequalizers (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory]
  [∀ X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory,
    PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory,
    PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [TensorCat.IsSphericalFusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory]
  [Simple U]

include k in
/-- In an indecomposable multifusion category whose component of a simple summand of the unit is
spherical fusion with the restricted pivotal structure, every Δ-separable symmetric
Frobenius algebra is Morita equivalent to an included one. -/
theorem exists_frobenius_included_equivalence (hC : MonoidalCategory.IsIndecomposable C)
    (hR : IsRestrictedPivotal R) (Y : SymmetricFrobeniusAlgebra C) :
    ∃ F : SymmetricFrobeniusAlgebra (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory,
      Nonempty (Bicategory.Equivalence ((includedAlgebras R).obj F.toAlgebraBicat)
        Y.toAlgebraBicat) := by
  let _ : RigidCategory C := { (inferInstance : RightRigidCategory C),
    (TensorCat.IsMultitensor.rigidCategory k C).toLeftRigidCategory with }
  obtain ⟨V, V', hVV', hV, hV', s, hs⟩ := exists_pairing_column k R hC
  obtain ⟨u, hu⟩ : ∃ u : V' ⟶ (Vᘁ : C), u ▷ V ≫ ε_ V (Vᘁ : C) = ε_ V V' :=
    ⟨_, whiskerRight_curry_evaluation (ε_ V V')⟩
  have hs' : (s ≫ u ▷ V) ≫ ε_ V (Vᘁ : C) = 𝟙 _ := by rw [Category.assoc, hu, hs]
  -- the sandwiched algebra
  let y : Mon C := Mon.mk Y.obj
  have hX : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) (Sandwich.mon y V (Vᘁ : C)).X :=
    TensorCat.componentSubcategory_tensor hV (TensorCat.componentSubcategory_tensor
      (componentSubcategory_id _) (TensorCat.componentSubcategory_of_exactPairing_left _ _ hV))
  obtain ⟨i₁⟩ := Sandwich.nonempty_iso_regular y V (Vᘁ : C)
  obtain ⟨i₂⟩ := Sandwich.nonempty_iso_regular_right y V (Vᘁ : C) (s ≫ u ▷ V) hs'
  let eS : Bicategory.Equivalence (⟨Sandwich.mon y V (Vᘁ : C)⟩ : AlgebraBicat C)
      Y.toAlgebraBicat :=
    Bicategory.Equivalence.mkOfAdjointifyCounit
      (f := Sandwich.left y V (Vᘁ : C)) (g := Sandwich.right y V (Vᘁ : C)) i₁.symm i₂
  let A := TensorCat.componentMon R (Sandwich.mon y V (Vᘁ : C)) hX
  have hA : Nonempty (Bicategory.Equivalence ((includedAlgebras R).obj ⟨A⟩) Y.toAlgebraBicat) := by
    change Nonempty (Bicategory.Equivalence (⟨(componentInclusion R).mapMon.obj A⟩ :
      AlgebraBicat C) Y.toAlgebraBicat)
    rw [mapMon_componentMon]
    exact ⟨eS⟩
  -- it is separable
  have hAsep : IsSeparableAlgebra A.X := by
    have hY : IsSemisimple (RightMod Y.toAlgebraBicat.toMon.X) :=
      ModuleMorita.isSemisimple_of_isSeparableAlgebra k
        (isSeparableAlgebra_of_comul_mul Y.isDeltaSeparableSymmetric.comul_mul)
    obtain ⟨e⟩ := CategoryTheory.Bicategory.nonempty_equivalence_symm hA
    have : IsSemisimple (RightMod ((componentInclusion R).mapMon.obj A).X) :=
      isSemisimple_rightMod_of_equivalence k e
    have := (isSemisimple_included_iff k R A).1 this
    exact ModuleMorita.isSeparableAlgebra_of_isSemisimple k _
  -- its form
  let e : A.X ⟶ 𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
    ObjectProperty.homMk (Sandwich.form y V ε[Y.obj] ≫ R.r)
  have hm : IsMatchedPair (μ[A.X] ≫ e) (μ[A.X] ≫ e) := by
    refine (isMatchedPair_restricted_iff R hR _).1 ?_
    have hc := formCopairing_counit Y.obj
    have h0 := isMatchedPair_of_formSymmetric hc.zigzag_right hc.zigzag_left
      ((formSymmetric_counit_iff Y.obj).2 Y.isDeltaSeparableSymmetric.symmetric)
    have h1 := Sandwich.isMatchedPair_form y V ε[Y.obj] h0
    have hEq : (μ[A.X] ≫ e).hom ≫ R.i =
        (Sandwich.mon y V (Vᘁ : C)).mon.mul ≫ Sandwich.form y V ε[Y.obj] := by
      change ((Sandwich.mon y V (Vᘁ : C)).mon.mul ≫ Sandwich.form y V ε[Y.obj] ≫ R.r) ≫ R.i = _
      rw [Category.assoc, Category.assoc, comp_idem_of_component hX]
    rw [hEq]
    exact h1
  obtain ⟨c, hc1, hc2⟩ := exists_formCopairing_of_isMatchedPair hm
  have hcop : FormCopairing A.X e c := ⟨hc1, hc2⟩
  let _ : FrobeniusObj A.X := hcop.frobenius
  -- its modules with a trace
  have := TensorCat.RightMod.actionLinear k A.X
  have := rightMod_isModuleCategory k hAsep
  have := TensorCat.RightMod.isFiniteAbelian_of_isSeparableAlgebra k hAsep
  have := TensorCat.RightMod.isSemisimple_of_isSeparableAlgebra k hAsep
  obtain ⟨Θ⟩ := exists_moduleTrace_of_symmetric (A := A.X) k (formSymmetric_of_isMatchedPair hm)
    hAsep
  obtain ⟨X', hX', hds, hM⟩ := exists_frobenius_isModuleEquivalent k Θ
  have hX'sep : IsSeparableAlgebra X' := isSeparableAlgebra_of_comul_mul hds.comul_mul
  have hXA : Nonempty (Bicategory.Equivalence (AlgebraBicat.of X') (AlgebraBicat.of A.X)) :=
    CategoryTheory.Bicategory.nonempty_equivalence_symm
      ((nonempty_equivalence_of_iff_rightMod k hAsep hX'sep).2 hM)
  have hI : Nonempty (Bicategory.Equivalence ((includedAlgebras R).obj (AlgebraBicat.of X'))
      ((includedAlgebras R).obj ⟨A⟩)) :=
    (nonempty_equivalence_map_iff (includedAlgebras R)
      (includedAlgebras_mapFunctor_isEquivalence R _ _)
      (includedAlgebras_mapFunctor_isEquivalence R _ _)
      (includedAlgebras_mapFunctor_isEquivalence R _ _)
      (includedAlgebras_mapFunctor_isEquivalence R _ _)).2 hXA
  obtain ⟨eXY⟩ := CategoryTheory.Bicategory.nonempty_equivalence_trans hI hA
  exact ⟨⟨X', hds⟩, ⟨eXY⟩⟩

variable (hR : IsRestrictedPivotal R)

/-- A Frobenius algebra of the component as one of the category. -/
def includedFrobeniusAlgebra
    (F : SymmetricFrobeniusAlgebra (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    SymmetricFrobeniusAlgebra C where
  obj := (componentInclusion R).obj F.obj
  frobenius := includedFrobenius R F.obj
  isDeltaSeparableSymmetric :=
    isDeltaSeparableSymmetric_includedFrobenius R hR F.obj F.isDeltaSeparableSymmetric

/-- The inclusion of algebras, restricted to Δ-separable symmetric Frobenius algebras. -/
noncomputable def includedFrobeniusBicat :
    Pseudofunctor
      (FrobeniusAlgebraBicat (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
      (FrobeniusAlgebraBicat C) :=
  (liftInduced (includedAlgebras R) SymmetricFrobeniusAlgebra.toAlgebraBicat).comp
    (reindex (g := (SymmetricFrobeniusAlgebra.toAlgebraBicat :
        SymmetricFrobeniusAlgebra C → AlgebraBicat C))
      (includedFrobeniusAlgebra R hR)).toPseudofunctor

omit [Preadditive C] [MonoidalPreadditive C] [Simple U] in
/-- The inclusion of Frobenius algebras lies over the inclusion of algebras. -/
theorem includedFrobeniusBicat_comp_forget :
    (includedFrobeniusBicat R hR).comp Bicategory.InducedBicategory.forget.toPseudofunctor =
      Bicategory.InducedBicategory.forget.toPseudofunctor.comp (includedAlgebras R) :=
  (comp_reindex_forget (g := (SymmetricFrobeniusAlgebra.toAlgebraBicat :
        SymmetricFrobeniusAlgebra C → AlgebraBicat C)) _).trans
    (liftInduced_comp_forget (includedAlgebras R) SymmetricFrobeniusAlgebra.toAlgebraBicat)

include k in
/-- Including Δ-separable symmetric Frobenius algebras of a spherical fusion component
with the restricted pivotal structure is an equivalence of bicategories. -/
theorem isBicategoryEquivalence_includedFrobeniusBicat
    (hC : MonoidalCategory.IsIndecomposable C) :
    IsBicategoryEquivalence (includedFrobeniusBicat R hR) := by
  refine ⟨fun Y => ?_, fun S T => ?_⟩
  · obtain ⟨F, e⟩ := exists_frobenius_included_equivalence k R hC hR Y
    exact ⟨F, nonempty_equivalence_induced_iff.2 e⟩
  · exact comp_mapFunctor_isEquivalence _ _
      (liftInduced_mapFunctor_isEquivalence _ _ (includedAlgebras_mapFunctor_isEquivalence R _ _))
      (reindex_mapFunctor_isEquivalence _ _ _)

end DefectTQFT.Walls
