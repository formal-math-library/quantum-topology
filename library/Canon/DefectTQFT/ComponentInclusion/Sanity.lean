/-
Tests for the inclusion of a component category.
-/
import Canon.DefectTQFT.ComponentInclusion
import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.Bimod.Component
import Canon.Lemmas.DefectTQFT.Walls.ColumnPairing
import Canon.Lemmas.DefectTQFT.Walls.FrobeniusTrace
import Canon.Lemmas.DefectTQFT.Walls.SandwichAlgebra
import Canon.Lemmas.DefectTQFT.Walls.SandwichForm
import Canon.Lemmas.TensorCat.Column.Indecomposable
import Canon.Lemmas.TensorCat.ComponentFusion
import Canon.Lemmas.TensorCat.EndPairVec
import Canon.Lemmas.TensorCat.PairUnitComponent
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.TensorCat.ComponentPivotal
import Canon.TensorCat.SeparableAlgebra
import Canon.TensorCat.Witnesses.PairCategory
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Tests for the inclusion of a component

* The unit comparison of the inclusion is forced.
* Included algebras have the same object and product and the unit composed with the projection;
  included bimodules have the same actions, and composites are compared by the quotient morphisms.
* Inclusion is fully faithful on bimodules, each bimodule between included algebras being one of
  the component; it keeps and reflects separability of algebras.
* In a pivotal category it keeps Δ-separable symmetric Frobenius algebras: the coproduct stays and
  the counit is followed by `U ⟶ 𝟙`.
* In an indecomposable multifusion category and for a simple summand of the unit every algebra is
  Morita equivalent to an included one.
* The 2 × 2 matrices of vector spaces are an example with a summand that is not the whole unit:
  there the included unit algebra has a unit that is no isomorphism.
* For the whole unit as summand an algebra keeps its unit.
* Where the idempotent is central, as in a braided category, only algebras of the component are
  Morita equivalent to included ones; so for pairs of vector spaces the unit algebra is not.
* For pairs and the summand `(ℚ, 0)` of the unit the included unit algebra has the projection for
  its unit, its regular bimodule goes to `(ℚ, 0)`, neither zero nor the unit of the pairs, and
  `(0, ℚ)` is no included object.
-/

namespace DefectTQFT.ComponentInclusionSanity

universe w v u

open CategoryTheory MonoidalCategory Limits TensorCat MonObj

/-- Bimodules can be composed: there are coequalisers, and products keep colimits. -/
class HasBimodules (C : Type u) [Category.{v} C] [MonoidalCategory C] : Prop where
  hasCoequalizers : HasCoequalizers C
  tensorLeft (X : C) : PreservesColimitsOfSize.{0, 0} (tensorLeft X)
  tensorRight (X : C) : PreservesColimitsOfSize.{0, 0} (tensorRight X)

attribute [local instance] HasBimodules.hasCoequalizers HasBimodules.tensorLeft
  HasBimodules.tensorRight

/-- In a multitensor category bimodules can be composed. -/
theorem hasBimodules_of_isMultitensor (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsMultitensor k C] : HasBimodules C :=
  ⟨IsMultitensor.hasCoequalizers k C, IsMultitensor.preservesColimits_tensorLeft k,
    IsMultitensor.preservesColimits_tensorRight k⟩

/-- The unit of an algebra. -/
abbrev one {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : AlgebraBicat C) :
    𝟙_ C ⟶ A.toMon.X :=
  η[A.toMon.X]

/-- The product of an algebra. -/
abbrev mul {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : AlgebraBicat C) :
    A.toMon.X ⊗ A.toMon.X ⟶ A.toMon.X :=
  μ[A.toMon.X]

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U : C} (R : Retract U (𝟙_ C))

/-- The component of a summand of the unit. -/
abbrev Component : Type u := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory

/-- Included objects are exactly the objects of the component. -/
theorem essImage_iff (X : C) :
    (componentInclusion R).essImage X ↔ componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) X :=
  ⟨fun ⟨Y, ⟨e⟩⟩ => (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).prop_of_iso e Y.property,
    fun h => ⟨⟨X, h⟩, ⟨Iso.refl X⟩⟩⟩

/-- An algebra lying in the component is included from itself read in the component. -/
theorem included_componentMon (A : Mon C)
    (hA : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) A.X) :
    (componentInclusion R).mapMon.obj (componentMon R A hA) = A :=
  congrArg (@Mon.mk C _ _ A.X) (MonObj.ext _ _ (Category.id_comp _))

/-- The unit comparison is forced: `𝟙 ⟶ U` is the projection as soon as it makes the inclusion
unital at `U`. -/
theorem unit_comparison_unique (e : 𝟙_ C ⟶ U) (h : e ▷ U ≫ R.i ▷ U = 𝟙 (𝟙_ C ⊗ U)) : e = R.r := by
  have h1 : (e ≫ R.i) ≫ R.r = R.r := by
    rw [← cancel_mono (λ_ U).inv, Category.assoc, leftUnitor_inv_naturality]
    calc (e ≫ R.i) ≫ (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ R.r
        = (λ_ (𝟙_ C)).inv ≫ (e ≫ R.i) ▷ 𝟙_ C ≫ 𝟙_ C ◁ R.r := by
          rw [unitors_inv_equal, rightUnitor_inv_naturality_assoc]
      _ = (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ R.r := by
          rw [← whisker_exchange, comp_whiskerRight, h, Category.comp_id]
  rwa [Category.assoc, R.retract, Category.comp_id] at h1

/-- Any lax monoidal structure on the inclusion that keeps products has the projection for its
unit comparison. -/
theorem laxMonoidal_unit_eq (L : (componentInclusion R).LaxMonoidal)
    (h : ∀ X, L.μ (𝟙_ _) X = 𝟙 _) : L.ε = R.r := by
  refine unit_comparison_unique R L.ε ?_
  have h2 := L.left_unitality ⟨U, componentSubcategory_retract R⟩
  rw [h] at h2
  let e : 𝟙_ C ⟶ U := L.ε
  change (λ_ U).hom = e ▷ U ≫ 𝟙 (U ⊗ U) ≫ R.i ▷ U ≫ (λ_ U).hom at h2
  change e ▷ U ≫ R.i ▷ U = 𝟙 _
  rw [Category.id_comp] at h2
  rw [← cancel_mono (λ_ U).hom, Category.assoc, ← h2, Category.id_comp]

/-- The unit of an included algebra absorbs the idempotent of the summand, which therefore acts
trivially on its left modules. -/
theorem idempotent_left {A : Mon (Component R)} {X : C}
    (a : ((componentInclusion R).mapMon.obj A).X ⊗ X ⟶ X)
    (ha : η[((componentInclusion R).mapMon.obj A).X] ▷ X ≫ a = (λ_ X).hom) :
    (λ_ X).inv ≫ (R.r ≫ R.i) ▷ X ≫ (λ_ X).hom = 𝟙 X := by
  have h : (R.r ≫ R.i) ≫ η[((componentInclusion R).mapMon.obj A).X] =
      η[((componentInclusion R).mapMon.obj A).X] := by
    change (R.r ≫ R.i) ≫ R.r ≫ η[A.X].hom = R.r ≫ η[A.X].hom
    rw [Category.assoc, R.retract_assoc]
  rw [← ha, ← comp_whiskerRight_assoc, h, ha, Iso.inv_hom_id]

/-- The same for right modules. -/
theorem idempotent_right {A : Mon (Component R)} {X : C}
    (a : X ⊗ ((componentInclusion R).mapMon.obj A).X ⟶ X)
    (ha : X ◁ η[((componentInclusion R).mapMon.obj A).X] ≫ a = (ρ_ X).hom) :
    (ρ_ X).inv ≫ X ◁ (R.r ≫ R.i) ≫ (ρ_ X).hom = 𝟙 X := by
  have h : (R.r ≫ R.i) ≫ η[((componentInclusion R).mapMon.obj A).X] =
      η[((componentInclusion R).mapMon.obj A).X] := by
    change (R.r ≫ R.i) ≫ R.r ≫ η[A.X].hom = R.r ≫ η[A.X].hom
    rw [Category.assoc, R.retract_assoc]
  rw [← ha, ← MonoidalCategory.whiskerLeft_comp_assoc, h, ha, Iso.inv_hom_id]

end General

section Multifusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {U : C} (R : Retract U (𝟙_ C)) [HasBimodules C] [HasBimodules (Component R)]

/-- The source's setting: in an indecomposable multifusion category and for a simple summand of
the unit, every algebra is Morita equivalent to an included one. -/
theorem exists_included_of_multifusion (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
    [IsMultifusion k C] [Simple U] (hC : MonoidalCategory.IsIndecomposable C)
    (Y : AlgebraBicat C) :
    ∃ A : AlgebraBicat (Component R),
      Nonempty (Bicategory.Equivalence ((includedAlgebras R).obj A) Y) := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  obtain ⟨V, V', hVV', hV, hV', s, hs⟩ := Walls.exists_pairing_column k R hC
  have hX : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) (Walls.Sandwich.mon Y.toMon V V').X :=
    componentSubcategory_tensor hV
      (componentSubcategory_tensor (Walls.componentSubcategory_id _) hV')
  obtain ⟨i₁⟩ := Walls.Sandwich.nonempty_iso_regular Y.toMon V V'
  obtain ⟨i₂⟩ := Walls.Sandwich.nonempty_iso_regular_right Y.toMon V V' s hs
  let e : Bicategory.Equivalence (⟨Walls.Sandwich.mon Y.toMon V V'⟩ : AlgebraBicat C) Y :=
    Bicategory.Equivalence.mkOfAdjointifyCounit (f := Walls.Sandwich.left Y.toMon V V')
      (g := Walls.Sandwich.right Y.toMon V V') i₁.symm i₂
  refine ⟨⟨componentMon R _ hX⟩, ?_⟩
  change Nonempty (Bicategory.Equivalence
    (⟨(componentInclusion R).mapMon.obj (componentMon R _ hX)⟩ : AlgebraBicat C) Y)
  rw [included_componentMon]
  exact ⟨e⟩

end Multifusion

section Matrices

/-- Bimodules of 2 × 2 matrices of complex vector spaces can be composed. -/
theorem hasBimodules_matrices : HasBimodules EndPair.Cat :=
  have : IsMultifusion ℂ EndPair.Cat := EndPair.isMultifusion
  hasBimodules_of_isMultitensor ℂ EndPair.Cat

/-- So can those of a component. -/
theorem hasBimodules_matrixComponent {U : EndPair.Cat} (R : Retract U (𝟙_ EndPair.Cat)) :
    HasBimodules (Component R) :=
  have : IsMultifusion ℂ EndPair.Cat := EndPair.isMultifusion
  have : IsMultifusion ℂ (Component R) := isMultifusion_component ℂ R
  hasBimodules_of_isMultitensor ℂ (Component R)

attribute [local instance] hasBimodules_matrices hasBimodules_matrixComponent

/-- The 2 × 2 matrices of complex vector spaces have a simple summand of the unit for which the
projection is no isomorphism. -/
theorem exists_matrix_summand :
    ∃ (U : EndPair.Cat) (R : Retract U (𝟙_ EndPair.Cat)), Simple U ∧ ¬ IsIso R.r := by
  have hC : IsMultifusion ℂ EndPair.Cat := EndPair.isMultifusion
  obtain ⟨U, R, hU⟩ := exists_simple_retract_unit ℂ EndPair.exists_not_isZero
  refine ⟨U, R, hU, fun _ => ?_⟩
  have hs : Simple (𝟙_ EndPair.Cat) := Simple.of_iso (asIso R.r)
  have hm : EndPair.mulEnd (1, 0) ≠ 0 := fun h => by
    have h1 := congrArg EndPair.value h
    rw [EndPair.value_mulEnd] at h1
    change ((1, 0) : ℂ × ℂ) = 0 at h1
    simp [Prod.ext_iff] at h1
  have := IsLocallyFinite.hasKernels (k := ℂ) (C := EndPair.Cat)
  have hi : IsIso (EndPair.mulEnd (1, 0)) := isIso_of_hom_simple hm
  have h2 : EndPair.mulEnd (1, 0) = 𝟙 _ := by
    rw [← cancel_epi (EndPair.mulEnd (1, 0)), Category.comp_id]
    refine EndPair.eq_of_value ?_
    rw [EndPair.value_mulEnd]
    change ((1, 0) : ℂ × ℂ) • ((1, 0) : ℂ × ℂ) • ((1, 1) : ℂ × ℂ) = (1, 0)
    simp
  have h3 := congrArg EndPair.value h2
  rw [EndPair.value_mulEnd] at h3
  change ((1, 0) : ℂ × ℂ) = (1, 1) at h3
  simp [Prod.ext_iff] at h3

/-- For such a summand every algebra of matrices is Morita equivalent to an included one, although
the included unit algebra has a unit that is no isomorphism. -/
theorem exists_matrix_example :
    ∃ (U : EndPair.Cat) (R : Retract U (𝟙_ EndPair.Cat)), Simple U ∧
      (∀ Y : AlgebraBicat EndPair.Cat, ∃ A : AlgebraBicat (Component R),
        Nonempty (Bicategory.Equivalence ((includedAlgebras R).obj A) Y)) ∧
      ¬ IsIso (one ((includedAlgebras R).obj ⟨Mon.trivial _⟩)) := by
  have hC : IsMultifusion ℂ EndPair.Cat := EndPair.isMultifusion
  obtain ⟨U, R, hU, hR⟩ := exists_matrix_summand
  refine ⟨U, R, hU, exists_included_of_multifusion R ℂ ⟨EndPair.exists_not_isZero,
    fun _ _ _ _ _ _ ⟨e⟩ => EndPair.forall_isZero_or e.toEquivalence.functor inferInstance⟩,
    fun hi => hR ?_⟩
  change IsIso (R.r ≫ 𝟙 _) at hi
  rwa [Category.comp_id] at hi

end Matrices

section Algebras

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U : C} (R : Retract U (𝟙_ C))
  [HasBimodules C] [HasBimodules (Component R)] {A B D : AlgebraBicat (Component R)}

/-- An included algebra has the same object and multiplication, and the projection followed by
its unit for its unit. -/
theorem included_algebra (A : AlgebraBicat (Component R)) :
    ((includedAlgebras R).obj A).toMon.X = A.toMon.X.obj ∧
      mul ((includedAlgebras R).obj A) = (mul A).hom ∧
      one ((includedAlgebras R).obj A) = R.r ≫ (one A).hom :=
  ⟨rfl, Category.id_comp _, rfl⟩

/-- An included bimodule has the same actions. -/
theorem included_bimodule (M : A ⟶ B) :
    ((includedAlgebras R).map M).actLeft = M.actLeft.hom ∧
      ((includedAlgebras R).map M).actRight = M.actRight.hom :=
  ⟨Category.id_comp _, Category.id_comp _⟩

/-- The comparison of composites is the one of the quotient morphisms. -/
theorem included_composite (M : A ⟶ B) (N : B ⟶ D) :
    Bimod.tensorπ ((includedAlgebras R).map M) ((includedAlgebras R).map N) ≫
      ((includedAlgebras R).mapComp M N).inv.hom = (Bimod.tensorπ M N).hom :=
  (MapAlgebras.tensorπ_compHom (componentInclusion R) M N).trans (Category.id_comp _)

/-- The comparison of a composite with the regular bimodule turns the left unitor into the left
action of the included bimodule. -/
theorem included_composite_unit (M : A ⟶ B) :
    Bimod.tensorπ ((includedAlgebras R).map (𝟙 A)) ((includedAlgebras R).map M) ≫
        ((includedAlgebras R).mapComp (𝟙 A) M).inv.hom ≫
          ((includedAlgebras R).map₂ (Bicategory.leftUnitor M).hom).hom =
      ((includedAlgebras R).map M).actLeft := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (included_composite R (𝟙 A) M)).trans
    (Eq.trans ?_ (included_bimodule R M).1.symm))
  exact congrArg (fun f => f.hom) (Bimod.tensorπ_leftUnitor_hom M)

/-- A bimodule between included algebras lies in the component. -/
theorem component_of_bimodule (N : (includedAlgebras R).obj A ⟶ (includedAlgebras R).obj B) :
    componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) N.X :=
  (componentSubcategory_iff_unitor _).2
    ⟨idempotent_left R N.actLeft N.one_actLeft, idempotent_right R N.actRight N.actRight_one⟩

/-- Inclusion is fully faithful on bimodules, and every bimodule between included algebras is
included. -/
theorem included_bimodules_equivalence (A B : AlgebraBicat (Component R)) :
    ((includedAlgebras R).mapFunctor A B).IsEquivalence := by
  have : ((includedAlgebras R).mapFunctor A B).Faithful :=
    ⟨fun h => Bimod.hom_ext _ _ (ObjectProperty.hom_ext _ (congrArg Bimod.Hom.hom h))⟩
  have : ((includedAlgebras R).mapFunctor A B).Full := ⟨fun {M N} g => by
    let f : M.X.obj ⟶ N.X.obj := g.hom
    have h1 : (𝟙 _ ≫ M.actLeft.hom) ≫ f = A.toMon.X.obj ◁ f ≫ 𝟙 _ ≫ N.actLeft.hom :=
      g.left_act_hom
    have h2 : (𝟙 _ ≫ M.actRight.hom) ≫ f = f ▷ B.toMon.X.obj ≫ 𝟙 _ ≫ N.actRight.hom :=
      g.right_act_hom
    simp only [Category.id_comp] at h1 h2
    exact ⟨⟨ObjectProperty.homMk f, ObjectProperty.hom_ext _ h1, ObjectProperty.hom_ext _ h2⟩,
      Bimod.hom_ext _ _ rfl⟩⟩
  have : ((includedAlgebras R).mapFunctor A B).EssSurj := ⟨fun N => by
    let a : A.toMon.X.obj ⊗ N.X ⟶ N.X := N.actLeft
    let b : N.X ⊗ B.toMon.X.obj ⟶ N.X := N.actRight
    have ha : (R.r ≫ η[A.toMon.X].hom) ▷ N.X ≫ a = (λ_ N.X).hom := N.one_actLeft
    have hb : N.X ◁ (R.r ≫ η[B.toMon.X].hom) ≫ b = (ρ_ N.X).hom := N.actRight_one
    have ha' := N.left_assoc
    have hb' := N.right_assoc
    change (𝟙 _ ≫ μ[A.toMon.X].hom) ▷ N.X ≫ N.actLeft = _ at ha'
    change N.X ◁ (𝟙 _ ≫ μ[B.toMon.X].hom) ≫ N.actRight = _ at hb'
    rw [Category.id_comp] at ha' hb'
    let M : A ⟶ B :=
      { X := ⟨N.X, component_of_bimodule R N⟩
        actLeft := ObjectProperty.homMk a
        actRight := ObjectProperty.homMk b
        one_actLeft := ObjectProperty.hom_ext _ (by
          change η[A.toMon.X].hom ▷ N.X ≫ a = R.i ▷ N.X ≫ (λ_ N.X).hom
          rw [← ha, ← comp_whiskerRight_assoc, R.retract_assoc])
        left_assoc := ObjectProperty.hom_ext _ ha'
        actRight_one := ObjectProperty.hom_ext _ (by
          change N.X ◁ η[B.toMon.X].hom ≫ b = N.X ◁ R.i ≫ (ρ_ N.X).hom
          rw [← hb, ← MonoidalCategory.whiskerLeft_comp_assoc, R.retract_assoc])
        right_assoc := ObjectProperty.hom_ext _ hb'
        middle_assoc := ObjectProperty.hom_ext _ N.middle_assoc }
    exact ⟨M, ⟨Bimod.isoOfIso (Iso.refl N.X)
      (by change (𝟙 _ ≫ a) ≫ 𝟙 N.X = _ ◁ 𝟙 N.X ≫ a; simp)
      (by change (𝟙 _ ≫ b) ≫ 𝟙 N.X = 𝟙 N.X ▷ _ ≫ b; simp)⟩⟩⟩
  exact { }

/-- An included algebra is separable exactly when the algebra of the component is. -/
theorem included_separable_iff (A : AlgebraBicat (Component R)) :
    IsSeparableAlgebra ((includedAlgebras R).obj A).toMon.X ↔ IsSeparableAlgebra A.toMon.X := by
  have hmul : μ[((includedAlgebras R).obj A).toMon.X] = μ[A.toMon.X].hom := Category.id_comp _
  constructor
  · rintro ⟨s, h1, h2, h3⟩
    rw [hmul] at h1 h2 h3
    exact ⟨ObjectProperty.homMk s, ObjectProperty.hom_ext _ h1, ObjectProperty.hom_ext _ h2,
      ObjectProperty.hom_ext _ h3⟩
  · rintro ⟨s, h1, h2, h3⟩
    refine ⟨s.hom, ?_, ?_, ?_⟩ <;> rw [hmul]
    exacts [congrArg (fun f => f.hom) h1, congrArg (fun f => f.hom) h2,
      congrArg (fun f => f.hom) h3]

end Algebras

section Pivotal

open ComonObj PivotalCategoryB StringNet

attribute [local instance 2000] RightRigidCategory.rightDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U : C} (R : Retract U (𝟙_ C))

/-- The Frobenius structure of a Frobenius algebra of the component in the whole category: the
coproduct stays and the counit is followed by `U ⟶ 𝟙`. -/
abbrev wholeFrobenius (X : Component R) [FrobeniusObj X] : FrobeniusObj X.obj where
  toMonObj := ((componentInclusion R).mapMon.obj (Mon.mk X)).mon
  comul := Δ[X].hom
  counit := ε[X].hom ≫ R.i
  counit_comul := by
    have h : Δ[X].hom ≫ ε[X].hom ▷ X.obj = (λ_ X.obj).inv ≫ R.r ▷ X.obj :=
      congrArg InducedCategory.Hom.hom (ComonObj.counit_comul X)
    have h' := X.property.1
    rw [comp_whiskerRight] at h' ⊢
    rw [reassoc_of% h, h', Category.comp_id]
  comul_counit := by
    have h : Δ[X].hom ≫ X.obj ◁ ε[X].hom = (ρ_ X.obj).inv ≫ X.obj ◁ R.r :=
      congrArg InducedCategory.Hom.hom (ComonObj.comul_counit X)
    have h' := X.property.2
    rw [MonoidalCategory.whiskerLeft_comp] at h' ⊢
    rw [reassoc_of% h, h', Category.comp_id]
  comul_assoc := congrArg InducedCategory.Hom.hom (ComonObj.comul_assoc X)
  mul_comul := by
    have h := congrArg InducedCategory.Hom.hom (FrobeniusObj.mul_comul X)
    change (𝟙 _ ≫ μ[X].hom) ≫ Δ[X].hom =
      Δ[X].hom ▷ X.obj ≫ (α_ X.obj X.obj X.obj).hom ≫ X.obj ◁ (𝟙 _ ≫ μ[X].hom)
    simp only [Category.id_comp]
    exact h
  mul_comul' := by
    have h := congrArg InducedCategory.Hom.hom (FrobeniusObj.mul_comul' X)
    change (𝟙 _ ≫ μ[X].hom) ≫ Δ[X].hom =
      X.obj ◁ Δ[X].hom ≫ (α_ X.obj X.obj X.obj).inv ≫ (𝟙 _ ≫ μ[X].hom) ▷ X.obj
    simp only [Category.id_comp]
    exact h

variable [RightRigidCategory C] [PivotalCategoryB C] [RightRigidCategory (Component R)]
  [PivotalCategoryB (Component R)]

/-- With the restricted pivotal structure a form matched with itself stays so when it is followed
by `U ⟶ 𝟙`. -/
theorem isMatchedPair_of_restricted (hR : IsRestrictedPivotal R) {X : Component R}
    {b : X ⊗ X ⟶ 𝟙_ (Component R)} (h : IsMatchedPair b b) :
    IsMatchedPair (C := C) (A := X.obj) (B := X.obj) (b.hom ≫ R.i) (b.hom ≫ R.i) := by
  obtain ⟨φ, h1, h2⟩ := hR X
  obtain ⟨θ, e1, e2⟩ := h
  refine ⟨(componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).ι.mapIso θ ≪≫ φ, ?_, ?_⟩
  · rw [congrArg InducedCategory.Hom.hom e1]
    change (θ.hom.hom ▷ X.obj ≫ _) ≫ R.i = (θ.hom.hom ≫ φ.hom) ▷ X.obj ≫ _
    rw [Category.assoc, ← h1, comp_whiskerRight, Category.assoc]
  · rw [congrArg InducedCategory.Hom.hom e2]
    change (X.obj ◁ θ.hom.hom ≫ _) ≫ R.i = X.obj ◁ (θ.hom.hom ≫ φ.hom) ≫ _
    rw [Category.assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    exact congrArg _ h2.symm

variable [HasBimodules C] [HasBimodules (Component R)]

/-- In a pivotal category whose component has the restricted pivotal structure, an included
Δ-separable symmetric Frobenius algebra is one, with the same coproduct and the counit followed
by `U ⟶ 𝟙`. -/
theorem included_frobenius (hR : IsRestrictedPivotal R) (X : Component R) [FrobeniusObj X]
    (h : IsDeltaSeparableSymmetric X) :
    ∃ f : FrobeniusObj ((includedAlgebras R).obj ⟨⟨X⟩⟩).toMon.X,
      f.toMonObj = ((includedAlgebras R).obj ⟨⟨X⟩⟩).toMon.mon ∧ f.comul = Δ[X].hom ∧
        f.counit = ε[X].hom ≫ R.i ∧
          IsDeltaSeparableSymmetric ((includedAlgebras R).obj ⟨⟨X⟩⟩).toMon.X := by
  let _ : FrobeniusObj X.obj := wholeFrobenius R X
  refine ⟨wholeFrobenius R X, rfl, rfl, rfl, (?_ : IsDeltaSeparableSymmetric X.obj)⟩
  have hc := Walls.formCopairing_counit X
  have hm := isMatchedPair_of_restricted R hR (Walls.isMatchedPair_of_formSymmetric
    hc.zigzag_right hc.zigzag_left ((Walls.formSymmetric_counit_iff X).2 h.symmetric))
  refine ⟨?_, (Walls.formSymmetric_counit_iff X.obj).1 (Walls.formSymmetric_of_isMatchedPair ?_)⟩
  · change Δ[X].hom ≫ 𝟙 _ ≫ μ[X].hom = 𝟙 X.obj
    rw [Category.id_comp]
    exact congrArg InducedCategory.Hom.hom h.comul_mul
  · have e : μ[X.obj] ≫ ε[X.obj] = (μ[X] ≫ ε[X]).hom ≫ R.i := by
      change (𝟙 _ ≫ μ[X].hom) ≫ ε[X].hom ≫ R.i = (μ[X].hom ≫ ε[X].hom) ≫ R.i
      simp
    rw [e]
    exact hm

end Pivotal

section WholeUnit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasBimodules C]

/-- For the whole unit as summand an algebra keeps its product and its unit. -/
theorem included_whole (R : Retract (𝟙_ C) (𝟙_ C)) (hR : R.r = 𝟙 _) [HasBimodules (Component R)]
    (A : AlgebraBicat (Component R)) :
    mul ((includedAlgebras R).obj A) = (mul A).hom ∧
      one ((includedAlgebras R).obj A) = (one A).hom := by
  refine ⟨(included_algebra R A).2.1, (included_algebra R A).2.2.trans ?_⟩
  exact (congrArg (fun f => f ≫ η[A.toMon.X].hom) hR).trans (Category.id_comp _)

end WholeUnit

section Central

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {U : C}
  (R : Retract U (𝟙_ C))

/-- In a braided category an idempotent of the unit acts alike from both sides. -/
theorem conj_left_eq_right (p : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    (λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ p ≫ (ρ_ X).hom := by
  rw [← braiding_rightUnitor, BraidedCategory.braiding_naturality_left_assoc,
    ← leftUnitor_inv_braiding, Category.assoc]

variable [HasBimodules C] [HasBimodules (Component R)]

/-- In a braided category only algebras lying in the component are Morita equivalent to included
ones, so the equivalence of the source needs a category that does not split. -/
theorem component_of_equivalence_included (A : AlgebraBicat (Component R))
    (Y : AlgebraBicat C) (e : Bicategory.Equivalence ((includedAlgebras R).obj A) Y) :
    componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) Y.toMon.X := by
  let M : Bimod ((componentInclusion R).mapMon.obj A.toMon) Y.toMon := e.hom
  let N : Bimod Y.toMon ((componentInclusion R).mapMon.obj A.toMon) := e.inv
  have hM := idempotent_left R M.actLeft M.one_actLeft
  have hN := idempotent_right R N.actRight N.actRight_one
  have hM' : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) M.X :=
    (componentSubcategory_iff_unitor _).2 ⟨hM, (conj_left_eq_right _ _).symm.trans hM⟩
  have hN' : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) N.X :=
    (componentSubcategory_iff_unitor _).2 ⟨(conj_left_eq_right _ _).trans hN, hN⟩
  have : Epi (Bimod.tensorπ N M) := inferInstanceAs (Epi (coequalizer.π _ _))
  have h := componentSubcategory_of_epi (Bimod.tensorπ N M)
    (componentSubcategory_tensor hN' hM')
  let i : (N.tensorBimod M).X ≅ Y.toMon.X :=
    ⟨e.counit.hom.hom, e.counit.inv.hom, congrArg (fun f => f.hom) e.counit.hom_inv_id,
      congrArg (fun f => f.hom) e.counit.inv_hom_id⟩
  exact (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).prop_of_iso i h

end Central

section Pairs

/-- Pairs of rational vector spaces. -/
abbrev Pairs : Type 1 := Discrete WalkingPair ⥤ FGModuleCat.{0} ℚ

/-- The summand `(ℚ, 0)` of the unit of pairs of vector spaces. -/
noncomputable def leftRetract : Retract (pairUnitSummand ℚ .left) (𝟙_ Pairs) where
  i := pairUnitSummandι ℚ .left
  r := pairUnitSummandπ ℚ .left
  retract := pairUnitSummandι_comp_π ℚ .left

/-- Bimodules of pairs can be composed. -/
theorem hasBimodules_pairs : HasBimodules Pairs :=
  have : IsMultifusion ℚ Pairs := pairFGModuleCat_isMultifusion ℚ
  hasBimodules_of_isMultitensor ℚ Pairs

/-- So can those of the component of `(ℚ, 0)`. -/
theorem hasBimodules_leftComponent : HasBimodules (Component leftRetract) :=
  have : IsMultifusion ℚ Pairs := pairFGModuleCat_isMultifusion ℚ
  have : IsMultifusion ℚ (Component leftRetract) := isMultifusion_component ℚ leftRetract
  hasBimodules_of_isMultitensor ℚ (Component leftRetract)

attribute [local instance] hasBimodules_pairs hasBimodules_leftComponent

/-- At the second entry nothing equals the identity of `ℚ` that is zero there. -/
theorem right_ne_id (f : 𝟙_ Pairs ⟶ 𝟙_ _) (h : f.app ⟨.right⟩ = 0) : f ≠ 𝟙 _ := fun e => by
  rw [e] at h
  exact fgModuleCat_id_unit_ne_zero ℚ h

/-- The idempotent of the summand is not one. -/
theorem idempotent_ne_id : leftRetract.r ≫ leftRetract.i ≠ 𝟙 (𝟙_ Pairs) :=
  right_ne_id _ comp_zero

/-- The other summand `(0, ℚ)` is not an included object. -/
theorem other_summand_not_included :
    ¬ (componentInclusion leftRetract).essImage (pairUnitSummand ℚ .right) := by
  rw [essImage_iff, componentSubcategory_iff_unitor]
  rintro ⟨h, -⟩
  have h1 := congrArg (fun f => f.app ⟨WalkingPair.right⟩) h
  change (λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫
    (0 : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) ▷ 𝟙_ (FGModuleCat.{0} ℚ) ≫
      (λ_ (𝟙_ (FGModuleCat.{0} ℚ))).hom = 𝟙 _ at h1
  simp at h1
  exact fgModuleCat_id_unit_ne_zero ℚ h1.symm

/-- The unit algebra of `(ℚ, 0)` goes to an algebra with the projection to `(ℚ, 0)` for its
unit. -/
theorem included_unit_eq_projection :
    one ((includedAlgebras leftRetract).obj ⟨Mon.trivial _⟩) = pairUnitSummandπ ℚ .left :=
  Category.comp_id leftRetract.r

/-- That unit is no isomorphism. -/
theorem included_unit_not_isIso :
    ¬ IsIso (one ((includedAlgebras leftRetract).obj ⟨Mon.trivial _⟩)) := by
  intro h
  have hπ : IsIso leftRetract.r := by
    change IsIso (leftRetract.r ≫ 𝟙 _) at h
    rwa [Category.comp_id] at h
  exact idempotent_ne_id (by
    rw [← cancel_mono leftRetract.r, Category.assoc, leftRetract.retract, Category.comp_id,
      Category.id_comp])

/-- The regular bimodule of the unit algebra of `(ℚ, 0)` goes to a bimodule on `(ℚ, 0)`, which is
neither zero nor isomorphic to the unit of the pairs. -/
theorem included_regular_bimodule (T : AlgebraBicat (Component leftRetract))
    (hT : T = ⟨Mon.trivial _⟩) :
    ¬ IsZero ((includedAlgebras leftRetract).map (𝟙 T)).X ∧
      ¬ Nonempty (((includedAlgebras leftRetract).map (𝟙 T)).X ≅ 𝟙_ Pairs) := by
  subst hT
  refine ⟨fun hz => ?_, ?_⟩
  · have h : IsZero (pairUnitSummand ℚ .left) := hz
    refine pairUnitIdempotent_ne_zero ℚ .left ?_
    rw [← pairUnitSummandπ_comp_ι ℚ .left, h.eq_of_tgt (pairUnitSummandπ ℚ .left) 0, zero_comp]
  · rintro ⟨i⟩
    let j : pairUnitSummand ℚ .left ≅ 𝟙_ Pairs := i
    refine right_ne_id ((j.inv ≫ pairUnitSummandι ℚ .left) ≫ pairUnitSummandπ ℚ .left ≫ j.hom)
      ?_ ?_
    · rw [NatTrans.comp_app, NatTrans.comp_app]
      exact (congrArg (· ≫ _) comp_zero).trans zero_comp
    · rw [Category.assoc, ← Category.assoc (pairUnitSummandι ℚ .left),
        pairUnitSummandι_comp_π, Category.id_comp, j.inv_hom_id]

/-- Pairs of vector spaces split, and their unit algebra is Morita equivalent to no included
algebra. -/
theorem not_equivalent_included (A : AlgebraBicat (Component leftRetract)) :
    IsEmpty (Bicategory.Equivalence ((includedAlgebras leftRetract).obj A)
      ⟨Mon.trivial Pairs⟩) := by
  refine ⟨fun e => ?_⟩
  have h := component_of_equivalence_included leftRetract A _ e
  have h' := ((componentSubcategory_iff_unitor _).1 h).1
  change (λ_ (𝟙_ Pairs)).inv ≫ (leftRetract.r ≫ leftRetract.i) ▷ 𝟙_ Pairs ≫
    (λ_ (𝟙_ Pairs)).hom = 𝟙 _ at h'
  rw [unitors_equal, rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc] at h'
  exact idempotent_ne_id h'

end Pairs

end DefectTQFT.ComponentInclusionSanity
