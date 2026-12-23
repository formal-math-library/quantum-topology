import Canon.Lemmas.Bimod.UnderlyingTensor
import Canon.Lemmas.CategoryTheory.RegularCoequalizer
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.Functor

/-!
# Bimodules over an algebra of bimodules: the tensor equivalence

Let `A` be an algebra of a monoidal category `C` and `B'` an algebra of the category of
`A`-`A`-bimodules. The functor `BimodCatB.underlying B'`, from `B'`-`B'`-bimodules to bimodules
of `C` over the underlying algebra of `B'`, is an equivalence. When the forgetful functor from
`A`-`A`-bimodules to `C` preserves coequalizers it is monoidal: the tensor product over `B'`
of two bimodules and the tensor product over the underlying algebra of their underlying
bimodules are the same quotient of the tensor product in `C` of the underlying objects.

* `BimodCatB.underlying B'`: the functor.
* `BimodCatB.underlyingTensorIso M N`, `BimodCatB.underlyingUnitIso B'`: the comparison
  isomorphisms.
* `BimodCatB.underlyingCoreMonoidal B'`: the monoidal structure.
* `TensorCat.BimodCatB.isTensorEquivalent_underlyingMon`: when the `A`-`A`-bimodules form a
  fusion category, the bimodules over `B'` and the bimodules over the underlying algebra of
  `B'` are tensor equivalent.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace BimodCatB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A : Mon C} (B' : Mon (BimodCatB A))

/-- The functor from the bimodules over an algebra `B'` of the category of `A`-`A`-bimodules
to the bimodules over the underlying algebra of `B'`. -/
noncomputable def underlying : BimodCatB B' ⥤ BimodCatB (Bimod.underlyingMon B') :=
  Bimod.underlying B' B'

instance underlying_isEquivalence : (underlying B').IsEquivalence :=
  Bimod.underlying_isEquivalence B' B'

variable {B'}

variable [HasCoequalizers (BimodCatB A)]
  [∀ X : BimodCatB A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : BimodCatB A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The projection `BimodCatB.π₂ M N`, between the objects of the underlying bimodules. -/
noncomputable def πF (M N : BimodCatB B') :
    ((underlying B').obj M).X ⊗ ((underlying B').obj N).X ⟶
      ((underlying B').obj (M ⊗ N)).X :=
  π₂ M N

/-- The projection identifies the two actions of the underlying algebra in the middle. -/
theorem actRight_whiskerRight_πF (M N : BimodCatB B') :
    ((underlying B').obj M).actRight ▷ ((underlying B').obj N).X ≫ πF M N =
      (α_ ((underlying B').obj M).X (Bimod.underlyingMon B').X ((underlying B').obj N).X).hom ≫
        ((underlying B').obj M).X ◁ ((underlying B').obj N).actLeft ≫ πF M N :=
  ract_whiskerRight_π₂ M N

/-- The projection respects the left actions of the underlying algebra. -/
theorem whiskerLeft_πF_actLeft (M N : BimodCatB B') :
    (Bimod.underlyingMon B').X ◁ πF M N ≫ ((underlying B').obj (M ⊗ N)).actLeft =
      (α_ (Bimod.underlyingMon B').X ((underlying B').obj M).X ((underlying B').obj N).X).inv ≫
        ((underlying B').obj M).actLeft ▷ ((underlying B').obj N).X ≫ πF M N :=
  whiskerLeft_π₂_lact M N

/-- The projection respects the right actions of the underlying algebra. -/
theorem πF_whiskerRight_actRight (M N : BimodCatB B') :
    πF M N ▷ (Bimod.underlyingMon B').X ≫ ((underlying B').obj (M ⊗ N)).actRight =
      (α_ ((underlying B').obj M).X ((underlying B').obj N).X (Bimod.underlyingMon B').X).hom ≫
        ((underlying B').obj M).X ◁ ((underlying B').obj N).actRight ≫ πF M N :=
  π₂_whiskerRight_ract M N

theorem πF_map_whiskerRight {M M' : BimodCatB B'} (f : M ⟶ M') (N : BimodCatB B') :
    πF M N ≫ ((underlying B').map (f ▷ N)).hom =
      ((underlying B').map f).hom ▷ ((underlying B').obj N).X ≫ πF M' N :=
  π₂_whiskerRight f N

theorem πF_map_whiskerLeft (M : BimodCatB B') {N N' : BimodCatB B'} (f : N ⟶ N') :
    πF M N ≫ ((underlying B').map (M ◁ f)).hom =
      ((underlying B').obj M).X ◁ ((underlying B').map f).hom ≫ πF M N' :=
  π₂_whiskerLeft M f

theorem πF_πF_map_associator (M N P : BimodCatB B') :
    πF M N ▷ ((underlying B').obj P).X ≫ πF (M ⊗ N) P ≫
        ((underlying B').map (α_ M N P).hom).hom =
      (α_ ((underlying B').obj M).X ((underlying B').obj N).X ((underlying B').obj P).X).hom ≫
        ((underlying B').obj M).X ◁ πF N P ≫ πF M (N ⊗ P) :=
  π₂_π₂_associator M N P

variable [PreservesColimitsOfShape WalkingParallelPair (forget A)]

instance epi_πF (M N : BimodCatB B') : Epi (πF M N) :=
  epi_π₂ M N

/-- The comparison of the tensor product over the underlying algebra of the underlying
bimodules with the object under the tensor product over `B'`. -/
noncomputable def tensorComparison (M N : BimodCatB B') :
    ((underlying B').obj M ⊗ (underlying B').obj N).X ⟶ ((underlying B').obj (M ⊗ N)).X :=
  desc ((underlying B').obj M) ((underlying B').obj N) (πF M N) (actRight_whiskerRight_πF M N)

omit [PreservesColimitsOfShape WalkingParallelPair (forget A)] in
@[reassoc (attr := simp)]
theorem π_tensorComparison (M N : BimodCatB B') :
    π ((underlying B').obj M) ((underlying B').obj N) ≫ tensorComparison M N = πF M N :=
  π_desc _ _ _ (actRight_whiskerRight_πF M N)

/-- The inverse of `BimodCatB.tensorComparison`. -/
noncomputable def tensorComparisonInv (M N : BimodCatB B') :
    ((underlying B').obj (M ⊗ N)).X ⟶ ((underlying B').obj M ⊗ (underlying B').obj N).X :=
  desc₂ M N (π ((underlying B').obj M) ((underlying B').obj N))
    (condition ((underlying B').obj M) ((underlying B').obj N))

@[reassoc (attr := simp)]
theorem πF_tensorComparisonInv (M N : BimodCatB B') :
    πF M N ≫ tensorComparisonInv M N = π ((underlying B').obj M) ((underlying B').obj N) :=
  π₂_desc₂ _ _ _ (condition ((underlying B').obj M) ((underlying B').obj N))

/-- The tensor product over the underlying algebra of the underlying bimodules is the object
under the tensor product over `B'`. -/
noncomputable def tensorComparisonIso (M N : BimodCatB B') :
    ((underlying B').obj M ⊗ (underlying B').obj N).X ≅ ((underlying B').obj (M ⊗ N)).X where
  hom := tensorComparison M N
  inv := tensorComparisonInv M N
  hom_inv_id := by
    rw [← cancel_epi (π ((underlying B').obj M) ((underlying B').obj N)),
      π_tensorComparison_assoc, πF_tensorComparisonInv, Category.comp_id]
  inv_hom_id := by
    rw [← cancel_epi (πF M N), πF_tensorComparisonInv_assoc, π_tensorComparison,
      Category.comp_id]

@[simp]
theorem tensorComparisonIso_hom (M N : BimodCatB B') :
    (tensorComparisonIso M N).hom = tensorComparison M N := rfl

/-- The underlying bimodule of a tensor product over `B'` is the tensor product over the
underlying algebra of the underlying bimodules. -/
noncomputable def underlyingTensorIso (M N : BimodCatB B') :
    (underlying B').obj M ⊗ (underlying B').obj N ≅ (underlying B').obj (M ⊗ N) :=
  Bimod.isoOfIso (tensorComparisonIso M N)
    (by
      rw [tensorComparisonIso_hom, ← cancel_epi ((Bimod.underlyingMon B').X ◁
        π ((underlying B').obj M) ((underlying B').obj N)), whiskerLeft_π_actLeft_assoc,
        π_tensorComparison, ← whiskerLeft_comp_assoc, π_tensorComparison,
        whiskerLeft_πF_actLeft])
    (by
      rw [tensorComparisonIso_hom, ← cancel_epi (π ((underlying B').obj M)
        ((underlying B').obj N) ▷ (Bimod.underlyingMon B').X), π_whiskerRight_actRight_assoc,
        π_tensorComparison, ← comp_whiskerRight_assoc, π_tensorComparison,
        πF_whiskerRight_actRight])

@[reassoc (attr := simp)]
theorem π_underlyingTensorIso_hom_hom (M N : BimodCatB B') :
    π ((underlying B').obj M) ((underlying B').obj N) ≫ (underlyingTensorIso M N).hom.hom =
      πF M N :=
  π_tensorComparison M N

variable (B') in
/-- The underlying bimodule of the unit bimodule of `B'` is the unit bimodule of the
underlying algebra. -/
noncomputable def underlyingUnitIso :
    𝟙_ (BimodCatB (Bimod.underlyingMon B')) ≅ (underlying B').obj (𝟙_ (BimodCatB B')) :=
  Bimod.isoOfIso (Iso.refl _)
    ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (whiskerLeft_id _ _).symm)))
    ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (id_whiskerRight _ _).symm)))

/-- The left unit constraint of the underlying bimodule functor, read before the
projections. -/
theorem πUnitLeft_underlyingUnitIso (M : BimodCatB B') :
    πUnitLeft ((underlying B').obj M) ≫
        ((underlyingUnitIso B').hom ▷ (underlying B').obj M).hom ≫
          (underlyingTensorIso (𝟙_ (BimodCatB B')) M).hom.hom ≫
            ((underlying B').map (λ_ M).hom).hom =
      ((underlying B').obj M).actLeft :=
  (π_whiskerRight_assoc (underlyingUnitIso B').hom ((underlying B').obj M) _).trans
    (((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).trans
      ((π_underlyingTensorIso_hom_hom_assoc _ _ _).trans (π₂UnitLeft_leftUnitor M)))

/-- The right unit constraint of the underlying bimodule functor, read before the
projections. -/
theorem πUnitRight_underlyingUnitIso (M : BimodCatB B') :
    πUnitRight ((underlying B').obj M) ≫
        ((underlying B').obj M ◁ (underlyingUnitIso B').hom).hom ≫
          (underlyingTensorIso M (𝟙_ (BimodCatB B'))).hom.hom ≫
            ((underlying B').map (ρ_ M).hom).hom =
      ((underlying B').obj M).actRight :=
  (π_whiskerLeft_assoc ((underlying B').obj M) (underlyingUnitIso B').hom _).trans
    (((congrArg (· ≫ _) (whiskerLeft_id _ _)).trans (Category.id_comp _)).trans
      ((π_underlyingTensorIso_hom_hom_assoc _ _ _).trans (π₂UnitRight_rightUnitor M)))

variable (B') in
/-- The monoidal structure of the underlying bimodule functor. -/
noncomputable def underlyingCoreMonoidal : (underlying B').CoreMonoidal where
  εIso := underlyingUnitIso B'
  μIso := underlyingTensorIso
  μIso_hom_natural_left {X Y} f Z := by
    refine Bimod.hom_ext _ _ ((cancel_epi (π ((underlying B').obj X)
      ((underlying B').obj Z))).1 ?_)
    rw [comp_hom, comp_hom, π_whiskerRight_assoc, π_underlyingTensorIso_hom_hom,
      π_underlyingTensorIso_hom_hom_assoc, πF_map_whiskerRight]
  μIso_hom_natural_right {X Y} Z f := by
    refine Bimod.hom_ext _ _ ((cancel_epi (π ((underlying B').obj Z)
      ((underlying B').obj X))).1 ?_)
    rw [comp_hom, comp_hom, π_whiskerLeft_assoc, π_underlyingTensorIso_hom_hom,
      π_underlyingTensorIso_hom_hom_assoc, πF_map_whiskerLeft]
  associativity X Y Z := by
    refine Bimod.hom_ext _ _ ((cancel_epi (π ((underlying B').obj X) ((underlying B').obj Y) ▷
      ((underlying B').obj Z).X ≫ π ((underlying B').obj X ⊗ (underlying B').obj Y)
        ((underlying B').obj Z))).1 ?_)
    simp only [comp_hom, Category.assoc]
    rw [π_whiskerRight_assoc, ← comp_whiskerRight_assoc, π_underlyingTensorIso_hom_hom,
      π_underlyingTensorIso_hom_hom_assoc, πF_πF_map_associator, π_π_associator_assoc,
      π_whiskerLeft_assoc, ← whiskerLeft_comp_assoc, π_underlyingTensorIso_hom_hom,
      π_underlyingTensorIso_hom_hom]
  left_unitality X := by
    refine Bimod.hom_ext _ _ ((cancel_epi (πUnitLeft ((underlying B').obj X))).1 ?_)
    rw [πUnitLeft_leftUnitor]
    exact (πUnitLeft_underlyingUnitIso X).symm
  right_unitality X := by
    refine Bimod.hom_ext _ _ ((cancel_epi (πUnitRight ((underlying B').obj X))).1 ?_)
    rw [πUnitRight_rightUnitor]
    exact (πUnitRight_underlyingUnitIso X).symm

end BimodCatB

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The forgetful functor from the bimodules over an algebra `A` preserves coequalizers when
the bimodules form a fusion category. -/
theorem BimodCatB.preservesColimitsOfShape_forget (A : Mon C) (hfus : IsFusion k (BimodCatB A)) :
    PreservesColimitsOfShape WalkingParallelPair (BimodCatB.forget A) :=
  haveI : (BimodCatB.forget A).Additive := Bimod.forget_additive (A := A) (B := A)
  preservesColimitsOfShape_walkingParallelPair_of_regular _
    fun f => SemisimpleAbelian.exists_regular_of_isSemisimple k f

/-- Let `A` be an algebra of `C` whose bimodules form a fusion category and `B'` an algebra
of `A`-`A`-bimodules. The bimodules over `B'` (in the bimodules over `A`) and the bimodules
over the underlying algebra of `B'` (in `C`) are tensor equivalent: the underlying bimodule
functor is monoidal, `(M ⊗_{B'} N).X.X` and `M.X.X ⊗_B N.X.X` being the same quotient of
`M.X.X ⊗ N.X.X`. -/
theorem BimodCatB.isTensorEquivalent_underlyingMon (A : Mon C)
    (hfus : IsFusion k (BimodCatB A)) [MonoidalPreadditive (BimodCatB A)]
    [MonoidalLinear k (BimodCatB A)] [HasCoequalizers (BimodCatB A)]
    [∀ X : BimodCatB A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : BimodCatB A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    (B' : Mon (BimodCatB A)) :
    IsTensorEquivalent k (BimodCatB B') (BimodCatB (Bimod.underlyingMon B')) := by
  have _ := BimodCatB.preservesColimitsOfShape_forget k A hfus
  let _ : (_root_.BimodCatB.underlying B').Monoidal :=
    (_root_.BimodCatB.underlyingCoreMonoidal B').toMonoidal
  have _ : (_root_.BimodCatB.underlying B').Additive := Bimod.underlying_additive B' B'
  have _ : (_root_.BimodCatB.underlying B').Linear k := Bimod.underlying_linear B' B' k
  exact ⟨_root_.BimodCatB.underlying B', inferInstance, IsTensorFunctor.of_isEquivalence _,
    inferInstance⟩

end TensorCat
