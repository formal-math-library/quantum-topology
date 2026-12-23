import Canon.Lemmas.Bimod.UnderlyingEquivalence

/-!
# The tensor product over an algebra of bimodules, on underlying objects

Let `A` be an algebra of a monoidal category `C` and `B'` an algebra of the category of
`A`-`A`-bimodules. For two `B'`-`B'`-bimodules `M`, `N` the object under `M ⊗ N`, the tensor
product over `B'`, receives a morphism `BimodCatB.π₂ M N` from the tensor product in `C` of the
objects under `M` and `N`. This file reads the structure maps of the tensor product over `B'`
before this projection.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace BimodCatB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A : Mon C} {B' : Mon (BimodCatB A)}

theorem lact_eq (M : BimodCatB B') : Bimod.lact M = π B'.X M.X ≫ M.actLeft.hom := rfl

theorem ract_eq (M : BimodCatB B') : Bimod.ract M = π M.X B'.X ≫ M.actRight.hom := rfl

theorem unitHom_whiskerRight_lact (M : BimodCatB B') :
    Bimod.unitHom B' ▷ M.X.X ≫ Bimod.lact M = M.X.actLeft :=
  Bimod.unitHom_whiskerRight_lact M

theorem whiskerLeft_unitHom_ract (M : BimodCatB B') :
    M.X.X ◁ Bimod.unitHom B' ≫ Bimod.ract M = M.X.actRight :=
  Bimod.whiskerLeft_unitHom_ract M

/-- A morphism out of `M.X.X ⊗ N.X.X` that identifies the two actions of the underlying
algebra of `B'` in the middle identifies the two actions of `A` in the middle. -/
theorem actRight_whiskerRight_eq_of_ract (M N : BimodCatB B') {Z : C} (f : M.X.X ⊗ N.X.X ⟶ Z)
    (h : Bimod.ract M ▷ N.X.X ≫ f =
      (α_ M.X.X B'.X.X N.X.X).hom ≫ M.X.X ◁ Bimod.lact N ≫ f) :
    M.X.actRight ▷ N.X.X ≫ f = (α_ M.X.X A.X N.X.X).hom ≫ M.X.X ◁ N.X.actLeft ≫ f := by
  rw [← whiskerLeft_unitHom_ract, ← unitHom_whiskerRight_lact, comp_whiskerRight_assoc, h,
    associator_naturality_middle_assoc, whiskerLeft_comp_assoc]

variable [HasCoequalizers (BimodCatB A)]
  [∀ X : BimodCatB A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : BimodCatB A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The projection of the tensor product in `C` of the objects under two `B'`-`B'`-bimodules
onto the object under their tensor product over `B'`. -/
noncomputable def π₂ (M N : BimodCatB B') : M.X.X ⊗ N.X.X ⟶ (M ⊗ N : BimodCatB B').X.X :=
  π M.X N.X ≫ (π M N).hom

theorem π₂_eq (M N : BimodCatB B') : π₂ M N = π M.X N.X ≫ (π M N).hom := rfl

/-- The projection identifies the two actions of the underlying algebra in the middle. -/
theorem ract_whiskerRight_π₂ (M N : BimodCatB B') :
    Bimod.ract M ▷ N.X.X ≫ π₂ M N =
      (α_ M.X.X B'.X.X N.X.X).hom ≫ M.X.X ◁ Bimod.lact N ≫ π₂ M N := by
  have h := congrArg Bimod.Hom.hom (condition M N)
  simp only [comp_hom] at h
  rw [ract_eq, π₂_eq, comp_whiskerRight, Category.assoc, ← π_whiskerRight_assoc, h,
    π_π_associator_assoc, π_whiskerLeft_assoc, lact_eq, whiskerLeft_comp, Category.assoc]

/-- The projection respects the left actions of the underlying algebra. -/
theorem whiskerLeft_π₂_lact (M N : BimodCatB B') :
    B'.X.X ◁ π₂ M N ≫ Bimod.lact (M ⊗ N : BimodCatB B') =
      (α_ B'.X.X M.X.X N.X.X).inv ≫ Bimod.lact M ▷ N.X.X ≫ π₂ M N := by
  have h := congrArg Bimod.Hom.hom (whiskerLeft_π_actLeft M N)
  simp only [comp_hom] at h
  rw [lact_eq, π₂_eq, whiskerLeft_comp, Category.assoc, ← π_whiskerLeft_assoc, h,
    π_π_associator_inv_assoc, π_whiskerRight_assoc, lact_eq, comp_whiskerRight, Category.assoc]

/-- The projection respects the right actions of the underlying algebra. -/
theorem π₂_whiskerRight_ract (M N : BimodCatB B') :
    π₂ M N ▷ B'.X.X ≫ Bimod.ract (M ⊗ N : BimodCatB B') =
      (α_ M.X.X N.X.X B'.X.X).hom ≫ M.X.X ◁ Bimod.ract N ≫ π₂ M N := by
  have h := congrArg Bimod.Hom.hom (π_whiskerRight_actRight M N)
  simp only [comp_hom] at h
  rw [ract_eq, π₂_eq, comp_whiskerRight, Category.assoc, ← π_whiskerRight_assoc, h,
    π_π_associator_assoc, π_whiskerLeft_assoc, ract_eq, whiskerLeft_comp, Category.assoc]

theorem π₂_whiskerRight {M M' : BimodCatB B'} (f : M ⟶ M') (N : BimodCatB B') :
    π₂ M N ≫ (f ▷ N).hom.hom = f.hom.hom ▷ N.X.X ≫ π₂ M' N := by
  have h := congrArg Bimod.Hom.hom (π_whiskerRight f N)
  simp only [comp_hom] at h
  rw [π₂_eq, Category.assoc, h, π_whiskerRight_assoc, π₂_eq]

theorem π₂_whiskerLeft (M : BimodCatB B') {N N' : BimodCatB B'} (f : N ⟶ N') :
    π₂ M N ≫ (M ◁ f).hom.hom = M.X.X ◁ f.hom.hom ≫ π₂ M N' := by
  have h := congrArg Bimod.Hom.hom (π_whiskerLeft M f)
  simp only [comp_hom] at h
  rw [π₂_eq, Category.assoc, h, π_whiskerLeft_assoc, π₂_eq]

theorem π₂_π₂_associator (M N P : BimodCatB B') :
    π₂ M N ▷ P.X.X ≫ π₂ (M ⊗ N) P ≫ (α_ M N P).hom.hom.hom =
      (α_ M.X.X N.X.X P.X.X).hom ≫ M.X.X ◁ π₂ N P ≫ π₂ M (N ⊗ P) := by
  have h := congrArg Bimod.Hom.hom (π_π_associator M N P)
  simp only [comp_hom] at h
  rw [π₂_eq, π₂_eq, comp_whiskerRight, Category.assoc, Category.assoc, ← π_whiskerRight_assoc, h,
    π_π_associator_assoc, π_whiskerLeft_assoc, π₂_eq, π₂_eq, whiskerLeft_comp, Category.assoc]

/-- The projection of `B'.X.X ⊗ M.X.X` onto the object under the tensor product over `B'` of
the unit bimodule and `M`. -/
noncomputable def π₂UnitLeft (M : BimodCatB B') :
    B'.X.X ⊗ M.X.X ⟶ (𝟙_ (BimodCatB B') ⊗ M).X.X :=
  π B'.X M.X ≫ (πUnitLeft M).hom

/-- The projection of `M.X.X ⊗ B'.X.X` onto the object under the tensor product over `B'` of
`M` and the unit bimodule. -/
noncomputable def π₂UnitRight (M : BimodCatB B') :
    M.X.X ⊗ B'.X.X ⟶ (M ⊗ 𝟙_ (BimodCatB B')).X.X :=
  π M.X B'.X ≫ (πUnitRight M).hom

@[simp]
theorem π₂UnitLeft_leftUnitor (M : BimodCatB B') :
    π₂UnitLeft M ≫ (λ_ M).hom.hom.hom = Bimod.lact M := by
  have h := congrArg Bimod.Hom.hom (πUnitLeft_leftUnitor M)
  simp only [comp_hom] at h
  rw [π₂UnitLeft, Category.assoc, h, lact_eq]

@[simp]
theorem π₂UnitRight_rightUnitor (M : BimodCatB B') :
    π₂UnitRight M ≫ (ρ_ M).hom.hom.hom = Bimod.ract M := by
  have h := congrArg Bimod.Hom.hom (πUnitRight_rightUnitor M)
  simp only [comp_hom] at h
  rw [π₂UnitRight, Category.assoc, h, ract_eq]

section Colimit

variable [PreservesColimitsOfShape WalkingParallelPair (forget A)]

/-- When the forgetful functor from `A`-`A`-bimodules preserves coequalizers, the projection
onto the tensor product over `B'` is a coequalizer in `C` on underlying objects. -/
noncomputable def isColimitπHom (M N : BimodCatB B') :
    IsColimit (Cofork.ofπ (π M N).hom (congrArg Bimod.Hom.hom
      (coequalizer.condition (M.actRight ▷ N.X) ((α_ M.X B'.X N.X).hom ≫ M.X ◁ N.actLeft))) :
      Cofork (M.actRight ▷ N.X).hom ((α_ M.X B'.X N.X).hom ≫ M.X ◁ N.actLeft).hom) :=
  isColimitOfHasCoequalizerOfPreservesColimit (forget A) (M.actRight ▷ N.X)
    ((α_ M.X B'.X N.X).hom ≫ M.X ◁ N.actLeft)

instance epi_π_hom (M N : BimodCatB B') : Epi (π M N).hom :=
  Cofork.IsColimit.epi (isColimitπHom M N)

instance epi_π₂ (M N : BimodCatB B') : Epi (π₂ M N) :=
  epi_comp _ _

/-- A morphism out of `M.X.X ⊗ N.X.X` that identifies the two actions of the underlying
algebra of `B'` in the middle factors through the object under the tensor product over
`B'`. -/
noncomputable def desc₂ (M N : BimodCatB B') {Z : C} (f : M.X.X ⊗ N.X.X ⟶ Z)
    (h : Bimod.ract M ▷ N.X.X ≫ f =
      (α_ M.X.X B'.X.X N.X.X).hom ≫ M.X.X ◁ Bimod.lact N ≫ f) :
    (M ⊗ N : BimodCatB B').X.X ⟶ Z :=
  Cofork.IsColimit.desc (isColimitπHom M N)
    (desc M.X N.X f (actRight_whiskerRight_eq_of_ract M N f h)) (by
      rw [← cancel_epi (π M.X B'.X ▷ N.X.X ≫ π (M.X ⊗ B'.X) N.X)]
      simp only [comp_hom, Category.assoc]
      rw [π_whiskerRight_assoc, π_desc, ← comp_whiskerRight_assoc, ← ract_eq, h,
        π_π_associator_assoc, π_whiskerLeft_assoc, π_desc, lact_eq, whiskerLeft_comp_assoc])

@[simp]
theorem π₂_desc₂ (M N : BimodCatB B') {Z : C} (f : M.X.X ⊗ N.X.X ⟶ Z)
    (h : Bimod.ract M ▷ N.X.X ≫ f =
      (α_ M.X.X B'.X.X N.X.X).hom ≫ M.X.X ◁ Bimod.lact N ≫ f) :
    π₂ M N ≫ desc₂ M N f h = f := by
  have h' : (π M N).hom ≫ desc₂ M N f h = desc M.X N.X f _ :=
    Cofork.IsColimit.π_desc' (isColimitπHom M N) _ _
  rw [π₂_eq, Category.assoc, h', π_desc]

end Colimit

end BimodCatB
