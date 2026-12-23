import Canon.Lemmas.Bimod.Trivial

/-!
# The underlying algebra of an algebra of bimodules

For an algebra `A` of a monoidal category `C`, an algebra `B'` of the monoidal category
`BimodCatB A` of `A`-`A`-bimodules has an underlying algebra of `C`: its object is the object
of `B'`, the unit is the unit of `A` followed by the unit of `B'`, and two elements are
multiplied by sending their tensor product to the tensor product over `A` and applying the
product of `B'`. A bimodule over algebras of `BimodCatB A` has an underlying bimodule over their
underlying algebras.

* `BimodCatB.π M N`: the projection of `M.X ⊗ N.X` onto the tensor product over `A`.
* `Bimod.unitHom B'`, `Bimod.mulHom B'`: unit and product of `B'` on underlying objects.
* `Bimod.underlyingMon B'`: the underlying algebra of `B'`.
* `Bimod.underlyingMonHom B'`: the unit of `B'`, as a morphism of algebras from `A`.
* `Bimod.underlying`: the functor from bimodules over algebras of `BimodCatB A` to bimodules
  over the underlying algebras; it is full and faithful.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace BimodCatB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Mon C}

@[simp]
theorem id_hom (M : BimodCatB A) : Bimod.Hom.hom (𝟙 M) = 𝟙 M.X := rfl

@[simp]
theorem comp_hom {M N P : BimodCatB A} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

@[reassoc]
theorem left_act_hom {M N : BimodCatB A} (f : M ⟶ N) :
    M.actLeft ≫ f.hom = A.X ◁ f.hom ≫ N.actLeft :=
  Bimod.Hom.left_act_hom f

theorem right_act_hom {M N : BimodCatB A} (f : M ⟶ N) :
    M.actRight ≫ f.hom = f.hom ▷ A.X ≫ N.actRight :=
  Bimod.Hom.right_act_hom f

theorem one_actLeft (M : BimodCatB A) : η[A.X] ▷ M.X ≫ M.actLeft = (λ_ M.X).hom :=
  Bimod.one_actLeft M

theorem actRight_one (M : BimodCatB A) : M.X ◁ η[A.X] ≫ M.actRight = (ρ_ M.X).hom :=
  Bimod.actRight_one M

theorem left_assoc (M : BimodCatB A) :
    μ[A.X] ▷ M.X ≫ M.actLeft = (α_ A.X A.X M.X).hom ≫ A.X ◁ M.actLeft ≫ M.actLeft :=
  Bimod.left_assoc M

theorem right_assoc (M : BimodCatB A) :
    M.X ◁ μ[A.X] ≫ M.actRight = (α_ M.X A.X A.X).inv ≫ M.actRight ▷ A.X ≫ M.actRight :=
  Bimod.right_assoc M

theorem middle_assoc (M : BimodCatB A) :
    M.actLeft ▷ A.X ≫ M.actRight = (α_ A.X M.X A.X).hom ≫ A.X ◁ M.actRight ≫ M.actLeft :=
  Bimod.middle_assoc M

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The projection of the tensor product of the underlying objects of two bimodules onto
their tensor product over `A`. -/
noncomputable def π (M N : BimodCatB A) : M.X ⊗ N.X ⟶ (M ⊗ N : BimodCatB A).X :=
  coequalizer.π (M.actRight ▷ N.X) ((α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft)

instance epi_π (M N : BimodCatB A) : Epi (π M N) :=
  inferInstanceAs (Epi (coequalizer.π _ _))

instance epi_whiskerLeft_π (X : C) (M N : BimodCatB A) : Epi (X ◁ π M N) :=
  inferInstanceAs (Epi ((tensorLeft X).map (coequalizer.π _ _)))

instance epi_π_whiskerRight (M N : BimodCatB A) (X : C) : Epi (π M N ▷ X) :=
  inferInstanceAs (Epi ((tensorRight X).map (coequalizer.π _ _)))

/-- The projection onto the tensor product over `A` identifies the two actions of `A` in the
middle. -/
theorem condition (M N : BimodCatB A) :
    M.actRight ▷ N.X ≫ π M N = (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft ≫ π M N :=
  (coequalizer.condition (M.actRight ▷ N.X) ((α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft)).trans
    (Category.assoc _ _ _)

/-- A morphism out of `M.X ⊗ N.X` that identifies the two actions of `A` in the middle factors
through the tensor product over `A`. -/
noncomputable def desc (M N : BimodCatB A) {Z : C} (f : M.X ⊗ N.X ⟶ Z)
    (h : M.actRight ▷ N.X ≫ f = (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft ≫ f) :
    (M ⊗ N : BimodCatB A).X ⟶ Z :=
  coequalizer.desc f (h.trans (Category.assoc _ _ _).symm)

@[simp]
theorem π_desc (M N : BimodCatB A) {Z : C} (f : M.X ⊗ N.X ⟶ Z)
    (h : M.actRight ▷ N.X ≫ f = (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft ≫ f) :
    π M N ≫ desc M N f h = f :=
  coequalizer.π_desc _ _

@[reassoc]
theorem π_whiskerRight {M M' : BimodCatB A} (f : M ⟶ M') (N : BimodCatB A) :
    π M N ≫ (f ▷ N).hom = f.hom ▷ N.X ≫ π M' N :=
  Bimod.Trivial.π_whiskerRight_hom f N

@[reassoc]
theorem π_whiskerLeft (M : BimodCatB A) {N N' : BimodCatB A} (f : N ⟶ N') :
    π M N ≫ (M ◁ f).hom = M.X ◁ f.hom ≫ π M N' :=
  Bimod.Trivial.π_whiskerLeft_hom M f

@[reassoc]
theorem π_π_associator (M N P : BimodCatB A) :
    π M N ▷ P.X ≫ π (M ⊗ N) P ≫ (α_ M N P).hom.hom =
      (α_ M.X N.X P.X).hom ≫ M.X ◁ π N P ≫ π M (N ⊗ P) :=
  Bimod.Trivial.π_associator_hom M N P

@[reassoc]
theorem π_π_associator_inv (M N P : BimodCatB A) :
    M.X ◁ π N P ≫ π M (N ⊗ P) ≫ (α_ M N P).inv.hom =
      (α_ M.X N.X P.X).inv ≫ π M N ▷ P.X ≫ π (M ⊗ N) P := by
  have h := congrArg Bimod.Hom.hom (α_ M N P).hom_inv_id
  rw [comp_hom, id_hom] at h
  rw [← cancel_epi (α_ M.X N.X P.X).hom, ← π_π_associator_assoc, h, Category.comp_id,
    Iso.hom_inv_id_assoc]

/-- The projection of `A.X ⊗ M.X` onto the tensor product over `A` of the unit bimodule and
`M`. -/
noncomputable def πUnitLeft (M : BimodCatB A) : A.X ⊗ M.X ⟶ (𝟙_ (BimodCatB A) ⊗ M).X :=
  π (𝟙_ (BimodCatB A)) M

/-- The projection of `M.X ⊗ A.X` onto the tensor product over `A` of `M` and the unit
bimodule. -/
noncomputable def πUnitRight (M : BimodCatB A) : M.X ⊗ A.X ⟶ (M ⊗ 𝟙_ (BimodCatB A)).X :=
  π M (𝟙_ (BimodCatB A))

instance epi_πUnitLeft (M : BimodCatB A) : Epi (πUnitLeft M) :=
  inferInstanceAs (Epi (π _ _))

instance epi_πUnitRight (M : BimodCatB A) : Epi (πUnitRight M) :=
  inferInstanceAs (Epi (π _ _))

@[reassoc (attr := simp)]
theorem πUnitLeft_leftUnitor (M : BimodCatB A) : πUnitLeft M ≫ (λ_ M).hom.hom = M.actLeft :=
  Bimod.Trivial.π_leftUnitor_hom M

@[reassoc (attr := simp)]
theorem πUnitRight_rightUnitor (M : BimodCatB A) : πUnitRight M ≫ (ρ_ M).hom.hom = M.actRight :=
  Bimod.Trivial.π_rightUnitor_hom M

@[reassoc]
theorem whiskerLeft_π_actLeft (M N : BimodCatB A) :
    A.X ◁ π M N ≫ (M ⊗ N : BimodCatB A).actLeft =
      (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X ≫ π M N :=
  Bimod.TensorBimod.whiskerLeft_π_actLeft M N

@[reassoc]
theorem π_whiskerRight_actRight (M N : BimodCatB A) :
    π M N ▷ A.X ≫ (M ⊗ N : BimodCatB A).actRight =
      (α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight ≫ π M N :=
  Bimod.TensorBimod.π_tensor_id_actRight M N

end BimodCatB

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A : Mon C} (B' : Mon (BimodCatB A))

/-- The unit of an algebra of `A`-`A`-bimodules, on underlying objects. -/
def unitHom : A.X ⟶ B'.X.X := (η[B'.X]).hom

/-- The product of an algebra of `A`-`A`-bimodules, on the tensor product of the underlying
objects: the projection onto the tensor product over `A`, then the product. -/
noncomputable def mulHom : B'.X.X ⊗ B'.X.X ⟶ B'.X.X := BimodCatB.π B'.X B'.X ≫ (μ[B'.X]).hom

theorem mulHom_eq : mulHom B' = BimodCatB.π B'.X B'.X ≫ (μ[B'.X]).hom := rfl

/-- The unit of `B'` respects the right actions of `A`. -/
theorem unitHom_whiskerRight_actRight :
    unitHom B' ▷ A.X ≫ B'.X.actRight = μ[A.X] ≫ unitHom B' :=
  (Bimod.Hom.right_act_hom η[B'.X]).symm

/-- Multiplying by the unit of `B'` on the left is the left action of `A`. -/
@[simp]
theorem unitHom_whiskerRight_mulHom : unitHom B' ▷ B'.X.X ≫ mulHom B' = B'.X.actLeft := by
  have h := congrArg Bimod.Hom.hom (MonObj.one_mul B'.X)
  have h' := BimodCatB.π_whiskerRight_assoc η[B'.X] B'.X (μ[B'.X]).hom
  exact h'.symm.trans ((congrArg (BimodCatB.π _ B'.X ≫ ·) h).trans
    (BimodCatB.πUnitLeft_leftUnitor B'.X))

/-- Multiplying by the unit of `B'` on the right is the right action of `A`. -/
@[simp]
theorem whiskerLeft_unitHom_mulHom : B'.X.X ◁ unitHom B' ≫ mulHom B' = B'.X.actRight := by
  have h := congrArg Bimod.Hom.hom (MonObj.mul_one B'.X)
  have h' := BimodCatB.π_whiskerLeft_assoc B'.X η[B'.X] (μ[B'.X]).hom
  exact h'.symm.trans ((congrArg (BimodCatB.π B'.X _ ≫ ·) h).trans
    (BimodCatB.πUnitRight_rightUnitor B'.X))

/-- The product of `B'` is associative on underlying objects. -/
theorem mulHom_assoc :
    mulHom B' ▷ B'.X.X ≫ mulHom B' =
      (α_ B'.X.X B'.X.X B'.X.X).hom ≫ B'.X.X ◁ mulHom B' ≫ mulHom B' := by
  have h := congrArg Bimod.Hom.hom (MonObj.mul_assoc B'.X)
  simp only [BimodCatB.comp_hom] at h
  rw [mulHom_eq, comp_whiskerRight, Category.assoc, ← BimodCatB.π_whiskerRight_assoc, h,
    BimodCatB.π_π_associator_assoc, whiskerLeft_comp, Category.assoc,
    BimodCatB.π_whiskerLeft_assoc]

/-- The unit of `B'` is multiplicative. -/
theorem mul_unitHom :
    μ[A.X] ≫ unitHom B' = unitHom B' ▷ A.X ≫ B'.X.X ◁ unitHom B' ≫ mulHom B' := by
  rw [whiskerLeft_unitHom_mulHom, unitHom_whiskerRight_actRight]

/-- Whiskering the unit of `B'` with a bimodule, read before the projections. -/
@[reassoc]
theorem πUnitLeft_unit_whiskerRight (M : BimodCatB A) :
    BimodCatB.πUnitLeft M ≫ (η[B'.X] ▷ M).hom = unitHom B' ▷ M.X ≫ BimodCatB.π B'.X M :=
  BimodCatB.π_whiskerRight η[B'.X] M

/-- Whiskering a bimodule with the unit of `B'`, read before the projections. -/
@[reassoc]
theorem πUnitRight_whiskerLeft_unit (M : BimodCatB A) :
    BimodCatB.πUnitRight M ≫ (M ◁ η[B'.X]).hom = M.X ◁ unitHom B' ≫ BimodCatB.π M B'.X :=
  BimodCatB.π_whiskerLeft M η[B'.X]

/-- The underlying algebra of an algebra `B'` of the category of `A`-`A`-bimodules: the unit
is the unit of `A` followed by the unit of `B'`, the product is the projection onto the tensor
product over `A` followed by the product of `B'`. -/
noncomputable def underlyingMon : Mon C where
  X := B'.X.X
  mon :=
    { one := η[A.X] ≫ unitHom B'
      mul := mulHom B'
      one_mul := by
        rw [comp_whiskerRight, Category.assoc, unitHom_whiskerRight_mulHom]
        exact BimodCatB.one_actLeft B'.X
      mul_one := by
        rw [whiskerLeft_comp, Category.assoc, whiskerLeft_unitHom_mulHom]
        exact BimodCatB.actRight_one B'.X
      mul_assoc := mulHom_assoc B' }

/-- The unit of `B'` is a morphism of algebras from `A` to the underlying algebra of `B'`. -/
noncomputable def underlyingMonHom : A ⟶ underlyingMon B' :=
  Mon.Hom.mk' (unitHom B') rfl
    (show μ[A.X] ≫ unitHom B' = (unitHom B' ⊗ₘ unitHom B') ≫ mulHom B' by
      rw [MonoidalCategory.tensorHom_def, Category.assoc, mul_unitHom])

section Module

variable {B'} {B'' : Mon (BimodCatB A)} (M : Bimod B' B'')

/-- The left action of the underlying algebra on the underlying object of a bimodule: the
projection onto the tensor product over `A`, then the left action. -/
noncomputable def lact : B'.X.X ⊗ M.X.X ⟶ M.X.X := BimodCatB.π B'.X M.X ≫ M.actLeft.hom

/-- The right action of the underlying algebra on the underlying object of a bimodule: the
projection onto the tensor product over `A`, then the right action. -/
noncomputable def ract : M.X.X ⊗ B''.X.X ⟶ M.X.X := BimodCatB.π M.X B''.X ≫ M.actRight.hom

theorem lact_eq : lact M = BimodCatB.π B'.X M.X ≫ M.actLeft.hom := rfl

theorem ract_eq : ract M = BimodCatB.π M.X B''.X ≫ M.actRight.hom := rfl

/-- Acting by the unit of `B'` on the left is the left action of `A`. -/
@[simp]
theorem unitHom_whiskerRight_lact : unitHom B' ▷ M.X.X ≫ lact M = M.X.actLeft := by
  have h := congrArg Bimod.Hom.hom (Bimod.one_actLeft M)
  have h' := BimodCatB.π_whiskerRight_assoc η[B'.X] M.X M.actLeft.hom
  exact h'.symm.trans ((congrArg (BimodCatB.π _ M.X ≫ ·) h).trans
    (BimodCatB.πUnitLeft_leftUnitor M.X))

/-- Acting by the unit of `B''` on the right is the right action of `A`. -/
@[simp]
theorem whiskerLeft_unitHom_ract : M.X.X ◁ unitHom B'' ≫ ract M = M.X.actRight := by
  have h := congrArg Bimod.Hom.hom (Bimod.actRight_one M)
  have h' := BimodCatB.π_whiskerLeft_assoc M.X η[B''.X] M.actRight.hom
  exact h'.symm.trans ((congrArg (BimodCatB.π M.X _ ≫ ·) h).trans
    (BimodCatB.πUnitRight_rightUnitor M.X))

theorem mulHom_whiskerRight_lact :
    mulHom B' ▷ M.X.X ≫ lact M = (α_ B'.X.X B'.X.X M.X.X).hom ≫ B'.X.X ◁ lact M ≫ lact M := by
  have h := congrArg Bimod.Hom.hom (Bimod.left_assoc M)
  simp only [BimodCatB.comp_hom] at h
  rw [mulHom_eq, lact_eq, comp_whiskerRight, Category.assoc, ← BimodCatB.π_whiskerRight_assoc, h,
    BimodCatB.π_π_associator_assoc, whiskerLeft_comp, Category.assoc,
    BimodCatB.π_whiskerLeft_assoc]

theorem whiskerLeft_mulHom_ract :
    M.X.X ◁ mulHom B'' ≫ ract M =
      (α_ M.X.X B''.X.X B''.X.X).inv ≫ ract M ▷ B''.X.X ≫ ract M := by
  have h := congrArg Bimod.Hom.hom (Bimod.right_assoc M)
  simp only [BimodCatB.comp_hom] at h
  rw [mulHom_eq, ract_eq, whiskerLeft_comp, Category.assoc, ← BimodCatB.π_whiskerLeft_assoc, h,
    comp_whiskerRight, Category.assoc, ← BimodCatB.π_whiskerRight_assoc,
    BimodCatB.π_π_associator_inv_assoc]

theorem lact_whiskerRight_ract :
    lact M ▷ B''.X.X ≫ ract M = (α_ B'.X.X M.X.X B''.X.X).hom ≫ B'.X.X ◁ ract M ≫ lact M := by
  have h := congrArg Bimod.Hom.hom (Bimod.middle_assoc M)
  simp only [BimodCatB.comp_hom] at h
  rw [lact_eq, ract_eq, comp_whiskerRight, Category.assoc, ← BimodCatB.π_whiskerRight_assoc, h,
    BimodCatB.π_π_associator_assoc, whiskerLeft_comp, Category.assoc,
    BimodCatB.π_whiskerLeft_assoc]

/-- The underlying bimodule, over the underlying algebras, of a bimodule over two algebras of
the category of `A`-`A`-bimodules. -/
noncomputable def underlyingObj : Bimod (underlyingMon B') (underlyingMon B'') where
  X := M.X.X
  actLeft := lact M
  actRight := ract M
  one_actLeft := by
    show (η[A.X] ≫ unitHom B') ▷ M.X.X ≫ lact M = (λ_ M.X.X).hom
    rw [comp_whiskerRight, Category.assoc, unitHom_whiskerRight_lact, BimodCatB.one_actLeft]
  left_assoc := mulHom_whiskerRight_lact M
  actRight_one := by
    show M.X.X ◁ (η[A.X] ≫ unitHom B'') ≫ ract M = (ρ_ M.X.X).hom
    rw [whiskerLeft_comp, Category.assoc, whiskerLeft_unitHom_ract, BimodCatB.actRight_one]
  right_assoc := whiskerLeft_mulHom_ract M
  middle_assoc := lact_whiskerRight_ract M

variable {M} in
/-- A morphism of bimodules respects the left actions of the underlying algebras. -/
theorem lact_hom_hom {N : Bimod B' B''} (f : M ⟶ N) :
    lact M ≫ f.hom.hom = B'.X.X ◁ f.hom.hom ≫ lact N := by
  have h := congrArg Bimod.Hom.hom (Bimod.Hom.left_act_hom f)
  simp only [BimodCatB.comp_hom] at h
  rw [lact_eq, Category.assoc, h, BimodCatB.π_whiskerLeft_assoc, lact_eq]

variable {M} in
/-- A morphism of bimodules respects the right actions of the underlying algebras. -/
theorem ract_hom_hom {N : Bimod B' B''} (f : M ⟶ N) :
    ract M ≫ f.hom.hom = f.hom.hom ▷ B''.X.X ≫ ract N := by
  have h := congrArg Bimod.Hom.hom (Bimod.Hom.right_act_hom f)
  simp only [BimodCatB.comp_hom] at h
  rw [ract_eq, Category.assoc, h, BimodCatB.π_whiskerRight_assoc, ract_eq]

variable {M} in
/-- A morphism of the underlying objects that respects the actions of the underlying algebras
is a morphism of `A`-`A`-bimodules. -/
def homMkAux {N : Bimod B' B''} (g : M.X.X ⟶ N.X.X)
    (hl : lact M ≫ g = B'.X.X ◁ g ≫ lact N) (hr : ract M ≫ g = g ▷ B''.X.X ≫ ract N) :
    M.X ⟶ N.X where
  hom := g
  left_act_hom := by
    rw [← unitHom_whiskerRight_lact, Category.assoc, hl, ← unitHom_whiskerRight_lact,
      whisker_exchange_assoc]
  right_act_hom := by
    rw [← whiskerLeft_unitHom_ract, Category.assoc, hr, ← whiskerLeft_unitHom_ract,
      ← whisker_exchange_assoc]

variable {M} in
/-- A morphism of the underlying objects that respects the actions of the underlying algebras
is a morphism of bimodules. -/
def homMk {N : Bimod B' B''} (g : M.X.X ⟶ N.X.X)
    (hl : lact M ≫ g = B'.X.X ◁ g ≫ lact N) (hr : ract M ≫ g = g ▷ B''.X.X ≫ ract N) :
    M ⟶ N where
  hom := homMkAux g hl hr
  left_act_hom := by
    refine Bimod.hom_ext _ _ ((cancel_epi (BimodCatB.π B'.X M.X)).1 ?_)
    rw [BimodCatB.comp_hom, BimodCatB.comp_hom, BimodCatB.π_whiskerLeft_assoc, ← Category.assoc]
    exact hl
  right_act_hom := by
    refine Bimod.hom_ext _ _ ((cancel_epi (BimodCatB.π M.X B''.X)).1 ?_)
    rw [BimodCatB.comp_hom, BimodCatB.comp_hom, BimodCatB.π_whiskerRight_assoc, ← Category.assoc]
    exact hr

end Module

variable (B'' : Mon (BimodCatB A))

/-- The functor from bimodules over two algebras of the category of `A`-`A`-bimodules to
bimodules over their underlying algebras: the underlying object, with the actions read on the
tensor products of the ambient category. -/
noncomputable def underlying : Bimod B' B'' ⥤ Bimod (underlyingMon B') (underlyingMon B'') where
  obj := underlyingObj
  map f :=
    { hom := f.hom.hom
      left_act_hom := lact_hom_hom f
      right_act_hom := ract_hom_hom f }
  map_id _ := rfl
  map_comp _ _ := rfl

instance underlying_faithful : (underlying B' B'').Faithful where
  map_injective {_ _} f₁ f₂ h := by
    have h' := congrArg Bimod.Hom.hom h
    exact Bimod.hom_ext _ _ (Bimod.hom_ext _ _ h')

instance underlying_full : (underlying B' B'').Full where
  map_surjective g := ⟨homMk g.hom g.left_act_hom g.right_act_hom, Bimod.hom_ext _ _ rfl⟩

end Bimod
