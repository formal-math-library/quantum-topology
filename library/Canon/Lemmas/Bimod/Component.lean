import Canon.Lemmas.Bimod.RetractCriterion
import Canon.Lemmas.TensorCat.ComponentFusion
import Canon.Lemmas.TensorCat.SeparableCopairing
import Canon.TensorCat.SeparableAlgebra

/-!
# Algebras and bimodules in a diagonal component

Let `U` be a direct summand of the unit object of a monoidal category `Q`, with idempotent `p`,
and `A` an algebra of `Q` whose underlying object lies in the diagonal component `Q_pp`. Then
`A` is an algebra of the monoidal category `Q_pp` (with unit object `U`), every `A`-bimodule of
`Q` lies in `Q_pp` and is an `A`-bimodule there, and this is a functor from the `A`-bimodules of
`Q` to the `A`-bimodules of `Q_pp` which is the identity on the underlying data. It sends the
unit bimodule to the unit bimodule and is surjective on objects; for an algebra with a central
normalised copairing, the tensor product of two values is a retract of the value at the tensor
product, and the algebra of `Q_pp` is separable.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] {U : Q} (R : Retract U (𝟙_ Q))

/-- Every bimodule over an algebra lying in the component of `p` on both sides
lies in that component. -/
theorem Bimod.mem_componentSubcategory {p : 𝟙_ Q ⟶ 𝟙_ Q} {A : Mon Q}
    (hA : componentSubcategory p p A.X) (M : Bimod A A) : componentSubcategory p p M.X := by
  have hη : p ≫ η[A.X] = η[A.X] := by
    have h := leftUnitor_conj_naturality p η[A.X]
    rw [((componentSubcategory_iff_unitor A.X).1 hA).1, Category.comp_id] at h
    simpa [unitors_equal, unitors_inv_equal] using h
  constructor
  · rw [← cancel_mono (λ_ M.X).hom, Category.id_comp, ← M.one_actLeft,
      ← comp_whiskerRight_assoc, hη]
  · rw [← cancel_mono (ρ_ M.X).hom, Category.id_comp, ← M.actRight_one,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hη]

/-- An algebra of `Q` lying in the diagonal component of the direct summand `U` of the unit
object, as an algebra of the component: the unit is `U ⟶ 𝟙 ⟶ A`, the product is that of `A`. -/
@[instance_reducible]
def componentMonObj (A : Mon Q) (hA : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) A.X) :
    MonObj (⟨A.X, hA⟩ : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) where
  one := ObjectProperty.homMk (R.i ≫ η[A.X])
  mul := ObjectProperty.homMk μ[A.X]
  one_mul := by
    refine ObjectProperty.hom_ext _ ?_
    change (R.i ≫ η[A.X]) ▷ A.X ≫ μ[A.X] = R.i ▷ A.X ≫ (λ_ A.X).hom
    rw [comp_whiskerRight, Category.assoc, MonObj.one_mul]
  mul_one := by
    refine ObjectProperty.hom_ext _ ?_
    change A.X ◁ (R.i ≫ η[A.X]) ≫ μ[A.X] = A.X ◁ R.i ≫ (ρ_ A.X).hom
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, MonObj.mul_one]
  mul_assoc := by
    refine ObjectProperty.hom_ext _ ?_
    change μ[A.X] ▷ A.X ≫ μ[A.X] = (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] ≫ μ[A.X]
    rw [MonObj.mul_assoc]

/-- An algebra of `Q` lying in the diagonal component of `U`, as an algebra of the component. -/
def componentMon (A : Mon Q) (hA : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) A.X) :
    Mon (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
  @Mon.mk _ _ _ ⟨A.X, hA⟩ (componentMonObj R A hA)

variable (A : Mon Q) (hA : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) A.X)

/-- A bimodule over an algebra of the diagonal component, as a bimodule in the component. -/
def componentBimod (M : Bimod A A) : Bimod (componentMon R A hA) (componentMon R A hA) where
  X := ⟨M.X, Bimod.mem_componentSubcategory hA M⟩
  actLeft := ObjectProperty.homMk M.actLeft
  actRight := ObjectProperty.homMk M.actRight
  one_actLeft := by
    refine ObjectProperty.hom_ext _ ?_
    change (R.i ≫ η[A.X]) ▷ M.X ≫ M.actLeft = R.i ▷ M.X ≫ (λ_ M.X).hom
    rw [comp_whiskerRight, Category.assoc, M.one_actLeft]
  left_assoc := by
    refine ObjectProperty.hom_ext _ ?_
    change μ[A.X] ▷ M.X ≫ M.actLeft = (α_ A.X A.X M.X).hom ≫ A.X ◁ M.actLeft ≫ M.actLeft
    rw [M.left_assoc]
  actRight_one := by
    refine ObjectProperty.hom_ext _ ?_
    change M.X ◁ (R.i ≫ η[A.X]) ≫ M.actRight = M.X ◁ R.i ≫ (ρ_ M.X).hom
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, M.actRight_one]
  right_assoc := by
    refine ObjectProperty.hom_ext _ ?_
    change M.X ◁ μ[A.X] ≫ M.actRight = (α_ M.X A.X A.X).inv ≫ M.actRight ▷ A.X ≫ M.actRight
    rw [M.right_assoc]
  middle_assoc := by
    refine ObjectProperty.hom_ext _ ?_
    change M.actLeft ▷ A.X ≫ M.actRight = (α_ A.X M.X A.X).hom ≫ A.X ◁ M.actRight ≫ M.actLeft
    rw [M.middle_assoc]

/-- The functor from the `A`-bimodules of `Q` to the `A`-bimodules of the diagonal component. -/
def componentBimodFunctor : BimodCatB A ⥤ BimodCatB (componentMon R A hA) where
  obj M := componentBimod R A hA M
  map {M N} f :=
    { hom := ObjectProperty.homMk f.hom
      left_act_hom := by
        refine ObjectProperty.hom_ext _ ?_
        change M.actLeft ≫ f.hom = A.X ◁ f.hom ≫ N.actLeft
        rw [f.left_act_hom]
      right_act_hom := by
        refine ObjectProperty.hom_ext _ ?_
        change M.actRight ≫ f.hom = f.hom ▷ A.X ≫ N.actRight
        rw [f.right_act_hom] }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Regarding bimodules in the component is an additive functor. -/
instance componentBimodFunctor_additive [Preadditive Q] [MonoidalPreadditive Q] :
    (componentBimodFunctor R A hA).Additive where
  map_add {_ _ _ _} := rfl

/-- A left unit law up to the inclusion of the summand gives the left unit law, on an object
on which the idempotent acts as the identity from the left. -/
theorem unit_actLeft_of_retract {X B : Q} (hX : (R.r ≫ R.i) ▷ X = 𝟙 (𝟙_ Q ⊗ X))
    (e : 𝟙_ Q ⟶ B) (a : B ⊗ X ⟶ X) (h : (R.i ≫ e) ▷ X ≫ a = R.i ▷ X ≫ (λ_ X).hom) :
    e ▷ X ≫ a = (λ_ X).hom :=
  calc e ▷ X ≫ a = (R.r ≫ R.i) ▷ X ≫ e ▷ X ≫ a := by rw [hX, Category.id_comp]
    _ = R.r ▷ X ≫ (R.i ≫ e) ▷ X ≫ a := by simp only [comp_whiskerRight, Category.assoc]
    _ = (R.r ≫ R.i) ▷ X ≫ (λ_ X).hom := by rw [h, comp_whiskerRight, Category.assoc]
    _ = (λ_ X).hom := by rw [hX, Category.id_comp]

/-- A right unit law up to the inclusion of the summand gives the right unit law, on an object
on which the idempotent acts as the identity from the right. -/
theorem unit_actRight_of_retract {X B : Q} (hX : X ◁ (R.r ≫ R.i) = 𝟙 (X ⊗ 𝟙_ Q))
    (e : 𝟙_ Q ⟶ B) (a : X ⊗ B ⟶ X) (h : X ◁ (R.i ≫ e) ≫ a = X ◁ R.i ≫ (ρ_ X).hom) :
    X ◁ e ≫ a = (ρ_ X).hom :=
  calc X ◁ e ≫ a = X ◁ (R.r ≫ R.i) ≫ X ◁ e ≫ a := by rw [hX, Category.id_comp]
    _ = X ◁ R.r ≫ X ◁ (R.i ≫ e) ≫ a := by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = X ◁ (R.r ≫ R.i) ≫ (ρ_ X).hom := by
      rw [h, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (ρ_ X).hom := by rw [hX, Category.id_comp]

/-- A bimodule of the component over the algebra, as a bimodule of `Q`: the same object with
the same actions. -/
def bimodOfComponent (Z : Bimod (componentMon R A hA) (componentMon R A hA)) : Bimod A A where
  X := Z.X.obj
  actLeft := Z.actLeft.hom
  actRight := Z.actRight.hom
  one_actLeft := unit_actLeft_of_retract R Z.X.property.1 η[A.X] Z.actLeft.hom
    (congrArg (fun f => f.hom) Z.one_actLeft)
  left_assoc := congrArg (fun f => f.hom) Z.left_assoc
  actRight_one := unit_actRight_of_retract R Z.X.property.2 η[A.X] Z.actRight.hom
    (congrArg (fun f => f.hom) Z.actRight_one)
  right_assoc := congrArg (fun f => f.hom) Z.right_assoc
  middle_assoc := congrArg (fun f => f.hom) Z.middle_assoc

/-- Every bimodule of the component over the algebra is a value of the
functor: the same object with the same actions. -/
theorem exists_componentBimodFunctor_iso (Z : BimodCatB (componentMon R A hA)) :
    ∃ M : BimodCatB A, Nonempty (Z ≅ (componentBimodFunctor R A hA).obj M) :=
  ⟨bimodOfComponent R A hA Z, ⟨Iso.refl _⟩⟩

/-- A central normalised copairing of `A` gives a section of the
multiplication of `A` in the component by morphisms of bimodules, `a ↦ a b`. -/
theorem isSeparableAlgebra_componentMon (b : 𝟙_ Q ⟶ A.X ⊗ A.X)
    (hc : (λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X)
    (hd : b ≫ μ[A.X] = η[A.X]) : IsSeparableAlgebra (componentMon R A hA).X := by
  obtain ⟨s, h1, h2, h3⟩ := isSeparableAlgebra_of_copairing b hc hd
  exact ⟨ObjectProperty.homMk s, ObjectProperty.hom_ext _ h1, ObjectProperty.hom_ext _ h2,
    ObjectProperty.hom_ext _ h3⟩

/-- An endomorphism of the unit object that acts as the identity on the left of `X` fixes
every morphism from the unit object to `X`. -/
private theorem comp_eq_of_whiskerRight_eq_id {p : 𝟙_ Q ⟶ 𝟙_ Q} {X : Q} (hX : p ▷ X = 𝟙 (𝟙_ Q ⊗ X))
    (y : 𝟙_ Q ⟶ X) : p ≫ y = y := by
  have h := leftUnitor_conj_naturality p y
  rw [hX, Category.id_comp, Iso.inv_hom_id, Category.comp_id, unitors_equal, unitors_inv_equal,
    rightUnitor_naturality, Iso.inv_hom_id_assoc] at h
  exact h

/-- If every element of `A` is a scalar multiple of the unit, which is not
zero, the morphisms from the unit object of the component to `A` form a space of dimension
one. -/
theorem finrank_unit_hom_componentMon (k : Type w) [Field k] [Preadditive Q] [Linear k Q]
    (hconn : ∀ y : 𝟙_ Q ⟶ A.X, ∃ t : k, y = t • η[A.X]) (hne : η[A.X] ≠ 0) :
    Module.finrank k
      (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory ⟶
        (componentMon R A hA).X) = 1 := by
  have hp : (R.r ≫ R.i) ≫ η[A.X] = η[A.X] := comp_eq_of_whiskerRight_eq_id hA.1 η[A.X]
  have hv : R.i ≫ η[A.X] ≠ 0 := by
    intro h
    apply hne
    rw [← hp, Category.assoc, h, comp_zero]
  have he : Module.finrank k
      (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory ⟶
        (componentMon R A hA).X) = Module.finrank k (U ⟶ A.X) :=
    (InducedCategory.homLinearEquiv (R := k)).finrank_eq
  rw [he, finrank_eq_one_iff_of_nonzero' (R.i ≫ η[A.X]) hv]
  intro z
  obtain ⟨t, ht⟩ := hconn (R.r ≫ z)
  refine ⟨t, ?_⟩
  rw [← Linear.comp_smul, ← ht, R.retract_assoc]

section Tensor

variable [HasCoequalizers Q] [∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [HasCoequalizers (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory]
  [∀ X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory,
    PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory,
    PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The functor to the bimodules of the component sends the unit bimodule to the unit
bimodule. -/
theorem nonempty_componentBimodFunctor_unit_iso :
    Nonempty ((componentBimodFunctor R A hA).obj (𝟙_ (BimodCatB A)) ≅
      𝟙_ (BimodCatB (componentMon R A hA))) :=
  ⟨Iso.refl _⟩

/-- For an algebra `A` with a central normalised copairing, the tensor product
over `A` in the component of two bimodules is a retract of (in fact isomorphic to) their
tensor product over `A` in `Q`: use `BimodCatB.nonempty_retract_tensor` with `j` the projection
of `Q` and `r` its section `BimodCatB.splitting`. -/
theorem nonempty_retract_componentBimodFunctor_tensor (b : 𝟙_ Q ⟶ A.X ⊗ A.X)
    (hc : (λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X)
    (hd : b ≫ μ[A.X] = η[A.X]) (M N : BimodCatB A) :
    Nonempty (Retract ((componentBimodFunctor R A hA).obj M ⊗ (componentBimodFunctor R A hA).obj N)
      ((componentBimodFunctor R A hA).obj (M ⊗ N))) := by
  let T := componentBimodFunctor R A hA
  let r : (T.obj (M ⊗ N)).X ⟶ (T.obj M).X ⊗ (T.obj N).X :=
    ObjectProperty.homMk (BimodCatB.splitting b hc M N)
  let c : (T.obj M).X ⟶ (T.obj M).X ⊗ (componentMon R A hA).X :=
    ObjectProperty.homMk (BimodCatB.coactRight b M)
  have el : (T.obj (M ⊗ N)).actLeft ≫ r =
      (componentMon R A hA).X ◁ r ≫ (α_ (componentMon R A hA).X (T.obj M).X (T.obj N).X).inv ≫
        (T.obj M).actLeft ▷ (T.obj N).X :=
    ObjectProperty.hom_ext _ (BimodCatB.actLeft_splitting b hc M N)
  have er : (T.obj (M ⊗ N)).actRight ≫ r =
      r ▷ (componentMon R A hA).X ≫ (α_ (T.obj M).X (T.obj N).X (componentMon R A hA).X).hom ≫
        (T.obj M).X ◁ (T.obj N).actRight :=
    ObjectProperty.hom_ext _ (BimodCatB.actRight_splitting b hc M N)
  have ejr : ObjectProperty.homMk (BimodCatB.π M N) ≫ r =
      c ▷ (T.obj N).X ≫ (α_ (T.obj M).X (componentMon R A hA).X (T.obj N).X).hom ≫
        (T.obj M).X ◁ (T.obj N).actLeft :=
    ObjectProperty.hom_ext _ (BimodCatB.π_splitting b hc M N)
  have ec : c ≫ (T.obj M).actRight = 𝟙 (T.obj M).X :=
    ObjectProperty.hom_ext _ (BimodCatB.coactRight_actRight b hd M)
  refine BimodCatB.nonempty_retract_tensor (T.obj M) (T.obj N) (T.obj (M ⊗ N))
    (ObjectProperty.homMk (BimodCatB.π M N)) ?_ ?_ ?_ r ?_ ?_ ?_
  · exact ObjectProperty.hom_ext _ (BimodCatB.condition M N)
  · exact ObjectProperty.hom_ext _ (BimodCatB.whiskerLeft_π_actLeft M N).symm
  · exact ObjectProperty.hom_ext _ (BimodCatB.π_whiskerRight_actRight M N).symm
  · rw [reassoc_of% el]
  · rw [reassoc_of% er]
  · rw [reassoc_of% ejr, ← BimodCatB.condition, ← comp_whiskerRight_assoc, ec, id_whiskerRight,
      Category.id_comp]

end Tensor

end TensorCat
