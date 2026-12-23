import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.TensorCat.Functor
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Bimodules over the trivial algebra

The unit object of a monoidal category `C` is an algebra, `Mon.trivial C`, with the unitor as
multiplication. A bimodule over it is an object and nothing more: the unit laws force the two
actions to be the unitors, and every morphism respects them. The tensor product over the
trivial algebra is the coequalizer of two equal maps, hence the tensor product of `C`.

* `Bimod.Trivial.actLeft_eq`, `Bimod.Trivial.actRight_eq`: the actions of the trivial algebra
  are the unitors.
* `Bimod.Trivial.π_whiskerLeft_hom`, `Bimod.Trivial.π_whiskerRight_hom`,
  `Bimod.Trivial.π_associator_hom`, `Bimod.Trivial.π_leftUnitor_hom`,
  `Bimod.Trivial.π_rightUnitor_hom`: the structure maps of the tensor product of bimodules over
  any algebras, read before the projection onto the coequalizer.
* `BimodCatB.isEquivalence_forget_trivial`, `BimodCatB.forgetTrivialCoreMonoidal`: the forgetful
  functor from bimodules over the trivial algebra is a monoidal equivalence.
* `TensorCat.isSeparableAlgebra_trivial`, `TensorCat.finrank_unit_hom_trivial`: the trivial
  algebra is separable, and connected in a tensor category.
* `TensorCat.BimodCatB.isTensorEquivalent_trivial`: the bimodules over the trivial algebra form
  a category tensor equivalent to `C`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace Bimod.Trivial

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left action of the trivial algebra on a bimodule is the left unitor. -/
theorem actLeft_eq {B : Mon C} (M : Bimod (Mon.trivial C) B) : M.actLeft = (λ_ M.X).hom := by
  have h : ∀ a : 𝟙_ C ⊗ M.X ⟶ M.X, 𝟙 (𝟙_ C) ▷ M.X ≫ a = (λ_ M.X).hom → a = (λ_ M.X).hom := by
    intro a ha
    rwa [id_whiskerRight, Category.id_comp] at ha
  exact h M.actLeft M.one_actLeft

/-- The right action of the trivial algebra on a bimodule is the right unitor. -/
theorem actRight_eq {B : Mon C} (M : Bimod B (Mon.trivial C)) : M.actRight = (ρ_ M.X).hom := by
  have h : ∀ a : M.X ⊗ 𝟙_ C ⟶ M.X, M.X ◁ 𝟙 (𝟙_ C) ≫ a = (ρ_ M.X).hom → a = (ρ_ M.X).hom := by
    intro a ha
    rwa [whiskerLeft_id, Category.id_comp] at ha
  exact h M.actRight M.actRight_one

/-- Every object is a bimodule over the trivial algebra, through the unitors. -/
def ofObj (X : C) : Bimod (Mon.trivial C) (Mon.trivial C) where
  X := X
  actLeft := (λ_ X).hom
  actRight := (ρ_ X).hom
  one_actLeft := by
    show 𝟙 (𝟙_ C) ▷ X ≫ (λ_ X).hom = (λ_ X).hom
    simp
  actRight_one := by
    show X ◁ 𝟙 (𝟙_ C) ≫ (ρ_ X).hom = (ρ_ X).hom
    simp
  left_assoc := by
    show (λ_ (𝟙_ C)).hom ▷ X ≫ (λ_ X).hom =
      (α_ (𝟙_ C) (𝟙_ C) X).hom ≫ 𝟙_ C ◁ (λ_ X).hom ≫ (λ_ X).hom
    monoidal
  right_assoc := by
    show X ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ X).hom =
      (α_ X (𝟙_ C) (𝟙_ C)).inv ≫ (ρ_ X).hom ▷ 𝟙_ C ≫ (ρ_ X).hom
    monoidal
  middle_assoc := by
    show (λ_ X).hom ▷ 𝟙_ C ≫ (ρ_ X).hom =
      (α_ (𝟙_ C) X (𝟙_ C)).hom ≫ 𝟙_ C ◁ (ρ_ X).hom ≫ (λ_ X).hom
    monoidal

/-- Every morphism between bimodules over the trivial algebra is a morphism of bimodules. -/
def homOfHom {M N : Bimod (Mon.trivial C) (Mon.trivial C)} (f : M.X ⟶ N.X) : M ⟶ N where
  hom := f
  left_act_hom := by
    rw [actLeft_eq, actLeft_eq]
    exact (leftUnitor_naturality f).symm
  right_act_hom := by
    rw [actRight_eq, actRight_eq]
    exact (rightUnitor_naturality f).symm

variable {R S T U : Mon C}

/-- The two maps whose coequalizer is the tensor product over the trivial algebra coincide. -/
theorem actRight_whiskerRight_eq (P : Bimod R (Mon.trivial C)) (Q : Bimod (Mon.trivial C) T) :
    P.actRight ▷ Q.X = (α_ P.X (Mon.trivial C).X Q.X).hom ≫ P.X ◁ Q.actLeft := by
  rw [actRight_eq, actLeft_eq]
  exact (triangle P.X Q.X).symm

variable [HasCoequalizers C]

/-- The projection of `P.X ⊗ Q.X` onto the tensor product over the trivial algebra is an
isomorphism. -/
theorem isIso_π (P : Bimod R (Mon.trivial C)) (Q : Bimod (Mon.trivial C) T) :
    IsIso (coequalizer.π (P.actRight ▷ Q.X)
      ((α_ P.X (Mon.trivial C).X Q.X).hom ≫ P.X ◁ Q.actLeft)) :=
  coequalizer.π_of_eq (actRight_whiskerRight_eq P Q)

variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Whiskering a morphism of bimodules on the right, read on `P.X ⊗ Q.X`. -/
theorem π_whiskerRight_hom {P P' : Bimod R S} (f : P ⟶ P') (Q : Bimod S T) :
    coequalizer.π (P.actRight ▷ Q.X) ((α_ P.X S.X Q.X).hom ≫ P.X ◁ Q.actLeft) ≫
        (whiskerRight f Q).hom =
      f.hom ▷ Q.X ≫
        coequalizer.π (P'.actRight ▷ Q.X) ((α_ P'.X S.X Q.X).hom ≫ P'.X ◁ Q.actLeft) :=
  ι_colimMap _ WalkingParallelPair.one

/-- Whiskering a morphism of bimodules on the left, read on `P.X ⊗ Q.X`. -/
theorem π_whiskerLeft_hom (P : Bimod R S) {Q Q' : Bimod S T} (f : Q ⟶ Q') :
    coequalizer.π (P.actRight ▷ Q.X) ((α_ P.X S.X Q.X).hom ≫ P.X ◁ Q.actLeft) ≫
        (whiskerLeft P f).hom =
      P.X ◁ f.hom ≫
        coequalizer.π (P.actRight ▷ Q'.X) ((α_ P.X S.X Q'.X).hom ≫ P.X ◁ Q'.actLeft) :=
  ι_colimMap _ WalkingParallelPair.one

/-- The associator of bimodules, read on `(P.X ⊗ Q.X) ⊗ L.X`. -/
theorem π_associator_hom (P : Bimod R S) (Q : Bimod S T) (L : Bimod T U) :
    coequalizer.π (P.actRight ▷ Q.X) ((α_ P.X S.X Q.X).hom ≫ P.X ◁ Q.actLeft) ▷ L.X ≫
        coequalizer.π ((P.tensorBimod Q).actRight ▷ L.X)
          ((α_ (P.tensorBimod Q).X T.X L.X).hom ≫ (P.tensorBimod Q).X ◁ L.actLeft) ≫
        (associatorBimod P Q L).hom.hom =
      (α_ P.X Q.X L.X).hom ≫
        P.X ◁ coequalizer.π (Q.actRight ▷ L.X) ((α_ Q.X T.X L.X).hom ≫ Q.X ◁ L.actLeft) ≫
        coequalizer.π (P.actRight ▷ (Q.tensorBimod L).X)
          ((α_ P.X S.X (Q.tensorBimod L).X).hom ≫ P.X ◁ (Q.tensorBimod L).actLeft) := by
  have h : coequalizer.π ((P.tensorBimod Q).actRight ▷ L.X)
      ((α_ (P.tensorBimod Q).X T.X L.X).hom ≫ (P.tensorBimod Q).X ◁ L.actLeft) ≫
        (associatorBimod P Q L).hom.hom = AssociatorBimod.homAux P Q L :=
    coequalizer.π_desc _ _
  exact (congrArg (_ ≫ ·) h).trans (π_tensor_id_preserves_coequalizer_inv_desc _ _ _ _)

/-- The left unitor of bimodules, read on `R.X ⊗ P.X`, is the left action. -/
theorem π_leftUnitor_hom (P : Bimod R S) :
    coequalizer.π ((regular R).actRight ▷ P.X)
        ((α_ (regular R).X R.X P.X).hom ≫ (regular R).X ◁ P.actLeft) ≫
        (leftUnitorBimod P).hom.hom = P.actLeft :=
  coequalizer.π_desc _ _

/-- The right unitor of bimodules, read on `P.X ⊗ S.X`, is the right action. -/
theorem π_rightUnitor_hom (P : Bimod R S) :
    coequalizer.π (P.actRight ▷ (regular S).X)
        ((α_ P.X S.X (regular S).X).hom ≫ P.X ◁ (regular S).actLeft) ≫
        (rightUnitorBimod P).hom.hom = P.actRight :=
  coequalizer.π_desc _ _

end Bimod.Trivial

namespace BimodCatB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The forgetful functor from bimodules over the trivial algebra is an equivalence of
categories: every object has exactly one structure of bimodule, and every morphism respects
it. -/
theorem isEquivalence_forget_trivial : (forget (Mon.trivial C)).IsEquivalence where
  faithful := ⟨fun h => Bimod.hom_ext _ _ h⟩
  full := ⟨fun f => ⟨Bimod.Trivial.homOfHom f, rfl⟩⟩
  essSurj := ⟨fun X => ⟨Bimod.Trivial.ofObj X, ⟨Iso.refl _⟩⟩⟩

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The tensor product over the trivial algebra is the tensor product of the category: the
projection `M.X ⊗ N.X ⟶ (M ⊗ N).X` as an isomorphism. -/
noncomputable def forgetTrivialTensorIso (M N : BimodCatB (Mon.trivial C)) :
    (forget (Mon.trivial C)).obj M ⊗ (forget (Mon.trivial C)).obj N ≅
      (forget (Mon.trivial C)).obj (M ⊗ N) :=
  @asIso _ _ _ _ (coequalizer.π (M.actRight ▷ N.X)
    ((α_ M.X (Mon.trivial C).X N.X).hom ≫ M.X ◁ N.actLeft)) (Bimod.Trivial.isIso_π M N)

/-- The monoidal structure of the forgetful functor from bimodules over the trivial algebra:
the unit objects coincide, and the tensor products are compared by
`BimodCatB.forgetTrivialTensorIso`. -/
noncomputable def forgetTrivialCoreMonoidal : (forget (Mon.trivial C)).CoreMonoidal where
  εIso := Iso.refl _
  μIso := forgetTrivialTensorIso
  μIso_hom_natural_left f Z := (Bimod.Trivial.π_whiskerRight_hom f Z).symm
  μIso_hom_natural_right Z f := (Bimod.Trivial.π_whiskerLeft_hom Z f).symm
  associativity X Y Z := Bimod.Trivial.π_associator_hom X Y Z
  left_unitality X :=
    (((Bimod.Trivial.π_leftUnitor_hom X).trans (Bimod.Trivial.actLeft_eq X)).symm.trans
      ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_whiskerRight _ _).symm)))
  right_unitality X :=
    (((Bimod.Trivial.π_rightUnitor_hom X).trans (Bimod.Trivial.actRight_eq X)).symm.trans
      ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (whiskerLeft_id _ _).symm)))

end BimodCatB

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

omit [Preadditive C] in
/-- The unit object, as the trivial algebra, is separable. -/
theorem isSeparableAlgebra_trivial : IsSeparableAlgebra (Mon.trivial C).X := by
  refine ⟨(λ_ (𝟙_ C)).inv, ?_, ?_, ?_⟩
  · show (λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C)
    simp
  · show 𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom ▷ 𝟙_ C =
      (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv
    monoidal
  · show (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv
    monoidal

omit [IsAlgClosed k] [CharZero k] in
/-- The trivial algebra of a tensor category is connected. -/
theorem finrank_unit_hom_trivial [IsTensor k C] :
    Module.finrank k (𝟙_ C ⟶ (Mon.trivial C).X) = 1 := by
  have e : k ≃ₗ[k] (𝟙_ C ⟶ 𝟙_ C) :=
    LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C))) IsTensor.unit_end
  exact e.finrank_eq.symm.trans (Module.finrank_self k)

omit [IsAlgClosed k] [CharZero k] in
/-- Bimodules over the trivial algebra are the objects of the category. -/
theorem BimodCatB.isTensorEquivalent_trivial [MonoidalPreadditive C] [MonoidalLinear k C]
    [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] :
    IsTensorEquivalent k (BimodCatB (Mon.trivial C)) C := by
  let _ : (BimodCatB.forget (Mon.trivial C)).Monoidal :=
    BimodCatB.forgetTrivialCoreMonoidal.toMonoidal
  have _ : (BimodCatB.forget (Mon.trivial C)).IsEquivalence :=
    BimodCatB.isEquivalence_forget_trivial
  have _ : (BimodCatB.forget (Mon.trivial C)).Additive :=
    Bimod.forget_additive (A := Mon.trivial C) (B := Mon.trivial C)
  have _ : (BimodCatB.forget (Mon.trivial C)).Linear k :=
    Bimod.forget_linear (A := Mon.trivial C) (B := Mon.trivial C) k
  exact ⟨BimodCatB.forget (Mon.trivial C), inferInstance,
    IsTensorFunctor.of_isEquivalence _, inferInstance⟩

end TensorCat
