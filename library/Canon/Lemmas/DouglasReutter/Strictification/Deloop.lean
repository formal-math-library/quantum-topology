import Canon.CategoryTheory.Bicategory.Semistrict.Basic
import Canon.CategoryTheory.Bicategory.Semistrict.PlanarPivotal
import Canon.Lemmas.DouglasReutter.Strictification.Pairings
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The semistrict 2-category of signed words

The signed words of a braided monoidal category with right duals are the 1-morphisms of a strict
2-category with one object, composed by concatenation.  The braiding makes it a semistrict
monoidal 2-category, and for a ribbon structure the dual words with their pairings form a
monoidal planar pivotal structure.

## Main definitions

* `DouglasReutter.Deloop C`: the 2-category.
* `DouglasReutter.Deloop.semistrict C`: its semistrict monoidal structure.
* `DouglasReutter.Deloop.planar hθ`: its monoidal planar pivotal structure.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace DouglasReutter

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The type of the only object of the 2-category of signed words of `C`. -/
structure Deloop (C : Type u) : Type u where

namespace Deloop

instance : Subsingleton (Deloop C) :=
  ⟨fun _ _ => rfl⟩

/-- The bicategory with one object whose 1-morphisms are the signed words. -/
instance : Bicategory.{v, u} (Deloop C) where
  Hom _ _ := SignedWord C
  id _ := 𝟙_ (SignedWord C)
  comp X Y := MonoidalCategory.tensorObj X Y
  whiskerLeft X _ _ f := X ◁ f
  whiskerRight f Z := f ▷ Z
  associator X Y Z := α_ X Y Z
  leftUnitor X := λ_ X
  rightUnitor X := ρ_ X
  whisker_exchange := whisker_exchange

instance : Bicategory.Strict (Deloop C) where
  id_comp f := SignedWord.ext (List.nil_append f.letters)
  comp_id f := SignedWord.ext (List.append_nil f.letters)
  assoc f g h := SignedWord.ext (List.append_assoc f.letters g.letters h.letters)
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

variable {C}

/-- The 1-morphism of a list of letters. -/
def hom {a b : Deloop C} (w : SignedWord C) : a ⟶ b :=
  w

/-- The list of the letters of a 1-morphism. -/
def letters {a b : Deloop C} (f : a ⟶ b) : List (C × Bool) :=
  SignedWord.letters (C := C) f

/-- A 1-morphism is determined by its letters. -/
theorem hom_eq_of_letters_eq {a b : Deloop C} {f g : a ⟶ b} (h : letters f = letters g) :
    f = g :=
  SignedWord.ext h

/-- The identity 1-morphism has no letters. -/
@[simp]
theorem letters_id (a : Deloop C) : letters (𝟙 a) = [] :=
  rfl

/-- The identity 1-morphism along an equality of objects has no letters. -/
@[simp]
theorem letters_eqToHom {a b : Deloop C} (h : a = b) : letters (eqToHom h : a ⟶ b) = [] := by
  subst h
  rfl

/-- The letters of a composite are those of the factors, one list after the other. -/
@[simp]
theorem letters_comp {a b c : Deloop C} (f : a ⟶ b) (g : b ⟶ c) :
    letters (f ≫ g) = letters f ++ letters g :=
  rfl

section Linear

variable [Preadditive C]

instance : Preadditive (SignedWord C) where
  homGroup P Q := Equiv.addCommGroup
    { toFun := SignedWord.Hom.hom, invFun := fun f => ⟨f⟩ }
  add_comp P Q R f f' g := SignedWord.hom_ext (Preadditive.add_comp P.obj Q.obj R.obj _ _ _)
  comp_add P Q R f g g' := SignedWord.hom_ext (Preadditive.comp_add P.obj Q.obj R.obj _ _ _)

instance (a b : Deloop C) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (SignedWord C))

instance : (SignedWord.forget C).Additive where

variable {k : Type w} [Semiring k] [Linear k C]

instance : Linear k (SignedWord C) where
  homModule P Q := Equiv.module k
    { toFun := SignedWord.Hom.hom, invFun := fun f => ⟨f⟩ }
  smul_comp P Q R r f g := SignedWord.hom_ext (Linear.smul_comp P.obj Q.obj R.obj r _ _)
  comp_smul P Q R f r g := SignedWord.hom_ext (Linear.comp_smul P.obj Q.obj R.obj _ r _)

instance (a b : Deloop C) : Linear k (a ⟶ b) :=
  inferInstanceAs (Linear k (SignedWord C))

instance : (SignedWord.forget C).Linear k where

end Linear

variable [BraidedCategory C]

variable (C) in
/-- The semistrict monoidal structure of the 2-category of signed words: the tensor product with
the object is the identity and the interchange 2-isomorphism of `f` and `g` is the braiding from
`g` followed by `f` to `f` followed by `g`. -/
noncomputable def semistrict : Bicategory.SemistrictMonoidal (Deloop C) where
  tensorObj _ _ := ⟨⟩
  tensorUnit := ⟨⟩
  tensorLeft _ {_ _} := 𝟭 _
  tensorRight _ {_ _} := 𝟭 _
  tensorLeft_id _ _ := rfl
  tensorLeft_comp := by
    intros
    rfl
  tensorLeft_whiskerLeft := by
    intros
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  tensorLeft_whiskerRight := by
    intros
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  tensorRight_id _ _ := rfl
  tensorRight_comp := by
    intros
    rfl
  tensorRight_whiskerLeft := by
    intros
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  tensorRight_whiskerRight := by
    intros
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  tensorObj_unit_left _ := rfl
  tensorObj_unit_right _ := rfl
  tensorObj_assoc _ _ _ := rfl
  tensorLeft_unit _ _ := HEq.rfl
  tensorRight_unit _ _ := HEq.rfl
  tensorLeft_tensorLeft _ _ _ _ := HEq.rfl
  tensorRight_tensorRight _ _ _ _ := HEq.rfl
  tensorLeft_tensorRight _ _ _ _ := HEq.rfl
  interchange f g := @BraidedCategory.braiding (SignedWord C) _ _ _ g f
  interchange_id_left := by
    intro A X X' g
    refine (braiding_tensorUnit_right (C := SignedWord C) g).trans ?_
    exact eqToHom_trans (C := SignedWord C) (SignedWord.ext (List.append_nil g.letters))
      (SignedWord.ext (List.nil_append g.letters).symm)
  interchange_id_right := by
    intro A A' f X
    refine (braiding_tensorUnit_left (C := SignedWord C) f).trans ?_
    exact eqToHom_trans (C := SignedWord C) (SignedWord.ext (List.nil_append f.letters))
      (SignedWord.ext (List.append_nil f.letters).symm)
  interchange_comp_left := by
    intro A A' A'' X X' f f' g
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact BraidedCategory.braiding_tensor_right_hom (C := SignedWord C) g f f'
  interchange_comp_right := by
    intro A A' X X' X'' f g g'
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact BraidedCategory.braiding_tensor_left_hom (C := SignedWord C) g g' f
  interchange_naturality_left := by
    intro A A' X X' f f' α g
    exact BraidedCategory.braiding_naturality_right (C := SignedWord C) g α
  interchange_naturality_right := by
    intro A A' X X' f g g' β
    exact BraidedCategory.braiding_naturality_left (C := SignedWord C) β f
  interchange_tensorLeft := by
    intros
    rfl
  interchange_tensorRight_tensorLeft := by
    intros
    rfl
  interchange_tensorRight := by
    intros
    rfl

variable {θ : 𝟭 C ≅ 𝟭 C}

variable (θ) in
/-- The adjunction of a word and its dual word given by their pairing. -/
noncomputable def adjunction {a b : Deloop C} (f : a ⟶ b) :
    Bicategory.Adjunction f (SignedWord.dual (C := C) f : b ⟶ a) :=
  let _ : ExactPairing (C := SignedWord C) f (SignedWord.dual f) := SignedWord.pairing θ f
  { unit := @ExactPairing.coevaluation (SignedWord C) _ _ f (SignedWord.dual f) _
    counit := @ExactPairing.evaluation (SignedWord C) _ _ f (SignedWord.dual f) _
    left_triangle := by
      have h := ExactPairing.evaluation_coevaluation (C := SignedWord C) f (SignedWord.dual f)
      simp only [Bicategory.leftZigzag, bicategoricalComp, BicategoricalCoherence.iso,
        Iso.trans_hom, Iso.refl_hom, Bicategory.whiskerRightIso_hom, Category.comp_id,
        Bicategory.id_whiskerRight]
      exact h
    right_triangle := by
      have h := ExactPairing.coevaluation_evaluation (C := SignedWord C) f (SignedWord.dual f)
      simp only [Bicategory.rightZigzag, bicategoricalComp, BicategoricalCoherence.iso,
        Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
        Category.id_comp, Bicategory.id_whiskerRight]
      exact h }

section Comp

/-- The coevaluation of a tensor product of pairings, bracketed as the unit of a composite
adjunction. -/
theorem tensor_coevaluation_eq {D : Type u} [Category.{v} D] [MonoidalCategory D]
    {X₁ X₂ Y₁ Y₂ : D} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = η_ X₁ Y₁ ≫ X₁ ◁ (λ_ Y₁).inv ≫ X₁ ◁ η_ X₂ Y₂ ▷ Y₁ ≫
      X₁ ◁ (α_ X₂ Y₂ Y₁).hom ≫ (α_ X₁ X₂ (Y₂ ⊗ Y₁)).inv := by
  rw [ExactPairing.tensor_coevaluation]
  monoidal

/-- The evaluation of a tensor product of pairings, bracketed as the counit of a composite
adjunction. -/
theorem tensor_evaluation_eq {D : Type u} [Category.{v} D] [MonoidalCategory D]
    {X₁ X₂ Y₁ Y₂ : D} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ (α_ Y₁ X₁ X₂).inv ≫
      Y₂ ◁ ε_ X₁ Y₁ ▷ X₂ ≫ Y₂ ◁ (λ_ X₂).hom ≫ ε_ X₂ Y₂ := by
  rw [ExactPairing.tensor_evaluation]
  monoidal

variable {a b c : Deloop C} (f : a ⟶ b) (g : b ⟶ c)

/-- The unit of the adjunction of a composite is that of the composite adjunction. -/
theorem adjunction_unit_comp :
    (adjunction θ (f ≫ g)).unit ≫
        eqToHom (congrArg ((f ≫ g) ≫ ·) (SignedWord.dual_tensor (C := C) f g)) =
      ((adjunction θ f).comp (adjunction θ g)).unit := by
  simp only [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit, bicategoricalComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.refl_iso, Iso.refl_trans, Bicategory.whiskerLeftIso_hom, Iso.symm_hom,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom, Bicategory.whiskerRightIso_hom,
    Iso.refl_hom, Bicategory.whiskerRight_comp, Bicategory.id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]
  let _ := SignedWord.pairing θ (f : SignedWord C)
  let _ := SignedWord.pairing θ (g : SignedWord C)
  refine Eq.trans ?_ (tensor_coevaluation_eq (D := SignedWord C) (X₁ := f) (X₂ := g)
    (Y₁ := SignedWord.dual f) (Y₂ := SignedWord.dual g))
  change @ExactPairing.coevaluation (SignedWord C) _ _
      ((f : SignedWord C) ⊗ (g : SignedWord C)) _
      (SignedWord.pairing θ ((f : SignedWord C) ⊗ (g : SignedWord C))) ≫ _ = _
  rw [SignedWord.pairing_tensor, Pivotal.castPairing_coevaluation,
    SignedWord.eqToHom_tensorHom_eqToHom]
  refine (Category.assoc (obj := SignedWord C) _ _ _).trans ?_
  exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)

/-- The counit of the adjunction of a composite is that of the composite adjunction. -/
theorem adjunction_counit_comp :
    eqToHom (congrArg (· ≫ (f ≫ g)) (SignedWord.dual_tensor (C := C) f g)).symm ≫
        (adjunction θ (f ≫ g)).counit =
      ((adjunction θ f).comp (adjunction θ g)).counit := by
  simp only [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit,
    bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Iso.refl_hom, Bicategory.whiskerRight_comp,
    Bicategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id, Iso.symm_hom,
    BicategoricalCoherence.left_iso, Iso.trans_refl, Category.assoc]
  let _ := SignedWord.pairing θ (f : SignedWord C)
  let _ := SignedWord.pairing θ (g : SignedWord C)
  refine Eq.trans ?_ (tensor_evaluation_eq (D := SignedWord C) (X₁ := f) (X₂ := g)
    (Y₁ := SignedWord.dual f) (Y₂ := SignedWord.dual g))
  change _ ≫ @ExactPairing.evaluation (SignedWord C) _ _
      ((f : SignedWord C) ⊗ (g : SignedWord C)) _
      (SignedWord.pairing θ ((f : SignedWord C) ⊗ (g : SignedWord C))) = _
  rw [SignedWord.pairing_tensor, Pivotal.castPairing_evaluation,
    SignedWord.eqToHom_tensorHom_eqToHom]
  refine (Category.assoc (obj := SignedWord C) _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) (eqToHom_trans _ _)).trans (Category.id_comp _)

end Comp

/-- The mate under the adjunctions of words and their duals is the mate of the pairings. -/
theorem conjugateEquiv_adjunction {a b : Deloop C} {f g : a ⟶ b} (α : f ⟶ g) :
    Bicategory.conjugateEquiv (adjunction θ g) (adjunction θ f) α =
      @Pivotal.rightMate (SignedWord C) _ _ f (SignedWord.dual f) g (SignedWord.dual g)
        (SignedWord.pairing θ f) (SignedWord.pairing θ g) α := by
  rw [Bicategory.conjugateEquiv_apply']
  rfl

/-- For a twist the mate of the mate of a 2-morphism is the 2-morphism. -/
theorem adjunction_mate_mate (hθ : IsTwist θ) {a b : Deloop C} {f g : a ⟶ b} (α : f ⟶ g) :
    Bicategory.conjugateEquiv (adjunction θ g) (adjunction θ f) α =
      (Bicategory.conjugateEquiv (adjunction θ (SignedWord.dual (C := C) f : b ⟶ a))
          (adjunction θ (SignedWord.dual (C := C) g : b ⟶ a))).symm
        (eqToHom (SignedWord.dual_dual (C := C) f) ≫ α ≫
          eqToHom (SignedWord.dual_dual (C := C) g).symm) := by
  rw [Equiv.eq_symm_apply, conjugateEquiv_adjunction, conjugateEquiv_adjunction,
    SignedWord.pairing_dual hθ, SignedWord.pairing_dual hθ, Pivotal.rightMate_castPairing]
  exact congrArg (fun β => eqToHom _ ≫ β ≫ eqToHom _)
    (@Pivotal.rightMate_rightMate_twistedSwap (SignedWord C) _ _ _ (SignedWord.twist θ) f
      (SignedWord.dual f) g (SignedWord.dual g) (SignedWord.pairing θ f) (SignedWord.pairing θ g)
      α)

variable (hθ : IsTwist θ)

/-- The planar pivotal structure of the 2-category of signed words: the chosen adjoint of a word
is its dual word, with their pairing. -/
noncomputable def planarPivotal : Bicategory.PlanarPivotal (Deloop C) where
  dual {a b} f := (SignedWord.dual (C := C) f : b ⟶ a)
  adj f := adjunction θ f
  dual_id _ := rfl
  dual_comp f g := SignedWord.dual_tensor (C := C) f g
  unit_id _ := Category.comp_id _
  counit_id _ := Category.id_comp _
  unit_comp f g := adjunction_unit_comp f g
  counit_comp f g := adjunction_counit_comp f g
  dual_dual f := SignedWord.dual_dual (C := C) f
  mate_eq α := adjunction_mate_mate hθ α

/-- The monoidal planar pivotal structure of the 2-category of signed words. -/
noncomputable def planar : (semistrict C).PlanarPivotal where
  toPlanarPivotal := planarPivotal hθ
  dual_tensorLeft := by
    intros
    rfl
  dual_tensorRight := by
    intros
    rfl
  unit_tensorLeft := by
    intros
    exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  counit_tensorLeft := by
    intros
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  unit_tensorRight := by
    intros
    exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  counit_tensorRight := by
    intros
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

end Deloop

end DouglasReutter
