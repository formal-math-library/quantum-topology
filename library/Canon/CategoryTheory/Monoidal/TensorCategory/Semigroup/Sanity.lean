import Canon.CategoryTheory.Monoidal.TensorCategory.Semigroup

noncomputable section

universe w v u

namespace CategoryTheory

open MonoidalCategory Limits

section Semigroup

/-- Every monoidal category, forgetting its unit, is a semigroup category with Mathlib's tensor
functor and associator.
Catalogue: qt-def-semigroup-category. -/
theorem SemigroupCategory.nonempty_of_monoidalCategory (C : Type u) [Category.{v} C]
    [MonoidalCategory C] : Nonempty (SemigroupCategory C) :=
  ⟨{ tensor := MonoidalCategory.tensor C
     associator := fun X Y Z => α_ X Y Z
     associator_naturality := fun f g h => MonoidalCategory.associator_naturality f g h
     pentagon := fun W X Y Z => by
       have hp := MonoidalCategory.pentagon W X Y Z
       rw [← tensorHom_id, ← id_tensorHom] at hp
       exact hp }⟩

/-- `Vec_ℚ`, the category of `ℚ`-vector spaces with `⊗_ℚ` and its associativity constraint
(forgetting the unit `ℚ` and the unitors), is a semigroup category.
Catalogue: qt-def-semigroup-category. -/
theorem SemigroupCategory.nonempty_moduleCat_rat :
    Nonempty (SemigroupCategory (ModuleCat.{0} ℚ)) :=
  SemigroupCategory.nonempty_of_monoidalCategory _

/-- On the one-object category of an abelian group `G` with tensor product the multiplication of
morphisms, a constant associativity constraint `u` must be `1`: the pentagon is the 3-cocycle
condition `u³ = u²`.
Catalogue: qt-def-semigroup-category. -/
theorem SemigroupCategory.eq_one_of_singleObj {G : Type u} [CommGroup G]
    (S : SemigroupCategory (SingleObj G)) (u : G)
    (hT : ∀ {X X' Y Y' : SingleObj G} (a : X ⟶ X') (b : Y ⟶ Y'),
      (S.tensor.map (Prod.mkHom a b) : G) = (a : G) * (b : G))
    (hα : ∀ X Y Z : SingleObj G, ((S.associator X Y Z).hom : G) = u) : u = 1 := by
  have hp := S.pentagon (Quiver.SingleObj.star G) (Quiver.SingleObj.star G)
    (Quiver.SingleObj.star G) (Quiver.SingleObj.star G)
  simp only [hT, SingleObj.comp_as_mul, SingleObj.id_as_one, hα, mul_one, one_mul] at hp
  simpa using hp

/-- On the one-object category of a group with tensor product the first projection, naturality
says that the associativity constraints are central.
Catalogue: qt-def-semigroup-category. -/
theorem SemigroupCategory.commute_of_singleObj_fst {G : Type u} [Group G]
    (S : SemigroupCategory (SingleObj G))
    (hT : ∀ {X X' Y Y' : SingleObj G} (a : X ⟶ X') (b : Y ⟶ Y'),
      (S.tensor.map (Prod.mkHom a b) : G) = (a : G))
    (X Y Z : SingleObj G) (g : G) : Commute g ((S.associator X Y Z).hom : G) := by
  have h := S.associator_naturality (X := X) (X' := X) (Y := Y) (Y' := Y) (Z := Z) (Z' := Z)
    (g : X ⟶ X) (𝟙 Y) (𝟙 Z)
  simp only [hT, SingleObj.comp_as_mul] at h
  exact h.symm

end Semigroup

section Duals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- `*(i*) = i`: the left dual of the right dual of `X` is isomorphic to `X`.
Catalogue: qt-not-dual-object-index-notation-i-i. -/
theorem MonoidalCategory.leftDualClass_dualClass (c : _root_.Quotient (isIsomorphicSetoid C)) :
    leftDualClass (dualClass c) = c :=
  _root_.Quotient.inductionOn c fun X =>
    _root_.Quotient.sound (s := isIsomorphicSetoid C)
      ⟨leftDualIso (HasLeftDual.exact (self := LeftRigidCategory.leftDual (Xᘁ)))
        (HasRightDual.exact (self := RightRigidCategory.rightDual X))⟩

/-- `(*i)* = i`: the right dual of the left dual of `X` is isomorphic to `X`.
Catalogue: qt-not-dual-object-index-notation-i-i. -/
theorem MonoidalCategory.dualClass_leftDualClass (c : _root_.Quotient (isIsomorphicSetoid C)) :
    dualClass (leftDualClass c) = c :=
  _root_.Quotient.inductionOn c fun X =>
    _root_.Quotient.sound (s := isIsomorphicSetoid C)
      ⟨rightDualIso (HasRightDual.exact (self := RightRigidCategory.rightDual (ᘁX)))
        (HasLeftDual.exact (self := LeftRigidCategory.leftDual X))⟩

end Duals

section LeftDuals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- Degenerate case: `*𝟙 ≅ 𝟙`, so the unit class is fixed by `i ↦ *i`.
Catalogue: qt-not-dual-object-index-notation-i-i. -/
theorem MonoidalCategory.leftDualClass_tensorUnit :
    leftDualClass (⟦𝟙_ C⟧ : _root_.Quotient (isIsomorphicSetoid C)) = ⟦𝟙_ C⟧ :=
  _root_.Quotient.sound (s := isIsomorphicSetoid C)
    ⟨leftDualIso (HasLeftDual.exact (self := LeftRigidCategory.leftDual (𝟙_ C)))
      exactPairingUnit⟩

end LeftDuals

namespace TensorCategorySemigroupSanity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- `tensorRightHomEquiv_whiskerRight_comp_evaluation` for an arbitrary exact pairing. -/
theorem tensorRightHomEquiv_whiskerRight_comp_evaluation' {A Y Y' : C} [ExactPairing Y Y']
    (f : A ⟶ Y') : (tensorRightHomEquiv A Y Y' (𝟙_ C)) (f ▷ Y ≫ ε_ Y Y') = f ≫ (λ_ _).inv :=
  calc
    _ = 𝟙 _ ⊗≫ (A ◁ η_ Y Y' ≫ f ▷ (Y ⊗ Y')) ⊗≫ ε_ Y Y' ▷ Y' := by
      dsimp [tensorRightHomEquiv]; monoidal
    _ = f ⊗≫ (Y' ◁ η_ Y Y' ⊗≫ ε_ Y Y' ▷ Y') := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- `tensorLeftHomEquiv_whiskerLeft_comp_evaluation` for an arbitrary exact pairing. -/
theorem tensorLeftHomEquiv_whiskerLeft_comp_evaluation' {A Y Y' : C} [ExactPairing Y Y']
    (f : A ⟶ Y) : (tensorLeftHomEquiv A Y Y' (𝟙_ C)) (Y' ◁ f ≫ ε_ Y Y') = f ≫ (ρ_ _).inv :=
  calc
    _ = 𝟙 _ ⊗≫ (η_ Y Y' ▷ A ≫ (Y ⊗ Y') ◁ f) ⊗≫ Y ◁ ε_ Y Y' := by
      dsimp [tensorLeftHomEquiv]; monoidal
    _ = f ⊗≫ (η_ Y Y' ▷ Y ⊗≫ Y ◁ ε_ Y Y') := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- Left mates are injective. -/
theorem leftAdjointMate_injective {A B : C} [HasLeftDual A] [HasLeftDual B] {f g : A ⟶ B}
    (h : (ᘁf) = (ᘁg)) : f = g := by
  have hf := leftAdjointMate_comp_evaluation f
  have hg := leftAdjointMate_comp_evaluation g
  have e : f ▷ (ᘁB) ≫ ε_ (ᘁB) B = g ▷ (ᘁB) ≫ ε_ (ᘁB) B := by rw [← hf, ← hg, h]
  have e2 := congrArg (tensorRightHomEquiv A (ᘁB) B (𝟙_ C)) e
  rw [
    CategoryTheory.TensorCategorySemigroupSanity.tensorRightHomEquiv_whiskerRight_comp_evaluation',
    CategoryTheory.TensorCategorySemigroupSanity.tensorRightHomEquiv_whiskerRight_comp_evaluation']
    at e2
  simpa only [cancel_mono] using e2

/-- Right mates are injective. -/
theorem rightAdjointMate_injective {A B : C} [HasRightDual A] [HasRightDual B] {f g : A ⟶ B}
    (h : fᘁ = gᘁ) : f = g := by
  have hf := rightAdjointMate_comp_evaluation f
  have hg := rightAdjointMate_comp_evaluation g
  have e : (Bᘁ) ◁ f ≫ ε_ B (Bᘁ) = (Bᘁ) ◁ g ≫ ε_ B (Bᘁ) := by rw [← hf, ← hg, h]
  have e2 := congrArg (tensorLeftHomEquiv A B (Bᘁ) (𝟙_ C)) e
  rw [CategoryTheory.TensorCategorySemigroupSanity.tensorLeftHomEquiv_whiskerLeft_comp_evaluation',
    CategoryTheory.TensorCategorySemigroupSanity.tensorLeftHomEquiv_whiskerLeft_comp_evaluation']
    at e2
  simpa only [cancel_mono] using e2

/-- The transpose `u ↦ η ≫ u ▷ W` of a morphism out of `ᘁW` is injective. -/
theorem coev_whiskerRight_injective {W Z : C} [HasLeftDual W] {u v : (ᘁW) ⟶ Z}
    (h : η_ (ᘁW) W ≫ u ▷ W = η_ (ᘁW) W ≫ v ▷ W) : u = v := by
  have e := congrArg (tensorRightHomEquiv _ (ᘁW) W Z).symm h
  rw [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight,
    tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight] at e
  simpa only [cancel_epi] using e

/-- The transpose `u ↦ η ≫ W ◁ u` of a morphism out of `Wᘁ` is injective. -/
theorem coev_whiskerLeft_injective {W Z : C} [HasRightDual W] {u v : Wᘁ ⟶ Z}
    (h : η_ W (Wᘁ) ≫ W ◁ u = η_ W (Wᘁ) ≫ W ◁ v) : u = v := by
  have e := congrArg (tensorLeftHomEquiv _ W (Wᘁ) Z).symm h
  rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,
    tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] at e
  simpa only [cancel_epi] using e

/-- The left mate of a monomorphism is an epimorphism. -/
theorem epi_leftAdjointMate {W D : C} [HasLeftDual W] [HasLeftDual D] [RightRigidCategory C]
    (g : W ⟶ D) [Mono g] : Epi (ᘁg) := by
  constructor
  intro Z u v huv
  have key : ∀ w : (ᘁW) ⟶ Z, η_ (ᘁD) D ≫ ((ᘁg) ≫ w) ▷ D = (η_ (ᘁW) W ≫ w ▷ W) ≫ Z ◁ g := by
    intro w
    rw [comp_whiskerRight, coevaluation_comp_leftAdjointMate_assoc, Category.assoc,
      whisker_exchange]
  have := Functor.preservesMonomorphisms_of_adjunction (tensorLeftAdjunction Z Zᘁ)
  have hm : Mono (Z ◁ g) := (tensorLeft Z).map_mono g
  apply CategoryTheory.TensorCategorySemigroupSanity.coev_whiskerRight_injective
  rw [← cancel_mono (Z ◁ g), ← key, ← key, huv]

/-- The right mate of a monomorphism is an epimorphism. -/
theorem epi_rightAdjointMate {W D : C} [HasRightDual W] [HasRightDual D] [LeftRigidCategory C]
    (g : W ⟶ D) [Mono g] : Epi (gᘁ) := by
  constructor
  intro Z u v huv
  have key : ∀ w : Wᘁ ⟶ Z, η_ D (Dᘁ) ≫ D ◁ (gᘁ ≫ w) = (η_ W (Wᘁ) ≫ W ◁ w) ≫ g ▷ Z := by
    intro w
    rw [whiskerLeft_comp, coevaluation_comp_rightAdjointMate_assoc, ← whisker_exchange,
      Category.assoc]
  have := Functor.preservesMonomorphisms_of_adjunction (tensorRightAdjunction (ᘁZ) Z)
  have hm : Mono (g ▷ Z) := (tensorRight Z).map_mono g
  apply CategoryTheory.TensorCategorySemigroupSanity.coev_whiskerLeft_injective
  rw [← cancel_mono (g ▷ Z), ← key, ← key, huv]

variable [Preadditive C] [MonoidalPreadditive C]

/-- The left mate of a zero morphism is zero. -/
theorem leftAdjointMate_zero {A B : C} [HasLeftDual A] [HasLeftDual B] :
    (ᘁ(0 : A ⟶ B)) = 0 := by
  simp only [leftAdjointMate, MonoidalPreadditive.whiskerLeft_zero,
    MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]

/-- The right mate of a zero morphism is zero. -/
theorem rightAdjointMate_zero {A B : C} [HasRightDual A] [HasRightDual B] :
    (0 : A ⟶ B)ᘁ = 0 := by
  simp only [rightAdjointMate, MonoidalPreadditive.whiskerLeft_zero,
    MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]

end TensorCategorySemigroupSanity

section SimpleDuals

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C]

/-- The right dual `Xᘁ` of a simple object of an abelian rigid monoidal category is simple. -/
theorem TensorCategorySemigroupSanity.simple_rightDual (X : C) [Simple X] : Simple Xᘁ := by
  let _ : HasLeftDual Xᘁ := hasLeftDualRightDual
  refine ⟨fun {W} g _ => ⟨fun hg h0 => ?_, fun h0 => ?_⟩⟩
  · apply id_nonzero X
    subst h0
    have h1 : 𝟙 (Xᘁ) = 0 := (IsIso.inv_hom_id (0 : W ⟶ Xᘁ)).symm.trans comp_zero
    have h2 := congrArg (fun f => (ᘁf : (ᘁXᘁ) ⟶ (ᘁXᘁ))) h1
    simp only [leftAdjointMate_id,
      CategoryTheory.TensorCategorySemigroupSanity.leftAdjointMate_zero] at h2
    exact h2
  · have hne : (ᘁg) ≠ 0 := fun h =>
      h0 (CategoryTheory.TensorCategorySemigroupSanity.leftAdjointMate_injective
        (h.trans CategoryTheory.TensorCategorySemigroupSanity.leftAdjointMate_zero.symm))
    have : Epi (ᘁg) := CategoryTheory.TensorCategorySemigroupSanity.epi_leftAdjointMate g
    have : IsIso (ᘁg) := isIso_of_epi_of_nonzero (X := X) hne
    have : Epi g := ⟨fun {Z} u v huv => by
      apply CategoryTheory.TensorCategorySemigroupSanity.leftAdjointMate_injective
      rw [← cancel_mono (ᘁg), ← comp_leftAdjointMate, ← comp_leftAdjointMate, huv]⟩
    exact isIso_of_mono_of_epi g

/-- The left dual `ᘁX` (EGNO's `*X`) of a simple object of an abelian rigid monoidal category is
simple. -/
theorem TensorCategorySemigroupSanity.simple_leftDual (X : C) [Simple X] : Simple (ᘁX) := by
  let _ : HasRightDual (ᘁX) := hasRightDualLeftDual
  refine ⟨fun {W} g _ => ⟨fun hg h0 => ?_, fun h0 => ?_⟩⟩
  · apply id_nonzero X
    subst h0
    have h1 : 𝟙 (ᘁX) = 0 := (IsIso.inv_hom_id (0 : W ⟶ ᘁX)).symm.trans comp_zero
    have h2 := congrArg (fun f => (fᘁ : (ᘁX)ᘁ ⟶ (ᘁX)ᘁ)) h1
    simp only [rightAdjointMate_id,
      CategoryTheory.TensorCategorySemigroupSanity.rightAdjointMate_zero] at h2
    exact h2
  · have hne : gᘁ ≠ 0 := fun h =>
      h0 (CategoryTheory.TensorCategorySemigroupSanity.rightAdjointMate_injective
        (h.trans CategoryTheory.TensorCategorySemigroupSanity.rightAdjointMate_zero.symm))
    have : Epi (gᘁ) := CategoryTheory.TensorCategorySemigroupSanity.epi_rightAdjointMate g
    have : IsIso (gᘁ) := isIso_of_epi_of_nonzero (X := X) hne
    have : Epi g := ⟨fun {Z} u v huv => by
      apply CategoryTheory.TensorCategorySemigroupSanity.rightAdjointMate_injective
      rw [← cancel_mono (gᘁ), ← comp_rightAdjointMate, ← comp_rightAdjointMate, huv]⟩
    exact isIso_of_mono_of_epi g

/-- `i ↦ i*` sends a simple class to a simple class (the right dual of a simple is simple). -/
theorem TensorCategorySemigroupSanity.simple_dualClass_out (i : SimpleClass C) :
    Simple (dualClass i.1).out := by
  have : Simple i.1.out := i.2
  have : Simple (i.1.out)ᘁ := CategoryTheory.TensorCategorySemigroupSanity.simple_rightDual _
  have e : dualClass i.1 = _root_.Quotient.mk (isIsomorphicSetoid C) (i.1.out)ᘁ := by
    conv_lhs => rw [← _root_.Quotient.out_eq i.1]
    rfl
  rw [e]
  exact Simple.of_iso
    (Nonempty.some (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) (i.1.out)ᘁ))

/-- In an abelian rigid monoidal category, in particular in a multitensor category (EGNO §6.1),
`i ↦ *i` sends the class of a simple object to the class of a simple object: the left dual of a
simple object is simple, so `leftDualClass` restricts to the simple classes `I`.
Catalogue: qt-not-dual-object-index-notation-i-i. -/
theorem MonoidalCategory.simple_leftDualClass_out (i : SimpleClass C) :
    Simple (leftDualClass i.1).out := by
  have : Simple i.1.out := i.2
  have : Simple (ᘁ(i.1.out)) := CategoryTheory.TensorCategorySemigroupSanity.simple_leftDual _
  have e : leftDualClass i.1 = _root_.Quotient.mk (isIsomorphicSetoid C) (ᘁ(i.1.out)) := by
    conv_lhs => rw [← _root_.Quotient.out_eq i.1]
    rfl
  rw [e]
  exact Simple.of_iso
    (Nonempty.some (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) (ᘁ(i.1.out))))

/-- On the simple classes `I`, `i ↦ *i` and `i ↦ i*` are maps `I → I` and mutually inverse
bijections: `*(i*) = i` and `(*i)* = i` restricted to `SimpleClass C`.
Catalogue: qt-not-dual-object-index-notation-i-i. -/
theorem MonoidalCategory.exists_simpleClass_leftDualClass_dualClass_inverse :
    ∃ f g : SimpleClass C → SimpleClass C, (∀ i, (f i).1 = leftDualClass i.1) ∧
      (∀ i, (g i).1 = dualClass i.1) ∧ (∀ i, f (g i) = i) ∧ ∀ i, g (f i) = i :=
  ⟨fun i => ⟨leftDualClass i.1, MonoidalCategory.simple_leftDualClass_out i⟩,
    fun i => ⟨dualClass i.1, CategoryTheory.TensorCategorySemigroupSanity.simple_dualClass_out i⟩,
    fun _ => rfl, fun _ => rfl,
    fun i => Subtype.ext (MonoidalCategory.leftDualClass_dualClass i.1),
    fun i => Subtype.ext (MonoidalCategory.dualClass_leftDualClass i.1)⟩

end SimpleDuals

section ZeroClass

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [MonoidalCategory C]
  [MonoidalPreadditive C] [LeftRigidCategory C]

open ZeroObject in
/-- Edge of the printed domain: the zero object is not simple, but `leftDualClass` is defined on
every class and fixes the class of `0`, since `*0 ≅ 0`.
Catalogue: qt-not-dual-object-index-notation-i-i. -/
theorem MonoidalCategory.leftDualClass_zero :
    leftDualClass (_root_.Quotient.mk (isIsomorphicSetoid C) (0 : C)) =
      _root_.Quotient.mk (isIsomorphicSetoid C) (0 : C) := by
  have h : IsZero (ᘁ(0 : C)) := by
    rw [IsZero.iff_id_eq_zero, ← leftAdjointMate_id,
      (isZero_zero C).eq_of_src (𝟙 (0 : C)) 0]
    exact CategoryTheory.TensorCategorySemigroupSanity.leftAdjointMate_zero
  exact _root_.Quotient.sound (s := isIsomorphicSetoid C) ⟨h.iso (isZero_zero C)⟩

end ZeroClass

section LeftExact

variable (k : Type w) [Field k] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]

/-- The identity functor lies in `End_l(M)`, and `End_l(M)` is closed under composition.
Catalogue: qt-con-category-of-left-exact-endofunctors. -/
theorem linearLeftExactFunctor_id_comp :
    linearLeftExactFunctor k M M (𝟭 M) ∧ ∀ F G : M ⥤ M, linearLeftExactFunctor k M M F →
      linearLeftExactFunctor k M M G → linearLeftExactFunctor k M M (F ⋙ G) := by
  refine ⟨⟨inferInstance, inferInstance⟩, fun F G hF hG => ?_⟩
  obtain ⟨_, _⟩ := hF
  obtain ⟨_, _⟩ := hG
  exact ⟨comp_preservesFiniteLimits F G, inferInstance⟩

/-- A `k`-linear endofunctor with a left adjoint lies in `End_l(M)`: right adjoints are left
exact (and need not be right exact).
Catalogue: qt-con-category-of-left-exact-endofunctors. -/
theorem linearLeftExactFunctor_of_isRightAdjoint (G : M ⥤ M) [G.IsRightAdjoint] [G.Linear k] :
    linearLeftExactFunctor k M M G :=
  ⟨inferInstance, inferInstance⟩

end LeftExact

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

/-- `h(Y)` at the unit object is the quantum dimension: `h(Y)_𝟙 = dim Y`.
Catalogue: qt-con-trace-homomorphism-k0-c-end-id-c. -/
theorem RibbonCategory.monodromyPartialTrace_app_tensorUnit (Y : C) :
    (RibbonCategory.monodromyPartialTrace Y).app (𝟙_ C) = RibbonCategory.dim Y := by
  have hm : ((β_ (𝟙_ C) Y).hom ≫ (β_ Y (𝟙_ C)).hom) = 𝟙 _ := by
    simp only [braiding_tensorUnit_left, braiding_tensorUnit_right,
        Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  simp only [RibbonCategory.monodromyPartialTrace, RibbonCategory.dim, hm]
  monoidal

/-- If `X` and `Y` have trivial monodromy, `h(Y)_X` is `dim Y` acting on `X`:
`h(Y)_X = ρ_X ∘ (id_X ⊗ dim Y) ∘ ρ_X⁻¹`.
Catalogue: qt-con-trace-homomorphism-k0-c-end-id-c. -/
theorem RibbonCategory.monodromyPartialTrace_app_of_monodromy_eq_id {X Y : C}
    (h : ((β_ X Y).hom ≫ (β_ Y X).hom) = 𝟙 _) :
    (RibbonCategory.monodromyPartialTrace Y).app X =
      (ρ_ X).inv ≫ X ◁ RibbonCategory.dim Y ≫ (ρ_ X).hom := by
  simp only [RibbonCategory.monodromyPartialTrace, RibbonCategory.dim, h]
  monoidal

end Ribbon

section LinearRibbon

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

/-- In a `k`-linear ribbon category, a scalar monodromy `c_{Y,X} ∘ c_{X,Y} = r · id` scales
`h(Y)_X` by `r`: `h(Y)_X = r · (ρ_X ∘ (id_X ⊗ dim Y) ∘ ρ_X⁻¹)`.
Catalogue: qt-con-trace-homomorphism-k0-c-end-id-c. -/
theorem RibbonCategory.monodromyPartialTrace_app_of_monodromy_eq_smul {X Y : C} (r : k)
    (h : ((β_ X Y).hom ≫ (β_ Y X).hom) = r • 𝟙 _) :
    (RibbonCategory.monodromyPartialTrace Y).app X =
      r • ((ρ_ X).inv ≫ X ◁ RibbonCategory.dim Y ≫ (ρ_ X).hom) := by
  simp only [RibbonCategory.monodromyPartialTrace, RibbonCategory.dim, h,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, id_whiskerRight]
  congr 1
  monoidal

end LinearRibbon

section Defect

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

open Classical in
/-- A projective object has projectivity defect `0` (one half of `p(X) = 0 ↔ X
projective`): every summand of a projective object is projective.
Catalogue: qt-def-projectivity-defect. -/
theorem MonoidalCategory.projectivityDefect_eq_zero_of_projective (X : C) [Projective X] :
    projectivityDefect X = 0 := by
  unfold projectivityDefect
  split_ifs with h
  · refine Finset.sum_eq_zero fun j hj => absurd ?_ (Finset.mem_filter.1 hj).2
    obtain ⟨e⟩ := h.choose_spec.choose_spec.2
    exact Retract.projective ⟨biproduct.ι _ j ≫ e.inv, e.hom ≫ biproduct.π _ j, by simp only
        [Category.assoc, Iso.inv_hom_id_assoc, bicone_ι_π_self]⟩
  · rfl

/-- The projectivity defect is non-negative.
Catalogue: qt-def-projectivity-defect. -/
theorem MonoidalCategory.projectivityDefect_nonneg (X : C) : 0 ≤ projectivityDefect X := by
  unfold projectivityDefect
  split_ifs
  · refine Finset.sum_nonneg fun j _ => finsum_nonneg fun l => mul_nonneg (Nat.cast_nonneg _) ?_
    unfold frobeniusPerronDimSimple Matrix.perronRoot
    exact Real.sSup_nonneg fun _ hr => hr.1
  · exact le_rfl

end Defect

section EquivalenceNotation

universe v₂ u₂

/-- Agreement of Mathlib's `CategoryTheory.Equivalence` (`C ≌ D`) with Müger's `C ≃ D`: there is
an equivalence exactly when there are functors `F : C → D`, `G : D → C` with natural
isomorphisms `G ∘ F ≅ id_C` and `F ∘ G ≅ id_D` (Mathlib's extra triangle law is no restriction:
any such data is adjointified by `Equivalence.mk`).
Catalogue: qt-not-notation-for-structured-isomorphism-equivalence-of-categorie. -/
theorem nonempty_equivalence_iff_exists_inverse_functors (C : Type u) [Category.{v} C]
    (D : Type u₂) [Category.{v₂} D] :
    Nonempty (Equivalence C D) ↔
      ∃ (F : C ⥤ D) (G : D ⥤ C), Nonempty (F ⋙ G ≅ 𝟭 C) ∧ Nonempty (G ⋙ F ≅ 𝟭 D) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.functor, e.inverse, ⟨e.unitIso.symm⟩, ⟨e.counitIso⟩⟩
  · rintro ⟨F, G, ⟨η⟩, ⟨ε⟩⟩
    exact ⟨Equivalence.mk F G η.symm ε⟩

end EquivalenceNotation

end CategoryTheory
