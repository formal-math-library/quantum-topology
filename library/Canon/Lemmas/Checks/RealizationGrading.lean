/-
The grading of a braided category by the characters of a group realised in it.
-/
import Canon.ModifiedTrace
import Canon.RelativeModular.Grading
import Mathlib.Algebra.Group.AddChar

/-!
# The grading by the characters of a realised group

Let `C` be a braided category with duals, linear over a field `k`, and `σ t`, `t : Z`, a family of
objects with `σ 0 ≅ 𝟙` and `σ s ⊗ σ t ≅ σ (s + t)`: a realisation of the abelian group `Z` in `C`.
An object `V` is homogeneous of degree `g`, for a character `g` of `Z`, when the double braiding of
`V` with `σ t` is multiplication by `g t`, for every `t`.  Costantino, Geer and Patureau-Mirand
(Remark 4.3 of their paper) say that these classes of objects are a grading and that every simple
object belongs to one of them.  Both are proved here, with their Lemma 4.1 on the way.

## Main results

* `Checks.RealizationGrading.whiskerRight_bijective`: tensoring with `σ t` is a bijection on
  morphisms.
* `Checks.RealizationGrading.isGrading`: the characters of `Z` grade the category.
* `Checks.RealizationGrading.existsUnique_degree`: a simple object has exactly one degree.
-/

universe w₂ w v u

namespace Checks.RealizationGrading

open CategoryTheory MonoidalCategory

section Braiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding is natural in its first factor. -/
theorem doubleBraiding_naturality_left {V W : C} (f : V ⟶ W) (X : C) :
    ((β_ V X).hom ≫ (β_ X V).hom) ≫ f ▷ X = f ▷ X ≫ (β_ W X).hom ≫ (β_ X W).hom := by
  simp

/-- The double braiding is natural in its second factor. -/
theorem doubleBraiding_naturality_right (V : C) {X Y : C} (f : X ⟶ Y) :
    ((β_ V X).hom ≫ (β_ X V).hom) ≫ V ◁ f = V ◁ f ≫ (β_ V Y).hom ≫ (β_ Y V).hom := by
  simp

/-- The double braiding of a tensor product with an object. -/
theorem doubleBraiding_tensor_left (V W X : C) :
    (β_ (V ⊗ W) X).hom ≫ (β_ X (V ⊗ W)).hom =
      (α_ V W X).hom ≫ V ◁ (β_ W X).hom ≫ (α_ V X W).inv ≫
        ((β_ V X).hom ≫ (β_ X V).hom) ▷ W ≫
          (α_ V X W).hom ≫ V ◁ (β_ X W).hom ≫ (α_ V W X).inv := by
  simp [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]

/-- The double braiding of an object with a tensor product. -/
theorem doubleBraiding_tensor_right (V X Y : C) :
    (β_ V (X ⊗ Y)).hom ≫ (β_ (X ⊗ Y) V).hom =
      (α_ V X Y).inv ≫ (β_ V X).hom ▷ Y ≫ (α_ X V Y).hom ≫
        X ◁ ((β_ V Y).hom ≫ (β_ Y V).hom) ≫
          (α_ X V Y).inv ≫ (β_ X V).hom ▷ Y ≫ (α_ V X Y).hom := by
  simp [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]

end Braiding

section Realization

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Z : Type w₂} [AddCommGroup Z]
  {σ : Z → C}

/-- Tensoring with an object `σ t` of a realisation is an equivalence. -/
theorem isEquivalence_tensorRight (h₀ : Nonempty (σ 0 ≅ 𝟙_ C))
    (hσ : ∀ s t, Nonempty (σ s ⊗ σ t ≅ σ (s + t))) (t : Z) :
    (tensorRight (σ t)).IsEquivalence := by
  obtain ⟨e₀⟩ := h₀
  have e : ∀ s t : Z, s + t = 0 → Nonempty (σ s ⊗ σ t ≅ 𝟙_ C) := fun s t h =>
    (hσ s t).map fun i => i ≪≫ eqToIso (congrArg σ h) ≪≫ e₀
  obtain ⟨e₁⟩ := e t (-t) (add_neg_cancel t)
  obtain ⟨e₂⟩ := e (-t) t (neg_add_cancel t)
  exact (CategoryTheory.Equivalence.mk (tensorRight (σ t)) (tensorRight (σ (-t)))
    ((rightUnitorNatIso C).symm ≪≫ (tensoringRight C).mapIso e₁.symm ≪≫ tensorRightTensor _ _)
    ((tensorRightTensor _ _).symm ≪≫ (tensoringRight C).mapIso e₂ ≪≫
      rightUnitorNatIso C)).isEquivalence_functor

/-- **Tensoring with an object of a realisation** is a bijection on morphisms. -/
theorem whiskerRight_bijective (h₀ : Nonempty (σ 0 ≅ 𝟙_ C))
    (hσ : ∀ s t, Nonempty (σ s ⊗ σ t ≅ σ (s + t))) (t : Z) (V W : C) :
    Function.Bijective fun f : V ⟶ W => f ▷ σ t := by
  have := isEquivalence_tensorRight h₀ hσ t
  exact (Functor.FullyFaithful.ofFullyFaithful (tensorRight (σ t))).map_bijective V W

end Realization

section Grading

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- The scalars of the double braiding with a fixed object multiply under tensor products. -/
theorem doubleBraiding_tensor_left_smul {V W X : C} {a b : k}
    (hV : (β_ V X).hom ≫ (β_ X V).hom = a • 𝟙 (V ⊗ X))
    (hW : (β_ W X).hom ≫ (β_ X W).hom = b • 𝟙 (W ⊗ X)) :
    (β_ (V ⊗ W) X).hom ≫ (β_ X (V ⊗ W)).hom = (a * b) • 𝟙 ((V ⊗ W) ⊗ X) := by
  have h : V ◁ (β_ W X).hom ≫ V ◁ (β_ X W).hom = b • 𝟙 (V ⊗ W ⊗ X) := by
    rw [← MonoidalCategory.whiskerLeft_comp, hW, MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.whiskerLeft_id]
  rw [doubleBraiding_tensor_left, hV]
  simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Iso.inv_hom_id_assoc, reassoc_of% h, Iso.hom_inv_id,
    smul_smul]

/-- The scalars of the double braiding of a fixed object multiply under tensor products. -/
theorem doubleBraiding_tensor_right_smul {V X Y : C} {a b : k}
    (hX : (β_ V X).hom ≫ (β_ X V).hom = a • 𝟙 (V ⊗ X))
    (hY : (β_ V Y).hom ≫ (β_ Y V).hom = b • 𝟙 (V ⊗ Y)) :
    (β_ V (X ⊗ Y)).hom ≫ (β_ (X ⊗ Y) V).hom = (a * b) • 𝟙 (V ⊗ X ⊗ Y) := by
  have h : (β_ V X).hom ▷ Y ≫ (β_ X V).hom ▷ Y = a • 𝟙 ((V ⊗ X) ⊗ Y) := by
    rw [← comp_whiskerRight, hX, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
  rw [doubleBraiding_tensor_right, hY]
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Iso.hom_inv_id_assoc, reassoc_of% h, Iso.inv_hom_id,
    smul_smul, mul_comm]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The scalar of the double braiding with an object depends on its isomorphism class only. -/
theorem doubleBraiding_smul_of_iso {V X Y : C} {a : k} (e : X ≅ Y)
    (h : (β_ V X).hom ≫ (β_ X V).hom = a • 𝟙 (V ⊗ X)) :
    (β_ V Y).hom ≫ (β_ Y V).hom = a • 𝟙 (V ⊗ Y) := by
  have h₁ := doubleBraiding_naturality_right V e.hom
  rw [h, Linear.smul_comp, Category.id_comp] at h₁
  rw [← cancel_epi (V ◁ e.hom), ← h₁, Linear.comp_smul, Category.comp_id]

/-- The scalar of the double braiding of a dual with a fixed object is the inverse one. -/
theorem doubleBraiding_rightDual_smul {V X : C} [HasRightDual V] {a b : k} (hab : a * b = 1)
    (hV : (β_ V X).hom ≫ (β_ X V).hom = a • 𝟙 (V ⊗ X)) :
    (β_ Vᘁ X).hom ≫ (β_ X Vᘁ).hom = b • 𝟙 (Vᘁ ⊗ X) := by
  have h : a • ((β_ Vᘁ X).hom ≫ (β_ X Vᘁ).hom) = 𝟙 (Vᘁ ⊗ X) := by
    apply (tensorLeftHomEquiv X V Vᘁ (Vᘁ ⊗ X)).injective
    have h₁ := doubleBraiding_naturality_left (η_ V Vᘁ) X =≫ (α_ V Vᘁ X).hom
    rw [doubleBraiding_tensor_left, hV] at h₁
    simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id, braiding_tensorUnit_left, braiding_tensorUnit_right] at h₁
    simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk, MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.whiskerLeft_comp, Linear.comp_smul, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
    rw [← Linear.comp_smul, ← h₁, Iso.hom_inv_id_assoc]
  rw [← h, smul_smul, mul_comm b a, hab, one_smul]

variable [RightRigidCategory C] {Z : Type w₂} [AddCommGroup Z] {σ : Z → C}

/-- **The grading by the characters of a realised group.** The objects whose double braiding with
`σ t` is multiplication by `g t`, for all `t`, are the objects of degree `g` of a grading. -/
theorem isGrading (h₀ : Nonempty (σ 0 ≅ 𝟙_ C)) (hσ : ∀ s t, Nonempty (σ s ⊗ σ t ≅ σ (s + t))) :
    RelativeModular.IsGrading fun (g : AddChar Z k) (V : C) =>
      ∀ t, (β_ V (σ t)).hom ≫ (β_ (σ t) V).hom = g t • 𝟙 (V ⊗ σ t) where
  tensor_mem hV hW t := doubleBraiding_tensor_left_smul (hV t) (hW t)
  rightDual_mem {g V} hV t :=
    doubleBraiding_rightDual_smul (by rw [AddChar.neg_apply, ← g.map_add_eq_mul,
      add_neg_cancel, g.map_zero_eq_one]) (hV t)
  eq_zero_of_ne {g h V W} hV hW hne f := by
    obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 hne
    have h₁ := doubleBraiding_naturality_left f (σ t)
    rw [hV t, hW t, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
      ← sub_eq_zero, ← sub_smul] at h₁
    refine (whiskerRight_bijective h₀ hσ t V W).injective ?_
    simpa [sub_ne_zero.2 ht] using h₁

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] in
/-- The objects `σ s` have degree `0` when their double braidings with one another are trivial. -/
theorem realization_degree (hσ : ∀ s t, (β_ (σ s) (σ t)).hom ≫ (β_ (σ t) (σ s)).hom = 𝟙 _)
    (s t : Z) :
    (β_ (σ s) (σ t)).hom ≫ (β_ (σ t) (σ s)).hom = (0 : AddChar Z k) t • 𝟙 (σ s ⊗ σ t) := by
  rw [hσ, AddChar.zero_apply, one_smul]

omit [RightRigidCategory C] in
/-- **A simple object has exactly one degree.** -/
theorem existsUnique_degree (h₀ : Nonempty (σ 0 ≅ 𝟙_ C))
    (hσ : ∀ s t, Nonempty (σ s ⊗ σ t ≅ σ (s + t))) {V : C} (hV : ModifiedTrace.IsSimple k V) :
    ∃! g : AddChar Z k, ∀ t, (β_ V (σ t)).hom ≫ (β_ (σ t) V).hom = g t • 𝟙 (V ⊗ σ t) := by
  have inj : ∀ (t : Z) {a b : k}, a • 𝟙 (V ⊗ σ t) = b • 𝟙 (V ⊗ σ t) → a = b := by
    intro t a b h
    refine hV.injective ((whiskerRight_bijective h₀ hσ t V V).injective ?_)
    simpa [MonoidalLinear.smul_whiskerRight] using h
  have ex : ∀ t, ∃ a : k, (β_ V (σ t)).hom ≫ (β_ (σ t) V).hom = a • 𝟙 (V ⊗ σ t) := by
    intro t
    obtain ⟨f, hf⟩ := (whiskerRight_bijective h₀ hσ t V V).surjective
      ((β_ V (σ t)).hom ≫ (β_ (σ t) V).hom)
    obtain ⟨a, rfl⟩ := hV.surjective f
    exact ⟨a, by simpa [MonoidalLinear.smul_whiskerRight] using hf.symm⟩
  choose a ha using ex
  obtain ⟨e₀⟩ := h₀
  refine ⟨⟨a, inj 0 ((ha 0).symm.trans (doubleBraiding_smul_of_iso e₀.symm (by simp))),
    fun s t => ?_⟩, ha, fun g hg => ?_⟩
  · obtain ⟨e⟩ := hσ s t
    exact inj (s + t) ((ha _).symm.trans
      (doubleBraiding_smul_of_iso e (doubleBraiding_tensor_right_smul (ha s) (ha t))))
  · exact DFunLike.ext _ _ fun t => inj t ((hg t).symm.trans (ha t))

end Grading

end Checks.RealizationGrading
