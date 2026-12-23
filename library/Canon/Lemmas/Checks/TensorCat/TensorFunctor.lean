/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.Monoidal.CenterTransparent
import Canon.Lemmas.SatakeTheory.Unique.MonoidalOfTensorator
import Canon.TensorCat.Functor
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Tensor functors given by their tensorators

Etingof, Gelaki, Nikshych and Ostrik (*Tensor categories*, Definitions 2.4.1 and 4.2.5) give a
tensor functor between multiring categories as an exact and faithful linear functor `F` with natural
isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)` that are compatible with the associators, such that `F 𝟙` is
isomorphic to `𝟙`; no isomorphism of the units is chosen.  This file states that form and proves
that it agrees with `TensorCat.IsTensorFunctor`: the isomorphism of the units exists and is unique.

## Main definitions

* `Checks.TensorStructure F`: the isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)`.
* `Checks.IsExactFaithfulLinear k F`: the functor `F` is linear, faithful and exact.

## Main results

* `Checks.TensorStructure.bijective_ofMonoidal`: monoidal functors in the two forms.
* `Checks.isTensorFunctor_iff`, `Checks.existsUnique_isTensorFunctor`: tensor functors in the two
  forms.
-/

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal

universe w v₁ v₂ u₁ u₂

namespace Checks

section Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D]

/-- The structure of a monoidal functor on `F`, without a chosen isomorphism of the units: natural
isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)`, compatible with the associators, where `F 𝟙` is isomorphic to
`𝟙`. -/
@[ext]
structure TensorStructure (F : C ⥤ D) where
  /-- The isomorphism `F X ⊗ F Y ≅ F (X ⊗ Y)`. -/
  iso : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)
  natural : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
    (F.map f ⊗ₘ F.map g) ≫ (iso X' Y').hom = (iso X Y).hom ≫ F.map (f ⊗ₘ g)
  assoc : ∀ X Y Z : C,
    (iso X Y).hom ▷ F.obj Z ≫ (iso (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ (iso Y Z).hom ≫ (iso X (Y ⊗ Z)).hom
  unit : Nonempty (F.obj (𝟙_ C) ≅ 𝟙_ D)

namespace TensorStructure

/-- The isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)` of a monoidal functor. -/
def ofMonoidal {F : C ⥤ D} (m : F.Monoidal) : TensorStructure F where
  iso X Y := Functor.Monoidal.μIso F X Y
  natural f g := by simp
  assoc X Y Z := by simp
  unit := ⟨(Functor.Monoidal.εIso F).symm⟩

/-- A morphism from the unit object is determined by its tensor product with an object isomorphic to
the unit object. -/
theorem eq_of_whiskerRight_eq {X Y : D} (u : Y ≅ 𝟙_ D) {f g : 𝟙_ D ⟶ X} (h : f ▷ Y = g ▷ Y) :
    f = g := by
  rw [← whiskerRight_iff, ← cancel_epi (𝟙_ D ◁ u.hom), whisker_exchange, whisker_exchange, h]

/-- A monoidal structure on a functor amounts to its isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)`: the
isomorphism of the units exists and is unique. -/
theorem bijective_ofMonoidal (F : C ⥤ D) :
    Function.Bijective (ofMonoidal : F.Monoidal → TensorStructure F) := by
  refine ⟨fun m₁ m₂ h => ?_, fun J => ?_⟩
  · have hμ (X Y : C) :
        @μ _ _ _ _ _ _ F m₁.toLaxMonoidal X Y = @μ _ _ _ _ _ _ F m₂.toLaxMonoidal X Y :=
      congrArg (fun J : TensorStructure F => (J.iso X Y).hom) h
    refine Functor.Monoidal.eq_of_ε_μ m₁ m₂ ?_ hμ
    refine eq_of_whiskerRight_eq (@Functor.Monoidal.εIso _ _ _ _ _ _ F m₁).symm ?_
    have h₁ := @left_unitality _ _ _ _ _ _ F m₁.toLaxMonoidal (𝟙_ C)
    have h₂ := @left_unitality _ _ _ _ _ _ F m₂.toLaxMonoidal (𝟙_ C)
    rw [h₁, hμ] at h₂
    have : IsIso (@μ _ _ _ _ _ _ F m₂.toLaxMonoidal (𝟙_ C) (𝟙_ C)) :=
      inferInstanceAs (IsIso (@Functor.Monoidal.μIso _ _ _ _ _ _ F m₂ (𝟙_ C) (𝟙_ C)).hom)
    exact (cancel_mono _).1 h₂
  · obtain ⟨u⟩ := J.unit
    obtain ⟨h, hm⟩ := SatakeTheory.exists_coreMonoidal F J.iso J.natural J.assoc u.symm
    refine ⟨h.toMonoidal, ?_⟩
    ext X Y
    exact congrArg (fun m => (m X Y).hom) hm

end TensorStructure

end Monoidal

section Tensor

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D] [MonoidalCategory D]

/-- The functor `F` between `k`-linear abelian categories is linear, faithful and exact: it carries
short exact sequences to short exact sequences. -/
def IsExactFaithfulLinear (F : C ⥤ D) : Prop :=
  ∃ _ : F.Additive, F.Linear k ∧ F.Faithful ∧
    ∀ S : ShortComplex C, S.ShortExact → (S.map F).ShortExact

/-- A monoidal functor between `k`-linear abelian monoidal categories is a tensor functor exactly
when it is linear, faithful and exact. -/
theorem isTensorFunctor_iff (F : C ⥤ D) [F.Monoidal] :
    IsTensorFunctor k F ↔ IsExactFaithfulLinear k F := by
  constructor
  · rintro ⟨ha, hl, hf, h₁, h₂⟩
    have key := (Functor.exact_tfae F).out 0 3
    exact ⟨ha, hl, hf, key.2 ⟨h₁, h₂⟩⟩
  · rintro ⟨ha, hl, hf, h⟩
    have key := (Functor.exact_tfae F).out 0 3
    exact ⟨ha, hl, hf, key.1 h⟩

/-- An exact and faithful linear functor with isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)` as in the source
is a tensor functor in exactly one way. -/
theorem existsUnique_isTensorFunctor {F : C ⥤ D} (h : IsExactFaithfulLinear k F)
    (J : TensorStructure F) :
    ∃! m : F.Monoidal, TensorStructure.ofMonoidal m = J ∧ IsTensorFunctor k F := by
  obtain ⟨m, hm⟩ := (TensorStructure.bijective_ofMonoidal F).2 J
  exact ⟨m, ⟨hm, (isTensorFunctor_iff k F).2 h⟩,
    fun m' h' => (TensorStructure.bijective_ofMonoidal F).1 (h'.1.trans hm.symm)⟩

end Tensor

end Checks
