import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite-dimensional morphism spaces under a linear Morita context

Let `J : b ⟶ a` and `J' : a ⟶ b` be 1-morphisms of a bicategory, `η : 1 ⟶ J J'` and `ε : J J' ⟶ 1`
2-morphisms at `b` whose composite is invertible, as in a Morita context. Then whiskering by `J`
on the right and by `J'` on the left is faithful at `b`. If the bicategory is linear over a field
and the endomorphism category of `a` has finite-dimensional morphism spaces, then so has that of
`b`.

This needs the linearity: an endomorphism category with another linear structure, along a field
endomorphism of infinite degree, is the same category and the same bicategory.

## Main results

* `ComplementaryLemmas.Morita.whiskerRight_injective`, `ComplementaryLemmas.Morita.whiskerLeft_injective`
* `ComplementaryLemmas.Morita.finiteDimensional_hom`
* `ComplementaryLemmas.Morita.finiteDimensional_hom_of_sum_retract`: finite-dimensional morphism spaces
  pass to the completion by direct sums and retracts, and back to full subcategories.
-/

open CategoryTheory Bicategory

namespace ComplementaryLemmas.Morita

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- Whiskering on the right by `J : b ⟶ a` is faithful when the identity of `b` is, up to an
automorphism, a retract of `J J'` for some `J'`. -/
theorem whiskerRight_injective {J : b ⟶ a} {J' : a ⟶ b} (η : 𝟙 b ⟶ J ≫ J') (ε : J ≫ J' ⟶ 𝟙 b)
    [IsIso (η ≫ ε)] (Y Y' : c ⟶ b) :
    Function.Injective fun f : Y ⟶ Y' => f ▷ J := by
  intro f g h
  have key (f : Y ⟶ Y') : Y ◁ η ≫ ((α_ Y J J').inv ≫ f ▷ J ▷ J' ≫ (α_ Y' J J').hom) ≫ Y' ◁ ε =
      ((ρ_ Y).hom ≫ f ≫ (ρ_ Y').inv) ≫ Y' ◁ (η ≫ ε) := by
    rw [← whiskerRight_comp, whisker_exchange_assoc, whiskerRight_id,
      Bicategory.whiskerLeft_comp]
  have h' := (key f).symm.trans ((congrArg (fun x : Y ≫ J ⟶ Y' ≫ J =>
    Y ◁ η ≫ ((α_ Y J J').inv ≫ x ▷ J' ≫ (α_ Y' J J').hom) ≫ Y' ◁ ε) h).trans (key g))
  simpa using (cancel_mono _).1 h'

/-- Whiskering on the left by `J' : a ⟶ b` is faithful when the identity of `b` is, up to an
automorphism, a retract of `J J'` for some `J`. -/
theorem whiskerLeft_injective {J : b ⟶ a} {J' : a ⟶ b} (η : 𝟙 b ⟶ J ≫ J') (ε : J ≫ J' ⟶ 𝟙 b)
    [IsIso (η ≫ ε)] (Y Y' : b ⟶ c) :
    Function.Injective fun f : Y ⟶ Y' => J' ◁ f := by
  intro f g h
  have key (f : Y ⟶ Y') : η ▷ Y ≫ ((α_ J J' Y).hom ≫ J ◁ J' ◁ f ≫ (α_ J J' Y').inv) ≫ ε ▷ Y' =
      ((λ_ Y).hom ≫ f ≫ (λ_ Y').inv) ≫ (η ≫ ε) ▷ Y' := by
    rw [← comp_whiskerLeft, ← whisker_exchange_assoc, id_whiskerLeft,
      Bicategory.comp_whiskerRight]
  have h' := (key f).symm.trans ((congrArg (fun x : J' ≫ Y ⟶ J' ≫ Y' =>
    η ▷ Y ≫ ((α_ J J' Y).hom ≫ J ◁ x ≫ (α_ J J' Y').inv) ≫ ε ▷ Y') h).trans (key g))
  simpa using (cancel_mono _).1 h'

variable (k : Type*) [Field k] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  [BicategoryLinear k B]

/-- In a linear bicategory with a Morita context between `a` and `b`, the endomorphism category of
`b` has finite-dimensional morphism spaces if that of `a` has. -/
theorem finiteDimensional_hom {J : b ⟶ a} {J' : a ⟶ b} (η : 𝟙 b ⟶ J ≫ J') (ε : J ≫ J' ⟶ 𝟙 b)
    [IsIso (η ≫ ε)] (h : ∀ X X' : a ⟶ a, FiniteDimensional k (X ⟶ X')) (Y Y' : b ⟶ b) :
    FiniteDimensional k (Y ⟶ Y') :=
  let φ : (Y ⟶ Y') →ₗ[k] (J' ≫ Y ≫ J ⟶ J' ≫ Y' ≫ J) :=
    { toFun f := J' ◁ (f ▷ J)
      map_add' f g := by
        rw [BicategoryLinear.add_whiskerRight k, BicategoryLinear.whiskerLeft_add k]
      map_smul' r f := by
        rw [BicategoryLinear.smul_whiskerRight, BicategoryLinear.whiskerLeft_smul,
          RingHom.id_apply] }
  have := h (J' ≫ Y ≫ J) (J' ≫ Y' ≫ J)
  FiniteDimensional.of_injective φ fun f g hfg =>
    whiskerRight_injective η ε Y Y' (whiskerLeft_injective η ε (Y ≫ J) (Y' ≫ J) hfg)

variable {C : Type*} [Category* C] [Preadditive C] [Linear k C] {D : Type*} [Category* D]
  [Preadditive D] [Linear k D] (F : C ⥤ D) [F.Additive] [F.Linear k]

/-- Finite-dimensional morphism spaces pass along a full linear functor to a category in which every
object is a retract of a finite direct sum of objects in the image. The retract is written by its
components `p i` and `q i`, so that the direct sum itself need not exist. -/
theorem finiteDimensional_hom_of_sum_retract [F.Full]
    (hC : ∀ X X' : C, FiniteDimensional k (X ⟶ X'))
    (hF : ∀ Y : D, ∃ (n : ℕ) (X : Fin n → C) (p : ∀ i, Y ⟶ F.obj (X i))
      (q : ∀ i, F.obj (X i) ⟶ Y), ∑ i, p i ≫ q i = 𝟙 Y) (Y Y' : D) :
    FiniteDimensional k (Y ⟶ Y') := by
  obtain ⟨n, X, p, q, h⟩ := hF Y
  obtain ⟨n', X', p', q', h'⟩ := hF Y'
  have (i : Fin n) (j : Fin n') : FiniteDimensional k (F.obj (X i) ⟶ F.obj (X' j)) :=
    Module.Finite.of_surjective (F.mapLinearMap k) F.map_surjective
  let φ : (Y ⟶ Y') →ₗ[k] ∀ (i : Fin n) (j : Fin n'), F.obj (X i) ⟶ F.obj (X' j) :=
    { toFun f i j := q i ≫ f ≫ p' j
      map_add' f g := by ext; simp
      map_smul' r f := by ext; simp }
  refine FiniteDimensional.of_injective φ fun f g hfg => ?_
  have key (f : Y ⟶ Y') : f = ∑ i, ∑ j, p i ≫ φ f i j ≫ q' j := by
    conv_lhs => rw [← Category.id_comp f, ← Category.comp_id f, ← h, ← h']
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, φ, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [Finset.sum_comm]
  rw [key f, key g, hfg]

/-- Finite-dimensional morphism spaces pass back along a faithful linear functor. -/
theorem finiteDimensional_hom_of_faithful [F.Faithful]
    (hD : ∀ Y Y' : D, FiniteDimensional k (Y ⟶ Y')) (X X' : C) : FiniteDimensional k (X ⟶ X') :=
  have := hD (F.obj X) (F.obj X')
  FiniteDimensional.of_injective (F.mapLinearMap k) F.map_injective

end ComplementaryLemmas.Morita
