/-
Fullness of a monoidal functor on the words in an object and its dual.
-/
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.Tangle.Ribbon.SignedCount
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Fullness on words from fullness on powers

Bending a strand identifies the morphisms from `A' ⊗ X` to `Z` with those from `X` to `A ⊗ Z`,
compatibly with a monoidal functor.  So if a monoidal functor on a braided category hits every
morphism between the images of the powers of an object, it hits every morphism between the images
of the words in the object and its dual.

* `CategoryTheory.Functor.surjective_map_of_iso`: invariance under isomorphisms.
* `CategoryTheory.Functor.surjective_map_of_retract`: invariance under retracts in the image.
* `CategoryTheory.Functor.Monoidal.surjective_map_tensor_iff`: bending.
* `CategoryTheory.Functor.Monoidal.surjective_map_of_signedCount`,
  `CategoryTheory.Functor.Monoidal.surjective_map_of_tensorPow`: the criterion.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Functor

variable {C : Type*} [Category C] {D : Type*} [Category D] (F : C ⥤ D)

/-- If every morphism between the images of two objects is an image, so is every one between
the images of retracts of these objects up to the functor. -/
theorem surjective_map_of_retract {A B A' B' : C} (i : A' ⟶ A) (r : A ⟶ A') (i' : B' ⟶ B)
    (r' : B ⟶ B') (hi : F.map i ≫ F.map r = 𝟙 _) (hi' : F.map i' ≫ F.map r' = 𝟙 _)
    (h : Function.Surjective (F.map : (A ⟶ B) → _)) :
    Function.Surjective (F.map : (A' ⟶ B') → _) := by
  intro f
  obtain ⟨g, hg⟩ := h (F.map r ≫ f ≫ F.map i')
  refine ⟨i ≫ g ≫ r', ?_⟩
  rw [F.map_comp, F.map_comp, hg]
  simp only [Category.assoc, hi', Category.comp_id]
  rw [← Category.assoc, hi, Category.id_comp]

/-- Fullness between two objects passes to isomorphic ones. -/
theorem surjective_map_of_iso {A B A' B' : C} (a : A ≅ A') (b : B ≅ B')
    (h : Function.Surjective (F.map : (A ⟶ B) → _)) :
    Function.Surjective (F.map : (A' ⟶ B') → _) :=
  F.surjective_map_of_retract a.inv a.hom b.inv b.hom (by rw [← F.map_comp]; simp)
    (by rw [← F.map_comp]; simp) h

namespace Monoidal

open LaxMonoidal OplaxMonoidal

variable [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal]

/-- A monoidal functor hits every morphism from `A' ⊗ X` to `Z` exactly when it hits every one
from `X` to `A ⊗ Z`, where `A'` is paired with `A`. -/
theorem surjective_map_tensor_iff (A A' X Z : C) [ExactPairing A A'] :
    Function.Surjective (F.map : (A' ⊗ X ⟶ Z) → _) ↔
      Function.Surjective (F.map : (X ⟶ A ⊗ Z) → _) := by
  let e := tensorLeftHomEquiv X A A' Z
  let := mapExactPairing F A A'
  let e' : (F.obj (A' ⊗ X) ⟶ F.obj Z) ≃ (F.obj X ⟶ F.obj (A ⊗ Z)) :=
    ((μIso F A' X).symm.homCongr (Iso.refl _)).trans
      ((tensorLeftHomEquiv (F.obj X) (F.obj A) (F.obj A') (F.obj Z)).trans
        ((Iso.refl _).homCongr (μIso F A Z)))
  have key : (F.map : (A' ⊗ X ⟶ Z) → _) = e'.symm ∘ F.map ∘ e := by
    funext f
    rw [Function.comp_apply, Function.comp_apply, Equiv.eq_symm_apply]
    change _ = F.map ((λ_ X).inv ≫ η_ A A' ▷ X ≫ (α_ _ _ _).hom ≫ A ◁ f)
    have hη : η_ (F.obj A) (F.obj A') = ε F ≫ F.map (η_ A A') ≫ δ F A A' := rfl
    simp only [e', hη, tensorLeftHomEquiv, Functor.map_comp, map_whiskerLeft, map_whiskerRight,
      map_associator, map_leftUnitor_inv, Equiv.trans_apply, Equiv.coe_fn_mk, Iso.homCongr_apply,
      Category.assoc]
    simp
  rw [key, Function.Surjective.of_comp_iff' e'.symm.bijective,
    e.surjective.of_comp_iff]

open BraidRep TangleB in
/-- **Fullness on words from fullness on powers, for given differences of the signed lengths.**  Let
`W` send the words in `false` and `true` to the tensor products of `X` and of its dual `Y`, and let
`p` be a property of integers.  If a monoidal functor hits every morphism between the images of two
powers of `X` whose exponents differ by a number with `p`, it hits every one between the images of
two words whose signed lengths differ by a number with `p`. -/
theorem surjective_map_of_signedCount [BraidedCategory C] (X Y : C) [ExactPairing X Y]
    (W : List Bool → C) (hnil : Nonempty (W [] ≅ 𝟙_ C))
    (hcons : ∀ c w, Nonempty (W (c :: w) ≅ (bif c then Y else X) ⊗ W w)) (p : ℤ → Prop)
    (h : ∀ a b : ℕ, p (b - a) → Function.Surjective (F.map : (tensorPow X a ⟶ tensorPow X b) → _))
    (w w' : List Bool) (hp : p (signedCount w' - signedCount w)) :
    Function.Surjective (F.map : (W w ⟶ W w') → _) := by
  let _ : ExactPairing Y X := BraidedCategory.exactPairing_swap X Y
  obtain ⟨e₀⟩ := hnil
  have hf : ∀ w, signedCount (false :: w) = 1 + signedCount w := fun w => by
    simp [signedCount]; ring
  have ht : ∀ w, signedCount (true :: w) = -1 + signedCount w := fun w => by
    simp [signedCount]; ring
  have h₁ : ∀ (w : List Bool) (a b : ℕ), p (b - (signedCount w + a)) →
      Function.Surjective (F.map : (W w ⊗ tensorPow X a ⟶ tensorPow X b) → _) := by
    intro w
    induction w with
    | nil =>
      exact fun a b hp => F.surjective_map_of_iso
        ((λ_ _).symm ≪≫ whiskerRightIso e₀.symm _) (Iso.refl _)
        (h a b (by simpa [signedCount] using hp))
    | cons c w ih =>
      intro a b hp
      obtain ⟨e⟩ := hcons c w
      cases c with
      | false =>
        exact F.surjective_map_of_iso
          ((α_ (W w) X _).symm ≪≫ whiskerRightIso (β_ (W w) X) _ ≪≫ whiskerRightIso e.symm _)
          (Iso.refl _) (ih (a + 1) b (by rw [hf] at hp; push_cast; convert hp using 1; ring))
      | true =>
        exact F.surjective_map_of_iso ((α_ Y (W w) _).symm ≪≫ whiskerRightIso e.symm _)
          (Iso.refl _) ((surjective_map_tensor_iff F X Y _ _).2
            (ih a (b + 1) (by rw [ht] at hp; push_cast; convert hp using 1; ring)))
  have h₂ : ∀ (w' w : List Bool) (b : ℕ), p (signedCount w' + b - signedCount w) →
      Function.Surjective (F.map : (W w ⟶ W w' ⊗ tensorPow X b) → _) := by
    intro w'
    induction w' with
    | nil =>
      exact fun w b hp => F.surjective_map_of_iso (ρ_ _)
        ((λ_ _).symm ≪≫ whiskerRightIso e₀.symm _) (h₁ w 0 b (by simpa [signedCount] using hp))
    | cons c w' ih =>
      intro w b hp
      obtain ⟨e⟩ := hcons c w'
      cases c with
      | false =>
        exact F.surjective_map_of_iso (Iso.refl _)
          ((α_ (W w') X _).symm ≪≫ whiskerRightIso (β_ (W w') X) _ ≪≫ whiskerRightIso e.symm _)
          (ih w (b + 1) (by rw [hf] at hp; push_cast; convert hp using 1; ring))
      | true =>
        obtain ⟨e'⟩ := hcons false w
        exact F.surjective_map_of_iso (Iso.refl _)
          ((α_ Y (W w') _).symm ≪≫ whiskerRightIso e.symm _)
          ((surjective_map_tensor_iff F Y X _ _).1
            (F.surjective_map_of_iso e' (Iso.refl _)
              (ih (false :: w) b (by rw [ht] at hp; rw [hf]; convert hp using 1; ring))))
  exact F.surjective_map_of_iso (Iso.refl _) (ρ_ _) (h₂ w' w 0 (by simpa using hp))

open BraidRep in
/-- **Fullness on words from fullness on powers.** Let `W` send the words in `false` and `true`
to the tensor products of `X` and of its dual `Y`.  If a monoidal functor hits every morphism
between the images of the powers of `X`, it hits every one between the images of the words. -/
theorem surjective_map_of_tensorPow [BraidedCategory C] (X Y : C) [ExactPairing X Y]
    (W : List Bool → C) (hnil : Nonempty (W [] ≅ 𝟙_ C))
    (hcons : ∀ c w, Nonempty (W (c :: w) ≅ (bif c then Y else X) ⊗ W w))
    (h : ∀ a b, Function.Surjective (F.map : (tensorPow X a ⟶ tensorPow X b) → _))
    (w w' : List Bool) : Function.Surjective (F.map : (W w ⟶ W w') → _) :=
  surjective_map_of_signedCount F X Y W hnil hcons (fun _ => True) (fun a b _ => h a b) w w' trivial

end Monoidal

end CategoryTheory.Functor
