/-
Objects of a presemisimple 2-category with a simple identity 1-morphism.
-/
import Canon.Lemmas.Bicategory.Presemisimple.DirectSum
import Canon.Lemmas.Bicategory.Presemisimple.Simple
import Canon.Lemmas.Bicategory.Presemisimple.Unfold
import Mathlib.CategoryTheory.Simple

/-!
# Objects with a simple identity

An object of a presemisimple 2-category is equivalent to a direct sum of simple objects, so its
identity is a direct sum of 1-morphisms through these objects.  When the identity is simple it is
isomorphic to one of them, and the object is equivalent to that simple object.

## Main results

* `CategoryTheory.exists_isIso_π_of_simple`: a simple direct sum is one of its summands.
* `CategoryTheory.Bicategory.Presemisimple.isSimple_of_simple_id`: an object whose identity
  1-morphism is simple is simple.
-/

universe w' w v u

namespace CategoryTheory

open Limits

/-- A simple finite direct sum projects isomorphically onto one of its summands. -/
theorem exists_isIso_π_of_simple {C : Type u} [Category.{v} C] [Preadditive C] {J : Type*}
    [Fintype J] {F : J → C} {b : Bicone F} (hb : b.IsBilimit) [Simple b.pt] :
    ∃ j, IsIso (b.π j) := by
  by_contra hc
  push Not at hc
  refine id_nonzero b.pt ((IsBilimit.total hb).symm.trans (Finset.sum_eq_zero fun j _ => ?_))
  have : Mono (b.ι j) := SplitMono.mono ⟨b.π j, bicone_ι_π_self b j⟩
  by_contra hj
  have : b.ι j ≠ 0 := fun h => hj (by rw [h, comp_zero])
  have := isIso_of_mono_of_nonzero this
  refine hc j ?_
  rw [show b.π j = inv (b.ι j) from IsIso.eq_inv_of_hom_inv_id (bicone_ι_π_self b j)]
  infer_instance

namespace Bicategory

variable {k : Type w'} [Field k] {B : Type u} [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

/-- An object of a presemisimple 2-category whose identity 1-morphism is simple is simple. -/
theorem Presemisimple.isSimple_of_simple_id (h : Presemisimple k B) {X : B} [Simple (𝟙 X)] :
    IsSimple X := by
  have := h.1.locallyPointed
  obtain ⟨n, Y, S, hY, ⟨ι, ρ, hιρ, -, b, ⟨hb⟩, ⟨e⟩⟩, hXS⟩ := h.2.2.1 X
  obtain ⟨f, hf⟩ := hXS
  obtain ⟨g, -, ⟨η⟩, ⟨ε⟩⟩ := hf.exists_inverse
  obtain ⟨c, ⟨hc⟩, hpt⟩ := exists_bicone_comp_comp (k := k) f g hb
  let a : c.pt ≅ 𝟙 X := eqToIso hpt ≪≫
    whiskerLeftIso f (whiskerRightIso e g ≪≫ λ_ g) ≪≫ η.symm
  have : Simple c.pt := Simple.of_iso a
  obtain ⟨j, hj⟩ := exists_isIso_π_of_simple hc
  obtain ⟨r⟩ := hιρ j
  refine (hY j).isSimple.of_equivalent ⟨ι j ≫ g, f ≫ ρ j, ⟨?_⟩, ⟨?_⟩⟩
  · exact r.symm ≪≫ whiskerLeftIso (ι j) ((λ_ (ρ j)).symm ≪≫ whiskerRightIso ε.symm (ρ j) ≪≫
      α_ g f (ρ j)) ≪≫ (α_ (ι j) g (f ≫ ρ j)).symm
  · exact α_ f (ρ j) (ι j ≫ g) ≪≫ whiskerLeftIso f (α_ (ρ j) (ι j) g).symm ≪≫
      (asIso (c.π j)).symm ≪≫ a

end Bicategory

end CategoryTheory
