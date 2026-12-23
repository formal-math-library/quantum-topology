import Canon.CategoryTheory.Bicategory.FullyDualizable
import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Category.Cat

namespace CategoryTheory

universe w v u

section Core

/-- Agreement of Mathlib's `Core C` with the source's `G_{>0} C` for a 1-category `C`: the
objects of `Core C` are those of `C`, its morphisms `a ⟶ b` are the isomorphisms `a ≅ b` of
`C`, and every morphism of `Core C` is invertible (so `Core C` is a groupoid).
See more: Teleman, Five lectures on topological field theory, Definition 4.15, pdf p. 24.
Catalogue: qt-def-groupoid-truncation-g-k. -/
theorem core_agreement (C : Type u) [Category.{v} C] :
    Nonempty (Core C ≃ C) ∧ (∀ a b : Core C, Nonempty ((a ⟶ b) ≃ (a.of ≅ b.of))) ∧
      (∀ {a b : Core C} (f : a ⟶ b), IsIso f) :=
  ⟨⟨⟨Core.of, Core.mk, fun _ => rfl, fun _ => rfl⟩⟩,
    fun _ _ => ⟨⟨fun f => f.iso, fun e => CoreHom.mk e, fun _ => rfl, fun _ => rfl⟩⟩,
    fun _ => inferInstance⟩

/-- Agreement of `Core C` with `G_{>0} C`, through Mathlib's inclusion functor
`Core.inclusion C : Core C ⥤ C`: it is a bijection on objects (all objects are kept), it is
faithful, and a morphism `g` of `C` between kept objects lies in its image exactly when `g` is
invertible (the source's invertibility condition, applied one level down).
See more: Teleman, Five lectures on topological field theory, Definition 4.15, pdf p. 24.
Catalogue: qt-def-groupoid-truncation-g-k. -/
theorem core_agreement_inclusion (C : Type u) [Category.{v} C] :
    Function.Bijective (Core.inclusion C).obj ∧
      (∀ a b : Core C, Function.Injective fun f : a ⟶ b => (Core.inclusion C).map f) ∧
      (∀ (a b : Core C) (g : a.of ⟶ b.of),
        IsIso g ↔ ∃ f : a ⟶ b, (Core.inclusion C).map f = g) := by
  refine ⟨⟨fun a b h => ?_, fun c => ⟨⟨c⟩, rfl⟩⟩, fun a b => (Core.inclusion C).map_injective,
    fun a b g => ⟨fun _ => ⟨CoreHom.mk (asIso g), rfl⟩, ?_⟩⟩
  · cases a
    cases b
    exact congrArg Core.mk h
  · rintro ⟨f, rfl⟩
    exact ⟨⟨f.iso.inv, f.iso.hom_inv_id, f.iso.inv_hom_id⟩⟩

/-- Separating example for `Core`: in the poset `Fin 2`, read as a category, there is a morphism
`0 ⟶ 1`, but no morphism `0 ⟶ 1` in `Core (Fin 2)`, since `0 ≤ 1` is not invertible. A reading
of `G_{>0}` that kept all morphisms fails this example.
See more: Teleman, Five lectures on topological field theory, Definition 4.15, pdf p. 24.
Catalogue: qt-def-groupoid-truncation-g-k. -/
theorem core_fin_two_drops_le :
    Nonempty ((0 : Fin 2) ⟶ 1) ∧ IsEmpty ((⟨0⟩ : Core (Fin 2)) ⟶ ⟨1⟩) :=
  ⟨⟨homOfLE (by decide)⟩,
    ⟨fun f => absurd (leOfHom (show (1 : Fin 2) ⟶ 0 from f.iso.inv)) (by decide)⟩⟩

end Core

section Pith

open Bicategory

/-- Agreement of Mathlib's `Pith B` with the source's `G_{>1} B` for a bicategory `B`, through
Mathlib's inclusion pseudofunctor `Pith.inclusion B`: it is a bijection on objects and on
1-morphisms (all objects and 1-morphisms are kept), it is faithful on 2-morphisms, and a
2-morphism `η` of `B` between kept 1-morphisms lies in its image exactly when `η` is
invertible (the source's invertibility condition on 2-morphisms).
See more: Teleman, Five lectures on topological field theory, Definition 4.15, pdf p. 24.
Catalogue: qt-def-groupoid-truncation-g-k. -/
theorem pith_agreement_inclusion (B : Type u) [Bicategory.{w, v} B] :
    Function.Bijective (Pith.inclusion B).obj ∧
      (∀ a b : Pith B, Function.Bijective fun f : a ⟶ b => (Pith.inclusion B).map f) ∧
      (∀ {a b : Pith B} (f g : a ⟶ b),
        Function.Injective fun θ : f ⟶ g => (Pith.inclusion B).map₂ θ) ∧
      (∀ {a b : Pith B} (f g : a ⟶ b) (η : f.of ⟶ g.of),
        IsIso η ↔ ∃ θ : f ⟶ g, (Pith.inclusion B).map₂ θ = η) := by
  refine ⟨⟨fun a b h => ?_, fun c => ⟨⟨c⟩, rfl⟩⟩, fun a b => ⟨fun f g h => ?_, fun x => ⟨⟨x⟩, rfl⟩⟩,
    fun f g θ θ' h => Pith.hom₂_ext B h, fun f g η => ⟨fun _ => ⟨CoreHom.mk (asIso η), rfl⟩, ?_⟩⟩
  · cases a
    cases b
    exact congrArg Pith.mk h
  · cases f
    cases g
    exact congrArg Core.mk h
  · rintro ⟨θ, rfl⟩
    exact ⟨⟨θ.iso.inv, θ.iso.hom_inv_id, θ.iso.inv_hom_id⟩⟩

/-- Separating example for `Pith`: in `Pith Cat`, between the two functors from the one-object
category to the poset `Fin 2` picking `0` and `1`, `Cat` has the 2-morphism given by `0 ≤ 1`,
but `Pith Cat` has no 2-morphism at all, since that one is not invertible. A reading of
`G_{>1}` that kept all 2-morphisms fails this example.
See more: Teleman, Five lectures on topological field theory, Definition 4.15, pdf p. 24.
Catalogue: qt-def-groupoid-truncation-g-k. -/
theorem pith_cat_drops_two_cell :
    ∃ (a b : Pith Cat.{0, 0}) (f g : a ⟶ b), Nonempty (f.of ⟶ g.of) ∧ IsEmpty (f ⟶ g) :=
  ⟨⟨Cat.of (Discrete PUnit.{1})⟩, ⟨Cat.of (Fin 2)⟩,
    ⟨((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2)).toCatHom⟩,
    ⟨((Functor.const (Discrete PUnit.{1})).obj (1 : Fin 2)).toCatHom⟩,
    ⟨NatTrans.toCatHom₂ { app := fun _ => homOfLE (by decide : (0 : Fin 2) ≤ 1) }⟩,
    ⟨fun η => absurd
      (leOfHom (show (1 : Fin 2) ⟶ 0 from η.iso.inv.toNatTrans.app ⟨⟨⟩⟩)) (by decide)⟩⟩

end Pith

end CategoryTheory
