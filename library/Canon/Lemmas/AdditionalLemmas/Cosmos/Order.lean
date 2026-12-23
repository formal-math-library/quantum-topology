import Canon.AlgebraicTopology.Quasicategory.Cosmos.InfinityCosmos
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Mathlib.Order.Heyting.Basic

/-!
# Orders as simplicial categories with products

An order with meets and a greatest element is a category with finite products, and a simplicial
category with discrete functor spaces.  Its products are simplicially enriched.

## Main definitions and results

* `AdditionalLemmas.Cosmos.orderCartesian`: the meets as chosen products.
* `AdditionalLemmas.Cosmos.isEnrichedLimit_order`: they are simplicially enriched.
-/

universe u

open CategoryTheory Limits SimplicialCategory CoherentNerve CartesianMonoidalCategory

namespace AdditionalLemmas.Cosmos

variable {H : Type u} [SemilatticeInf H]

/-- An order with meets and a greatest element, as a simplicial category with discrete functor
spaces, has the meets as chosen products. -/
noncomputable abbrev orderCartesian (H : Type u) [SemilatticeInf H] [OrderTop H] :
    CartesianMonoidalCategory (DiscreteHoms H) :=
  .ofChosenFiniteProducts
    ⟨asEmptyCone ⟨⊤⟩, IsTerminal.ofUniqueHom (fun _ ↦ homOfLE le_top)
      fun _ _ ↦ Subsingleton.elim (α := _ ⟶ (⊤ : H)) _ _⟩
    fun a b ↦ ⟨BinaryFan.mk (P := (⟨a.obj ⊓ b.obj⟩ : DiscreteHoms H)) (homOfLE inf_le_left)
        (homOfLE inf_le_right),
      BinaryFan.IsLimit.mk _ (fun f g ↦ homOfLE (le_inf (leOfHom f) (leOfHom g)))
        (fun _ _ ↦ Subsingleton.elim (α := _ ⟶ a.obj) _ _)
        (fun _ _ ↦ Subsingleton.elim (α := _ ⟶ b.obj) _ _)
        fun _ _ _ _ _ ↦ Subsingleton.elim (α := _ ⟶ (a.obj ⊓ b.obj)) _ _⟩

/-- Maps into a functor space of an order are equal. -/
theorem sHom_order_ext {S : SSet.{u}} {a b : DiscreteHoms H} (f g : S ⟶ sHom a b) : f = g := by
  ext n x
  exact Subsingleton.elim (α := (a.obj ⟶ b.obj)) _ _

attribute [local instance] orderCartesian in
/-- The meets are simplicially enriched products. -/
theorem isEnrichedLimit_order [OrderTop H] (a b : DiscreteHoms H) :
    IsEnrichedLimit (BinaryFan.mk (fst a b) (snd a b)) where
  isLimit := ⟨tensorProductIsBinaryProduct a b⟩
  isLimit_eCoyoneda x := ⟨{
    lift s := { app n := ↾fun t ↦ homOfLE (le_inf
      (leOfHom (show x.obj ⟶ a.obj from (s.π.app ⟨.left⟩).app n t))
      (leOfHom (show x.obj ⟶ b.obj from (s.π.app ⟨.right⟩).app n t))) }
    fac s j := by
      rcases j with ⟨_ | _⟩ <;> exact sHom_order_ext (H := H) _ _
    uniq s m _ := sHom_order_ext _ _ }⟩

end AdditionalLemmas.Cosmos
