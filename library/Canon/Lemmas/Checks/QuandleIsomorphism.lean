/-
Isomorphisms of quandles as bijective homomorphisms.
-/
import Canon.Skein.Quandle.Basic

/-!
# Isomorphisms of quandles

An isomorphism of quandles is a bijection that respects the operation.  The library asks this for
the operation `◃` of Mathlib, which has the factors in the other order.

## Main results

* `Checks.QuandleIsomorphism.exists_shelfEquiv_eq_iff`: isomorphisms by the operation `∗`.
-/

open Quandles

namespace Checks.QuandleIsomorphism

/-- **An isomorphism of quandles** is a bijection `f` with `f (a ∗ b) = f a ∗ f b`. -/
theorem exists_shelfEquiv_eq_iff {Q Q' : Type*} [Quandle Q] [Quandle Q'] (f : Q → Q') :
    (∃ e : ShelfEquiv Q Q', e.toFun = f) ↔
      Function.Bijective f ∧ ∀ a b : Q, f (a ∗ b) = f a ∗ f b := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.toEquiv.bijective, fun _ _ => e.map_act'⟩
  · rintro ⟨hf, h⟩
    exact ⟨⟨Equiv.ofBijective f hf, fun {_ _} => h _ _⟩, rfl⟩

end Checks.QuandleIsomorphism
