/-
Good infinity-categories with several compatible tensor products.
-/
import Canon.InfinityCat.DeltaRestriction
import Canon.InfinityCat.GoodMonoidal

/-!
# Good `E_n`-monoidal infinity-categories

An infinity-category with `n` compatible tensor products is good if, forgetting all tensor
products but one, it is a good monoidal infinity-category; if there is no tensor product at all,
if it has the colimits of the small sifted shapes.

## Main definitions

* `InfinityCat.IsGoodDeltaMonoidal n p`: the map `p : V ⟶ N((Δⁿ)ᵒᵖ)` is a good `E_n`-monoidal
  infinity-category.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- A map `p : V ⟶ N((Δⁿ)ᵒᵖ)` is a *good `E_n`-monoidal infinity-category* if it is an
infinity-category with `n` compatible tensor products, each monoidal infinity-category obtained
from it by keeping a single one of these is good and, in the case `n = 0`, the underlying
infinity-category has an object, to serve as the distinguished object of an `E_0`-monoidal
structure, and has colimits of all diagrams indexed by small sifted simplicial sets. Here `V`
lives in the universe `u + 1`, and small refers to the universe `u`.

See more: lurie-classification-tft-cobordism-hypothesis p.88
Convention: an E_n-monoidal infinity-category is, as in Haugseng, a coCartesian fibration over N((Δⁿ)ᵒᵖ) with Segal's condition; one tensor product is kept by pullback to an axis, every axis is asked; for n = 0 it is an infinity-category with some object as unit, whose choice goodness does not see. -/
def IsGoodDeltaMonoidal (n : ℕ) {V : SSet.{u + 1}} (p : V ⟶ NDelta.{u + 1} n) : Prop :=
  IsDeltaMonoidal n p ∧
    (∀ (σ : Fin 1 ↪ Fin n) (W : SSet.{u + 1}) (q : W ⟶ NDelta.{u + 1} 1),
      IsDeltaRestriction σ p q → IsGoodMonoidal q) ∧
    (n = 0 → Nonempty ((deltaUnderlying n p : SSet.{u + 1}) _⦋0⦌) ∧
      ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
        HasColimitsOfShape K (deltaUnderlying n p : SSet.{u + 1}))

end InfinityCat
