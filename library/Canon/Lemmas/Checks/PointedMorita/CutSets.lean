/-
The nonempty finite sets of natural numbers and the simplex category.
-/
import Canon.InfinityCat.DeltaCut
import Mathlib.Data.Finset.Sort

/-!
# Finite sets of cuts

A finite set of cuts of an interval, taken from a sequence of cuts, is a finite set of natural
numbers.  The functor that counts the cuts goes to the simplex category.

## Main definitions

* `FactorizationHomology.CutSet`: the nonempty finite sets of natural numbers.
* `FactorizationHomology.CutSet.count`: the functor to the simplex category.
-/

open CategoryTheory Simplicial InfinityCat

namespace FactorizationHomology

/-- The nonempty finite sets of natural numbers, ordered by inclusion. -/
abbrev CutSet : Type :=
  {K : Finset ℕ // K.Nonempty}

namespace CutSet

/-- The members of a nonempty finite set of natural numbers in increasing order. -/
def enum (K : CutSet) : Fin (K.1.card - 1 + 1) ≃o K.1 :=
  K.1.orderIsoOfFin (Nat.sub_add_cancel K.2.card_pos).symm

/-- The place of each member of a set in a larger set. -/
def place {K L : CutSet} (h : K ≤ L) : Fin (K.1.card - 1 + 1) →o Fin (L.1.card - 1 + 1) where
  toFun i := L.enum.symm ⟨K.enum i, h (K.enum i).2⟩
  monotone' _ _ hij := L.enum.symm.monotone (K.enum.monotone hij)

@[simp]
theorem enum_place {K L : CutSet} (h : K ≤ L) (i) : (L.enum (place h i) : ℕ) = K.enum i :=
  congrArg Subtype.val (L.enum.apply_symm_apply _)

/-- The functor to the simplex category that sends a set with `a + 1` members to `[a]`. -/
def count : CutSet ⥤ DeltaN.{0} 1 where
  obj K := DeltaN.of fun _ => ⦋K.1.card - 1⦌
  map f := fun _ => SimplexCategory.mkHom (place (leOfHom f))
  map_id K := funext fun _ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
    K.enum.injective (Subtype.ext (enum_place le_rfl i))))
  map_comp {_ _ M} f g := funext fun _ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
    fun i => M.enum.injective (Subtype.ext ((enum_place (leOfHom (f ≫ g)) i).trans
      ((enum_place (leOfHom g) _).trans (enum_place (leOfHom f) i)).symm))))

end CutSet

end FactorizationHomology
