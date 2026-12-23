/-
The equivalence given by a full and faithful functor and a choice of preimages.
-/
import Mathlib.CategoryTheory.Equivalence

/-!
# The equivalence given by a choice of preimages

A full and faithful functor `G : C ⥤ D` together with a choice, for every object `Y` of `D`,
of an object `A Y` of `C` and an isomorphism `η Y : G (A Y) ≅ Y`, is an equivalence whose
inverse sends `Y` to `A Y` and whose counit at `Y` is `η Y`.  The inverse of an equivalence
obtained from essential surjectivity alone has an unspecified counit; here the counit is the
chosen family.

## Main definitions

* `CategoryTheory.Functor.inverseOfChoice G A η`: the inverse functor.
* `CategoryTheory.Functor.equivalenceOfChoice G A η`: the equivalence.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

namespace Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (G : C ⥤ D) [G.Full]
  [G.Faithful] (A : D → C) (η : ∀ Y : D, G.obj (A Y) ≅ Y)

/-- The inverse of a full and faithful functor `G` given by a choice, for every object `Y` of
the target, of an object `A Y` and an isomorphism `η Y : G (A Y) ≅ Y`. -/
noncomputable def inverseOfChoice : D ⥤ C where
  obj := A
  map {Y Y'} f := G.preimage ((η Y).hom ≫ f ≫ (η Y').inv)
  map_id Y := G.map_injective (by simp)
  map_comp f g := G.map_injective (by simp)

/-- The equivalence with functor `G` given by a choice of preimages: its inverse sends `Y` to
`A Y` and its counit at `Y` is `η Y`. -/
noncomputable def equivalenceOfChoice : C ≌ D :=
  Equivalence.mk G (inverseOfChoice G A η)
    (NatIso.ofComponents (fun X => G.preimageIso (η (G.obj X)).symm)
      (fun f => G.map_injective (by simp [inverseOfChoice])))
    (NatIso.ofComponents η (fun f => by simp [inverseOfChoice]))

end Functor

end CategoryTheory
