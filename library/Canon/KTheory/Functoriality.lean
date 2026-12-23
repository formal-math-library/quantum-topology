import Canon.KTheory.SplitK0
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Homomorphisms out of and between split Grothendieck groups

The universal property of the split Grothendieck group as a construction, and the
homomorphism induced by an additive functor.

## Main definitions

* `KTheory.SplitK0.lift`: the homomorphism out of `SplitK0 C` given by an additive invariant.
* `KTheory.SplitK0.map F`: the homomorphism induced by an additive functor.
-/

universe v v' u u'

open CategoryTheory CategoryTheory.Limits

namespace KTheory

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- An additive invariant of objects, `d X = d Y + d Z` whenever `X ≅ Y ⊞ Z`, with values in
an abelian group `G`, gives the homomorphism `SplitK0 C →+ G` with `[X] ↦ d X`. -/
def SplitK0.lift {G : Type*} [AddCommGroup G] (d : C → G)
    (hd : ∀ X Y Z : C, Nonempty (X ≅ Y ⊞ Z) → d X = d Y + d Z) : SplitK0 C →+ G :=
  QuotientAddGroup.lift (splitRelations C) (FreeAbelianGroup.lift d)
    ((AddSubgroup.closure_le _).2 (by
      rintro _ ⟨X, Y, Z, h, rfl⟩
      simp [hd X Y Z h]))

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]

/-- The homomorphism of split Grothendieck groups induced by an additive functor `F`; it
sends `[X]` to `[F X]`. -/
def SplitK0.map (F : C ⥤ D) [F.Additive] : SplitK0 C →+ SplitK0 D :=
  SplitK0.lift (fun X => SplitK0.of (F.obj X)) (by
    rintro X Y Z ⟨e⟩
    have := preservesBinaryBiproducts_of_preservesBiproducts F
    exact (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.subset_closure
      ⟨F.obj X, F.obj Y, F.obj Z, ⟨F.mapIso e ≪≫ F.mapBiprod Y Z⟩, rfl⟩))

end KTheory
