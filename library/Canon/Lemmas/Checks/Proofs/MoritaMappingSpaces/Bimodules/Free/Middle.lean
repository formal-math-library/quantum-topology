import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.ShapeFamilies
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.MiddleValue
import Canon.Lemmas.InfinityCat.BaseChange

/-!
# The value at the identity of the interval

The objects underlying bimodules form the part of `C` whose first coordinate is `[1]`.  A family on
a simplicial set over the interval is evaluated at a vertex over the identity of the interval.

## Main definitions

* `Checks.MoritaMapping.middlePart`: the objects with first coordinate `[1]`.
* `Checks.MoritaMapping.shapeValue` and `Checks.MoritaMapping.bimoduleValue`: the values.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat InfinityCat

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ} {C S T : SSet.{u}}

/-- The nerve of the opposite of `Δᵐ` as the part of that of `Δᵐ⁺¹` with first coordinate `[1]`. -/
def middleBase (m : ℕ) : NDelta.{u} m ⟶ NDelta.{u} (m + 1) :=
  lift (SSet.const middle) (𝟙 _) ≫ intervalBase.{u} m

/-- The objects with first coordinate `[1]`. -/
abbrev middlePart (p : C ⟶ NDelta.{u} (m + 1)) : SSet.{u} := pullback p (middleBase.{u} m)

/-- The projection to the nerve of the opposite of `Δᵐ`. -/
abbrev middlePart.proj (p : C ⟶ NDelta.{u} (m + 1)) : middlePart p ⟶ NDelta.{u} m :=
  pullback.snd p (middleBase.{u} m)

theorem isCoCartesianFibration_middlePart {p : C ⟶ NDelta.{u} (m + 1)}
    (hp : IsCoCartesianFibration p) : IsCoCartesianFibration (middlePart.proj p) :=
  hp.of_isPullback (IsPullback.of_hasPullback p (middleBase.{u} m))

variable {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C} {π : S ⟶ interval.{u}}
  {M : Set (S _⦋1⦌)}

/-- The value of a family at a vertex over the identity of the interval. -/
def shapeValue (p : C ⟶ NDelta.{u} (m + 1)) (A B : NDelta.{u} (m + 1) ⟶ C) (M : Set (S _⦋1⦌))
    {s : S _⦋0⦌} (hs : π.app _ s = middle) :
    (shapeFamilies p A B π M : SSet.{u}) ⟶ middlePart p :=
  pullback.lift (lift (SSet.const s) (𝟙 _) ≫ shapeMap (𝟙 _)) (shapeFamilies.proj p A B π M) (by
    rw [Category.assoc, shapeMap_comp, Category.id_comp, middleBase, ← Category.assoc,
      ← Category.assoc, lift_map, SSet.const_comp, Category.id_comp, comp_lift, SSet.comp_const,
      Category.comp_id, hs])

theorem shapeValue_fst {s : S _⦋0⦌} (hs : π.app _ s = middle)
    (g : T ⟶ (shapeFamilies p A B π M : SSet.{u})) :
    g ≫ shapeValue p A B M hs ≫ pullback.fst _ _ = lift (SSet.const s) (𝟙 T) ≫ shapeMap g := by
  rw [shapeValue, pullback.lift_fst, ← Category.assoc, comp_lift, SSet.comp_const,
    Category.comp_id]
  conv_rhs => rw [← Category.comp_id g, shapeMap_precomp]
  rw [← Category.assoc, lift_whiskerLeft, Category.id_comp]

theorem shapeValue_proj {s : S _⦋0⦌} (hs : π.app _ s = middle) :
    shapeValue p A B M hs ≫ middlePart.proj p = shapeFamilies.proj p A B π M :=
  pullback.lift_snd _ _ _

/-- The value of a bimodule at the identity of the interval. -/
def bimoduleValue (p : C ⟶ NDelta.{u} (m + 1)) (A B : NDelta.{u} (m + 1) ⟶ C) :
    (deltaBimodules p A B : SSet.{u}) ⟶ middlePart p :=
  pullback.lift (lift (SSet.const middle) (𝟙 _) ≫ family (𝟙 _)) (deltaBimodules.proj p A B) (by
    rw [Category.assoc, family_comp, Category.id_comp, middleBase, ← Category.assoc,
      ← Category.assoc, lift_whiskerLeft, Category.id_comp, comp_lift, SSet.comp_const,
      Category.comp_id])

theorem bimoduleValue_fst (g : T ⟶ (deltaBimodules p A B : SSet.{u})) :
    g ≫ bimoduleValue p A B ≫ pullback.fst _ _ =
      lift (SSet.const middle) (𝟙 T) ≫ family g := by
  rw [bimoduleValue, pullback.lift_fst, ← Category.assoc, comp_lift, SSet.comp_const,
    Category.comp_id]
  conv_rhs => rw [← Category.comp_id g, family_precomp]
  rw [← Category.assoc, lift_whiskerLeft, Category.id_comp]

theorem bimoduleValue_proj :
    bimoduleValue p A B ≫ middlePart.proj p = deltaBimodules.proj p A B :=
  pullback.lift_snd _ _ _

end Checks.MoritaMapping

end
