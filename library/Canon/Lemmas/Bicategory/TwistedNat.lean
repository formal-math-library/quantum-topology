import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# A bicategory that is not strict

The natural numbers, with exactly one morphism between any two of them, form a monoidal category
under `a ⊗ b = 2 * a + b` with unit `0`: every coherence diagram commutes because each hom-set is
a point. The tensor product is not associative on objects, `(1 ⊗ 0) ⊗ 0 = 4` and
`1 ⊗ (0 ⊗ 0) = 2`, so the one-object bicategory of this monoidal category is not strict.
-/

namespace CategoryTheory

/-- The natural numbers, as the objects of a category with one morphism between any two
objects. -/
structure TwistedNat : Type where
  /-- The underlying natural number. -/
  val : ℕ

namespace TwistedNat

/-- The category on `TwistedNat` with exactly one morphism between any two objects. -/
instance : Category.{0} TwistedNat where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- Any two morphisms of `TwistedNat` with the same source and target are equal. -/
instance (a b : TwistedNat) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The isomorphism between any two objects. -/
def iso (a b : TwistedNat) : a ≅ b where
  hom := PUnit.unit
  inv := PUnit.unit
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

/-- The monoidal structure on `TwistedNat` with `a ⊗ b = 2 * a + b` on objects and unit `0`; all
coherence isomorphisms are the unique morphisms. -/
instance : MonoidalCategory TwistedNat where
  tensorObj a b := ⟨2 * a.val + b.val⟩
  tensorUnit := ⟨0⟩
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := iso _ _
  leftUnitor _ := iso _ _
  rightUnitor _ := iso _ _
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- In the one-object bicategory of `TwistedNat` the composition of 1-morphisms is not
associative: `(1 ≫ 0) ≫ 0` is `4` and `1 ≫ (0 ≫ 0)` is `2`. -/
theorem exists_comp_assoc_ne :
    ∃ f g h : MonoidalSingleObj.star TwistedNat ⟶ MonoidalSingleObj.star TwistedNat,
      (f ≫ g) ≫ h ≠ f ≫ g ≫ h :=
  ⟨⟨1⟩, ⟨0⟩, ⟨0⟩, fun h => absurd (congrArg TwistedNat.val h : (4 : ℕ) = 2) (by decide)⟩

/-- The one-object bicategory of `TwistedNat` is not strict. -/
theorem not_strict : ¬ Bicategory.Strict (MonoidalSingleObj TwistedNat) := fun h => by
  obtain ⟨f, g, k, hne⟩ := exists_comp_assoc_ne
  exact hne (h.assoc f g k)

end TwistedNat

end CategoryTheory
