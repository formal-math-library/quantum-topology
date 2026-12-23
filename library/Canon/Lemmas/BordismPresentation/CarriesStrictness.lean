/-
Strictness of small homomorphisms on which carrying is tested.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.StrictHomomorphism
import Canon.Lemmas.BordismPresentation.CarriesWitnesses

/-!
# Strict and non-strict homomorphisms of two-object bicategories

The collapse onto the first object is strict.  The identity of the objects and morphisms with the
comparison `1` of tensor products and `-1` of units is a symmetric monoidal homomorphism which is
not strict, although it sends every word, sentence and paragraph of a model to itself.

* `collapseHom_isStrict`.
* `offsetHom`: the second homomorphism; `not_isStrict_offsetHom`.
-/

open CategoryTheory Bicategory MonoidalCategory

namespace BordismPresentation.CarriesWitnesses

/-- Over the trivial monoid there is one 1-cell between two objects. -/
theorem twoObject_hom_eq {a b : (twoObjectBicat PUnit.{1}).carrier} (f g : a ⟶ b) : f = g :=
  eq_of_heq (heq_of_as f g rfl)

/-- Two isomorphisms of 1-cells of a two-object bicategory are equal. -/
theorem twoObject_iso_eq {G : Type} [AddCommMonoid G] {a b : (twoObjectBicat G).carrier}
    {f g : a ⟶ b}
    (i j : f ≅ g) : i = j :=
  Iso.ext (eq_of_heq (heq₂ i.hom j.hom))

/-- The collapse onto the first object is strict. -/
theorem collapseHom_isStrict : collapseHom.IsStrict := by
  refine
    { mapId_eq := fun _ => ⟨?_, ?_⟩
      mapComp_eq := fun _ _ => ⟨?_, ?_⟩
      tensor_obj := fun _ _ => rfl
      χ_app := fun _ _ => ?_
      χ_naturality := fun _ _ => ?_
      unit_obj := rfl
      ι_hom := ?_
      u_eq := fun _ _ => ?_
      ω_eq := fun _ _ _ => ?_
      γ_eq := fun _ => ?_
      δ_eq := fun _ => ?_ }
  all_goals first
    | exact twoObject_hom_eq _ _
    | exact twoObject_iso_eq _ _
    | exact ⟨twoObject_hom_eq _ _, twoObject_iso_eq _ _⟩

/-- The identity functor of the category with two objects, to be given other comparisons. -/
def offset : TwoObject ℤ ⥤ TwoObject ℤ where
  obj a := a
  map f := f

/-- The isomorphism `n` between two objects. -/
def TwoObject.isoOf (n : ℤ) (a b : TwoObject ℤ) : a ≅ b :=
  ⟨(n : ℤ), (-n : ℤ), add_neg_cancel n, neg_add_cancel n⟩

instance : offset.Braided where
  toMonoidal :=
    Functor.CoreMonoidal.toMonoidal
      { εIso := TwoObject.isoOf (-1) _ _
        μIso := fun _ _ => TwoObject.isoOf 1 _ _
        μIso_hom_natural_left := fun f _ => by
          change (show ℤ from f) + 1 = 1 + (show ℤ from f)
          ring
        μIso_hom_natural_right := fun _ f => by
          change (show ℤ from f) + 1 = 1 + (show ℤ from f)
          ring
        associativity := fun _ _ _ => by
          change (1 : ℤ) + (1 + 0) = 0 + (1 + 1)
          ring
        left_unitality := fun _ => by
          change (0 : ℤ) = -1 + (1 + 0)
          ring
        right_unitality := fun _ => by
          change (0 : ℤ) = -1 + (1 + 0)
          ring }
  braided _ _ := by
    change (1 : ℤ) + 0 = 0 + 1
    ring

/-- The identity of objects and morphisms with comparisons `1` and `-1`. -/
def offsetHom : SymmetricMonoidalHomomorphism (twoObjectBicat ℤ) (twoObjectBicat ℤ) :=
  LocallyDiscrete.symmetricMonoidalHomomorphism offset

/-- `offsetHom` is not strict: its comparison of tensor products is `1`, not an identity. -/
theorem not_isStrict_offsetHom : ¬ offsetHom.IsStrict := fun h =>
  absurd (congrArg Discrete.as (h.χ_app ⟨⟨false⟩⟩ ⟨⟨false⟩⟩))
    (show (1 : ℤ) ≠ 0 by decide)

end BordismPresentation.CarriesWitnesses
