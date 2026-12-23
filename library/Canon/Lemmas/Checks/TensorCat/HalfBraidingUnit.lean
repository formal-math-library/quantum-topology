/-
Half-braidings without the assumption of invertibility.
-/
import Canon.Lemmas.DrinfeldCenter.Dual
import Canon.TensorCat.DrinfeldCenter

/-!
# Half-braidings in a category with duals

Müger (page 8, Definition 3.1 and Lemma 3.2) names two ways to complete the conditions on a
half-braiding, naturality and the braid relation: ask that every component is an isomorphism, or
ask that the component at the unit is the unit constraint.  The library's centre takes the first.
In a category whose objects have duals the two are the same.

* `existsUnique_halfBraiding_iff`: a family of morphisms is the half-braiding of an object of the
  centre exactly when it satisfies the conditions of the second kind.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Checks.HalfBraidingUnit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The unit condition in place of invertibility**: in a category with duals a family of
morphisms `Z ⊗ U ⟶ U ⊗ Z` is the half-braiding of an object of the centre over `Z`, and then of
exactly one, if and only if it is natural, satisfies the braid relation and is the unit constraint
at the unit. -/
theorem existsUnique_halfBraiding_iff [LeftRigidCategory C] {Z : C} (e : ∀ U : C, Z ⊗ U ⟶ U ⊗ Z) :
    (∃! b : HalfBraiding Z, ∀ U : C, (DrinfeldCenter.halfBraiding (.mk Z b) U).hom = e U) ↔
      (∀ (U V : C) (t : U ⟶ V), Z ◁ t ≫ e V = e U ≫ t ▷ Z) ∧
      (∀ U V : C, e (U ⊗ V) =
        (α_ Z U V).inv ≫ e U ▷ V ≫ (α_ U Z V).hom ≫ U ◁ e V ≫ (α_ U V Z).inv) ∧
      e (𝟙_ C) = (ρ_ Z).hom ≫ (λ_ Z).inv := by
  constructor
  · rintro ⟨b, hb, -⟩
    obtain rfl : (fun U => (b.β U).hom) = e := funext hb
    exact ⟨fun U V t => b.naturality t, b.monoidal, b.β_tensorUnit_hom_eq⟩
  · rintro ⟨nat, braid, unit⟩
    let β (U : C) : Z ⊗ U ≅ U ⊗ Z :=
      ⟨e U, _, lax_hom_inv_id e (nat _ _ ·) braid unit (ᘁU) U,
        lax_inv_hom_id e (nat _ _ ·) braid unit (ᘁU) U⟩
    refine ⟨⟨β, braid, nat _ _⟩, fun U => rfl, fun ⟨β', _, _⟩ h => ?_⟩
    obtain rfl : β' = β := funext fun U => Iso.ext (h U)
    rfl

end Checks.HalfBraidingUnit
