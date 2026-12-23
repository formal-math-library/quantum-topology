import Canon.CategoryTheory.Idempotents.Condensation

universe w v u

namespace CategoryTheory.Bicategory.Condensation

open Category

variable {B : Type u} [Bicategory.{w, v} B] {X Y : B} (c : Condensation X Y)

/-- Specialness of the structure maps induced by a condensation: `c.comul ≫ c.mul = 𝟙`, for every
condensation `c` (module `CategoryTheory.Idempotents.Condensation`).

Catalogue: qt-def-condensation-monad. -/
theorem comul_mul : c.comul ≫ c.mul = 𝟙 (c.f ≫ c.g) := by
  simp only [mul, comul, assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc]
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight_assoc,
    c.retract.retract, id_whiskerRight, id_comp, Iso.inv_hom_id, whiskerLeft_id]

/-- Associativity of the multiplication induced by a condensation: for every condensation `c`,
`c.mul` on `c.f ≫ c.g` is associative (module `CategoryTheory.Idempotents.Condensation`).

Catalogue: qt-def-condensation-monad. -/
theorem mul_assoc : (α_ (c.f ≫ c.g) (c.f ≫ c.g) (c.f ≫ c.g)).inv ≫ c.mul ▷ (c.f ≫ c.g) ≫ c.mul =
    (c.f ≫ c.g) ◁ c.mul ≫ c.mul := by
  have h1 : (α_ (c.f ≫ c.g) (c.f ≫ c.g) (c.f ≫ c.g)).inv ≫ c.mul ▷ (c.f ≫ c.g) ≫ c.mul =
      𝟙 _ ⊗≫ c.f ◁ (c.retract.r ▷ ((c.g ≫ c.f) ≫ c.g) ≫ 𝟙 Y ◁ (c.retract.r ▷ c.g)) ⊗≫
        𝟙 (c.f ≫ c.g) := by
    simp only [mul]
    bicategory
  have h2 : (c.f ≫ c.g) ◁ c.mul ≫ c.mul =
      𝟙 _ ⊗≫ c.f ◁ ((c.g ≫ c.f) ◁ (c.retract.r ▷ c.g) ≫ c.retract.r ▷ (𝟙 Y ≫ c.g)) ⊗≫
        𝟙 (c.f ≫ c.g) := by
    simp only [mul]
    bicategory
  rw [h1, h2, whisker_exchange]

/-- Coassociativity of the comultiplication induced by a condensation: for every condensation `c`,
`c.comul` on `c.f ≫ c.g` is coassociative (module `CategoryTheory.Idempotents.Condensation`).

Catalogue: qt-def-condensation-monad. -/
theorem comul_coassoc : c.comul ≫ c.comul ▷ (c.f ≫ c.g) ≫
    (α_ (c.f ≫ c.g) (c.f ≫ c.g) (c.f ≫ c.g)).hom = c.comul ≫ (c.f ≫ c.g) ◁ c.comul := by
  have h1 : c.comul ≫ c.comul ▷ (c.f ≫ c.g) ≫ (α_ (c.f ≫ c.g) (c.f ≫ c.g) (c.f ≫ c.g)).hom =
      𝟙 _ ⊗≫ c.f ◁ (𝟙 Y ◁ (c.retract.i ▷ c.g) ≫ c.retract.i ▷ ((c.g ≫ c.f) ≫ c.g)) ⊗≫
        𝟙 ((c.f ≫ c.g) ≫ ((c.f ≫ c.g) ≫ (c.f ≫ c.g))) := by
    simp only [comul]
    bicategory
  have h2 : c.comul ≫ (c.f ≫ c.g) ◁ c.comul =
      𝟙 _ ⊗≫ c.f ◁ (c.retract.i ▷ (𝟙 Y ≫ c.g) ≫ (c.g ≫ c.f) ◁ (c.retract.i ▷ c.g)) ⊗≫
        𝟙 ((c.f ≫ c.g) ≫ ((c.f ≫ c.g) ≫ (c.f ≫ c.g))) := by
    simp only [comul]
    bicategory
  rw [h1, h2, whisker_exchange]

/-- The right Frobenius law for the structure maps induced by a condensation: for every
condensation `c`, `c.comul` is a map of right `c.f ≫ c.g`-modules (module
`CategoryTheory.Idempotents.Condensation`).

Catalogue: qt-def-condensation-monad. -/
theorem frobenius_right : c.comul ▷ (c.f ≫ c.g) ≫ (α_ (c.f ≫ c.g) (c.f ≫ c.g) (c.f ≫ c.g)).hom ≫
    (c.f ≫ c.g) ◁ c.mul = c.mul ≫ c.comul := by
  have h1 : c.comul ▷ (c.f ≫ c.g) ≫ (α_ (c.f ≫ c.g) (c.f ≫ c.g) (c.f ≫ c.g)).hom ≫
      (c.f ≫ c.g) ◁ c.mul =
      𝟙 _ ⊗≫ c.f ◁ (c.retract.i ▷ ((c.g ≫ c.f) ≫ c.g) ≫ (c.g ≫ c.f) ◁ (c.retract.r ▷ c.g)) ⊗≫
        𝟙 ((c.f ≫ c.g) ≫ (c.f ≫ c.g)) := by
    simp only [mul, comul]
    bicategory
  have h2 : c.mul ≫ c.comul =
      𝟙 _ ⊗≫ c.f ◁ (𝟙 Y ◁ (c.retract.r ▷ c.g) ≫ c.retract.i ▷ (𝟙 Y ≫ c.g)) ⊗≫
        𝟙 ((c.f ≫ c.g) ≫ (c.f ≫ c.g)) := by
    simp only [mul, comul]
    bicategory
  rw [h1, h2, whisker_exchange]

/-- The left Frobenius law for the structure maps induced by a condensation: for every
condensation `c`, `c.comul` is a map of left `c.f ≫ c.g`-modules (module
`CategoryTheory.Idempotents.Condensation`).

Catalogue: qt-def-condensation-monad. -/
theorem frobenius_left : (c.f ≫ c.g) ◁ c.comul ≫ (α_ (c.f ≫ c.g) (c.f ≫ c.g) (c.f ≫ c.g)).inv ≫
    c.mul ▷ (c.f ≫ c.g) = c.mul ≫ c.comul := by
  have h1 : (c.f ≫ c.g) ◁ c.comul ≫ (α_ (c.f ≫ c.g) (c.f ≫ c.g) (c.f ≫ c.g)).inv ≫
      c.mul ▷ (c.f ≫ c.g) =
      𝟙 _ ⊗≫ c.f ◁ ((c.g ≫ c.f) ◁ (c.retract.i ▷ c.g) ≫ c.retract.r ▷ ((c.g ≫ c.f) ≫ c.g)) ⊗≫
        𝟙 ((c.f ≫ c.g) ≫ (c.f ≫ c.g)) := by
    simp only [mul, comul]
    bicategory
  have h2 : c.mul ≫ c.comul =
      𝟙 _ ⊗≫ c.f ◁ (c.retract.r ▷ (𝟙 Y ≫ c.g) ≫ 𝟙 Y ◁ (c.retract.i ▷ c.g)) ⊗≫
        𝟙 ((c.f ≫ c.g) ≫ (c.f ≫ c.g)) := by
    simp only [mul, comul]
    bicategory
  rw [h1, h2, whisker_exchange]

/-- Every condensation `c : X ↪ Y` induces a condensation monad on `c.f ≫ c.g` whose
multiplication and comultiplication are `c.mul` and `c.comul` (module
`CategoryTheory.Idempotents.Condensation`).

Catalogue: qt-def-condensation-monad. -/
theorem induces_condensationMonad :
    ∃ P : CondensationMonad (c.f ≫ c.g), P.mul = c.mul ∧ P.comul = c.comul :=
  ⟨{ mul := c.mul
     comul := c.comul
     mul_assoc := c.mul_assoc
     frobenius_right := c.frobenius_right
     frobenius_left := c.frobenius_left
     comul_mul := c.comul_mul }, rfl, rfl⟩

end CategoryTheory.Bicategory.Condensation
