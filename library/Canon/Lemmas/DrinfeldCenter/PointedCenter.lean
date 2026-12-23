import Canon.Lemmas.TensorCat.Pointed
import Canon.Lemmas.DrinfeldCenter.LeftDual
import Canon.TensorCat.DrinfeldCenter

/-!
# Objects of the Drinfeld centre of the pointed category of a bicharacter

In the category `TensorCat.Pointed b` of an abelian group `G` with scalars in a commutative ring
`R`, every object has degree in `G` and every morphism is a scalar.  Each element `g` of `G`
with a character `χ : G → Rˣ` gives an object of the Drinfeld centre: the object of degree `g`
whose half-braiding with the object of degree `u` is the scalar `χ u`.  These objects are the
test objects for structures on the Drinfeld centre.

* `TensorCat.Pointed.rigidCategory`: left duals, next to the right duals of the category.
* `TensorCat.Pointed.charObj`: the object of the centre of an element and a character.
* `TensorCat.Pointed.scalar_rotate`, `scalar_rotateLeft`: bending a morphism along a dual pair
  keeps its scalar.
-/

universe v u

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- The object of degree `-x` is a left dual of the object of degree `x`, with evaluation and
coevaluation of scalar one. -/
@[reducible]
def exactPairingNeg (x : Pointed b) : ExactPairing (⟨-x.deg⟩ : Pointed b) x where
  coevaluation' := ofScalar 1 (by simp)
  evaluation' := ofScalar 1 (by simp)
  coevaluation_evaluation' := hom_ext (by simp)
  evaluation_coevaluation' := hom_ext (by simp)

/-- The pointed category is rigid: the object of degree `-x` is a right dual and a left dual of
the object of degree `x`.  The right duals are those of the category. -/
@[reducible]
def rigidCategory : RigidCategory (Pointed b) where
  leftDual x := { leftDual := ⟨-x.deg⟩, exact := exactPairingNeg x }

/-- Bending a morphism along the pairing of an object with its right dual does not change its
scalar. -/
theorem scalar_rotate (x : Pointed b) {z : Pointed b} (m : z ⊗ x ⟶ x ⊗ z) :
    scalar (ExactPairing.rotate x xᘁ m) = scalar m := by
  rw [ExactPairing.rotate_eq_comp]
  simp

section LeftDual

attribute [local instance] rigidCategory

/-- The left dual of the object of degree `x` has degree `-x`. -/
@[simp]
theorem deg_leftDual (x : Pointed b) : (ᘁx : Pointed b).deg = -x.deg :=
  rfl

/-- The coevaluation of the left dual has scalar one. -/
@[simp]
theorem scalar_coevaluation_leftDual (x : Pointed b) : scalar (η_ (ᘁx) x) = 1 :=
  rfl

/-- The evaluation of the left dual has scalar one. -/
@[simp]
theorem scalar_evaluation_leftDual (x : Pointed b) : scalar (ε_ (ᘁx) x) = 1 :=
  rfl

/-- Bending a morphism to the left along the pairing of the left dual of an object with the
object does not change its scalar. -/
theorem scalar_rotateLeft (x : Pointed b) {z : Pointed b} (m : x ⊗ z ⟶ z ⊗ x) :
    scalar (ExactPairing.rotateLeft x (ᘁx) m) = scalar m := by
  simp [ExactPairing.rotateLeft]

end LeftDual

/-- The object of the Drinfeld centre of the pointed category given by the object of degree
`g` and the half-braiding with the object of degree `u` of scalar `χ u`, for a character `χ`
of `G` with values in the units of `R`. -/
def charObj (g : G) (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) :
    DrinfeldCenter (Pointed b) :=
  DrinfeldCenter.mk ⟨g⟩
    { β := fun u => isoOfUnit (χ u.deg) (add_comm _ _)
      monoidal := fun u u' => hom_ext (by simp [hχ])
      naturality := fun {u u'} f => hom_ext (by
        by_cases h : u.deg = u'.deg
        · simp only [scalar_comp, scalar_whiskerLeft, scalar_whiskerRight, scalar_isoOfUnit_hom]
          rw [h, mul_comm]
        · simp [scalar_eq_zero f h]) }

variable (g : G) (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v)

/-- The underlying object of `charObj g χ` has degree `g`. -/
@[simp]
theorem forget_obj_charObj :
    (DrinfeldCenter.forget (Pointed b)).obj (charObj g χ hχ) = ⟨g⟩ :=
  rfl

/-- The half-braiding of `charObj g χ` with an object of degree `u` has scalar `χ u`. -/
@[simp]
theorem scalar_halfBraiding_charObj_hom (u : Pointed b) :
    scalar (DrinfeldCenter.halfBraiding (charObj g χ hχ) u).hom = χ u.deg :=
  rfl

/-- The inverse half-braiding of `charObj g χ` with an object of degree `u` has scalar
`(χ u)⁻¹`. -/
@[simp]
theorem scalar_halfBraiding_charObj_inv (u : Pointed b) :
    scalar (DrinfeldCenter.halfBraiding (charObj g χ hχ) u).inv = ↑(χ u.deg)⁻¹ :=
  rfl

end Pointed

end TensorCat
