/-
The two discs that bound the circle, their gluing, and their Euler weights.
-/
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.EulerCharExamples
import Canon.Lemmas.Bordism.SurfaceWeight

/-!
# The sphere as a gluing of two discs

The disc is a surface with boundary the circle, and the disc with the opposite orientation is a
surface with boundary the circle with the opposite orientation.  Read as surfaces with boundaries
`∅ ⊔ S¹` and `∅ ⊔ S̄¹`, they can be glued along the circle; the result is a sphere.  For
`ℓ = 1 / 2` the Euler weight of each disc is `exp κ`, and that of the sphere is `exp (2 * κ)`.
-/

open CategoryTheory MonoidalCategory AlgebraicTopology

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- The class of the disc, as a surface with boundary `∅ ⊔ S¹`. -/
def discEnd : Hom (empty 1) ((empty 1).sum circle) :=
  (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ (λ_ circle).inv

/-- The class of the disc with the opposite orientation, as a surface with boundary
`∅ ⊔ S̄¹`. -/
def discEndOpposite : Hom (empty 1) ((empty 1).sum circle.reverse) :=
  ((Hom.mk disc).opposite : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle.reverse) ≫
    (λ_ circle.reverse).inv

variable {κ : ℂ}

/-- The disc has weight `exp κ` for `ℓ = 1 / 2`: its Euler characteristic is `1`, and that of
its boundary is `0`. -/
theorem eulerWeight_disc : eulerWeight κ (1 / 2) disc = Complex.exp κ := by
  simp only [eulerWeight, eulerCharacteristic_disc, eulerCharacteristic_circle,
    ClosedOrientedManifold.eulerCharacteristic_empty]
  congr 1
  push_cast
  ring

/-- The class `discEnd` of the disc has weight `exp κ` for `ℓ = 1 / 2`. -/
theorem eulerWeight_discEnd : discEnd.eulerWeight κ (1 / 2) = Complex.exp κ := by
  have h : Hom.eulerWeight κ (1 / 2) (Hom.mk disc) = Complex.exp κ := eulerWeight_disc
  rw [discEnd, Hom.eulerWeight_categoryComp, leftUnitor_eq, isoOfDiffeo_inv,
    Hom.eulerWeight_ofDiffeo, mul_one, h]

/-- The class `discEndOpposite` of the disc with the opposite orientation has weight `exp κ` for `ℓ
= 1 / 2`. -/
theorem eulerWeight_discEndOpposite : discEndOpposite.eulerWeight κ (1 / 2) = Complex.exp κ := by
  have h : Hom.eulerWeight κ (1 / 2) (Hom.mk disc) = Complex.exp κ := eulerWeight_disc
  rw [discEndOpposite, Hom.eulerWeight_categoryComp, leftUnitor_eq, isoOfDiffeo_inv,
    Hom.eulerWeight_ofDiffeo, mul_one, Hom.eulerWeight_opposite, h]

/-- The sphere, the gluing of the two discs along the circle, has weight `exp (2 * κ)` for
`ℓ = 1 / 2`: its Euler characteristic is `2`. -/
theorem eulerWeight_discEnd_glueAlong :
    (discEnd.glueAlong discEndOpposite).eulerWeight κ (1 / 2) = Complex.exp (2 * κ) := by
  rw [Hom.eulerWeight_glueAlong, eulerWeight_discEnd, eulerWeight_discEndOpposite,
    ← Complex.exp_add, two_mul]

end BordismB
