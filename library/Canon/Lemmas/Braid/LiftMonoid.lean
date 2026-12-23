/-
Homomorphisms from a braid group to a monoid.
-/
import Canon.Lemmas.Braid.Basic

/-!
# Homomorphisms from a braid group to a monoid

Invertible elements of a monoid that satisfy far commutation and the braid relation define a
homomorphism from the braid group to the monoid.

## Main definitions

* `Braid.BraidGroup.liftMonoid`: the homomorphism with given values on the Artin generators.
-/

namespace Braid

namespace BraidGroup

variable {n : ℕ} {M : Type*} [Monoid M]

/-- The universal property of Artin's presentation for a monoid: invertible elements `f i` of a
monoid that satisfy far commutation and the braid relation define a homomorphism from the braid
group on `n` strands to the monoid, which sends the generator `σ i` to `f i`. -/
noncomputable def liftMonoid (f : Fin (n - 1) → M) (hu : ∀ i, IsUnit (f i))
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) :
    BraidGroup n →* M :=
  (Units.coeHom M).comp (lift (fun i => (hu i).unit)
    (fun i j h => Units.ext (hcomm i j h)) (fun i j h => Units.ext (hbraid i j h)))

/-- The homomorphism to a monoid sends the generator `σ i` to the given element `f i`. -/
@[simp]
theorem liftMonoid_σ (f : Fin (n - 1) → M) (hu : ∀ i, IsUnit (f i))
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j)
    (i : Fin (n - 1)) : liftMonoid f hu hcomm hbraid (σ i) = f i := by
  unfold liftMonoid
  rw [MonoidHom.comp_apply, lift_σ]
  rfl

end BraidGroup

end Braid
