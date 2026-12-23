import Mathlib.Algebra.Order.Group.Synonym
import Mathlib.Algebra.Tropical.BigOperators

/-!
# The elements of a tropical semifield with the maximum as sum

For an ordered abelian group `A`, the tropical semifield `A^t` of Fock and Goncharov is `A` with
the sum of `A` as product and the maximum as sum.  It is `Tropical Aᵒᵈ`, the tropical numbers on
the order dual of `A`, whose sum is the minimum of the dual order.  This file names its
elements and gives its operations on them.
-/

namespace Cluster

variable {A : Type*}

/-- The element `a` of the tropical semifield `A^t`, the type `A` with the sum as product and
the maximum as sum. -/
def maxPlus (a : A) : Tropical Aᵒᵈ :=
  Tropical.trop (OrderDual.toDual a)

/-- The map `maxPlus` from `A` to the tropical semifield `Tropical Aᵒᵈ` is injective. -/
theorem maxPlus_injective : Function.Injective (maxPlus : A → Tropical Aᵒᵈ) :=
  fun _ _ h => OrderDual.toDual.injective (Tropical.trop_injective h)

/-- The map `maxPlus` from `A` to the tropical semifield `Tropical Aᵒᵈ` is surjective. -/
theorem maxPlus_surjective : Function.Surjective (maxPlus : A → Tropical Aᵒᵈ) :=
  fun x => ⟨OrderDual.ofDual (Tropical.untrop x), rfl⟩

/-- The elements `maxPlus a` and `maxPlus b` of the tropical semifield are equal exactly when `a =
b`. -/
theorem maxPlus_inj {a b : A} : maxPlus a = maxPlus b ↔ a = b :=
  maxPlus_injective.eq_iff

/-- The product of `A^t` is the sum of `A`. -/
theorem maxPlus_mul [Add A] (a b : A) : maxPlus a * maxPlus b = maxPlus (a + b) :=
  rfl

/-- The sum of `A^t` is the maximum of `A`. -/
theorem maxPlus_add [LinearOrder A] (a b : A) : maxPlus a + maxPlus b = maxPlus (max a b) :=
  (Tropical.trop_min (R := Aᵒᵈ) _ _).symm

/-- The unit of `A^t` is the zero of `A`. -/
theorem maxPlus_zero [Zero A] : maxPlus (0 : A) = 1 :=
  rfl

/-- The inverse of `A^t` is the negative of `A`. -/
theorem maxPlus_inv [Neg A] (a : A) : (maxPlus a)⁻¹ = maxPlus (-a) :=
  rfl

/-- The powers of `A^t` are the multiples of `A`. -/
theorem maxPlus_pow [AddMonoid A] (a : A) (n : ℕ) : maxPlus a ^ n = maxPlus (n • a) :=
  rfl

/-- The powers of `A^t` with integer exponents are the multiples of `A`. -/
theorem maxPlus_zpow [AddGroup A] (a : A) (n : ℤ) : maxPlus a ^ n = maxPlus (n • a) :=
  rfl

/-- The finite products of `A^t` are the finite sums of `A`. -/
theorem prod_maxPlus [AddCommMonoid A] {ι : Type*} (s : Finset ι) (a : ι → A) :
    ∏ i ∈ s, maxPlus (a i) = maxPlus (∑ i ∈ s, a i) :=
  (trop_sum (R := Aᵒᵈ) s fun i => OrderDual.toDual (a i)).symm

end Cluster
