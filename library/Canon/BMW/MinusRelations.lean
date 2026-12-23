import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Nat.Dist

/-!
# The relations of the algebra with the skein relation `g - g⁻¹ = z (e - 1)`

## Main definitions

* `BWMAlgebra.Relations`: the relations of Goodman and Hauschild for units `G i` and elements
  `E i` of any algebra over the ground ring.
-/

namespace BWMAlgebra

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) {n : ℕ}

/-- The relations (2) to (7) of Goodman and Hauschild for units `G i` and elements `E i` of an
`R`-algebra; their relation (1) says that the `G i` are units.  Such a family is
the same as the images of the generators under an algebra map out of the algebra `W_n`
(`BWMAlgebra.lift`).

See more: goodman-hauschild-affine-bmw p.15
Convention: indices start at `0`; `δ` and `z` are any elements of `R`, as for `BWMAlgebra`. -/
structure Relations {A : Type*} [Ring A] [Algebra R A] (G : Fin (n - 1) → Aˣ)
    (E : Fin (n - 1) → A) : Prop where
  e_mul_e : ∀ i, E i * E i = δ • E i
  braid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → (G i : A) * G j * G i = G j * G i * G j
  g_comm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → (G i : A) * G j = G j * G i
  g_e_comm : ∀ i j : Fin (n - 1), 2 ≤ Nat.dist i.val j.val → (G i : A) * E j = E j * G i
  e_comm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → E i * E j = E j * E i
  e_e_e : ∀ i j : Fin (n - 1), Nat.dist i.val j.val = 1 → E i * E j * E i = E i
  g_g_e : ∀ i j : Fin (n - 1), Nat.dist i.val j.val = 1 → (G i : A) * G j * E i = E j * E i
  e_g_g : ∀ i j : Fin (n - 1), Nat.dist i.val j.val = 1 → E i * (G j : A) * G i = E i * E j
  skein : ∀ i, (G i : A) - ((G i)⁻¹ : Aˣ) = z • (E i - 1)
  g_mul_e : ∀ i, (G i : A) * E i = ((lam⁻¹ : Rˣ) : R) • E i
  e_mul_g : ∀ i, E i * (G i : A) = ((lam⁻¹ : Rˣ) : R) • E i
  e_g_e : ∀ i j : Fin (n - 1), Nat.dist i.val j.val = 1 → E i * (G j : A) * E i = (lam : R) • E i

end BWMAlgebra
