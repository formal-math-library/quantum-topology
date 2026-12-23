/-
The P₀ algebra of polyvector fields on the plane.
-/
import Canon.FieldTheory.P0Algebra
import Mathlib.RingTheory.Derivation.Basic

/-!
# Derived critical loci in the plane

The main examples of P₀ algebras are the polyvector fields with the Schouten bracket and, for a
function `S`, the differential `{S, -}`: the functions on the derived critical locus of `S`. Here
they are written for two commuting derivations of a commutative algebra. As there are bivector
fields, whose degree is even, all the signs of a P₀ algebra are seen.

## Main results

* `Checks.CriticalLocus.isP0AlgebraOn`: the polyvector fields with differential `{S, -}` are a
  P₀ algebra.
* `Checks.CriticalLocus.schouten_function_bivector`: two elements of even degree with a bracket that
  does not change when they are exchanged.
-/

namespace Checks.CriticalLocus

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

variable (A) in
/-- A tuple `(f, u, v, w)` stands for `f + u ξ + v η + w ξ η`, where `ξ` and `η` are odd. -/
abbrev Polyvector : Type _ := A × A × A × A

variable (A) in
/-- The polyvector fields of degree `p`: functions have degree `0`, vector fields `-1` and bivector
fields `-2`. -/
def piece (p : ℤ) : Set (Polyvector A) :=
  {a | (p ≠ 0 → a.1 = 0) ∧ (p ≠ -1 → a.2.1 = 0 ∧ a.2.2.1 = 0) ∧ (p ≠ -2 → a.2.2.2 = 0)}

/-- The exterior product. -/
def wedge (a b : Polyvector A) : Polyvector A :=
  (a.1 * b.1, a.1 * b.2.1 + a.2.1 * b.1, a.1 * b.2.2.1 + a.2.2.1 * b.1,
    a.1 * b.2.2.2 + a.2.2.2 * b.1 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1)

/-- The derivative of the coefficients. -/
def along (D : Derivation R A A) (a : Polyvector A) : Polyvector A :=
  (D a.1, D a.2.1, D a.2.2.1, D a.2.2.2)

/-- The Schouten bracket of polyvector fields: the derivatives by `ξ` and `η` are taken from the
right in the first argument and from the left in the second. -/
def schouten (D D' : Derivation R A A) (a b : Polyvector A) : Polyvector A :=
  wedge (a.2.1, 0, -a.2.2.2, 0) (along D b) + wedge (a.2.2.1, a.2.2.2, 0, 0) (along D' b) -
    wedge (along D a) (b.2.1, 0, b.2.2.2, 0) - wedge (along D' a) (b.2.2.1, -b.2.2.2, 0, 0)

/-- The elements of a piece. -/
theorem piece_cases {p : ℤ} {a : Polyvector A} (h : a ∈ piece A p) :
    (p = 0 ∧ a = (a.1, 0, 0, 0)) ∨ (p = -1 ∧ a = (0, a.2.1, a.2.2.1, 0)) ∨
      (p = -2 ∧ a = (0, 0, 0, a.2.2.2)) ∨ a = 0 := by
  by_cases h0 : p = 0
  · exact .inl ⟨h0, Prod.ext rfl (Prod.ext (h.2.1 (by omega)).1
      (Prod.ext (h.2.1 (by omega)).2 (h.2.2 (by omega))))⟩
  by_cases h1 : p = -1
  · exact .inr (.inl ⟨h1, Prod.ext (h.1 h0) (Prod.ext rfl (Prod.ext rfl (h.2.2 (by omega))))⟩)
  by_cases h2 : p = -2
  · exact .inr (.inr (.inl ⟨h2, Prod.ext (h.1 h0)
      (Prod.ext (h.2.1 h1).1 (Prod.ext (h.2.1 h1).2 rfl))⟩))
  · exact .inr (.inr (.inr (Prod.ext (h.1 h0)
      (Prod.ext (h.2.1 h1).1 (Prod.ext (h.2.1 h1).2 (h.2.2 h2))))))

/-- Elements of even degree have no part with one odd variable, those of odd degree have no other
part. -/
theorem parity_cases {p : ℤ} {a : Polyvector A} (h : a ∈ piece A p) :
    (Even p ∧ ∃ f w, a = (f, 0, 0, w)) ∨ (¬Even p ∧ ∃ u v, a = (0, u, v, 0)) := by
  by_cases hp : Even p
  · have h1 : p ≠ -1 := by rintro rfl; exact absurd hp (by decide)
    exact .inl ⟨hp, a.1, a.2.2.2,
      Prod.ext rfl (Prod.ext (h.2.1 h1).1 (Prod.ext (h.2.1 h1).2 rfl))⟩
  · have h0 : p ≠ 0 := by rintro rfl; exact hp Even.zero
    have h2 : p ≠ -2 := by rintro rfl; exact hp (by decide)
    exact .inr ⟨hp, a.2.1, a.2.2.1,
      Prod.ext (h.1 h0) (Prod.ext rfl (Prod.ext rfl (h.2.2 h2)))⟩

/-- The sign of a degree. -/
theorem negOnePow_smul (k : ℤ) (a : Polyvector A) :
    k.negOnePow • a = if Even k then a else -a := by
  by_cases h : Even k
  · simp [Int.negOnePow_even k h, h]
  · simp [Int.negOnePow_odd k (Int.not_even_iff_odd.mp h), h]

/-- The product is graded commutative. -/
theorem wedge_comm {p q : ℤ} {a b : Polyvector A} (ha : a ∈ piece A p) (hb : b ∈ piece A q) :
    wedge a b = (p * q).negOnePow • wedge b a := by
  rw [negOnePow_smul]
  rcases parity_cases ha with ⟨hp, f, w, rfl⟩ | ⟨hp, u, v, rfl⟩ <;>
    rcases parity_cases hb with ⟨hq, g, z, rfl⟩ | ⟨hq, s, t, rfl⟩ <;>
      simp only [Int.even_mul, hp, hq, or_self, or_true, true_or, if_true, if_false] <;>
      ext <;> simp [wedge] <;> ring

variable (D D' : Derivation R A A)

/-- The components of the bracket. -/
theorem schouten_eq (f u v w f' u' v' w' : A) :
    schouten D D' (f, u, v, w) (f', u', v', w') =
      (u * D f' + v * D' f' - D f * u' - D' f * v',
        u * D u' + v * D' u' + w * D' f' - D u * u' - D' u * v' + D' f * w',
        u * D v' + v * D' v' - w * D f' - D v * u' - D' v * v' - D f * w',
        u * D w' + v * D' w' + w * D u' + w * D' v' - D w * u' - D' w * v' - D u * w' -
          D' v * w') := by
  ext <;> simp only [schouten, wedge, along, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub] <;> ring

/-- The bracket of a function with the bivector field `ξ η` is, in both orders, the Hamiltonian
vector field of the function. -/
theorem schouten_function_bivector (f : A) :
    schouten D D' (f, 0, 0, 0) (0, 0, 0, 1) = (0, D' f, -D f, 0) ∧
      schouten D D' (0, 0, 0, 1) (f, 0, 0, 0) = (0, D' f, -D f, 0) := by
  constructor <;> rw [schouten_eq] <;> simp

/-- The bracket is additive in the first argument. -/
theorem schouten_add_left (a a' b : Polyvector A) :
    schouten D D' (a + a') b = schouten D D' a b + schouten D D' a' b := by
  ext <;> simp [schouten, wedge, along] <;> ring

/-- The bracket commutes with scalars in the first argument. -/
theorem schouten_smul_left (r : R) (a b : Polyvector A) :
    schouten D D' (r • a) b = r • schouten D D' a b := by
  ext <;> simp [schouten, wedge, along, smul_sub, smul_add]

/-- The bracket is antisymmetric for the degrees shifted by one. -/
theorem schouten_comm {p q : ℤ} {a b : Polyvector A} (ha : a ∈ piece A p) (hb : b ∈ piece A q) :
    schouten D D' a b = -(((p + 1) * (q + 1)).negOnePow • schouten D D' b a) := by
  rw [negOnePow_smul]
  rcases parity_cases ha with ⟨hp, f, w, rfl⟩ | ⟨hp, u, v, rfl⟩ <;>
    rcases parity_cases hb with ⟨hq, g, z, rfl⟩ | ⟨hq, s, t, rfl⟩ <;>
      simp only [Int.even_mul, Int.even_add_one, hp, hq, not_true, not_false_iff, or_self,
        or_true, true_or, if_true, if_false, schouten_eq] <;>
      ext <;> simp only [Prod.fst_neg, Prod.snd_neg, map_zero] <;> ring

/-- The bracket is a derivation of the product. -/
theorem schouten_wedge {p q : ℤ} {a b : Polyvector A} (ha : a ∈ piece A p) (hb : b ∈ piece A q)
    (c : Polyvector A) : schouten D D' a (wedge b c) = wedge (schouten D D' a b) c +
      ((p + 1) * q).negOnePow • wedge b (schouten D D' a c) := by
  rw [negOnePow_smul]
  obtain ⟨f', u', v', w'⟩ := c
  rcases parity_cases ha with ⟨hp, f, w, rfl⟩ | ⟨hp, u, v, rfl⟩ <;>
    rcases parity_cases hb with ⟨hq, g, z, rfl⟩ | ⟨hq, s, t, rfl⟩ <;>
      simp only [Int.even_mul, Int.even_add_one, hp, hq, not_true, not_false_iff, or_self,
        or_true, true_or, if_true, if_false, wedge, schouten_eq] <;>
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, map_add, map_sub,
        map_zero, Derivation.leibniz, smul_eq_mul] <;> ring

/-- The Jacobi identity for two elements of even degree. -/
theorem jacobi_even (hD : ∀ f, D (D' f) = D' (D f)) (f w g z : A) (c : Polyvector A) :
    schouten D D' (f, 0, 0, w) (schouten D D' (g, 0, 0, z) c) =
      schouten D D' (schouten D D' (f, 0, 0, w) (g, 0, 0, z)) c -
        schouten D D' (g, 0, 0, z) (schouten D D' (f, 0, 0, w) c) := by
  obtain ⟨f', u', v', w'⟩ := c
  ext <;> simp only [schouten_eq, Prod.fst_sub, Prod.snd_sub, map_add, map_sub, map_zero,
    Derivation.leibniz, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, sub_zero, hD] <;> ring

/-- The Jacobi identity for a vector field and any polyvector field. -/
theorem jacobi_vector (hD : ∀ f, D (D' f) = D' (D f)) (u v : A) (b c : Polyvector A) :
    schouten D D' (0, u, v, 0) (schouten D D' b c) =
      schouten D D' (schouten D D' (0, u, v, 0) b) c +
        schouten D D' b (schouten D D' (0, u, v, 0) c) := by
  obtain ⟨g, s, t, z⟩ := b
  obtain ⟨f', u', v', w'⟩ := c
  ext <;> simp only [schouten_eq, Prod.fst_add, Prod.snd_add, map_add, map_sub, map_zero,
    Derivation.leibniz, smul_eq_mul, zero_mul, add_zero, sub_zero, hD] <;> ring

/-- The Jacobi identity. -/
theorem jacobi (hD : ∀ f, D (D' f) = D' (D f)) {p q : ℤ} {a b : Polyvector A}
    (ha : a ∈ piece A p) (hb : b ∈ piece A q) (c : Polyvector A) :
    schouten D D' a (schouten D D' b c) = schouten D D' (schouten D D' a b) c +
      ((p + 1) * (q + 1)).negOnePow • schouten D D' b (schouten D D' a c) := by
  rw [negOnePow_smul]
  rcases parity_cases ha with ⟨hp, f, w, rfl⟩ | ⟨hp, u, v, rfl⟩
  · rcases parity_cases hb with ⟨hq, g, z, rfl⟩ | ⟨hq, s, t, rfl⟩
    · simp only [Int.even_mul, Int.even_add_one, hp, hq, not_true, or_self, if_false]
      rw [jacobi_even D D' hD, sub_eq_add_neg]
    · simp only [Int.even_mul, Int.even_add_one, hq, not_false_iff, or_true, if_true]
      have h := schouten_comm D D' hb ha
      rw [negOnePow_smul, if_pos (Int.even_mul.2 (.inl (Int.even_add_one.2 hq)))] at h
      have h1 := schouten_smul_left D D' (-1 : R) (schouten D D' (f, 0, 0, w) (0, s, t, 0)) c
      rw [neg_one_smul, neg_one_smul, ← h] at h1
      rw [jacobi_vector D D' hD s t, h1]
      abel
  · simp only [Int.even_mul, Int.even_add_one, hp, not_false_iff, true_or, if_true]
    exact jacobi_vector D D' hD u v b c

/-- Degrees add under the product. -/
theorem wedge_mem {p q : ℤ} {a b : Polyvector A} (ha : a ∈ piece A p) (hb : b ∈ piece A q) :
    wedge a b ∈ piece A (p + q) := by
  rcases piece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
    rcases piece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
      (rw [ea, eb]; simp [piece, wedge])

/-- The bracket raises the degree by one. -/
theorem schouten_mem {p q : ℤ} {a b : Polyvector A} (ha : a ∈ piece A p) (hb : b ∈ piece A q) :
    schouten D D' a b ∈ piece A (p + q + 1) := by
  rcases piece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
    rcases piece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
      (rw [ea, eb]; simp [piece, schouten, wedge, along])

/-- **Derived critical loci are P₀ algebras.** The polyvector fields with the exterior product, the
Schouten bracket and the differential `{S, -}` of a function `S`. -/
theorem isP0AlgebraOn (hD : ∀ f, D (D' f) = D' (D f)) (S : A) :
    IsP0AlgebraOn R (piece A) (1, 0, 0, 0) wedge (schouten D D' (S, 0, 0, 0))
      (schouten D D') := by
  have hS : ((S, 0, 0, 0) : Polyvector A) ∈ piece A 0 := by simp [piece]
  exact {
    zero_mem := fun p => by simp [piece]
    add_mem := fun p a ha b hb => ⟨fun h => by simp [ha.1 h, hb.1 h],
      fun h => by simp [ha.2.1 h, hb.2.1 h], fun h => by simp [ha.2.2 h, hb.2.2 h]⟩
    smul_mem := fun p r a ha =>
      ⟨fun h => by simp [ha.1 h], fun h => by simp [ha.2.1 h], fun h => by simp [ha.2.2 h]⟩
    one_mem := by simp [piece]
    mul_mem := fun p q a ha b hb => wedge_mem ha hb
    d_mem := fun p a ha => by simpa using schouten_mem D D' hS ha
    add_mul := fun p q a ha a' ha' b hb => by ext <;> simp [wedge] <;> ring
    smul_mul := fun p q r a ha b hb => by ext <;> simp [wedge, smul_sub, smul_add]
    one_mul := fun p a ha => by ext <;> simp [wedge]
    mul_assoc := fun p q r a ha b hb c hc => by ext <;> simp [wedge] <;> ring
    mul_comm := fun p q a ha b hb => wedge_comm ha hb
    d_add := fun p a ha b hb => by ext <;> simp [schouten, wedge, along] <;> ring
    d_smul := fun p r a ha => by ext <;> simp [schouten, wedge, along, smul_sub]
    d_d := fun p a ha => by ext <;> simp [schouten, wedge, along]; ring
    d_mul := fun p q a ha b hb => by simpa using schouten_wedge D D' hS ha b
    br_mem := fun p q a ha b hb => schouten_mem D D' ha hb
    add_br := fun p q a ha a' ha' b hb => schouten_add_left D D' a a' b
    smul_br := fun p q r a ha b hb => schouten_smul_left D D' r a b
    br_comm := fun p q a ha b hb => schouten_comm D D' ha hb
    br_mul := fun p q r a ha b hb c hc => schouten_wedge D D' ha hb c
    jacobi := fun p q r a ha b hb c hc => jacobi D D' hD ha hb c
    d_br := fun p q a ha b hb => by simpa using jacobi D D' hD hS ha b }

end Checks.CriticalLocus
