/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Poisson.PolynomialBracket
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NoncommRing

/-!
# Quadratic Poisson brackets of matrix entries

For two matrices `ρ` and `τ` on the square of a free module, the table
`{U₁, U₂} = ρ U₁ U₂ - U₁ U₂ τ` on the entries of a generic matrix `U` extends to a Poisson bracket
of the polynomials in the entries, as soon as `ρ` and `τ` solve the classical Yang–Baxter equation
and `U₁ U₂` exchanges their symmetric parts. For `τ = ρ` this is the Sklyanin bracket. The standard
r-matrix of `gl m` is an example.

## Main results

* `ComplementaryLemmas.Sklyanin.exists_poissonAlgebra`: the Poisson bracket with these values.
* `yangBaxter_standard`, `standard_add_flip`: the standard r-matrix solves the equation, and its
  symmetric part is twice the flip.
* `table_standard`: the values of its bracket on the entries.
-/

open MvPolynomial
open scoped Kronecker

noncomputable section

namespace ComplementaryLemmas.Sklyanin

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

section Legs

variable {A : Type*} [CommRing A]

/-- The matrix `r` on the first two factors of three. -/
def leg₁₂ (r : Matrix (n × n) (n × n) A) : Matrix (n × n × n) (n × n × n) A :=
  .of fun x y => r (x.1, x.2.1) (y.1, y.2.1) * (1 : Matrix n n A) x.2.2 y.2.2

/-- The matrix `r` on the first and the third factor of three. -/
def leg₁₃ (r : Matrix (n × n) (n × n) A) : Matrix (n × n × n) (n × n × n) A :=
  .of fun x y => r (x.1, x.2.2) (y.1, y.2.2) * (1 : Matrix n n A) x.2.1 y.2.1

/-- The matrix `r` on the last two factors of three. -/
def leg₂₃ (r : Matrix (n × n) (n × n) A) : Matrix (n × n × n) (n × n × n) A :=
  .of fun x y => r x.2 y.2 * (1 : Matrix n n A) x.1 y.1

/-- The left side of the classical Yang–Baxter equation
`[r₁₂, r₂₃] + [r₁₂, r₁₃] + [r₁₃, r₂₃] = 0`. -/
def yangBaxter (r : Matrix (n × n) (n × n) A) : Matrix (n × n × n) (n × n × n) A :=
  (leg₁₂ r * leg₂₃ r - leg₂₃ r * leg₁₂ r) + (leg₁₂ r * leg₁₃ r - leg₁₃ r * leg₁₂ r) +
    (leg₁₃ r * leg₂₃ r - leg₂₃ r * leg₁₃ r)

theorem leg₁₂_mul_apply (r : Matrix (n × n) (n × n) A) (M : Matrix (n × n × n) (n × n × n) A)
    (a b c : n) (y : n × n × n) :
    (leg₁₂ r * M) (a, b, c) y = ∑ e, ∑ f, r (a, b) (e, f) * M (e, f, c) y := by
  simp [leg₁₂, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem leg₁₃_mul_apply (r : Matrix (n × n) (n × n) A) (M : Matrix (n × n × n) (n × n × n) A)
    (a b c : n) (y : n × n × n) :
    (leg₁₃ r * M) (a, b, c) y = ∑ e, ∑ f, r (a, c) (e, f) * M (e, b, f) y := by
  simp [leg₁₃, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem leg₂₃_mul_apply (r : Matrix (n × n) (n × n) A) (M : Matrix (n × n × n) (n × n × n) A)
    (a b c : n) (y : n × n × n) :
    (leg₂₃ r * M) (a, b, c) y = ∑ e, ∑ f, r (b, c) (e, f) * M (a, e, f) y := by
  simp [leg₂₃, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem mul_leg₁₂_apply (r : Matrix (n × n) (n × n) A) (M : Matrix (n × n × n) (n × n × n) A)
    (a b c : n) (x : n × n × n) :
    (M * leg₁₂ r) x (a, b, c) = ∑ e, ∑ f, M x (e, f, c) * r (e, f) (a, b) := by
  simp [leg₁₂, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem mul_leg₁₃_apply (r : Matrix (n × n) (n × n) A) (M : Matrix (n × n × n) (n × n × n) A)
    (a b c : n) (x : n × n × n) :
    (M * leg₁₃ r) x (a, b, c) = ∑ e, ∑ f, M x (e, b, f) * r (e, f) (a, c) := by
  simp [leg₁₃, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem mul_leg₂₃_apply (r : Matrix (n × n) (n × n) A) (M : Matrix (n × n × n) (n × n × n) A)
    (a b c : n) (x : n × n × n) :
    (M * leg₂₃ r) x (a, b, c) = ∑ e, ∑ f, M x (a, e, f) * r (e, f) (b, c) := by
  simp [leg₂₃, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- The identity behind the Jacobi identity: the commutators of the operators
`T ↦ ρᵢⱼ T - T τᵢⱼ` are those of the Yang–Baxter equation. -/
theorem jacobi_matrix {S : Type*} [Ring S] (a b c a' b' c' T : S)
    (h : a * c - c * a + (a * b - b * a) + (b * c - c * b) = 0)
    (h' : a' * c' - c' * a' + (a' * b' - b' * a') + (b' * c' - c' * b') = 0) :
    (c * ((a * T - T * a') + (b * T - T * b')) - ((a * T - T * a') + (b * T - T * b')) * c') =
      (a * ((b * T - T * b') + (c * T - T * c')) - ((b * T - T * b') + (c * T - T * c')) * a') +
        (b * ((c * T - T * c') - (a * T - T * a')) -
          ((c * T - T * c') - (a * T - T * a')) * b') := by
  have key : (c * ((a * T - T * a') + (b * T - T * b')) -
        ((a * T - T * a') + (b * T - T * b')) * c') -
      ((a * ((b * T - T * b') + (c * T - T * c')) - ((b * T - T * b') + (c * T - T * c')) * a') +
        (b * ((c * T - T * c') - (a * T - T * a')) -
          ((c * T - T * c') - (a * T - T * a')) * b')) =
      T * (a' * c' - c' * a' + (a' * b' - b' * a') + (b' * c' - c' * b')) -
        (a * c - c * a + (a * b - b * a) + (b * c - c * b)) * T := by
    noncomm_ring
  rw [h, h', mul_zero, zero_mul, sub_zero] at key
  exact sub_eq_zero.1 key

theorem leg₁₂_map {B : Type*} [CommRing B] (f : A →+* B) (r : Matrix (n × n) (n × n) A) :
    leg₁₂ (f.mapMatrix r) = f.mapMatrix (leg₁₂ r) := by
  ext x y
  by_cases h : x.2.2 = y.2.2 <;> simp [leg₁₂, Matrix.one_apply, h]

theorem leg₁₃_map {B : Type*} [CommRing B] (f : A →+* B) (r : Matrix (n × n) (n × n) A) :
    leg₁₃ (f.mapMatrix r) = f.mapMatrix (leg₁₃ r) := by
  ext x y
  by_cases h : x.2.1 = y.2.1 <;> simp [leg₁₃, Matrix.one_apply, h]

theorem leg₂₃_map {B : Type*} [CommRing B] (f : A →+* B) (r : Matrix (n × n) (n × n) A) :
    leg₂₃ (f.mapMatrix r) = f.mapMatrix (leg₂₃ r) := by
  ext x y
  by_cases h : x.1 = y.1 <;> simp [leg₂₃, Matrix.one_apply, h]

theorem yangBaxter_map {B : Type*} [CommRing B] (f : A →+* B) (r : Matrix (n × n) (n × n) A) :
    yangBaxter (f.mapMatrix r) = f.mapMatrix (yangBaxter r) := by
  simp only [yangBaxter, leg₁₂_map, leg₁₃_map, leg₂₃_map, map_add, map_sub, map_mul]

end Legs

section Table

/-- A matrix of constants, as a matrix of polynomials in the entries. -/
abbrev const (ρ : Matrix (n × n) (n × n) R) :
    Matrix (n × n) (n × n) (MvPolynomial (n × n) R) :=
  (C : R →+* MvPolynomial (n × n) R).mapMatrix ρ

/-- The matrix `U₁ U₂` for the generic matrix `U`. -/
def double : Matrix (n × n) (n × n) (MvPolynomial (n × n) R) :=
  .of fun x y => X (x.1, y.1) * X (x.2, y.2)

/-- The matrix `U₁ U₂ U₃`. -/
def triple : Matrix (n × n × n) (n × n × n) (MvPolynomial (n × n) R) :=
  .of fun x y => X (x.1, y.1) * (X (x.2.1, y.2.1) * X (x.2.2, y.2.2))

/-- The value `{U_{ab}, U_{cd}}` of the bracket `{U₁, U₂} = ρ U₁ U₂ - U₁ U₂ τ`. -/
def table (ρ τ : Matrix (n × n) (n × n) R) (v w : n × n) : MvPolynomial (n × n) R :=
  (const ρ * double - double * const τ : Matrix (n × n) (n × n) (MvPolynomial (n × n) R))
    (v.1, w.1) (v.2, w.2)

omit [Fintype n] [DecidableEq n] in
theorem double_eq : (double : Matrix (n × n) (n × n) (MvPolynomial (n × n) R)) =
    (Matrix.of fun a b => X (a, b) : Matrix n n (MvPolynomial (n × n) R)) ⊗ₖ
      (Matrix.of fun a b => X (a, b) : Matrix n n (MvPolynomial (n × n) R)) := by
  ext x y
  simp [double]

variable (ρ τ : Matrix (n × n) (n × n) R)

theorem table_apply (a b c d : n) :
    table ρ τ (a, b) (c, d) = ∑ e, ∑ f, C (ρ (a, c) (e, f)) * (X (e, b) * X (f, d)) -
      ∑ e, ∑ f, X (a, e) * X (c, f) * C (τ (e, f) (b, d)) := by
  simp [table, double, Matrix.mul_apply, Fintype.sum_prod_type]

theorem comm₁₂_apply (a b c a' b' c' : n) :
    (leg₁₂ (const ρ) * triple - triple * leg₁₂ (const τ) :
      Matrix (n × n × n) (n × n × n) (MvPolynomial (n × n) R)) (a, b, c) (a', b', c') =
      table ρ τ (a, a') (b, b') * X (c, c') := by
  rw [Matrix.sub_apply, leg₁₂_mul_apply, mul_leg₁₂_apply, table_apply, sub_mul, Finset.sum_mul,
    Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;> rw [Finset.sum_mul] <;>
    refine Finset.sum_congr rfl fun f _ => ?_ <;> simp only [triple, Matrix.of_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply] <;> ring

theorem comm₁₃_apply (a b c a' b' c' : n) :
    (leg₁₃ (const ρ) * triple - triple * leg₁₃ (const τ) :
      Matrix (n × n × n) (n × n × n) (MvPolynomial (n × n) R)) (a, b, c) (a', b', c') =
      table ρ τ (a, a') (c, c') * X (b, b') := by
  rw [Matrix.sub_apply, leg₁₃_mul_apply, mul_leg₁₃_apply, table_apply, sub_mul, Finset.sum_mul,
    Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;> rw [Finset.sum_mul] <;>
    refine Finset.sum_congr rfl fun f _ => ?_ <;> simp only [triple, Matrix.of_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply] <;> ring

theorem comm₂₃_apply (a b c a' b' c' : n) :
    (leg₂₃ (const ρ) * triple - triple * leg₂₃ (const τ) :
      Matrix (n × n × n) (n × n × n) (MvPolynomial (n × n) R)) (a, b, c) (a', b', c') =
      table ρ τ (b, b') (c, c') * X (a, a') := by
  rw [Matrix.sub_apply, leg₂₃_mul_apply, mul_leg₂₃_apply, table_apply, sub_mul, Finset.sum_mul,
    Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;> rw [Finset.sum_mul] <;>
    refine Finset.sum_congr rfl fun f _ => ?_ <;> simp only [triple, Matrix.of_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply] <;> ring

/-- A bracket with a value of the table expands over the two products in it. -/
theorem polyBracket_table (p : MvPolynomial (n × n) R) (a b c d : n) :
    PoissonAlgebra.polyBracket (table ρ τ) p (table ρ τ (a, b) (c, d)) =
      (∑ e, ∑ f, C (ρ (a, c) (e, f)) *
        (X (e, b) * PoissonAlgebra.polyBracket (table ρ τ) p (X (f, d)) +
          X (f, d) * PoissonAlgebra.polyBracket (table ρ τ) p (X (e, b)))) -
      ∑ e, ∑ f, (X (a, e) * PoissonAlgebra.polyBracket (table ρ τ) p (X (c, f)) +
          X (c, f) * PoissonAlgebra.polyBracket (table ρ τ) p (X (a, e))) *
            C (τ (e, f) (b, d)) := by
  rw [table_apply, map_sub, map_sum, map_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;> rw [map_sum] <;>
    refine Finset.sum_congr rfl fun f _ => ?_ <;>
    simp only [PoissonAlgebra.polyBracket_mul_right, PoissonAlgebra.polyBracket_C_right] <;> ring

variable {ρ τ}

/-- The Jacobi identity on the entries. -/
theorem jacobi_entries (hc : ∀ v w, table ρ τ v w = -table ρ τ w v)
    (hρ : yangBaxter ρ = 0) (hτ : yangBaxter τ = 0) (u v w : n × n) :
    PoissonAlgebra.polyBracket (table ρ τ) (X u) (table ρ τ v w) =
      PoissonAlgebra.polyBracket (table ρ τ) (table ρ τ u v) (X w) +
        PoissonAlgebra.polyBracket (table ρ τ) (X v) (table ρ τ u w) := by
  obtain ⟨a, a'⟩ := u
  obtain ⟨b, b'⟩ := v
  obtain ⟨c, c'⟩ := w
  have hρ' := yangBaxter_map (C : R →+* MvPolynomial (n × n) R) ρ
  have hτ' := yangBaxter_map (C : R →+* MvPolynomial (n × n) R) τ
  rw [hρ, map_zero] at hρ'
  rw [hτ, map_zero] at hτ'
  have key := congrFun (congrFun (jacobi_matrix _ _ _ _ _ _ triple hρ' hτ') (a, b, c))
    (a', b', c')
  rw [PoissonAlgebra.polyBracket_swap hc (table ρ τ (a, a') (b, b')), polyBracket_table,
    polyBracket_table, polyBracket_table]
  simp only [PoissonAlgebra.polyBracket_X_X hc]
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, leg₂₃_mul_apply,
    mul_leg₂₃_apply, leg₁₂_mul_apply, mul_leg₁₂_apply, leg₁₃_mul_apply, mul_leg₁₃_apply] at key
  simp only [Matrix.add_apply, Matrix.sub_apply (A := _ - _), comm₁₂_apply, comm₁₃_apply,
    comm₂₃_apply] at key
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
    RingHom.mapMatrix_apply, Matrix.map_apply] at key ⊢
  refine Eq.trans (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_)
    (key.trans (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_))
  · ring
  · rw [hc (c, c') (f, b'), hc (c, c') (e, a'), hc (c, c') (b, f), hc (c, c') (a, e),
      hc (b, b') (e, a'), hc (b, b') (a, e)]
    ring

/-- The flip of a matrix on the square. -/
def flip {A : Type*} (r : Matrix (n × n) (n × n) A) : Matrix (n × n) (n × n) A :=
  r.submatrix Prod.swap Prod.swap

/-- The flipped table is that of the flipped matrices. -/
theorem table_swap (ρ τ : Matrix (n × n) (n × n) R) (v w : n × n) :
    table ρ τ w v = table (flip ρ) (flip τ) v w := by
  obtain ⟨a, b⟩ := v
  obtain ⟨c, d⟩ := w
  rw [table_apply, table_apply]
  congr 1 <;> rw [Finset.sum_comm] <;> refine Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun f _ => ?_ <;> simp only [flip, Matrix.submatrix_apply,
      Prod.swap_prod_mk] <;> ring

/-- The table is skew when `U₁ U₂` exchanges the symmetric parts. -/
theorem table_skew (hs : const (ρ + flip ρ) * double = double * const (τ + flip τ)) (v w : n × n) :
    table ρ τ v w = -table ρ τ w v := by
  rw [eq_neg_iff_add_eq_zero, table_swap ρ τ v w, table, table, ← Matrix.add_apply]
  have h : const ρ * double - double * const τ +
      (const (flip ρ) * double - double * const (flip τ)) =
        (0 : Matrix (n × n) (n × n) (MvPolynomial (n × n) R)) := by
    rw [const, const, map_add, map_add, add_mul, mul_add] at hs
    rw [← sub_eq_zero] at hs
    rw [← hs]
    noncomm_ring
  rw [h, Matrix.zero_apply]

/-- **Quadratic Poisson brackets.** If `ρ` and `τ` solve the classical Yang–Baxter equation and
`U₁ U₂` exchanges their symmetric parts, then `{U₁, U₂} = ρ U₁ U₂ - U₁ U₂ τ` are the values on the
entries of a Poisson bracket. -/
theorem exists_poissonAlgebra (h2 : IsUnit (2 : R))
    (hs : const (ρ + flip ρ) * double = double * const (τ + flip τ))
    (hρ : yangBaxter ρ = 0) (hτ : yangBaxter τ = 0) :
    ∃ P : PoissonAlgebra R (MvPolynomial (n × n) R),
      ∀ v w, P.bracket (X v) (X w) = table ρ τ v w := by
  have hc := table_skew hs
  obtain ⟨P, -, hP⟩ := PoissonAlgebra.exists_bracket_X_X (table ρ τ) (fun v => by
    have h := hc v v
    rw [eq_neg_iff_add_eq_zero, ← two_mul] at h
    have h2' : IsUnit (2 : MvPolynomial (n × n) R) := by
      rw [← map_ofNat (C : R →+* MvPolynomial (n × n) R)]
      exact h2.map _
    exact (h2'.mul_right_eq_zero).1 h) hc (jacobi_entries hc hρ hτ)
  exact ⟨P, hP⟩

/-- The Yang–Baxter equation is quadratic. -/
theorem yangBaxter_neg {A : Type*} [CommRing A] (r : Matrix (n × n) (n × n) A) :
    yangBaxter (-r) = yangBaxter r := by
  have h₁ : leg₁₂ (-r) = -leg₁₂ r := by ext; simp [leg₁₂]
  have h₂ : leg₁₃ (-r) = -leg₁₃ r := by ext; simp [leg₁₃]
  have h₃ : leg₂₃ (-r) = -leg₂₃ r := by ext; simp [leg₂₃]
  simp only [yangBaxter, h₁, h₂, h₃, neg_mul_neg]

end Table

section Standard

variable {m : Type*} [LinearOrder m]

/-- The coefficients of the standard r-matrix: one for equal indices, two for increasing ones. -/
def weight (R : Type*) [CommRing R] (a b : m) : R :=
  if a = b then 1 else if a < b then 2 else 0

/-- The standard r-matrix `∑ᵢ Eᵢᵢ ⊗ Eᵢᵢ + 2 ∑_{i < j} Eᵢⱼ ⊗ Eⱼᵢ` of `gl m`, read on the square of
the vector representation. -/
def standard (R : Type*) [CommRing R] : Matrix (m × m) (m × m) R :=
  .of fun x y => if y = (x.2, x.1) then weight R x.1 x.2 else 0

theorem weight_self (a : m) : weight R a a = 1 := if_pos rfl

theorem weight_of_lt {a b : m} (h : a < b) : weight R a b = 2 := by
  rw [weight, if_neg h.ne, if_pos h]

theorem weight_of_gt {a b : m} (h : b < a) : weight R a b = 0 := by
  rw [weight, if_neg h.ne', if_neg h.le.not_gt]

theorem weight_add (a b : m) : weight R a b + weight R b a = 2 := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [weight_of_lt h, weight_of_gt h, add_zero]
  · rw [weight_self, one_add_one_eq_two]
  · rw [weight_of_lt h, weight_of_gt h, zero_add]

/-- The identity between the coefficients behind the Yang–Baxter equation. -/
theorem weight_relation {a b c : m} (h : ¬(a = b ∧ b = c)) :
    weight R a b * weight R a c - weight R a c * weight R c b - weight R b c * weight R a b =
      0 := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · rcases lt_trichotomy b c with hbc | rfl | hbc
    · rw [weight_of_lt hab, weight_of_lt hbc, weight_of_gt hbc, weight_of_lt (hab.trans hbc)]
      ring
    · rw [weight_of_lt hab, weight_self]
      ring
    · rw [weight_of_lt hab, weight_of_gt hbc, weight_of_lt hbc]
      ring
  · rcases lt_trichotomy a c with hbc | rfl | hbc
    · rw [weight_self, weight_of_lt hbc, weight_of_gt hbc]
      ring
    · exact absurd ⟨rfl, rfl⟩ h
    · rw [weight_self, weight_of_lt hbc, weight_of_gt hbc]
      ring
  · rcases lt_trichotomy b c with hbc | rfl | hbc
    · rw [weight_of_gt hab, weight_of_gt hbc]
      ring
    · rw [weight_of_gt hab, weight_self]
      ring
    · rw [weight_of_gt hab, weight_of_gt (hbc.trans hab)]
      ring

variable [Fintype m]

/-- Multiplication by the standard r-matrix exchanges the two indices. -/
theorem sum_standard (a b : m) (g : m → m → R) :
    ∑ e, ∑ f, standard R (a, b) (e, f) * g e f = weight R a b * g b a := by
  rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
  · simp [standard]
  · intro f _ hf
    simp [standard, hf]
  · simp
  · intro e _ he
    exact Finset.sum_eq_zero fun f _ => by simp [standard, he]
  · simp

/-- The standard r-matrix solves the classical Yang–Baxter equation. -/
theorem yangBaxter_standard : yangBaxter (standard (m := m) R) = 0 := by
  ext ⟨a, b, c⟩ ⟨x, y, z⟩
  simp only [yangBaxter, Matrix.add_apply, Matrix.sub_apply, leg₁₂_mul_apply, leg₁₃_mul_apply,
    leg₂₃_mul_apply, sum_standard, Matrix.zero_apply]
  simp only [leg₁₂, leg₁₃, leg₂₃, standard, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
    mul_ite, mul_one, mul_zero]
  have e₁ {p q r p' q' r' : m} : (p' = p ∧ q = q' ∧ r = r') ↔ p = p' ∧ q = q' ∧ r = r' :=
    ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩
  have e₂ : (a = z ∧ x = b ∧ y = c) ↔ x = b ∧ y = c ∧ z = a :=
    ⟨fun h => ⟨h.2.1, h.2.2, h.1.symm⟩, fun h => ⟨h.2.2.symm, h.1, h.2.1⟩⟩
  have e₃ : (c = y ∧ x = b ∧ z = a) ↔ x = b ∧ y = c ∧ z = a :=
    ⟨fun h => ⟨h.2.1, h.1.symm, h.2.2⟩, fun h => ⟨h.2.1.symm, h.1, h.2.2⟩⟩
  have e₄ : (b = z ∧ x = c ∧ y = a) ↔ x = c ∧ y = a ∧ z = b :=
    ⟨fun h => ⟨h.2.1, h.2.2, h.1.symm⟩, fun h => ⟨h.2.2.symm, h.1, h.2.1⟩⟩
  have e₅ : (a = y ∧ x = c ∧ z = b) ↔ x = c ∧ y = a ∧ z = b :=
    ⟨fun h => ⟨h.2.1, h.1.symm, h.2.2⟩, fun h => ⟨h.2.1.symm, h.1, h.2.2⟩⟩
  simp only [← ite_and]
  rw [if_congr (e₁ (p := x) (p' := b)) rfl rfl, if_congr e₄ rfl rfl, if_congr e₅ rfl rfl,
    if_congr e₂ rfl rfl, if_congr (e₁ (p := x) (p' := c)) rfl rfl, if_congr e₃ rfl rfl]
  by_cases h : a = b ∧ b = c
  · obtain ⟨rfl, rfl⟩ := h
    simp only [weight_self]
    ring
  · have h₁ := weight_relation (R := R) h
    have h₂ := weight_relation (R := R) (a := b) (b := c) (c := a) fun h' =>
      h ⟨(h'.1.trans h'.2).symm, h'.1⟩
    have h₃ := weight_add (R := R) a b
    have h₄ := weight_add (R := R) a c
    split_ifs
    · linear_combination h₁ - h₂ + weight R b c * h₃ - weight R b c * h₄
    · linear_combination h₁
    · linear_combination -h₂ + weight R b c * h₃ - weight R b c * h₄
    · ring

omit [Fintype m] in
/-- The symmetric part of the standard r-matrix is twice the flip. -/
theorem standard_add_flip : (standard R + flip (standard R) : Matrix (m × m) (m × m) R) =
    .of fun x y => if y = (x.2, x.1) then 2 else 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  by_cases h : c = b ∧ d = a
  · obtain ⟨rfl, rfl⟩ := h
    simp [standard, flip, weight_add]
  · have h' : ¬(d = a ∧ c = b) := fun h'' => h h''.symm
    simp [standard, flip, h, h']

/-- The values of the table of the standard r-matrix: `{U_{ab}, U_{cd}}` is a multiple of
`U_{ad} U_{cb}`. -/
theorem table_standard (a b c d : m) :
    table (standard R) (standard R) (a, b) (c, d) =
      C (weight R a c - weight R d b) * (X (a, d) * X (c, b)) := by
  rw [table_apply, Finset.sum_eq_single c, Finset.sum_eq_single a, Finset.sum_eq_single d,
    Finset.sum_eq_single b]
  · simp only [standard, Matrix.of_apply, if_true, map_sub]
    ring
  · intro f _ hf
    simp [standard, hf.symm]
  · simp
  · intro e _ he
    exact Finset.sum_eq_zero fun f _ => by simp [standard, he.symm]
  · simp
  · intro f _ hf
    simp [standard, hf]
  · simp
  · intro e _ he
    exact Finset.sum_eq_zero fun f _ => by simp [standard, he]
  · simp

end Standard

end ComplementaryLemmas.Sklyanin
