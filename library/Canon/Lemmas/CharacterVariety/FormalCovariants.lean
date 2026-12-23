import Canon.Lemmas.InvariantTheory.SecondOrderOperator
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# The formal algebra of covariants of a trace-like function

Let `t` be a function on a group `G` with values in a commutative ring `T` such that `t 1 = 2`
and `t g * t h = t (g * h) + t (g * h⁻¹)`, as the trace of a representation of `G` in `SL₂`
is. This file builds, from `t` alone, the algebra which the covariants of such a representation
would generate, and proves Cayley's identity in it. The representation itself is recovered
from this algebra in `Canon.Lemmas.CharacterVariety.SkeinCharRingInjective`.

If `ρ` is a representation with trace `t` and `g` is a generic `2 × 2` matrix with rows `g 0`
and `g 1`, the entries of the matrices `g * ρ h * J * gᵀ`, with `J` the standard symplectic
matrix, are the determinants of the pairs of vectors `(ρ x)ᵀ (g a)`, `(ρ y)ᵀ (g b)` with
`x * y⁻¹ = h`. The formal algebra has one generator `F h a b` for each such entry, written
`Br (x, a) (y, b)` when `h = x * y⁻¹`, and the relations are those that hold among such
determinants whatever `ρ` is: a bracket of a vector with itself vanishes, the bracket is
antisymmetric, the brackets respect the relation `ρ h + ρ h⁻¹ = t h`, and they satisfy the
Plücker relations. The generator `F 1 0 1` stands for the determinant of `g`.

Cayley's operator `Ω = ∂₀₀ ∂₁₁ - ∂₀₁ ∂₁₀` in the entries of `g` sends `F h a b` to
`J a b * t h`, and its pairing of two generators is a signed sum of four generators. So twice
this operator can be written down on the polynomial ring in the `F h a b` with no
representation at hand (`cayley`), as a formal second order operator in the sense of
`Canon.Lemmas.InvariantTheory.SecondOrderOperator`. The ideal of relations is stable under it,
which is checked on the generators of the ideal, and the relations have no constant term.
Cayley's identity `Ω ^ n (det ^ n) = n! * (n + 1)!` then shows that a constant `s` with
`s * det ^ n` in the ideal of relations is killed by a nonzero integer.

## Main definitions

* `FormalCovariants.IsTraceLike t`: the two identities above.
* `FormalCovariants.Rel t`, `FormalCovariants.relIdeal t`, `FormalCovariants.Cov t`: the
  relations, their ideal, and the formal algebra of covariants.
* `FormalCovariants.cayley t`: the formal operator of Cayley.

## Main results

* `FormalCovariants.cayley_pow_mem_relIdeal`: the ideal of relations is stable under the powers
  of the operator.
* `FormalCovariants.mk_cayley_pow_det_pow`: Cayley's identity in the formal algebra.
* `FormalCovariants.cayleyConst_mul_eq_zero`: if `s * det ^ n` is a relation then
  `2 ^ n * n! * (n + 1)! * s = 0`.
-/

namespace FormalCovariants

open MvPolynomial FormalOmega

variable {T : Type*} [CommRing T] {G : Type*} [Group G]

/-- The entries of the standard symplectic matrix: `eps 0 1 = 1`, `eps 1 0 = -1` and
`eps a a = 0`. -/
def eps (a b : Fin 2) : ℤ :=
  (b : ℤ) - (a : ℤ)

/-- The diagonal entries of the symplectic matrix vanish. -/
theorem eps_self (a : Fin 2) : eps a a = 0 :=
  sub_self _

/-- The symplectic matrix is antisymmetric. -/
theorem eps_swap (a b : Fin 2) : eps b a = -eps a b := by
  unfold eps
  ring

/-- The entry `(0, 1)` of the symplectic matrix is `1`. -/
theorem eps_zero_one : eps 0 1 = 1 := by
  simp [eps]

/-- The entry `(1, 0)` of the symplectic matrix is `-1`. -/
theorem eps_one_zero : eps 1 0 = -1 := by
  simp [eps]

/-- A function `t` on a group with values in a commutative ring is trace-like when `t 1 = 2`
and `t g * t h = t (g * h) + t (g * h⁻¹)`: these are the relations satisfied by the trace of a
representation in `SL₂`. -/
structure IsTraceLike (t : G → T) : Prop where
  map_one : t 1 = 2
  mul : ∀ g h, t g * t h = t (g * h) + t (g * h⁻¹)

namespace IsTraceLike

variable {t : G → T} (ht : IsTraceLike t)
include ht

/-- A trace-like function takes the same value on an element and its inverse. -/
theorem map_inv (g : G) : t g⁻¹ = t g := by
  have h := ht.mul 1 g
  rw [ht.map_one, one_mul, one_mul, two_mul] at h
  exact (add_left_cancel h).symm

/-- A trace-like function is a class function. -/
theorem map_mul_comm (g h : G) : t (g * h) = t (h * g) := by
  have h1 := ht.mul g h
  have h2 := ht.mul h g
  have h3 : t (h * g⁻¹) = t (g * h⁻¹) := by
    rw [← ht.map_inv (h * g⁻¹), mul_inv_rev, inv_inv]
  rw [h3, mul_comm] at h2
  exact add_right_cancel (h1.symm.trans h2)

/-- Inserting an element or its inverse in the middle of a product. -/
theorem map_mul_mul (u h v : G) : t (u * h * v) + t (u * h⁻¹ * v) = t h * t (u * v) := by
  have h1 := ht.mul h (v * u)
  have h2 : t (u * h * v) = t (h * (v * u)) := by
    rw [mul_assoc, ht.map_mul_comm u (h * v), mul_assoc]
  have h3 : t (u * h⁻¹ * v) = t (h * (v * u)⁻¹) := by
    rw [← ht.map_inv (u * h⁻¹ * v), mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc,
      ht.map_mul_comm (v⁻¹ * h) u⁻¹, mul_inv_rev, ← mul_assoc, ht.map_mul_comm (u⁻¹ * v⁻¹) h]
  rw [h2, h3, ← h1, ht.map_mul_comm u v]

end IsTraceLike

/-! ### The polynomial ring, the brackets and the relations -/

variable (T G) in
/-- The polynomial ring over `T` in the indeterminates `F h a b`, for `h` in `G` and `a`, `b`
in `Fin 2`. The indeterminate `F h a b` stands for the `(a, b)` entry of `g * ρ h * J * gᵀ`,
where `ρ` is a representation with trace `t`, `g` is a generic matrix and `J` is the standard
symplectic matrix. -/
abbrev Poly : Type _ :=
  MvPolynomial (G × Fin 2 × Fin 2) T

/-- The bracket of two formal vectors `(x, a)` and `(y, b)`: the indeterminate
`F (x * y⁻¹) a b`. It stands for the determinant of the vectors `(ρ x)ᵀ g_a` and `(ρ y)ᵀ g_b`,
where `g_a` is the row `a` of the generic matrix. -/
noncomputable def Br (p q : G × Fin 2) : Poly T G :=
  X (p.1 * q.1⁻¹, p.2, q.2)

/-- The second order coefficients of the formal operator of Cayley: the polynomial that stands
for the pairing of the indeterminates `F p a b` and `F q c d`. -/
noncomputable def gam (x y : G × Fin 2 × Fin 2) : Poly T G :=
  (eps x.2.1 y.2.1 : Poly T G) * X (x.1⁻¹ * y.1, x.2.2, y.2.2)
    - (eps x.2.1 y.2.2 : Poly T G) * X (x.1⁻¹ * y.1⁻¹, x.2.2, y.2.1)
    - (eps x.2.2 y.2.1 : Poly T G) * X (x.1 * y.1, x.2.1, y.2.2)
    + (eps x.2.2 y.2.2 : Poly T G) * X (x.1 * y.1⁻¹, x.2.1, y.2.1)

variable (t : G → T)

/-- The first order coefficients of the formal operator of Cayley: twice the value of the
operator `Ω` on the indeterminate `F h a b`, which is `J a b * t h`. -/
noncomputable def om (x : G × Fin 2 × Fin 2) : Poly T G :=
  C (2 * (eps x.2.1 x.2.2 : T) * t x.1)

/-- The formal operator of Cayley on the polynomial ring: twice the operator
`Ω = ∂₀₀ ∂₁₁ - ∂₀₁ ∂₁₀` in the entries of the generic matrix, transported to the
indeterminates `F h a b`. -/
noncomputable def cayley : Poly T G →ₗ[T] Poly T G :=
  secondOrder (om t) gam

/-- The relations of the formal algebra of covariants: a bracket of a vector with itself
vanishes, the bracket is antisymmetric, it is linear with respect to the relation
`x * h + x * h⁻¹ = t h • x` on vectors, and the brackets satisfy the Plücker relations. -/
inductive Rel : Poly T G → Prop
  | diag (p : G × Fin 2) : Rel (Br p p)
  | anti (p q : G × Fin 2) : Rel (Br p q + Br q p)
  | lin (u h : G) (a : Fin 2) (q : G × Fin 2) :
      Rel (Br (u * h, a) q + Br (u * h⁻¹, a) q - C (t h) * Br (u, a) q)
  | plucker (p q r s : G × Fin 2) : Rel (Br p q * Br r s - Br p r * Br q s + Br p s * Br q r)

/-- The ideal of relations of the formal algebra of covariants. -/
noncomputable def relIdeal : Ideal (Poly T G) :=
  Ideal.span {r | Rel t r}

/-- The formal algebra of covariants of a trace-like function `t`: the quotient of the
polynomial ring in the indeterminates `F h a b` by the ideal of relations. -/
abbrev Cov : Type _ :=
  Poly T G ⧸ relIdeal t

/-- The quotient map onto the formal algebra of covariants. -/
noncomputable def mk : Poly T G →+* Cov t :=
  Ideal.Quotient.mk (relIdeal t)

/-- The class of a bracket in the formal algebra of covariants. -/
noncomputable def br (p q : G × Fin 2) : Cov t :=
  mk t (Br p q)

variable {t}

/-- The relations vanish in the formal algebra of covariants. -/
theorem mk_eq_zero {r : Poly T G} (hr : Rel t r) : mk t r = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hr)

/-- A polynomial vanishes in the formal algebra of covariants exactly when it lies in the ideal
of relations. -/
theorem mk_eq_zero_iff {r : Poly T G} : mk t r = 0 ↔ r ∈ relIdeal t :=
  Ideal.Quotient.eq_zero_iff_mem

/-- The bracket of a formal vector with itself vanishes. -/
theorem br_self (p : G × Fin 2) : br t p p = 0 :=
  mk_eq_zero (Rel.diag p)

/-- The bracket is antisymmetric. -/
theorem br_swap (p q : G × Fin 2) : br t q p = -br t p q := by
  have h := mk_eq_zero (Rel.anti (t := t) p q)
  rw [map_add] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Linearity of the bracket in its first vector. -/
theorem br_lin_left (u h : G) (a : Fin 2) (q : G × Fin 2) :
    br t (u * h, a) q + br t (u * h⁻¹, a) q = mk t (C (t h)) * br t (u, a) q := by
  have h := mk_eq_zero (Rel.lin (t := t) u h a q)
  rw [map_sub, map_add, map_mul, sub_eq_zero] at h
  exact h

/-- Linearity of the bracket in its second vector. -/
theorem br_lin_right (p : G × Fin 2) (u h : G) (a : Fin 2) :
    br t p (u * h, a) + br t p (u * h⁻¹, a) = mk t (C (t h)) * br t p (u, a) := by
  rw [br_swap (u * h, a) p, br_swap (u * h⁻¹, a) p, br_swap (u, a) p, ← neg_add, br_lin_left]
  ring

/-- Moving a factor from the first vector of a bracket to the second. -/
theorem Br_mul_inv (u v h : G) (a b : Fin 2) :
    (Br (u * h⁻¹, a) (v, b) : Poly T G) = Br (u, a) (v * h, b) := by
  simp only [Br, mul_inv_rev, mul_assoc]

/-- Linearity of the bracket in a factor shared between its two vectors. -/
theorem br_lin_mixed (u v h : G) (a b : Fin 2) :
    br t (u * h, a) (v, b) + br t (u, a) (v * h, b) = mk t (C (t h)) * br t (u, a) (v, b) := by
  rw [← br_lin_left u h a (v, b)]
  simp only [br, Br_mul_inv]

/-- The Plücker relation between the brackets of four formal vectors. -/
theorem br_plucker (p q r s : G × Fin 2) :
    br t p q * br t r s - br t p r * br t q s + br t p s * br t q r = 0 := by
  have h := mk_eq_zero (Rel.plucker (t := t) p q r s)
  rw [map_add, map_sub, map_mul, map_mul, map_mul] at h
  exact h

/-! ### The derivations attached to the second order coefficients -/

/-- The class of an indeterminate, written as a bracket. -/
theorem mk_X (a b : Fin 2) {g u v : G} (h : u * v⁻¹ = g) :
    mk t (X (g, a, b)) = br t (u, a) (v, b) := by
  subst h
  rfl

variable (t) in
/-- The common value, in the formal algebra of covariants, of the two pairings of the
indeterminate `x = F z e f` with the bracket of `p` and `q`: each vector `(u, a)` of the bracket
is replaced by `eps e a • (z⁻¹ * u, f) - eps f a • (z * u, e)`. -/
noncomputable def dbr (x : G × Fin 2 × Fin 2) (p q : G × Fin 2) : Cov t :=
  (eps x.2.1 p.2 : Cov t) * br t (x.1⁻¹ * p.1, x.2.2) q
    - (eps x.2.2 p.2 : Cov t) * br t (x.1 * p.1, x.2.1) q
    + (eps x.2.1 q.2 : Cov t) * br t p (x.1⁻¹ * q.1, x.2.2)
    - (eps x.2.2 q.2 : Cov t) * br t p (x.1 * q.1, x.2.1)

/-- The derivation with coefficients `gam x` on a bracket, in the formal algebra of
covariants. -/
theorem mk_mkDerivation_gam_Br (x : G × Fin 2 × Fin 2) (p q : G × Fin 2) :
    mk t (mkDerivation T (gam x) (Br p q)) = dbr t x p q := by
  obtain ⟨z, e, f⟩ := x
  obtain ⟨u, a⟩ := p
  obtain ⟨v, b⟩ := q
  rw [Br, mkDerivation_X]
  simp only [gam, dbr, map_add, map_sub, map_mul, map_intCast]
  rw [mk_X (t := t) f b (g := z⁻¹ * (u * v⁻¹)) (u := z⁻¹ * u) (v := v) (by group),
    mk_X (t := t) f a (g := z⁻¹ * (u * v⁻¹)⁻¹) (u := z⁻¹ * v) (v := u) (by group),
    mk_X (t := t) e b (g := z * (u * v⁻¹)) (u := z * u) (v := v) (by group),
    mk_X (t := t) e a (g := z * (u * v⁻¹)⁻¹) (u := z * v) (v := u) (by group),
    br_swap (u, a) (z⁻¹ * v, f), br_swap (u, a) (z * v, e)]
  ring

/-- The contraction of the gradient of a bracket with an indeterminate, in the formal algebra
of covariants. -/
theorem mk_contraction_gradient_Br (y : G × Fin 2 × Fin 2) (p q : G × Fin 2) :
    mk t (contraction gam (gradient (Br p q : Poly T G)) (X y)) = dbr t y p q := by
  obtain ⟨z, e, f⟩ := y
  obtain ⟨u, a⟩ := p
  obtain ⟨v, b⟩ := q
  rw [Br, gradient_X, contraction_single, one_mul, mkDerivation_X]
  simp only [gam, dbr, map_add, map_sub, map_mul, map_intCast]
  rw [mk_X (t := t) b f (g := (u * v⁻¹)⁻¹ * z) (u := v) (v := z⁻¹ * u) (by group),
    mk_X (t := t) b e (g := (u * v⁻¹)⁻¹ * z⁻¹) (u := v) (v := z * u) (by group),
    mk_X (t := t) a f (g := u * v⁻¹ * z) (u := u) (v := z⁻¹ * v) (by group),
    mk_X (t := t) a e (g := u * v⁻¹ * z⁻¹) (u := u) (v := z * v) (by group),
    br_swap (z⁻¹ * u, f) (v, b), br_swap (z * u, e) (v, b), eps_swap e a, eps_swap f a,
    eps_swap e b, eps_swap f b]
  push_cast
  ring

/-- A derivation which replaces each vector of a bracket by a combination of two other vectors
preserves the Plücker relations. -/
theorem deriv_plucker_eq_zero {P R V : Type*} [CommRing P] [CommRing R] (φ : P →+* R)
    (δ : P → R) (hadd : ∀ a b, δ (a + b) = δ a + δ b) (hsub : ∀ a b, δ (a - b) = δ a - δ b)
    (hmul : ∀ a b, δ (a * b) = φ a * δ b + φ b * δ a)
    (B : V → V → P) (w₁ w₂ : V → R) (d₁ d₂ : V → V)
    (hB : ∀ p q, δ (B p q) = w₁ p * φ (B (d₁ p) q) - w₂ p * φ (B (d₂ p) q)
      + w₁ q * φ (B p (d₁ q)) - w₂ q * φ (B p (d₂ q)))
    (hP : ∀ p q r s, φ (B p q) * φ (B r s) - φ (B p r) * φ (B q s) + φ (B p s) * φ (B q r) = 0)
    (p q r s : V) : δ (B p q * B r s - B p r * B q s + B p s * B q r) = 0 := by
  rw [hadd, hsub, hmul, hmul, hmul, hB, hB, hB, hB, hB, hB]
  linear_combination w₁ p * hP (d₁ p) q r s - w₂ p * hP (d₂ p) q r s
    + w₁ q * hP p (d₁ q) r s - w₂ q * hP p (d₂ q) r s
    + w₁ r * hP p q (d₁ r) s - w₂ r * hP p q (d₂ r) s
    + w₁ s * hP p q r (d₁ s) - w₂ s * hP p q r (d₂ s)

/-- A derivation of the polynomial ring with values in the formal algebra of covariants which
acts on brackets by the rule `dbr` kills the relations. -/
theorem delta_rel_eq_zero (δ : Poly T G → Cov t) (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hsub : ∀ a b, δ (a - b) = δ a - δ b) (hmul : ∀ a b, δ (a * b) = mk t a * δ b + mk t b * δ a)
    (hC : ∀ c, δ (C c) = 0) (x : G × Fin 2 × Fin 2) (hBr : ∀ p q, δ (Br p q) = dbr t x p q)
    {r : Poly T G} (hr : Rel t r) : δ r = 0 := by
  obtain ⟨z, e, f⟩ := x
  cases hr with
  | diag p =>
    rw [hBr, dbr, br_swap p (z⁻¹ * p.1, f), br_swap p (z * p.1, e)]
    ring
  | anti p q =>
    rw [hadd, hBr, hBr, dbr, dbr, br_swap p (z⁻¹ * q.1, f), br_swap p (z * q.1, e),
      br_swap q (z⁻¹ * p.1, f), br_swap q (z * p.1, e)]
    ring
  | lin u h a q =>
    rw [hsub, hadd, hmul, hC, mul_zero, add_zero, hBr, hBr, hBr]
    simp only [dbr, ← mul_assoc]
    linear_combination (eps e a : Cov t) * br_lin_left (t := t) (z⁻¹ * u) h f q
      - (eps f a : Cov t) * br_lin_left (t := t) (z * u) h e q
      + (eps e q.2 : Cov t) * br_lin_left (t := t) u h a (z⁻¹ * q.1, f)
      - (eps f q.2 : Cov t) * br_lin_left (t := t) u h a (z * q.1, e)
  | plucker p q r s =>
    exact deriv_plucker_eq_zero (mk t) δ hadd hsub hmul Br
      (fun p => (eps e p.2 : Cov t)) (fun p => (eps f p.2 : Cov t))
      (fun p => (z⁻¹ * p.1, f)) (fun p => (z * p.1, e)) hBr (fun p q r s => br_plucker p q r s)
      p q r s

/-- The derivations with coefficients `gam x` preserve the ideal of relations. -/
theorem mkDerivation_gam_mem (x : G × Fin 2 × Fin 2) {r : Poly T G} (hr : Rel t r) :
    mkDerivation T (gam x) r ∈ relIdeal t := by
  rw [← mk_eq_zero_iff]
  refine delta_rel_eq_zero (fun r => mk t (mkDerivation T (gam x) r)) (fun a b => ?_)
    (fun a b => ?_) (fun a b => ?_) (fun c => ?_) x (mk_mkDerivation_gam_Br x) hr
  · rw [map_add, map_add]
  · rw [map_sub, map_sub]
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  · show mk t (mkDerivationₗ T (gam x) (C c)) = 0
    rw [mkDerivationₗ_C, map_zero]

/-- The contractions of the gradient of a relation with the indeterminates lie in the ideal of
relations. -/
theorem contraction_gradient_mem (y : G × Fin 2 × Fin 2) {r : Poly T G} (hr : Rel t r) :
    contraction gam (gradient r) (X y) ∈ relIdeal t := by
  rw [← mk_eq_zero_iff]
  refine delta_rel_eq_zero (fun r => mk t (contraction gam (gradient r) (X y))) (fun a b => ?_)
    (fun a b => ?_) (fun a b => ?_) (fun c => ?_) y (mk_contraction_gradient_Br y) hr
  · rw [map_add, contraction_add_left, map_add]
  · rw [sub_eq_add_neg, map_add, map_neg, contraction_add_left, sub_eq_add_neg, map_add,
      ← neg_one_smul (Poly T G) (gradient b), contraction_smul_left, neg_one_mul, map_neg]
  · rw [gradient_mul, contraction_add_left, contraction_smul_left, contraction_smul_left,
      map_add, map_mul, map_mul]
  · rw [gradient_C, contraction_zero_left, map_zero]

/-! ### The ideal of relations is stable under the formal operator of Cayley -/

/-- The formal operator of Cayley on a bracket. -/
theorem cayley_Br (p q : G × Fin 2) :
    cayley t (Br p q) = C (2 * (eps p.2 q.2 : T) * t (p.1 * q.1⁻¹)) := by
  rw [cayley, Br, secondOrder_X, om]

/-- The formal operator of Cayley on a product of two brackets, in the formal algebra of
covariants. -/
theorem mk_cayley_Br_mul_Br (p q r s : G × Fin 2) :
    mk t (cayley t (Br p q * Br r s))
      = 2 * (eps p.2 q.2 : Cov t) * mk t (C (t (p.1 * q.1⁻¹))) * br t r s
        + 2 * (eps r.2 s.2 : Cov t) * mk t (C (t (r.1 * s.1⁻¹))) * br t p q
        + 2 * dbr t (p.1 * q.1⁻¹, p.2, q.2) r s := by
  have h1 := mk_mkDerivation_gam_Br (t := t) (p.1 * q.1⁻¹, p.2, q.2) r s
  have h2 := mk_contraction_gradient_Br (t := t) (p.1 * q.1⁻¹, p.2, q.2) r s
  rw [Br, mkDerivation_X] at h1
  rw [Br, gradient_X, contraction_single, one_mul, mkDerivation_X] at h2
  rw [cayley, Br, Br, secondOrder_X_mul_X, map_add, map_add, map_add, map_mul, map_mul, h1, h2,
    om, om]
  simp only [map_mul, map_ofNat, map_intCast]
  show _ = _ * mk t (X (r.1 * s.1⁻¹, r.2, s.2)) + _ * mk t (X (p.1 * q.1⁻¹, p.2, q.2)) + _
  ring

variable (ht : IsTraceLike t)
include ht

/-- The formal operator of Cayley sends the relations into the ideal of relations. -/
theorem cayley_mem {r : Poly T G} (hr : Rel t r) : cayley t r ∈ relIdeal t := by
  cases hr with
  | diag p =>
    rw [cayley_Br, eps_self, Int.cast_zero, mul_zero, zero_mul, map_zero]
    exact Ideal.zero_mem _
  | anti p q =>
    rw [map_add, cayley_Br, cayley_Br, eps_swap p.2 q.2, ← ht.map_inv (p.1 * q.1⁻¹), mul_inv_rev,
      inv_inv, ← map_add]
    have h : 2 * (eps p.2 q.2 : T) * t (q.1 * p.1⁻¹) + 2 * ((-eps p.2 q.2 : ℤ) : T)
        * t (q.1 * p.1⁻¹) = 0 := by
      push_cast
      ring
    rw [h, map_zero]
    exact Ideal.zero_mem _
  | lin u h a q =>
    rw [map_sub, map_add, ← smul_eq_C_mul, map_smul, cayley_Br, cayley_Br, cayley_Br,
      smul_eq_C_mul, ← map_mul, ← map_add, ← map_sub]
    have h : 2 * (eps a q.2 : T) * t (u * h * q.1⁻¹) + 2 * (eps a q.2 : T) * t (u * h⁻¹ * q.1⁻¹)
        - t h * (2 * (eps a q.2 : T) * t (u * q.1⁻¹)) = 0 := by
      linear_combination 2 * (eps a q.2 : T) * ht.map_mul_mul u h q.1⁻¹
    rw [h, map_zero]
    exact Ideal.zero_mem _
  | plucker p q r s =>
    obtain ⟨x₁, a₁⟩ := p
    obtain ⟨x₂, a₂⟩ := q
    obtain ⟨x₃, a₃⟩ := r
    obtain ⟨x₄, a₄⟩ := s
    have hτ : ∀ x y : G, mk t (C (t (x⁻¹ * y))) = mk t (C (t (x * y⁻¹))) := by
      intro x y
      rw [ht.map_mul_comm x⁻¹ y, ← ht.map_inv (y * x⁻¹), mul_inv_rev, inv_inv]
    have e12 := br_lin_mixed (t := t) x₃ x₄ (x₁⁻¹ * x₂) a₃ a₄
    have e34 := br_lin_right (t := t) (x₂, a₂) x₁ (x₃⁻¹ * x₄) a₁
    have e13 := br_lin_mixed (t := t) x₂ x₄ (x₁⁻¹ * x₃) a₂ a₄
    have e24 := br_lin_left (t := t) x₁ (x₂⁻¹ * x₄) a₁ (x₃, a₃)
    have e14 := br_lin_mixed (t := t) x₂ x₃ (x₁⁻¹ * x₄) a₂ a₃
    have e23 := br_lin_left (t := t) x₁ (x₂⁻¹ * x₃) a₁ (x₄, a₄)
    rw [hτ] at e12 e34 e13 e24 e14 e23
    simp only [mul_inv_rev, inv_inv] at e12 e34 e13 e24 e14 e23
    rw [← mk_eq_zero_iff, map_add, map_sub, map_add, map_sub, mk_cayley_Br_mul_Br,
      mk_cayley_Br_mul_Br, mk_cayley_Br_mul_Br]
    simp only [dbr, mul_inv_rev, inv_inv, mul_assoc]
    rw [br_swap (x₁, a₁) (x₂, a₂)] at e34
    rw [eps_swap a₂ a₃, eps_swap a₂ a₄, eps_swap a₃ a₄,
      br_swap (x₃, a₃) (x₄ * (x₁⁻¹ * x₂), a₄), br_swap (x₂ * (x₁⁻¹ * x₄), a₂) (x₃, a₃),
      br_swap (x₁ * (x₂⁻¹ * x₄), a₁) (x₃, a₃)]
    push_cast
    linear_combination (-2 * (eps a₁ a₂ : Cov t)) * e12 + (2 * (eps a₃ a₄ : Cov t)) * e34
      + (2 * (eps a₁ a₃ : Cov t)) * e13 + (2 * (eps a₂ a₄ : Cov t)) * e24
      - (2 * (eps a₁ a₄ : Cov t)) * e14 - (2 * (eps a₂ a₃ : Cov t)) * e23

/-- The ideal of relations is stable under the powers of the formal operator of Cayley. -/
theorem cayley_pow_mem_relIdeal (n : ℕ) {p : Poly T G} (hp : p ∈ relIdeal t) :
    (cayley t ^ n) p ∈ relIdeal t :=
  secondOrder_pow_mem_span (om t) gam (fun _ hr => cayley_mem ht hr)
    (fun _ hr x => mkDerivation_gam_mem x hr) (fun _ hr y => contraction_gradient_mem y hr) n hp

omit ht in
/-- The elements of the ideal of relations have no constant term. -/
theorem constantCoeff_eq_zero_of_mem {p : Poly T G} (hp : p ∈ relIdeal t) :
    constantCoeff p = 0 := by
  have hle : relIdeal t ≤ RingHom.ker (constantCoeff : Poly T G →+* T) := by
    refine Ideal.span_le.2 ?_
    rintro r hr
    rw [SetLike.mem_coe, RingHom.mem_ker]
    cases hr <;> simp [Br]
  exact hle hp

/-! ### Cayley's identity -/

variable (T G) in
/-- The indeterminate `F 1 0 1`, which stands for the determinant of the generic matrix. -/
noncomputable def det : Poly T G :=
  X (1, 0, 1)

omit ht in
/-- The pairing of the determinant with itself is twice the determinant, in the formal algebra
of covariants. -/
theorem mk_gam_det :
    mk t (gam ((1 : G), (0 : Fin 2), (1 : Fin 2)) (1, 0, 1)) = 2 * mk t (det T G) := by
  have h := br_swap (t := t) ((1 : G), (0 : Fin 2)) (1, 1)
  simp only [br, Br, inv_one, mul_one] at h
  simp only [gam, eps_self, eps_zero_one, eps_one_zero, inv_one, mul_one, Int.cast_zero,
    Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_mul, add_zero, zero_sub,
    sub_neg_eq_add, map_add, map_neg, h, det]
  ring

/-- Cayley's identity in the formal algebra of covariants: the formal operator lowers the
exponent of a power of the determinant. -/
theorem mk_cayley_det_pow (n : ℕ) :
    mk t (cayley t (det T G ^ (n + 1)))
      = ((2 * (n + 1) * (n + 2) : ℕ) : Cov t) * mk t (det T G) ^ n := by
  have h4 : mk t (C 4) = 4 := by
    rw [show (4 : T) = ((4 : ℕ) : T) by norm_num, map_natCast, map_natCast]
    norm_num
  have hd : cayley t (det T G) = C 4 := by
    rw [cayley, det, secondOrder_X, om, eps_zero_one, ht.map_one]
    norm_num
  have hgd : gradient (det T G)
      = Finsupp.single ((1 : G), (0 : Fin 2), (1 : Fin 2)) (1 : Poly T G) :=
    gradient_X _
  have hmd : mkDerivation T (gam ((1 : G), (0 : Fin 2), (1 : Fin 2))) (det T G)
      = (gam (1, 0, 1) (1, 0, 1) : Poly T G) :=
    mkDerivation_X _ _ _
  have hg : ∀ m : ℕ, mkDerivation T (gam ((1 : G), (0 : Fin 2), (1 : Fin 2))) (det T G ^ (m + 1))
      = ((m + 1 : ℕ) : Poly T G) * det T G ^ m * gam (1, 0, 1) (1, 0, 1) := by
    intro m
    rw [Derivation.leibniz_pow, hmd, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, mul_assoc]
  induction n with
  | zero =>
    rw [zero_add, pow_one, hd, pow_zero, mul_one, h4]
    norm_num
  | succ n ih =>
    have hgrad : gradient (det T G ^ (n + 1))
        = (((n + 1 : ℕ) : Poly T G) * det T G ^ n) • Finsupp.single ((1 : G), (0 : Fin 2),
          (1 : Fin 2)) (1 : Poly T G) := by
      rw [Derivation.leibniz_pow, hgd, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul (Poly T G),
        smul_smul]
    have hmul : cayley t (det T G ^ (n + 1) * det T G)
        = cayley t (det T G ^ (n + 1)) * det T G + det T G ^ (n + 1) * cayley t (det T G)
          + contraction gam (gradient (det T G ^ (n + 1))) (det T G)
          + contraction gam (gradient (det T G)) (det T G ^ (n + 1)) :=
      secondOrder_mul _ _ _ _
    rw [pow_succ, hmul, hd, hgrad, hgd, contraction_smul_left, contraction_single,
      contraction_single, one_mul, one_mul, hmd, hg n]
    simp only [map_add, map_mul, map_pow, map_natCast, ih, mk_gam_det, h4]
    push_cast
    ring

/-- The constants of Cayley's identity: `cayleyConst n = 2 ^ n * n! * (n + 1)!`. -/
def cayleyConst : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * (n + 1) * (n + 2) * cayleyConst n

omit ht in
/-- The constants of Cayley's identity do not vanish. -/
theorem cayleyConst_ne_zero (n : ℕ) : cayleyConst n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih =>
    rw [cayleyConst]
    exact Nat.mul_ne_zero (by positivity) ih

/-- Cayley's identity, iterated: the `n`-th power of the formal operator sends `s * det ^ n` to
a nonzero integer multiple of `s`, in the formal algebra of covariants. -/
theorem mk_cayley_pow_det_pow (n : ℕ) (s : T) :
    mk t ((cayley t ^ n) (C s * det T G ^ n)) = (cayleyConst n : Cov t) * mk t (C s) := by
  induction n with
  | zero => simp [cayleyConst]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply]
    have h1 : mk t (cayley t (C s * det T G ^ (n + 1)))
        = mk t ((2 * (n + 1) * (n + 2) : ℕ) • (C s * det T G ^ n)) := by
      rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul, map_mul, mk_cayley_det_pow ht, nsmul_eq_mul,
        map_mul, map_mul, map_natCast, map_pow]
      ring
    have h2 : cayley t (C s * det T G ^ (n + 1))
        - (2 * (n + 1) * (n + 2) : ℕ) • (C s * det T G ^ n) ∈ relIdeal t := by
      rw [← mk_eq_zero_iff, map_sub, h1, sub_self]
    have h3 := cayley_pow_mem_relIdeal ht n h2
    rw [map_sub, ← mk_eq_zero_iff, map_sub, sub_eq_zero] at h3
    rw [h3, map_nsmul, nsmul_eq_mul, map_mul, map_natCast, ih, cayleyConst]
    push_cast
    ring

/-- **The determinant is not a zero divisor on the constants.** If `s * det ^ n` lies in the
ideal of relations of the formal algebra of covariants, then a nonzero integer multiple of `s`
vanishes. -/
theorem cayleyConst_mul_eq_zero (n : ℕ) (s : T) (h : C s * det T G ^ n ∈ relIdeal t) :
    (cayleyConst n : T) * s = 0 := by
  have h1 := cayley_pow_mem_relIdeal ht n h
  rw [← mk_eq_zero_iff, mk_cayley_pow_det_pow ht, ← map_natCast (mk t), ← map_mul,
    mk_eq_zero_iff] at h1
  have h2 := constantCoeff_eq_zero_of_mem h1
  rwa [map_mul, map_natCast, constantCoeff_C] at h2

end FormalCovariants
