import Canon.Algebra.Polynomial.Gcd
import Canon.RingTheory.MvPolynomial.Elementary
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

noncomputable section

open UniqueFactorizationMonoid

namespace Polynomial

section FactorizationType

variable {K : Type*} [Field K] [DecidableEq K]

/-- The *factorization type* of a polynomial `f` over a field: the multiset of pairs
`(deg g, e)`, one for each distinct monic irreducible factor `g` of `f`, where `e` is the
multiplicity of `g` in `f`. Its cardinality is the number of distinct irreducible factors. The
source takes `K` finite; any field is allowed here. A nonzero constant has the empty type; the
source leaves `f = 0` aside, and it also gets the empty type (`normalizedFactors 0 = 0`).
See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), §2.8, unnumbered.
Catalogue: nt-def-factorization-type-of-a-polynomial. -/
def factorizationType (f : K[X]) : Multiset (ℕ × ℕ) :=
  (normalizedFactors f).dedup.map fun g => (g.natDegree, (normalizedFactors f).count g)

end FactorizationType

section Resolvent

variable {L ι : Type*} [CommRing L] [Fintype ι] [DecidableEq ι]

/-- The linear form `t = ∑ᵢ αᵢ tᵢ` in the variables `tᵢ` (`MvPolynomial.X i`) attached to a
tuple of roots `α = (α₁, …, αₙ)` of a polynomial, with `αᵢ` in an extension `L` of `K`.
Original citation: Milne, Algebraic Number Theory, §8.
See more: Wikipedia, Resolvent (Galois theory), Terminology.
Catalogue: nt-con-galois-resolvent. -/
def resolventLinearForm (α : ι → L) : MvPolynomial ι L :=
  ∑ i, MvPolynomial.C (α i) * MvPolynomial.X i

/-- The *Galois resolvent* `F(X, t) = ∏_{τ ∈ S_n} (X − τ·t)` of a tuple of roots
`α = (α₁, …, αₙ)` (indexed by any finite `ι`), where `t = ∑ αᵢ tᵢ` and
`τ·g = g(t_{τ(1)}, …, t_{τ(n)})`, i.e. `rename τ g`; so `τ·t = ∑ αᵢ t_{τ(i)}`. A polynomial in
`X` of degree `n!` over `L[t₁, …, tₙ]`. For `n = 0`, `F = X`.
Original citation: Milne, Algebraic Number Theory, §8.
See more: Wikipedia, Resolvent (Galois theory), Terminology.
Catalogue: nt-con-galois-resolvent. -/
def galoisResolvent (α : ι → L) : (MvPolynomial ι L)[X] :=
  ∏ τ : Equiv.Perm ι, (X - C (MvPolynomial.rename τ (resolventLinearForm α)))

variable (K : Type*) [Field K] [Algebra K L]

/-- An admissible choice `F₁` in the direct algorithm: a monic (in `X`) irreducible factor over
`K` of the Galois resolvent of `α`, i.e. `F₁ ∈ K[t][X]` irreducible whose image in `L[t][X]`
divides `F(X, t)`. A standard treatment runs the algorithm for monic `f ∈ ℤ[X]`, `K = ℚ`, with the roots
computed numerically in `ℂ` only to obtain `F` exactly; here `K ⊆ L` is arbitrary.
Original citation: Milne, Algebraic Number Theory, p. 144.
See more: Fieker, Klüners, Computation of Galois groups of rational polynomials, arXiv:1211.3588, §3,
Lemma 3.1 and Theorem 3.2.
Catalogue: nt-con-direct-algorithm-for-computing-a-galois-group-via-the-resolv. -/
def IsResolventFactor (α : ι → L) (F₁ : (MvPolynomial ι K)[X]) : Prop :=
  F₁.Monic ∧ Irreducible F₁ ∧ F₁.map (MvPolynomial.map (algebraMap K L)) ∣ galoisResolvent α

variable {K}

/-- The output of the direct algorithm on the chosen factor `F₁`: the subgroup of the `τ ∈ S_n`
with `τ·F₁ = F₁`, where `τ` acts on the variables `tᵢ` by `rename τ` (Theorem 8.20 identifies it
with the Galois group of `f`). The action is a left action, so this is a subgroup.
Original citation: Milne, Algebraic Number Theory, p. 144.
See more: Fieker, Klüners, Computation of Galois groups of rational polynomials, arXiv:1211.3588, §3,
Lemma 3.1 and Theorem 3.2.
Catalogue: nt-con-direct-algorithm-for-computing-a-galois-group-via-the-resolv. -/
def resolventStabilizer (F₁ : (MvPolynomial ι K)[X]) : Subgroup (Equiv.Perm ι) where
  carrier := {τ | F₁.map (MvPolynomial.rename τ).toRingHom = F₁}
  one_mem' := by
    have h : (MvPolynomial.rename (R := K) ⇑(1 : Equiv.Perm ι)).toRingHom = RingHom.id _ :=
      RingHom.ext fun p => by
        simp only [Equiv.Perm.coe_one, MvPolynomial.rename_id, AlgHom.toRingHom_eq_coe,
          AlgHom.id_toRingHom, RingHom.id_apply]
    simp only [Set.mem_ofPred_eq, h, Polynomial.map_id]
  mul_mem' {σ τ} hσ hτ := by
    have h : (MvPolynomial.rename (R := K) ⇑(σ * τ)).toRingHom =
        (MvPolynomial.rename (R := K) σ).toRingHom.comp (MvPolynomial.rename τ).toRingHom :=
      RingHom.ext fun p => by
        simp only [Equiv.Perm.coe_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          RingHom.coe_comp, Function.comp_apply, MvPolynomial.rename_rename]
    simp only [Set.mem_ofPred_eq] at hσ hτ ⊢
    rw [h, ← Polynomial.map_map, hτ, hσ]
  inv_mem' {τ} hτ := by
    have h : (MvPolynomial.rename ⇑τ⁻¹).toRingHom.comp (MvPolynomial.rename (R := K) τ).toRingHom =
        RingHom.id _ :=
      RingHom.ext fun p => by
        simp only [Equiv.Perm.coe_inv, AlgHom.toRingHom_eq_coe, RingHom.coe_comp,
          RingHom.coe_coe, Function.comp_apply, MvPolynomial.rename_rename,
          Equiv.symm_comp_self, MvPolynomial.rename_id, AlgHom.coe_id, id_eq, RingHom.id_apply]
    simp only [Set.mem_ofPred_eq] at hτ ⊢
    conv_lhs => rw [← hτ]
    rw [Polynomial.map_map, h, Polynomial.map_id]

end Resolvent

/-- The input of Milne's construction of a degree-`n` polynomial with Galois group `S_n`: monic
`f₁, f₂, f₃ ∈ ℤ[X]` of degree `n` such that (a) `f₁` is irreducible mod 2, (b) `f₂` is a linear
factor times an irreducible factor of degree `n − 1` mod 3, (c) `f₃` mod 5 has distinct roots and
is an irreducible quadratic times one or two irreducible factors of odd degree. All three are
stated through the factorization type; (b) asks the two factors to be distinct, which matters
only for `n = 2`, where (c) is impossible anyway. No such data exist for `n ≤ 2`.
Original citation: Milne, Algebraic Number Theory, Example 8.27.
See more: Conrad, Recognizing Galois groups S_n and A_n, §1 and Theorem 2.1.
Catalogue: nt-con-constructing-a-degree-n-polynomial-with-galois-group-s-n. -/
structure SymmetricGroupConstruction (n : ℕ) where
  /-- The polynomial irreducible mod 2. -/
  f₁ : ℤ[X]
  /-- The polynomial of type `(1)(n − 1)` mod 3. -/
  f₂ : ℤ[X]
  /-- The polynomial of type `(2)(odd)` or `(2)(odd)(odd)` mod 5. -/
  f₃ : ℤ[X]
  /-- `f₁` is monic. -/
  monic₁ : f₁.Monic
  /-- `f₂` is monic. -/
  monic₂ : f₂.Monic
  /-- `f₃` is monic. -/
  monic₃ : f₃.Monic
  /-- `f₁` has degree `n`. -/
  natDegree₁ : f₁.natDegree = n
  /-- `f₂` has degree `n`. -/
  natDegree₂ : f₂.natDegree = n
  /-- `f₃` has degree `n`. -/
  natDegree₃ : f₃.natDegree = n
  /-- Condition (a): `f₁` is irreducible mod 2 (factorization type `{(n, 1)}`). -/
  factorizationType_mod_two :
    factorizationType (K := ZMod 2) (f₁.map (Int.castRingHom (ZMod 2))) = {(n, 1)}
  /-- Condition (b): `f₂` mod 3 is a linear factor times a distinct irreducible factor of
  degree `n − 1` (factorization type `{(1, 1), (n − 1, 1)}`). -/
  factorizationType_mod_three : factorizationType (K := ZMod 3)
    (f₂.map (Int.castRingHom (ZMod 3))) = {(1, 1), (n - 1, 1)}
  /-- Condition (c): `f₃` mod 5 has distinct roots and is an irreducible quadratic times one or
  two irreducible factors of odd degree (factorization type `(2, 1) :: s`). -/
  factorizationType_mod_five : haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ∃ s : Multiset (ℕ × ℕ),
      factorizationType (K := ZMod 5) (f₃.map (Int.castRingHom (ZMod 5))) =
          (2, 1) ::ₘ s ∧
        (Multiset.card s = 1 ∨ Multiset.card s = 2) ∧ ∀ d ∈ s, Odd d.1 ∧ d.2 = 1

/-- The combination `15 f₁ + 10 f₂ + 6 f₃` has
leading coefficient `31` and is not monic.
Original citation: Milne, Algebraic Number Theory, Example 8.27.
See more: Conrad, Recognizing Galois groups S_n and A_n, §1 and Theorem 2.1.
Catalogue: nt-con-constructing-a-degree-n-polynomial-with-galois-group-s-n. -/
def SymmetricGroupConstruction.polynomial {n : ℕ} (D : SymmetricGroupConstruction n) : ℤ[X] :=
  C (-15) * D.f₁ + C 10 * D.f₂ + C 6 * D.f₃

end Polynomial
