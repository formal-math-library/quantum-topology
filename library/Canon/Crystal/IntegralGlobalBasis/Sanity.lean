/-
Tests for the canonical basis (global crystal basis) of the integral form of the negative part.
-/
import Canon.Crystal.IntegralGlobalBasis
import Canon.Crystal.GlobalBasis.Sanity
import Canon.Lemmas.Crystal.IntegralGlobalBasis

/-!
# Tests for the global crystal basis of `A_f`

Here `f` is the negative part of the quantum group of a Cartan datum `C`, `A_f` its integral form
over `ℤ[q, q⁻¹]` and `B = LusztigAlgebraB.integralGlobalBasis C` the global crystal basis of
`A_f`.

* Members: the unit `1`, the generators `θ_i`, all their divided powers `θ_i^(k)` and, for two
  different indices, the products `θ_i^(a) θ_j^(b)`.
* Non-members: `0`, `-1`, the negative of every member, and the scalar multiples `a • 1` with
  `a ≠ 1`.  Four scalars show that each of the four conditions is needed: `q • 1` (class zero
  modulo `q`), `2 • 1` (class not in `B(∞)`), `(1 + q) • 1` (not fixed by the bar involution) and
  `((1 + q + q²) / (1 + q²)) • 1` (not in `A_f`).
* The set `B` lies in `A_f`; each member of `B(∞)` is the class of exactly one member of `B`, and
  of exactly one element of `A_f ∩ L(∞)` fixed by the bar involution; `B` is a basis of `A_f` over
  `ℤ[q, q⁻¹]` and a basis of `f` over `ℚ(q)`.
* `B` is Lusztig's canonical basis of `f`, and it is Kashiwara's lower global basis, taken in the
  form over `ℚ[q, q⁻¹]`.
* For a dominant weight `lam` of a weight lattice, the nonzero vectors `b • u_lam`, `b` in `B`,
  form a basis of the integrable highest weight module `V(lam)` over `ℚ(q)`.
* For `𝔰𝔩₂` (a Cartan datum on a one-element index set) `B` is the set of the divided powers
  `θ^(k)`.
* Type `A₂`: the monomials `θ_0^(2) θ_1` and `θ_1 θ_0^(2)` are members with different classes in
  `B(∞)`; their sum `θ_0 θ_1 θ_0` lies in `A_f` and in `L(∞)` and is fixed by the bar involution,
  but it is not a member.
-/

namespace QuantumGroup

namespace IntegralGlobalBasisSanity

open scoped Pointwise

open LusztigAlgebraB

section Members

variable {I : Type*} (C : CartanDatum I)

/-- The unit `1` belongs to the global crystal basis of `A_f`. -/
theorem one_mem : (1 : LusztigAlgebraB C) ∈ integralGlobalBasis C := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact GlobalBasisSanity.one_mem_globalBasis C

/-- Every divided power `θ_i^(k) = θ_i^k / [k]_{q_i}!` belongs to the global crystal basis of
`A_f`. -/
theorem dividedPower_theta_mem (i : I) (k : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) k ∈
      integralGlobalBasis C := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact GlobalBasisSanity.dividedPower_theta_mem_globalBasis C i k

/-- Every generator `θ_i` belongs to the global crystal basis of `A_f`. -/
theorem theta_mem (i : I) : theta C i ∈ integralGlobalBasis C := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact GlobalBasisSanity.theta_mem_globalBasis C i

/-- For two different indices `i`, `j` the products `θ_i^(a) θ_j^(b)` of divided powers belong to
the global crystal basis of `A_f`. -/
theorem dividedPower_mul_dividedPower_mem {i j : I} (h : j ≠ i) (a b : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) a *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j) (theta C j)
          b ∈ integralGlobalBasis C := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact GlobalBasisSanity.dividedPower_mul_dividedPower_mem_globalBasis C h a b

/-- For two different indices `i`, `j` both products `θ_i θ_j` and `θ_j θ_i` belong to the global
crystal basis of `A_f`. -/
theorem theta_mul_theta_mem {i j : I} (h : j ≠ i) :
    theta C i * theta C j ∈ integralGlobalBasis C ∧
      theta C j * theta C i ∈ integralGlobalBasis C := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact GlobalBasisSanity.theta_mul_theta_mem_globalBasis C h

/-- `0` does not belong to the global crystal basis of `A_f`. -/
theorem zero_not_mem : (0 : LusztigAlgebraB C) ∉ integralGlobalBasis C := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact GlobalBasisSanity.zero_not_mem_globalBasis C

/-- Among the scalar multiples of `1` only `1` itself belongs to the global crystal basis of
`A_f`. -/
theorem smul_one_mem_iff (a : RatFunc ℚ) :
    a • (1 : LusztigAlgebraB C) ∈ integralGlobalBasis C ↔ a = 1 := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact GlobalBasisSanity.smul_one_mem_globalBasis_iff C a

/-- `-1` does not belong to the global crystal basis of `A_f`: the signs of its members are
fixed. -/
theorem neg_one_not_mem : (-1 : LusztigAlgebraB C) ∉ integralGlobalBasis C := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact GlobalBasisSanity.neg_one_not_mem_globalBasis C

/-- The negative of a member of the global crystal basis of `A_f` is not a member. -/
theorem neg_not_mem {G : LusztigAlgebraB C} (hG : G ∈ integralGlobalBasis C) :
    -G ∉ integralGlobalBasis C := by
  rw [integralGlobalBasis_eq_globalBasis] at hG ⊢
  exact GlobalBasisSanity.neg_not_mem_globalBasis C hG

/-- `q • 1` does not belong to the global crystal basis of `A_f`: its class modulo `q L(∞)` is
zero. -/
theorem X_smul_one_not_mem :
    (RatFunc.X : RatFunc ℚ) • (1 : LusztigAlgebraB C) ∉ integralGlobalBasis C := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact GlobalBasisSanity.X_smul_one_not_mem_globalBasis C

/-- `2 • 1` does not belong to the global crystal basis of `A_f`: it lies in `A_f` and in `L(∞)`
and is fixed by the bar involution, but its class modulo `q L(∞)` is not in `B(∞)`. -/
theorem two_smul_one_not_mem :
    (2 : RatFunc ℚ) • (1 : LusztigAlgebraB C) ∉ integralGlobalBasis C := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact GlobalBasisSanity.two_smul_one_not_mem_globalBasis C

/-- `(1 + q) • 1` does not belong to the global crystal basis of `A_f`: it lies in `A_f` and has
the class of `1` modulo `q L(∞)`, but the bar involution sends it to `(1 + q⁻¹) • 1`. -/
theorem one_add_X_smul_one_not_mem :
    (1 + RatFunc.X : RatFunc ℚ) • (1 : LusztigAlgebraB C) ∉ integralGlobalBasis C := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact GlobalBasisSanity.one_add_X_smul_one_not_mem_globalBasis C

/-- `((1 + q + q²) / (1 + q²)) • 1` does not belong to the global crystal basis of `A_f`: it is
fixed by the bar involution and has the class of `1` modulo `q L(∞)`, but its coefficient is not
a Laurent polynomial in `q`. -/
theorem symmetric_quotient_smul_one_not_mem :
    ((1 + RatFunc.X + RatFunc.X ^ 2) / (1 + RatFunc.X ^ 2) : RatFunc ℚ) •
      (1 : LusztigAlgebraB C) ∉ integralGlobalBasis C := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact GlobalBasisSanity.symmetric_quotient_smul_one_not_mem_globalBasis C

end Members

/-! ### The basis -/

section Basis

variable {I : Type*} (C : CartanDatum I)

/-- The global crystal basis lies in the integral form `A_f`. -/
theorem subset_integralForm : integralGlobalBasis C ⊆ integralForm C :=
  fun _ hG => hG.1

/-- The members of the global crystal basis of `A_f` are fixed by the bar involution. -/
theorem bar_eq_of_mem {G : LusztigAlgebraB C} (hG : G ∈ integralGlobalBasis C) : bar C G = G :=
  hG.2.2.1

/-- Each member `b` of `B(∞)` is the class in `L(∞) / q L(∞)` of exactly one member `G(b)` of the
global crystal basis of `A_f`. -/
theorem existsUnique_mem {b : ↥(crystalLattice C) ⧸
      Submodule.comap (crystalLattice C).subtype ((RatFunc.X : RatFunc ℚ) • crystalLattice C)}
    (hb : b ∈ crystal C) :
    ∃! G : crystalLattice C,
      (G : LusztigAlgebraB C) ∈ integralGlobalBasis C ∧ Submodule.Quotient.mk G = b := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact GlobalBasisSanity.existsUnique_mem_globalBasis C hb

/-- Each member `b` of `B(∞)` is the class in `L(∞) / q L(∞)` of exactly one element of
`A_f ∩ L(∞)` that is fixed by the bar involution. -/
theorem existsUnique_mem_integralForm {b : ↥(crystalLattice C) ⧸
      Submodule.comap (crystalLattice C).subtype ((RatFunc.X : RatFunc ℚ) • crystalLattice C)}
    (hb : b ∈ crystal C) :
    ∃! G : crystalLattice C, (G : LusztigAlgebraB C) ∈ integralForm C ∧
      bar C (G : LusztigAlgebraB C) = G ∧ Submodule.Quotient.mk G = b := by
  obtain ⟨G, ⟨hG, hGb⟩, huniq⟩ := existsUnique_mem C hb
  refine ⟨G, ⟨hG.1, hG.2.2.1, hGb⟩, fun G' hG' => huniq G' ⟨⟨hG'.1, G'.2, hG'.2.1, G', rfl, ?_⟩,
    hG'.2.2⟩⟩
  rw [hG'.2.2]
  exact hb

/-- The global crystal basis is the set of the elements `G(b)`: an element belongs to it exactly
when it is an element of `A_f ∩ L(∞)` fixed by the bar involution whose class is a member of
`B(∞)`. -/
theorem mem_iff (G : LusztigAlgebraB C) :
    G ∈ integralGlobalBasis C ↔ ∃ b ∈ crystal C, ∃ x : crystalLattice C,
      (x : LusztigAlgebraB C) = G ∧ G ∈ integralForm C ∧ bar C G = G ∧
        Submodule.Quotient.mk x = b := by
  constructor
  · rintro ⟨h1, -, h3, x, hx, hb⟩
    exact ⟨_, hb, x, hx, h1, h3, rfl⟩
  · rintro ⟨b, hb, x, rfl, h1, h3, rfl⟩
    exact ⟨h1, x.2, h3, x, rfl, hb⟩

/-- The global crystal basis is linearly independent over `ℤ[q, q⁻¹]`. -/
theorem linearIndependent_int :
    LinearIndependent (laurentSubalgebra ℤ ℚ)
      (fun G : integralGlobalBasis C => (G : LusztigAlgebraB C)) := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact (GlobalBasisSanity.isCanonicalBasisUpToSign_globalBasis C).1

/-- The global crystal basis spans the integral form `A_f` over `ℤ[q, q⁻¹]`: with the linear
independence, it is a basis of `A_f` over `ℤ[q, q⁻¹]`. -/
theorem span_int :
    Submodule.span (laurentSubalgebra ℤ ℚ) (integralGlobalBasis C) =
      Subalgebra.toSubmodule (integralForm C) := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact (GlobalBasisSanity.isCanonicalBasisUpToSign_globalBasis C).2.1

/-- The global crystal basis of `A_f` is a basis of the negative part over `ℚ(q)`: its members
are linearly independent and span the negative part. -/
theorem linearIndependent_and_span :
    LinearIndependent (RatFunc ℚ) (fun G : integralGlobalBasis C => (G : LusztigAlgebraB C)) ∧
      Submodule.span (RatFunc ℚ) (integralGlobalBasis C) = ⊤ := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact GlobalBasisSanity.linearIndependent_and_span_globalBasis C

/-- The global crystal basis of `A_f` is almost orthonormal for Lusztig's form: it is a canonical
basis up to signs. -/
theorem isCanonicalBasisUpToSign : IsCanonicalBasisUpToSign C (integralGlobalBasis C) := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact GlobalBasisSanity.isCanonicalBasisUpToSign_globalBasis C

/-- The global crystal basis of `A_f` is Lusztig's canonical basis of the negative part. -/
theorem eq_canonicalBasis : integralGlobalBasis C = canonicalBasis C := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact (GlobalBasisSanity.canonicalBasis_eq_globalBasis C).symm

/-- The global crystal basis of `A_f` is Kashiwara's lower global basis of the negative part,
which is taken in the larger form over `ℚ[q, q⁻¹]`. -/
theorem eq_globalBasis : integralGlobalBasis C = globalBasis C :=
  integralGlobalBasis_eq_globalBasis C

end Basis

/-! ### The basis of an integrable highest weight module -/

section Module

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- For a dominant weight `lam`, the nonzero vectors `b • u_lam` with `b` in the global crystal
basis of `A_f` are linearly independent over `ℚ(q)` and span the integrable highest weight module
`V(lam)`: they form a basis of `V(lam)`. -/
theorem linearIndependent_and_span_smul_vector :
    LinearIndependent (RatFunc ℚ)
        (fun x : {x : IntegrableModule W lam hlam | x ≠ 0 ∧
          ∃ b ∈ integralGlobalBasis C, x = b • IntegrableModule.vector W lam hlam} =>
          (x : IntegrableModule W lam hlam)) ∧
      Submodule.span (RatFunc ℚ) {x : IntegrableModule W lam hlam | x ≠ 0 ∧
        ∃ b ∈ integralGlobalBasis C, x = b • IntegrableModule.vector W lam hlam} = ⊤ := by
  rw [eq_canonicalBasis]
  exact ⟨GlobalBasisSanity.linearIndependent_canonicalBasis_module W lam hlam,
    GlobalBasisSanity.span_canonicalBasis_module W lam hlam⟩

end Module

/-! ### Rank one -/

section RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I)

/-- For `𝔰𝔩₂`, that is for a Cartan datum on a one-element index set, the global crystal basis
of `A_f` is the set of the divided powers `θ^(k)`. -/
theorem eq_range_dividedPower_of_unique :
    integralGlobalBasis C = Set.range fun k : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (theta C default) k := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact GlobalBasisSanity.globalBasis_eq_of_unique C

end RankOne

/-! ### Type `A₂` -/

section TypeATwo

/-- In type `A₂` (the quantum group of `𝔰𝔩₃`) the monomials `θ_0^(2) θ_1` and `θ_1 θ_0^(2)` belong
to the global crystal basis of `A_f`, and their classes modulo `q L(∞)` are different. -/
theorem typeA_two_dividedPower_mul_theta_mem :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (theta (CartanDatum.typeA 2) 0) 2 * theta (CartanDatum.typeA 2) 1 ∈
        integralGlobalBasis (CartanDatum.typeA 2) ∧
      theta (CartanDatum.typeA 2) 1 *
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (theta (CartanDatum.typeA 2) 0) 2 ∈
        integralGlobalBasis (CartanDatum.typeA 2) ∧
      (Submodule.Quotient.mk
          (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (theta (CartanDatum.typeA 2) 0) 2 * theta (CartanDatum.typeA 2) 1) :
        LusztigAlgebraB (CartanDatum.typeA 2) ⧸
          (RatFunc.X : RatFunc ℚ) • crystalLattice (CartanDatum.typeA 2)) ≠
        Submodule.Quotient.mk
          (theta (CartanDatum.typeA 2) 1 *
            dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (theta (CartanDatum.typeA 2) 0) 2) := by
  rw [integralGlobalBasis_eq_globalBasis]
  exact GlobalBasisSanity.typeA_two_dividedPower_mul_theta_mem_globalBasis

/-- In type `A₂` the quantum Serre relation reads `θ_0 θ_1 θ_0 = θ_0^(2) θ_1 + θ_1 θ_0^(2)`.
This element lies in `A_f` and in `L(∞)` and is fixed by the bar involution, but it does not
belong to the global crystal basis of `A_f`: it is the sum of two different members. -/
theorem typeA_two_theta_mul_theta_mul_theta_not_mem :
    theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
          theta (CartanDatum.typeA 2) 0 =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (theta (CartanDatum.typeA 2) 0) 2 * theta (CartanDatum.typeA 2) 1 +
          theta (CartanDatum.typeA 2) 1 *
            dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (theta (CartanDatum.typeA 2) 0) 2 ∧
      theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
          theta (CartanDatum.typeA 2) 0 ∈ integralForm (CartanDatum.typeA 2) ∧
      theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
          theta (CartanDatum.typeA 2) 0 ∈ crystalLattice (CartanDatum.typeA 2) ∧
      bar (CartanDatum.typeA 2)
          (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
            theta (CartanDatum.typeA 2) 0) =
        theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
          theta (CartanDatum.typeA 2) 0 ∧
      theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
          theta (CartanDatum.typeA 2) 0 ∉ integralGlobalBasis (CartanDatum.typeA 2) := by
  obtain ⟨h1, -, h3, h4, h5⟩ :=
    GlobalBasisSanity.typeA_two_theta_mul_theta_mul_theta_not_mem_globalBasis
  refine ⟨h1, ?_, h3, h4, ?_⟩
  · exact mul_mem (mul_mem (theta_mem_integralForm _ _ 0) (theta_mem_integralForm _ _ 1))
      (theta_mem_integralForm _ _ 0)
  · rw [integralGlobalBasis_eq_globalBasis]
    exact h5

end TypeATwo

end IntegralGlobalBasisSanity

end QuantumGroup
