/-
Truncated polynomial rings and their residue functional.
-/
import Canon.Lemmas.Cluster.ResidueRank.GeometricBound
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Jets

The quotient of a polynomial ring by the powers `x v ^ D v` carries the functional that reads
the coefficient of `∏ x v ^ (D v - 1)`. In it a polynomial with nonzero constant term is a unit,
and the top power of one variable times a polynomial in that variable extracts a coefficient.

## Main definitions

* `Cluster.ResidueRank.Jet`: the quotient.
* `Cluster.ResidueRank.jetResidue`: the functional.
* `Cluster.ResidueRank.dropVar`: setting one variable to zero.

## Main results

* `Cluster.ResidueRank.isUnit_jetMk`: the units.
* `Cluster.ResidueRank.jetResidue_coeff`: extraction of a coefficient.
* `Cluster.ResidueRank.jetResidue_jetMk`: the link with `coeffResidue`.
-/

noncomputable section

open MvPolynomial

namespace Cluster.ResidueRank

variable {K σ : Type*} [Field K]

/-- The ideal of the powers `x v ^ D v`. -/
def jetIdeal (K : Type*) [Field K] (D : σ → ℕ) : Ideal (MvPolynomial σ K) :=
  Ideal.span (Set.range fun v => X v ^ D v)

/-- The polynomials below the exponents `D`. -/
abbrev Jet (K : Type*) [Field K] (D : σ → ℕ) : Type _ :=
  MvPolynomial σ K ⧸ jetIdeal K D

/-- The class of a polynomial. -/
def jetMk (D : σ → ℕ) : MvPolynomial σ K →ₐ[K] Jet K D :=
  Ideal.Quotient.mkₐ K _

/-- The class of a variable. -/
def jetVar (D : σ → ℕ) (v : σ) : Jet K D :=
  jetMk D (X v)

/-- Every class comes from a polynomial. -/
theorem jetMk_surjective (D : σ → ℕ) : Function.Surjective (jetMk (K := K) D) :=
  Ideal.Quotient.mkₐ_surjective K _

variable {D : σ → ℕ}

/-- The defining powers vanish. -/
theorem jetVar_pow_eq_zero {v : σ} {n : ℕ} (h : D v ≤ n) : jetVar (K := K) D v ^ n = 0 := by
  refine pow_eq_zero_of_le h ?_
  rw [jetVar, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨v, rfl⟩)

/-- A class differs from that of its constant term by a nilpotent. -/
theorem isNilpotent_jetMk_sub (p : MvPolynomial σ K) :
    IsNilpotent (jetMk D p - algebraMap K (Jet K D) (constantCoeff p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [jetMk]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact (Commute.all _ _).isNilpotent_add hp hq
  | mul_X p v _ =>
    rw [map_mul, map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero]
    exact (Commute.all _ _).isNilpotent_mul_left ⟨D v, jetVar_pow_eq_zero le_rfl⟩

/-- A polynomial with nonzero constant term is a unit. -/
theorem isUnit_jetMk {p : MvPolynomial σ K} (hp : constantCoeff p ≠ 0) :
    IsUnit (jetMk D p) := by
  simpa using (isNilpotent_jetMk_sub p).isUnit_add_left_of_commute
    ((Ne.isUnit hp).map (algebraMap K (Jet K D))) (Commute.all _ _)

/-- The constant term of a unit is not zero. -/
theorem constantCoeff_ne_zero_of_isUnit (hD : ∀ v, 0 < D v) {p : MvPolynomial σ K}
    (hp : IsUnit (jetMk D p)) : constantCoeff p ≠ 0 := by
  obtain ⟨x, hx⟩ := hp.exists_right_inv
  obtain ⟨q, rfl⟩ := jetMk_surjective D x
  rw [← map_mul, ← map_one (jetMk (K := K) D)] at hx
  have hle : jetIdeal K D ≤ RingHom.ker (constantCoeff (σ := σ) (R := K)) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨v, rfl⟩
    simp [(hD v).ne']
  have h := hle (Ideal.Quotient.eq.1 hx)
  rw [RingHom.mem_ker, map_sub, map_mul, map_one, sub_eq_zero] at h
  exact fun h0 => by simp [h0] at h

/-- The top exponent. -/
def topExponent [Fintype σ] (D : σ → ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => D v - 1

/-- The functional `coeff (∏ x v ^ (D v - 1))` kills the defining ideal. -/
theorem coeff_topExponent_eq_zero [Fintype σ] (hD : ∀ v, 0 < D v) {p : MvPolynomial σ K}
    (hp : p ∈ jetIdeal K D) : ∀ q, coeff (topExponent D) (p * q) = 0 := by
  classical
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    intro q
    change coeff _ (X v ^ D v * q) = 0
    rw [X_pow_eq_monomial, coeff_monomial_mul', if_neg]
    intro hle
    have h := hle v
    simp only [topExponent, Finsupp.single_eq_same,
      Finsupp.equivFunOnFinite_symm_apply_apply] at h
    have := hD v
    omega
  | zero => intro q; rw [zero_mul, coeff_zero]
  | add x y _ _ hx hy => intro q; rw [add_mul, coeff_add, hx, hy, add_zero]
  | smul a x _ hx => intro q; rw [smul_eq_mul, mul_comm a x, mul_assoc, hx]

/-- The residue functional of the jets. -/
def jetResidue [Fintype σ] (hD : ∀ v, 0 < D v) : Jet K D →ₗ[K] K :=
  ((jetIdeal K D).restrictScalars K).liftQ (lcoeff K (topExponent D))
      (fun p hp => by simpa using coeff_topExponent_eq_zero hD hp 1) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv K (jetIdeal K D)).symm.toLinearMap

/-- The value of the functional on a class. -/
theorem jetResidue_apply [Fintype σ] (hD : ∀ v, 0 < D v) (p : MvPolynomial σ K) :
    jetResidue hD (jetMk D p) = coeff (topExponent D) p :=
  rfl

section DropVar

variable [DecidableEq σ]

/-- Setting the variable `a` to zero, on polynomials. -/
theorem coeff_aeval_update_zero (a : σ) (p : MvPolynomial σ K) :
    ∀ e : σ →₀ ℕ, e a ≠ 0 →
      coeff e (aeval (R := K) (Function.update (X : σ → MvPolynomial σ K) a 0) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro e he
    rw [aeval_C, algebraMap_eq, coeff_C, if_neg]
    rintro rfl
    exact he rfl
  | add p q hp hq => intro e he; rw [map_add, coeff_add, hp e he, hq e he, add_zero]
  | mul_X p i hp =>
    intro e he
    rw [map_mul, aeval_X]
    rcases eq_or_ne i a with rfl | hi
    · rw [Function.update_self, mul_zero, coeff_zero]
    · rw [Function.update_of_ne hi, coeff_mul_X']
      split_ifs
      · refine hp _ ?_
        simpa [Finsupp.single_eq_of_ne hi.symm] using he
      · rfl

/-- Setting the variable `a` to zero. -/
def dropVar (D : σ → ℕ) (a : σ) : Jet K D →ₐ[K] Jet K D :=
  Ideal.Quotient.liftₐ _ ((jetMk D).comp (aeval (Function.update X a 0))) fun p hp => by
    have hle : jetIdeal K D ≤
        RingHom.ker ((jetMk (K := K) D).comp (aeval (Function.update X a 0))) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨v, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.comp_apply, map_pow, map_pow, aeval_X]
      rcases eq_or_ne v a with rfl | hv
      · rw [Function.update_self, map_zero]
        rcases (D v).eq_zero_or_pos with h | h
        · rw [h, pow_zero]
          simpa [h] using jetVar_pow_eq_zero (K := K) (D := D) (v := v) (n := 0) h.le
        · exact zero_pow h.ne'
      · rw [Function.update_of_ne hv]
        exact jetVar_pow_eq_zero le_rfl
    exact hle hp

/-- The value on the class of a polynomial. -/
theorem dropVar_jetMk (a : σ) (p : MvPolynomial σ K) :
    dropVar D a (jetMk D p) = jetMk D (aeval (Function.update X a 0) p) :=
  rfl

/-- The dropped variable becomes zero, the others stay. -/
theorem dropVar_jetVar (a v : σ) :
    dropVar (K := K) D a (jetVar D v) = if v = a then 0 else jetVar D v := by
  rw [jetVar, dropVar_jetMk, aeval_X]
  split_ifs with h
  · rw [h, Function.update_self, map_zero]
  · rw [Function.update_of_ne h]

/-- The top power of a variable only sees the value at zero of the rest. -/
theorem jetVar_pow_mul_dropVar (a : σ) {n : ℕ} (hn : D a ≤ n + 1) (z : Jet K D) :
    jetVar D a ^ n * dropVar D a z = jetVar D a ^ n * z := by
  obtain ⟨p, rfl⟩ := jetMk_surjective D z
  induction p using MvPolynomial.induction_on with
  | C c => rw [dropVar_jetMk, aeval_C]; rfl
  | add p q hp hq => rw [map_add, map_add, mul_add, mul_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, ← mul_assoc, hp, ← jetVar.eq_def, dropVar_jetVar]
    split_ifs with h
    · subst h
      rw [mul_zero, mul_left_comm, ← pow_succ, jetVar_pow_eq_zero hn, mul_zero]
    · rw [mul_assoc]

variable [Fintype σ] (hD : ∀ v, 0 < D v)

/-- Only the top power of a variable survives the residue. -/
theorem jetResidue_dropVar_mul_pow {a : σ} {n : ℕ} (hn : n ≠ D a - 1) (z : Jet K D) :
    jetResidue hD (dropVar D a z * jetVar D a ^ n) = 0 := by
  obtain ⟨p, rfl⟩ := jetMk_surjective D z
  rw [dropVar_jetMk, jetVar, ← map_pow, ← map_mul, jetResidue_apply, X_pow_eq_monomial,
    coeff_mul_monomial']
  split_ifs with h
  · rw [mul_one]
    refine coeff_aeval_update_zero a p _ ?_
    have h1 := h a
    simp only [topExponent, Finsupp.single_eq_same, Finsupp.tsub_apply,
      Finsupp.equivFunOnFinite_symm_apply_apply] at h1 ⊢
    omega
  · rfl

/-- **Extraction**: the top power of a variable times the coefficient of that degree is the value
at that variable, against anything free of it. -/
theorem jetResidue_coeff {a : σ} {M : Jet K D} (hM : dropVar D a M = M)
    (Ψ : Polynomial (Jet K D)) :
    jetResidue hD (M * jetVar D a ^ (D a - 1) * Ψ.coeff (D a - 1)) =
      jetResidue hD (M * Ψ.eval₂ ((dropVar (K := K) D a).toRingHom) (jetVar D a)) := by
  induction Ψ using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [Polynomial.coeff_add, Polynomial.eval₂_add, mul_add, mul_add, map_add, map_add, hP, hQ]
  | monomial n z =>
    rw [Polynomial.eval₂_monomial, Polynomial.coeff_monomial]
    split_ifs with h
    · rw [h, mul_assoc, mul_comm (jetVar D a ^ _) z]
      congr 2
      rw [mul_comm, mul_comm (_ : Jet K D) (jetVar D a ^ _)]
      exact (jetVar_pow_mul_dropVar a (by omega) z).symm
    · rw [mul_zero, map_zero, ← mul_assoc, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      conv_rhs => rw [← hM, ← map_mul]
      exact (jetResidue_dropVar_mul_pow hD h _).symm

end DropVar

/-- On classes the functional is the residue with unit weight. -/
theorem jetResidue_jetMk {ι : Type*} [Fintype ι] {β : ι → ℕ} {E : ι → ℕ}
    (hE : ∀ v : Var β, 0 < E v.1) (p : MvPolynomial (Var β) K) :
    jetResidue (D := fun v : Var β => E v.1) hE (jetMk _ p) =
      coeffResidue (fun k => (E k : ℤ)) β 1 p := by
  rw [jetResidue_apply, coeffResidue, if_pos fun v => by exact_mod_cast hE v,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, one_mul, lcoeff_apply]
  congr 1
  ext v
  simp [topExponent]

end Cluster.ResidueRank

end
