import Canon.Hecke.MarkovTrace
import Canon.Lemmas.Hecke.SymmetricModel
import Canon.Lemmas.Hecke.ConjAnti
import Canon.Lemmas.Hecke.OcneanuTrace
import Canon.Lemmas.Hecke.MarkovFamily
import Canon.Lemmas.Hecke.Tower
import Canon.Lemmas.Homfly.SkeinAlgebra

/-!
# Tests for the idempotent generators and for Markov traces

The idempotent generators: they are idempotents, they are the eigenprojections of the
generators for the eigenvalue `-1`, they recover the generators, they satisfy the two relations
that present the Hecke algebra in terms of idempotents, their values under the two
one-dimensional representations are `0` and `1`, in the quotient of the group algebra of the
braid group they are the elements `(q - s t σ_i) / (1 + q)`, and over the complex numbers, for
`q` real or of modulus one, exactly one star operation fixes them.

Markov traces: the two one-dimensional representations are Markov traces, with the values `0`
and `1` on the first idempotent generator; at `q = 1` the coefficient of the identity in the
group algebra of the symmetric group is a Markov trace with the value `1 / 2` there.  A
functional with the same Markov property that is not a trace is not a Markov trace, nor is the
mean of the two one-dimensional representations, a normalised trace.  The factor `η` in the
Markov property is the value on the first idempotent generator, the parameter of the trace.  A
Markov trace takes the value `η` on every idempotent generator, multiplies by `q - η (1 + q)`
when the last generator is inserted, has the Markov property in two-sided form, and is
determined by `η`; more precisely, a normalised functional with the two-sided Markov property is
equal to the Markov trace with the same parameter.  For `1 + q ≠ 0` there is a Markov trace with
any given parameter, in particular exactly one with the parameter
`(q - q ^ N) / ((1 + q) * (1 - q ^ N))`.
-/

namespace HeckeAlgebraB.Sanity.MarkovTrace

variable {k : Type*} [Field k]

/-! ### The idempotent generators -/

/-- The idempotent generator is an idempotent. -/
theorem idem_mul_self (q : k) (hq : 1 + q ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    idem q i * idem q i = idem q i :=
  Quadratic.idemOf_mul_self hq (T_mul_self (q - 1) q i)

/-- The idempotent generator is the eigenprojection of the generator for the eigenvalue `-1`:
`g_i * e_i = -e_i`. -/
theorem T_mul_idem (q : k) {n : ℕ} (i : Fin (n - 1)) :
    T (q - 1) q i * idem q i = -idem q i :=
  Quadratic.mul_idemOf (T_mul_self (q - 1) q i)

/-- The generator is recovered from its idempotent: `g_i = q - (1 + q) e_i`. -/
theorem T_eq_smul_one_sub_smul_idem (q : k) (hq : 1 + q ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    T (q - 1) q i = q • (1 : HeckeAlgebraB k (q - 1) q n) - (1 + q) • idem q i :=
  Quadratic.eq_sub_smul_idemOf hq (T (q - 1) q i)

/-- Idempotent generators at distance at least two commute. -/
theorem idem_mul_idem_comm (q : k) {n : ℕ} (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    idem q i * idem q j = idem q j * idem q i :=
  Quadratic.idemOf_comm (T_comm (q - 1) q i j h)

/-- Neighbouring idempotent generators satisfy
`e_i e_j e_i - q / (1 + q)² e_i = e_j e_i e_j - q / (1 + q)² e_j`. -/
theorem idem_braid (q : k) (hq : 1 + q ≠ 0) {n : ℕ} (i j : Fin (n - 1))
    (h : j.val = i.val + 1) :
    idem q i * idem q j * idem q i - (q / (1 + q) ^ 2) • idem q i =
      idem q j * idem q i * idem q j - (q / (1 + q) ^ 2) • idem q j :=
  Quadratic.idemOf_braid hq (T_mul_self (q - 1) q i) (T_mul_self (q - 1) q j)
    (T_braid (q - 1) q i j h)

/-- The one-dimensional representation `g_i ↦ q` sends every idempotent generator to `0`. -/
theorem character_self_idem (q : k) {n : ℕ} (i : Fin (n - 1)) :
    character (q - 1) q q (by ring) n (idem q i) = 0 := by
  simp [idem, character_T]

/-- The one-dimensional representation `g_i ↦ -1` sends every idempotent generator to `1`. -/
theorem character_neg_one_idem (q : k) (hq : 1 + q ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    character (q - 1) q (-1) (by ring) n (idem q i) = 1 := by
  simp only [idem, map_smul, map_sub, map_one, character_T, smul_eq_mul, mul_one]
  field_simp
  ring

/-- For `1 + q ≠ 0` the idempotent generators are not zero. -/
theorem idem_ne_zero (q : k) (hq : 1 + q ≠ 0) {n : ℕ} (i : Fin (n - 1)) : idem q i ≠ 0 := by
  intro h
  have h1 := character_neg_one_idem q hq i
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The idempotent generators are not one. -/
theorem idem_ne_one (q : k) {n : ℕ} (i : Fin (n - 1)) : idem q i ≠ 1 := by
  intro h
  have h0 := character_self_idem q i
  rw [h, map_one] at h0
  exact one_ne_zero h0

/-- The value at `q = -1`, where the quotient by `1 + q` has no meaning, is zero. -/
theorem idem_neg_one {n : ℕ} (i : Fin (n - 1)) : idem (-1 : k) i = 0 := by
  simp [idem]

/-- The tower maps send idempotent generators to idempotent generators with the same index. -/
theorem incl_idem (q : k) {m n : ℕ} (h : m ≤ n) (i : Fin (m - 1)) :
    incl (q - 1) q h (idem q i) = idem q (Fin.castLE (Nat.sub_le_sub_right h 1) i) := by
  simp [idem, incl_T]

/-- For `1 + q ≠ 0` the idempotent generators generate the Hecke algebra. -/
theorem adjoin_range_idem (q : k) (hq : 1 + q ≠ 0) (n : ℕ) :
    Algebra.adjoin k (Set.range (idem q : Fin (n - 1) → HeckeAlgebraB k (q - 1) q n)) = ⊤ := by
  have key : ∀ x : HeckeAlgebraB k (q - 1) q n,
      x ∈ Algebra.adjoin k (Set.range (idem q : Fin (n - 1) → HeckeAlgebraB k (q - 1) q n)) := by
    intro x
    induction x using Induced.induction_left with
    | h1 => exact Subalgebra.one_mem _
    | hadd x y hx hy => exact Subalgebra.add_mem _ hx hy
    | hsmul r x hx => exact Subalgebra.smul_mem _ hx r
    | hmul i x hx =>
      refine Subalgebra.mul_mem _ ?_ hx
      rw [T_eq_smul_one_sub_smul_idem q hq i]
      exact Subalgebra.sub_mem _ (Subalgebra.smul_mem _ (Subalgebra.one_mem _) q)
        (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) (1 + q))
  exact eq_top_iff.mpr fun x _ => key x

/-- The idempotent generators in the quotient of the group algebra of the braid group: for
`q = s ^ 2` and `t ≠ 0`, the standard isomorphism from the Hecke algebra onto the group algebra
of the braid group modulo `t σ_i - t⁻¹ σ_i⁻¹ = s - s⁻¹` sends the idempotent generator to
`(q - s t σ_i) / (1 + q)`. -/
theorem heckeEquiv_idem (s t : k) (hs : s ≠ 0) (ht : t ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    Homfly.SkeinAlgebra.heckeEquiv t (s - s⁻¹) ht (s * t) (mul_ne_zero hs ht) (s * s - 1) (s * s)
        (by field_simp) (by ring) n (idem (s * s) i) =
      (1 + s * s)⁻¹ • ((s * s) • (1 : Homfly.SkeinAlgebra k t (s - s⁻¹) n) -
        (s * t) • Homfly.SkeinAlgebra.ofBraid t (s - s⁻¹) (Braid.BraidGroup.σ i)) := by
  rw [idem, map_smul, map_sub, map_smul, map_one, Homfly.SkeinAlgebra.heckeEquiv_T]

open ComplexConjugate in
/-- The assignment `e_i ↦ e_i` defines a star operation on the complex Hecke algebra: for a
complex parameter `q ≠ -1` that is real or of modulus one, exactly one conjugate-linear
involution that reverses products fixes every idempotent generator. -/
theorem existsUnique_star_fixing_idem (q : ℂ) (hq : 1 + q ≠ 0)
    (hq' : conj q = q ∨ q * conj q = 1) (n : ℕ) :
    ∃! s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n,
      (∀ x y, s (x + y) = s x + s y) ∧ (∀ (c : ℂ) x, s (c • x) = conj c • s x) ∧
        (∀ x y, s (x * y) = s y * s x) ∧ (∀ x, s (s x) = x) ∧ ∀ i, s (idem q i) = idem q i := by
  refine ⟨starAnti q hq hq' n, ⟨starAnti_add hq hq', starAnti_smul hq hq', starAnti_mul hq hq',
    starAnti_starAnti hq hq', starAnti_idem hq hq'⟩, ?_⟩
  -- the five properties determine the values on `1` and on the generators
  have key : ∀ s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n,
      ((∀ x y, s (x + y) = s x + s y) ∧ (∀ (c : ℂ) x, s (c • x) = conj c • s x) ∧
        (∀ x y, s (x * y) = s y * s x) ∧ (∀ x, s (s x) = x) ∧ ∀ i, s (idem q i) = idem q i) →
      s 1 = 1 ∧ ∀ i, s (T (q - 1) q i) =
        conj q • (1 : HeckeAlgebraB ℂ (q - 1) q n) - (1 + conj q) • idem q i := by
    rintro s ⟨hadd, hsmul, hmul, hinv, hidem⟩
    have h1 : s 1 = 1 := by
      have h := hmul (s 1) 1
      rw [mul_one, hinv 1, mul_one] at h
      exact h.symm
    have hneg : ∀ x y, s (x - y) = s x - s y := fun x y => by
      have h := hadd (x - y) y
      rw [sub_add_cancel] at h
      rw [h, add_sub_cancel_right]
    refine ⟨h1, fun i => ?_⟩
    have hT : T (q - 1) q i = q • (1 : HeckeAlgebraB ℂ (q - 1) q n) - (1 + q) • idem q i :=
      Quadratic.eq_sub_smul_idemOf hq (T (q - 1) q i)
    conv_lhs => rw [hT]
    rw [hneg, hsmul, hsmul, h1, hidem, map_add, map_one]
  intro s hs
  obtain ⟨h1, hT⟩ := key s hs
  obtain ⟨h1', hT'⟩ := key (starAnti q hq hq' n)
    ⟨starAnti_add hq hq', starAnti_smul hq hq', starAnti_mul hq hq', starAnti_starAnti hq hq',
      starAnti_idem hq hq'⟩
  funext x
  induction x using Induced.induction_left with
  | h1 => rw [h1, h1']
  | hadd x y hx hy => rw [hs.1, starAnti_add hq hq', hx, hy]
  | hsmul r x hx => rw [hs.2.1, starAnti_smul hq hq', hx]
  | hmul i x hx => rw [hs.2.2.1, starAnti_mul hq hq', hx, hT, hT']

/-! ### Markov traces: examples and non-examples -/

/-- The one-dimensional representation `g_i ↦ q` is a Markov trace, with the value `0` on the
first idempotent generator. -/
theorem isMarkovTrace_limitCharacter_self (q : k) :
    IsMarkovTrace q (limitCharacter (q - 1) q q (by ring)).toLinearMap ∧
      (limitCharacter (q - 1) q q (by ring)).toLinearMap (toLimit (q - 1) q 2 (idem q 0)) = 0 := by
  refine isMarkovTrace_and_apply_idem_iff.mpr ⟨?_, fun x y => ?_, fun n x => ?_⟩
  · rw [AlgHom.toLinearMap_apply, map_one]
  · rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, map_mul, mul_comm]
  · rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, limitCharacter_toLimit,
      limitCharacter_toLimit, character_self_idem, mul_zero, zero_mul]

/-- For `1 + q ≠ 0` the one-dimensional representation `g_i ↦ -1` is a Markov trace, with the
value `1` on the first idempotent generator. -/
theorem isMarkovTrace_limitCharacter_neg_one (q : k) (hq : 1 + q ≠ 0) :
    IsMarkovTrace q (limitCharacter (q - 1) q (-1) (by ring)).toLinearMap ∧
      (limitCharacter (q - 1) q (-1) (by ring)).toLinearMap
        (toLimit (q - 1) q 2 (idem q 0)) = 1 := by
  refine isMarkovTrace_and_apply_idem_iff.mpr ⟨?_, fun x y => ?_, fun n x => ?_⟩
  · rw [AlgHom.toLinearMap_apply, map_one]
  · rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, map_mul, mul_comm]
  · rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, limitCharacter_toLimit,
      limitCharacter_toLimit, character_neg_one_idem q hq, mul_one, one_mul]

/-- At `q = 1` the Hecke tower maps to the group algebras of the symmetric groups, and the
coefficient of the identity permutation is a Markov trace, with the value `1 / 2` on the first
idempotent generator. -/
theorem isMarkovTrace_regularTrace :
    IsMarkovTrace (1 : k) (regularTrace ((1 : k) - 1) 1 (sub_self 1) rfl) ∧
      regularTrace ((1 : k) - 1) 1 (sub_self 1) rfl
        (toLimit ((1 : k) - 1) 1 2 (idem 1 0)) = 2⁻¹ := by
  refine isMarkovTrace_and_apply_idem_iff.mpr
    ⟨regularTrace_one _ _ _ _, regularTrace_mul_comm _ _ _ _, fun n x => ?_⟩
  rw [idem, map_smul, mul_smul_comm, map_smul, one_smul, map_sub, map_one, mul_sub, mul_one,
    map_sub, regularTrace_mul_T, sub_zero, one_add_one_eq_two, smul_eq_mul]

/-- At `q = 1`, the sum of the coefficients of the identity and of a `3`-cycle has the Markov
property with the factor `1 / 2` but is not a trace, so it is not a Markov trace. -/
theorem not_isMarkovTrace_skewFunctional :
    ¬ IsMarkovTrace (1 : k) (skewFunctional ((1 : k) - 1) 1 (sub_self 1) rfl) := by
  rintro ⟨-, htr, -⟩
  have h := htr (toLimit ((1 : k) - 1) 1 3 (T ((1 : k) - 1) 1 1))
    (toLimit ((1 : k) - 1) 1 3 (T ((1 : k) - 1) 1 0))
  rw [← map_mul, ← map_mul, skewFunctional_T_one_mul_T_zero,
    skewFunctional_T_zero_mul_T_one] at h
  exact one_ne_zero h

/-- The zero functional is not a Markov trace. -/
theorem not_isMarkovTrace_zero (q : k) :
    ¬ IsMarkovTrace q (0 : Limit k (q - 1) q →ₗ[k] k) := by
  rintro ⟨h, -, -⟩
  exact zero_ne_one h

/-- A normalised trace need not be a Markov trace: for `1 + q ≠ 0` and `2 ≠ 0` the mean of the
two one-dimensional representations, both of them Markov traces, has no Markov property.  Its
values on `e₁` and on `e₁ e₂` are both `1 / 2`, while the Markov property would give `η = 1 / 2`
and then `η ^ 2 = 1 / 2`. -/
theorem not_isMarkovTrace_mean (q : k) (hq : 1 + q ≠ 0) (h2 : (2 : k) ≠ 0) :
    ¬ IsMarkovTrace q ((2 : k)⁻¹ • ((limitCharacter (q - 1) q q (by ring)).toLinearMap +
      (limitCharacter (q - 1) q (-1) (by ring)).toLinearMap)) := by
  rintro ⟨-, -, η, hm⟩
  have ha := hm 0 1
  have hb := hm 1 (idem q 0)
  simp only [LinearMap.smul_apply, LinearMap.add_apply, AlgHom.toLinearMap_apply, map_mul,
    map_one, limitCharacter_toLimit, character_self_idem, character_neg_one_idem q hq,
    smul_eq_mul, mul_zero, mul_one, zero_add] at ha hb
  have h4 : (2 : k)⁻¹ * (1 + 1) = 1 := by
    rw [one_add_one_eq_two, inv_mul_cancel₀ h2]
  rw [h4, mul_one] at ha
  rw [← ha] at hb
  have h5 : (2 : k)⁻¹ * (2 : k)⁻¹ = (2 : k)⁻¹ * 1 := by rw [mul_one, ← hb]
  have h6 : (2 : k)⁻¹ = 1 := mul_left_cancel₀ (inv_ne_zero h2) h5
  have h7 : (2 : k) = 1 := by rw [← inv_inv (2 : k), h6, inv_one]
  have h8 : (1 : k) = 0 := by
    have h9 : (1 : k) + 1 = 1 := by rw [one_add_one_eq_two, h7]
    exact add_eq_left.mp h9
  exact one_ne_zero h8

/-! ### Markov traces: values and properties -/

/-- The factor in the Markov property of a Markov trace is determined by the trace: it is the
value on the first idempotent generator. -/
theorem parameter_unique {q η : k} {Tr : Limit k (q - 1) q →ₗ[k] k} (h : IsMarkovTrace q Tr)
    (hη : ∀ (n : ℕ) (x : HeckeAlgebraB k (q - 1) q (n + 1)),
      Tr (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (idem q (Fin.last n))) =
        η * Tr (toLimit (q - 1) q (n + 1) x)) :
    η = Tr (toLimit (q - 1) q 2 (idem q 0)) := by
  have h0 := hη 0 1
  rw [map_one, one_mul, h.1, mul_one] at h0
  exact h0.symm

/-- The Markov property of a Markov trace, with its value on the first idempotent generator as
the factor. -/
theorem apply_mul_idem_of_isMarkovTrace {q : k} {Tr : Limit k (q - 1) q →ₗ[k] k}
    (h : IsMarkovTrace q Tr) (n : ℕ) (x : HeckeAlgebraB k (q - 1) q (n + 1)) :
    Tr (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (idem q (Fin.last n))) =
      Tr (toLimit (q - 1) q 2 (idem q 0)) * Tr (toLimit (q - 1) q (n + 1) x) :=
  (isMarkovTrace_and_apply_idem_iff.mp ⟨h, rfl⟩).2.2 n x

/-- A Markov trace takes the same value on every idempotent generator. -/
theorem apply_idem_of_isMarkovTrace {q : k} {Tr : Limit k (q - 1) q →ₗ[k] k}
    (h : IsMarkovTrace q Tr) (n : ℕ) :
    Tr (toLimit (q - 1) q (n + 2) (idem q (Fin.last n))) =
      Tr (toLimit (q - 1) q 2 (idem q 0)) := by
  have h0 := apply_mul_idem_of_isMarkovTrace h n 1
  rwa [map_one, one_mul, h.1, mul_one] at h0

/-- A Markov trace with the value `η` on the first idempotent generator takes the value `η ^ 2`
on the product of the first two idempotent generators. -/
theorem apply_idem_mul_idem_of_isMarkovTrace {q : k} {Tr : Limit k (q - 1) q →ₗ[k] k}
    (h : IsMarkovTrace q Tr) :
    Tr (toLimit (q - 1) q 3 (idem q 0 * idem q 1)) =
      Tr (toLimit (q - 1) q 2 (idem q 0)) ^ 2 := by
  have h0 : Tr (toLimit (q - 1) q 2 (idem q (0 : Fin (2 - 1))) *
      toLimit (q - 1) q 3 (idem q (1 : Fin (3 - 1)))) =
        Tr (toLimit (q - 1) q 2 (idem q 0)) *
          Tr (toLimit (q - 1) q 2 (idem q (0 : Fin (2 - 1)))) :=
    apply_mul_idem_of_isMarkovTrace h 1 (idem q 0)
  have e : toLimit (q - 1) q 3 (idem q (0 : Fin (3 - 1))) =
      toLimit (q - 1) q 2 (idem q (0 : Fin (2 - 1))) := by
    rw [← toLimit_incl (q - 1) q (Nat.le_succ 2), incl_idem]
    rfl
  rw [map_mul, e, h0, sq]

/-- For `1 + q ≠ 0`, the Markov property in terms of the generators: inserting the last
generator multiplies a Markov trace with the value `η` on the first idempotent generator by
`q - η (1 + q)`. -/
theorem apply_mul_T_of_isMarkovTrace {q : k} (hq : 1 + q ≠ 0)
    {Tr : Limit k (q - 1) q →ₗ[k] k} (h : IsMarkovTrace q Tr) (n : ℕ)
    (x : HeckeAlgebraB k (q - 1) q (n + 1)) :
    Tr (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (T (q - 1) q (Fin.last n))) =
      (q - Tr (toLimit (q - 1) q 2 (idem q 0)) * (1 + q)) *
        Tr (toLimit (q - 1) q (n + 1) x) := by
  have h0 := apply_mul_idem_of_isMarkovTrace h n x
  rw [T_eq_smul_one_sub_smul_idem q hq (n := n + 2) (Fin.last n), map_sub, map_smul, map_smul,
    map_one, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, map_sub, map_smul, map_smul, h0,
    smul_eq_mul, smul_eq_mul]
  ring

/-- For `1 + q ≠ 0`, the Markov property in two-sided form: a Markov trace with the value `η` on
the first idempotent generator satisfies `Tr (x g y) = (q - η (1 + q)) Tr (x y)` for `x`, `y`
from the algebra on `n + 1` strands and `g` the last generator of the algebra on `n + 2`
strands. -/
theorem apply_mul_T_mul_of_isMarkovTrace {q : k} (hq : 1 + q ≠ 0)
    {Tr : Limit k (q - 1) q →ₗ[k] k} (h : IsMarkovTrace q Tr) (n : ℕ)
    (x y : HeckeAlgebraB k (q - 1) q (n + 1)) :
    Tr (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (T (q - 1) q (Fin.last n)) *
      toLimit (q - 1) q (n + 1) y) =
        (q - Tr (toLimit (q - 1) q 2 (idem q 0)) * (1 + q)) *
          Tr (toLimit (q - 1) q (n + 1) (x * y)) := by
  rw [h.2.1, ← mul_assoc, ← map_mul, apply_mul_T_of_isMarkovTrace hq h, map_mul, h.2.1,
    ← map_mul (toLimit (q - 1) q (n + 1))]

/-- The Markov property in two-sided form: a Markov trace with the value `η` on the first
idempotent generator satisfies `Tr (x e y) = η Tr (x y)` for `x`, `y` from the algebra on
`n + 1` strands and `e` the idempotent of the last generator of the algebra on `n + 2`
strands. -/
theorem apply_mul_idem_mul_of_isMarkovTrace {q : k} {Tr : Limit k (q - 1) q →ₗ[k] k}
    (h : IsMarkovTrace q Tr) (n : ℕ) (x y : HeckeAlgebraB k (q - 1) q (n + 1)) :
    Tr (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (idem q (Fin.last n)) *
      toLimit (q - 1) q (n + 1) y) =
        Tr (toLimit (q - 1) q 2 (idem q 0)) * Tr (toLimit (q - 1) q (n + 1) (x * y)) := by
  rw [h.2.1, ← mul_assoc, ← map_mul, apply_mul_idem_of_isMarkovTrace h, map_mul, h.2.1,
    ← map_mul (toLimit (q - 1) q (n + 1))]

/-- For `1 + q ≠ 0`, two linear functionals with value `1` at `1` that satisfy the two-sided
Markov property with the same parameter are equal. -/
theorem eq_of_two_sided {q η : k} (hq : 1 + q ≠ 0) {φ ψ : Limit k (q - 1) q →ₗ[k] k}
    (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    (hMφ : ∀ (n : ℕ) (x y : HeckeAlgebraB k (q - 1) q (n + 1)),
      φ (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (idem q (Fin.last n)) *
        toLimit (q - 1) q (n + 1) y) = η * φ (toLimit (q - 1) q (n + 1) (x * y)))
    (hMψ : ∀ (n : ℕ) (x y : HeckeAlgebraB k (q - 1) q (n + 1)),
      ψ (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (idem q (Fin.last n)) *
        toLimit (q - 1) q (n + 1) y) = η * ψ (toLimit (q - 1) q (n + 1) (x * y))) :
    φ = ψ := by
  have key : ∀ {S : Limit k (q - 1) q →ₗ[k] k}, S 1 = 1 →
      (∀ (n : ℕ) (x y : HeckeAlgebraB k (q - 1) q (n + 1)),
        S (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (idem q (Fin.last n)) *
          toLimit (q - 1) q (n + 1) y) = η * S (toLimit (q - 1) q (n + 1) (x * y))) →
      (∀ n, (S.comp (toLimit (q - 1) q n).toLinearMap) 1 = 1) ∧
      (∀ n (x : HeckeAlgebraB k (q - 1) q n),
        (S.comp (toLimit (q - 1) q (n + 1)).toLinearMap) (incl (q - 1) q (Nat.le_succ n) x) =
          (S.comp (toLimit (q - 1) q n).toLinearMap) x) ∧
      (∀ n (x y : HeckeAlgebraB k (q - 1) q (n + 1)),
        (S.comp (toLimit (q - 1) q (n + 2)).toLinearMap)
          (incl (q - 1) q (Nat.le_succ (n + 1)) x * T (q - 1) q (n := n + 2) (Fin.last n) *
            incl (q - 1) q (Nat.le_succ (n + 1)) y) =
          (q - η * (1 + q)) * (S.comp (toLimit (q - 1) q (n + 1)).toLinearMap) (x * y)) := by
    intro S hS hM
    refine ⟨fun n => ?_, fun n x => ?_, fun n x y => ?_⟩
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, hS]
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, toLimit_incl]
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, toLimit_incl]
      have h0 : S (toLimit (q - 1) q (n + 1) x *
          toLimit (q - 1) q (n + 2) (idem q (Fin.last n)) * toLimit (q - 1) q (n + 1) y) =
            η * S (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 1) y) := by
        rw [← map_mul (toLimit (q - 1) q (n + 1))]
        exact hM n x y
      rw [T_eq_smul_one_sub_smul_idem q hq (n := n + 2) (Fin.last n), map_sub, map_smul,
        map_smul, map_one, mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
        smul_mul_assoc, mul_one, map_sub, map_smul, map_smul, h0, smul_eq_mul, smul_eq_mul]
      ring
  obtain ⟨a1, a2, a3⟩ := key hφ hMφ
  obtain ⟨b1, b2, b3⟩ := key hψ hMψ
  have hfam := ocneanu_family_unique (q - 1) q (q - η * (1 + q))
    (fun n => φ.comp (toLimit (q - 1) q n).toLinearMap)
    (fun n => ψ.comp (toLimit (q - 1) q n).toLinearMap) a1 b1 a2 b2 a3 b3
  refine LinearMap.ext fun y => ?_
  obtain ⟨n, x, rfl⟩ := exists_toLimit_eq (q - 1) q y
  exact congrArg (fun f : ∀ n, HeckeAlgebraB k (q - 1) q n →ₗ[k] k => f n x) hfam

/-- For `1 + q ≠ 0`, a linear functional with value `1` at `1` that has the two-sided Markov
property with the parameter of a Markov trace, its value on the first idempotent generator, is
equal to that trace; in particular it is a trace. -/
theorem eq_of_isMarkovTrace_of_two_sided {q : k} (hq : 1 + q ≠ 0)
    {Tr φ : Limit k (q - 1) q →ₗ[k] k} (h : IsMarkovTrace q Tr) (hφ : φ 1 = 1)
    (hM : ∀ (n : ℕ) (x y : HeckeAlgebraB k (q - 1) q (n + 1)),
      φ (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (idem q (Fin.last n)) *
        toLimit (q - 1) q (n + 1) y) =
          Tr (toLimit (q - 1) q 2 (idem q 0)) * φ (toLimit (q - 1) q (n + 1) (x * y))) :
    φ = Tr :=
  eq_of_two_sided hq hφ h.1 hM (apply_mul_idem_mul_of_isMarkovTrace h)

/-- For `1 + q ≠ 0` a Markov trace is determined by its value on the first idempotent
generator. -/
theorem isMarkovTrace_unique {q : k} (hq : 1 + q ≠ 0) {Tr Tr' : Limit k (q - 1) q →ₗ[k] k}
    (h : IsMarkovTrace q Tr) (h' : IsMarkovTrace q Tr')
    (he : Tr (toLimit (q - 1) q 2 (idem q 0)) = Tr' (toLimit (q - 1) q 2 (idem q 0))) :
    Tr = Tr' :=
  eq_of_isMarkovTrace_of_two_sided hq h' h.1 fun n x y => by
    rw [← he]
    exact apply_mul_idem_mul_of_isMarkovTrace h n x y

/-- For `1 + q ≠ 0` and any `η` there is a Markov trace with the value `η` on the first
idempotent generator.  It is the limit of the family of traces on the algebras of the tower
that multiplies by `q - η * (1 + q)` when the last generator is inserted. -/
theorem exists_isMarkovTrace (q η : k) (hq : 1 + q ≠ 0) :
    ∃ Tr : Limit k (q - 1) q →ₗ[k] k,
      IsMarkovTrace q Tr ∧ Tr (toLimit (q - 1) q 2 (idem q 0)) = η := by
  obtain ⟨tr, h1, hincl, htr, hM⟩ := exists_ocneanu_family (q - 1) q (q - η * (1 + q))
  have hTr : ∀ n x, Limit.liftLinear (q - 1) q tr hincl (toLimit (q - 1) q n x) = tr n x :=
    fun n x => rfl
  have markov : ∀ (n : ℕ) (x : HeckeAlgebraB k (q - 1) q (n + 1)),
      Limit.liftLinear (q - 1) q tr hincl
          (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (idem q (Fin.last n))) =
        η * Limit.liftLinear (q - 1) q tr hincl (toLimit (q - 1) q (n + 1) x) := by
    intro n x
    have h := hM n x 1
    rw [map_one, mul_one, mul_one] at h
    rw [← toLimit_incl (q - 1) q (Nat.le_succ (n + 1)) x, ← map_mul, hTr, hTr, idem,
      mul_smul_comm, mul_sub, mul_smul_comm, mul_one, map_smul, map_sub, map_smul, h, hincl,
      smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hone : Limit.liftLinear (q - 1) q tr hincl 1 = 1 := by
    rw [← map_one (toLimit (q - 1) q 0), hTr, h1]
  refine ⟨Limit.liftLinear (q - 1) q tr hincl,
    isMarkovTrace_and_apply_idem_iff.mpr ⟨hone, ?_, markov⟩⟩
  intro x y
  obtain ⟨n, x', y', rfl, rfl⟩ := exists_toLimit_eq₂ (q - 1) q x y
  rw [← map_mul, ← map_mul, hTr, hTr, htr]

/-- The parameter `(q - q ^ N) / ((1 + q) * (1 - q ^ N))` used in the source: there is exactly one
Markov trace with this value on the first idempotent generator. -/
theorem existsUnique_isMarkovTrace_of_level (q : k) (N : ℕ) (hq : 1 + q ≠ 0) :
    ∃! Tr : Limit k (q - 1) q →ₗ[k] k,
      IsMarkovTrace q Tr ∧
        Tr (toLimit (q - 1) q 2 (idem q 0)) = (q - q ^ N) / ((1 + q) * (1 - q ^ N)) := by
  obtain ⟨Tr, h, he⟩ := exists_isMarkovTrace q ((q - q ^ N) / ((1 + q) * (1 - q ^ N))) hq
  exact ⟨Tr, ⟨h, he⟩, fun Tr' h' => isMarkovTrace_unique hq h'.1 h (h'.2.trans he.symm)⟩

end HeckeAlgebraB.Sanity.MarkovTrace
