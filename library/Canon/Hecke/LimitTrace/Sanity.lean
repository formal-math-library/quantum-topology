import Canon.Hecke.LimitTrace
import Canon.Hecke.MarkovTrace.Sanity
import Canon.Lemmas.Homfly.SkeinLimit

/-!
# Tests for traces on the limit of the tower of complex Hecke algebras

The limit is the union of the algebras of the tower, and the maps into it are compatible with the
tower.  In the presentation by braids: for `v ≠ 0`, a square root `s ≠ 0` of `q`, the group
algebras of the braid groups modulo `v σ_i - v⁻¹ σ_i⁻¹ = s - s⁻¹` form a tower whose limit is
identified with the limit of the Hecke tower by `σ_i ↦ (v s)⁻¹ g_i`, and under this
identification the traces are the normalised functionals with `S (x y) = S (y x)`.

Examples: the one-dimensional representations, such as the sign representation at `q = 16`; at
`q = 1` the coefficient of the identity permutation; every Markov trace; affine combinations of
traces, such as the mean of the two one-dimensional representations, which is a trace but not a
Markov trace.  Non-examples: the
zero functional; twice a one-dimensional representation; a normalised functional that is not
symmetric.  Properties: a trace vanishes on commutators, is invariant under conjugation, and for
`q ≠ 0` takes the same value on neighbouring generators.
-/

namespace HeckeAlgebraB.Sanity.LimitTrace

open HeckeAlgebraB.Sanity.MarkovTrace

/-! ### The tower and its limit -/

/-- The limit is the union of the algebras of the tower: every element comes from the algebra on
`n` strands for some `n`. -/
theorem exists_toLimit_eq_of_limit (q : ℂ) (y : Limit ℂ (q - 1) q) :
    ∃ (n : ℕ) (x : HeckeAlgebraB ℂ (q - 1) q n), toLimit (q - 1) q n x = y :=
  exists_toLimit_eq (q - 1) q y

/-- The maps into the limit are compatible with the maps of the tower, and the generator `g_i`
of the algebra on `m` strands and the generator `g_i` of the algebra on `n ≥ m` strands give the
same element of the limit. -/
theorem toLimit_incl_and_T (q : ℂ) {m n : ℕ} (h : m ≤ n) :
    (∀ x : HeckeAlgebraB ℂ (q - 1) q m,
      toLimit (q - 1) q n (incl (q - 1) q h x) = toLimit (q - 1) q m x) ∧
    ∀ i : Fin (m - 1), toLimit (q - 1) q n
        (T (q - 1) q (Fin.castLE (Nat.sub_le_sub_right h 1) i)) =
      toLimit (q - 1) q m (T (q - 1) q i) :=
  ⟨toLimit_incl (q - 1) q h, fun i => by rw [← toLimit_incl (q - 1) q h, incl_T]⟩

/-! ### The presentation by braids -/

section Braids

open Homfly Homfly.SkeinAlgebra

/-- For `v ≠ 0`, `s ≠ 0` and `q = s ^ 2`, the identification of the limit of the tower of the
group algebras of the braid groups modulo `v σ_i - v⁻¹ σ_i⁻¹ = s - s⁻¹` with the limit of the
Hecke tower with parameter `q`: the standard isomorphism with the scalar `v s`. -/
noncomputable def braidLimitEquiv (v s : ℂ) (hv : v ≠ 0) (hs : s ≠ 0) :
    SkeinLimit ℂ v (s - s⁻¹) ≃ₐ[ℂ] Limit ℂ (s ^ 2 - 1) (s ^ 2) :=
  limitEquiv
    (fun k => (heckeEquiv v (s - s⁻¹) hv (v * s) (mul_ne_zero hv hs)
      (s ^ 2 - 1) (s ^ 2) (by field_simp) (by ring) k).symm)
    (fun _ _ h y => heckeEquiv_symm_incl v (s - s⁻¹) hv (v * s) (mul_ne_zero hv hs)
      (s ^ 2 - 1) (s ^ 2) (by field_simp) (by ring) h y)

/-- The identification sends the class of the braid generator `σ_i` on `k` strands to
`(v s)⁻¹ g_i`: the Hecke generator is `g_i = v q^(1/2) σ_i`. -/
theorem braidLimitEquiv_σ (v s : ℂ) (hv : v ≠ 0) (hs : s ≠ 0) (k : ℕ) (i : Fin (k - 1)) :
    braidLimitEquiv v s hv hs (toSkeinLimit v (s - s⁻¹) k
        (ofBraid v (s - s⁻¹) (Braid.BraidGroup.σ i))) =
      (v * s)⁻¹ • toLimit (s ^ 2 - 1) (s ^ 2) k (T (s ^ 2 - 1) (s ^ 2) i) := by
  rw [braidLimitEquiv, limitEquiv_toSkeinLimit, heckeEquiv_symm_ofBraid_σ, map_smul]

/-- The notion in the presentation by braids: for `v ≠ 0` and a square root `s ≠ 0` of `q`, a
linear functional `S` on the limit of the tower of the group algebras of the braid groups modulo
`v σ_i - v⁻¹ σ_i⁻¹ = s - s⁻¹` corresponds to a trace exactly when `S 1 = 1` and
`S (x y) = S (y x)` for all `x` and `y`. -/
theorem isLimitTrace_comp_braidLimitEquiv_symm_iff (v s : ℂ) (hv : v ≠ 0) (hs : s ≠ 0)
    (S : SkeinLimit ℂ v (s - s⁻¹) →ₗ[ℂ] ℂ) :
    IsLimitTrace (s ^ 2) (S ∘ₗ (braidLimitEquiv v s hv hs).symm.toLinearMap) ↔
      S 1 = 1 ∧ ∀ x y : SkeinLimit ℂ v (s - s⁻¹), S (x * y) = S (y * x) := by
  constructor
  · rintro ⟨h1, htr⟩
    refine ⟨by simpa using h1, fun x y => ?_⟩
    have h := htr (braidLimitEquiv v s hv hs x) (braidLimitEquiv v s hv hs y)
    simpa using h
  · rintro ⟨h1, htr⟩
    refine ⟨by simpa using h1, fun x y => ?_⟩
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul]
    exact htr _ _

end Braids

/-! ### Examples -/

/-- Every one-dimensional representation `g_i ↦ r`, where `r ^ 2 = (q - 1) r + q`, is a trace:
these are `g_i ↦ q` and `g_i ↦ -1`. -/
theorem isLimitTrace_limitCharacter (q r : ℂ) (hr : r * r = (q - 1) * r + q) :
    IsLimitTrace q (limitCharacter (q - 1) q r hr).toLinearMap :=
  ⟨by rw [AlgHom.toLinearMap_apply, map_one],
    fun x y => by rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, map_mul,
      mul_comm]⟩

/-- An instance: at `q = 16`, which is `x ^ (2 * N)` for `x = 2` and `N = 2`, the sign
representation `g_i ↦ -1` is a trace; it is the Markov trace with the value `1` on the first
idempotent generator. -/
theorem isLimitTrace_sign_sixteen :
    IsLimitTrace 16 (limitCharacter ((16 : ℂ) - 1) 16 (-1) (by ring)).toLinearMap ∧
      IsMarkovTrace 16 (limitCharacter ((16 : ℂ) - 1) 16 (-1) (by ring)).toLinearMap ∧
      (limitCharacter ((16 : ℂ) - 1) 16 (-1) (by ring)).toLinearMap
        (toLimit ((16 : ℂ) - 1) 16 2 (idem 16 0)) = 1 :=
  ⟨isLimitTrace_limitCharacter 16 (-1) (by ring),
    isMarkovTrace_limitCharacter_neg_one 16 (by norm_num)⟩

/-- At `q = 1` the Hecke tower maps to the group algebras of the symmetric groups, and the
coefficient of the identity permutation is a trace. -/
theorem isLimitTrace_regularTrace :
    IsLimitTrace 1 (regularTrace ((1 : ℂ) - 1) 1 (sub_self 1) rfl) :=
  ⟨regularTrace_one _ _ _ _, regularTrace_mul_comm _ _ _ _⟩

/-- Every Markov trace is a trace, and the Markov traces are the traces with the Markov
property. -/
theorem isMarkovTrace_iff_isLimitTrace_and (q : ℂ) (Tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ) :
    IsMarkovTrace q Tr ↔ IsLimitTrace q Tr ∧
      ∃ η : ℂ, ∀ (n : ℕ) (x : HeckeAlgebraB ℂ (q - 1) q (n + 1)),
        Tr (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (idem q (Fin.last n))) =
          η * Tr (toLimit (q - 1) q (n + 1) x) :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-- For `q ≠ -1` and any complex `η` there is a trace with the value `η` on the first
idempotent generator `(q - g_1) / (1 + q)`. -/
theorem exists_isLimitTrace (q η : ℂ) (hq : q ≠ -1) :
    ∃ Tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ,
      IsLimitTrace q Tr ∧ Tr (toLimit (q - 1) q 2 (idem q 0)) = η := by
  obtain ⟨Tr, h, hη⟩ := exists_isMarkovTrace q η fun h => hq (eq_neg_of_add_eq_zero_right h)
  exact ⟨Tr, ⟨h.1, h.2.1⟩, hη⟩

/-- An affine combination of two traces is a trace. -/
theorem isLimitTrace_affine {q : ℂ} {Tr Tr' : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ}
    (h : IsLimitTrace q Tr) (h' : IsLimitTrace q Tr') (t : ℂ) :
    IsLimitTrace q (t • Tr + (1 - t) • Tr') := by
  refine ⟨?_, fun x y => ?_⟩
  · rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, h.1, h'.1, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one, add_sub_cancel]
  · rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, h.2 x y, h'.2 x y]

/-- The mean of the two one-dimensional representations is a trace, and for `q ≠ -1` it is not
a Markov trace: the traces are more than the Markov traces. -/
theorem isLimitTrace_mean (q : ℂ) (hq : q ≠ -1) :
    IsLimitTrace q ((2 : ℂ)⁻¹ • ((limitCharacter (q - 1) q q (by ring)).toLinearMap +
        (limitCharacter (q - 1) q (-1) (by ring)).toLinearMap)) ∧
      ¬ IsMarkovTrace q ((2 : ℂ)⁻¹ • ((limitCharacter (q - 1) q q (by ring)).toLinearMap +
        (limitCharacter (q - 1) q (-1) (by ring)).toLinearMap)) := by
  refine ⟨⟨?_, fun x y => ?_⟩,
    not_isMarkovTrace_mean q (fun h => hq (eq_neg_of_add_eq_zero_right h)) two_ne_zero⟩
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, AlgHom.toLinearMap_apply, map_one,
      smul_eq_mul]
    norm_num
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, AlgHom.toLinearMap_apply, map_mul]
    rw [mul_comm (limitCharacter (q - 1) q q _ x), mul_comm (limitCharacter (q - 1) q (-1) _ x)]

/-! ### Non-examples -/

/-- The zero functional is not a trace: it is not normalised. -/
theorem not_isLimitTrace_zero (q : ℂ) : ¬ IsLimitTrace q (0 : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ) :=
  fun h => zero_ne_one h.1

/-- Twice a one-dimensional representation is symmetric but not normalised, so it is not a
trace. -/
theorem not_isLimitTrace_two_smul (q : ℂ) :
    ¬ IsLimitTrace q ((2 : ℂ) • (limitCharacter (q - 1) q q (by ring)).toLinearMap) := by
  rintro ⟨h, -⟩
  rw [LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_one, smul_eq_mul, mul_one] at h
  norm_num at h

/-- At `q = 1`, the sum of the coefficients of the identity and of a `3`-cycle is normalised but
takes different values on `g_2 g_1` and on `g_1 g_2`, so it is not a trace. -/
theorem not_isLimitTrace_skewFunctional :
    ¬ IsLimitTrace 1 (skewFunctional ((1 : ℂ) - 1) 1 (sub_self 1) rfl) := by
  rintro ⟨-, htr⟩
  have h := htr (toLimit ((1 : ℂ) - 1) 1 3 (T ((1 : ℂ) - 1) 1 1))
    (toLimit ((1 : ℂ) - 1) 1 3 (T ((1 : ℂ) - 1) 1 0))
  rw [← map_mul, ← map_mul, skewFunctional_T_one_mul_T_zero,
    skewFunctional_T_zero_mul_T_one] at h
  exact one_ne_zero h

/-! ### Properties -/

/-- A trace vanishes on commutators. -/
theorem apply_commutator_of_isLimitTrace {q : ℂ} {Tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ}
    (h : IsLimitTrace q Tr) (x y : Limit ℂ (q - 1) q) : Tr (x * y - y * x) = 0 := by
  rw [map_sub, h.2 x y, sub_self]

/-- A trace is invariant under conjugation. -/
theorem apply_conj_of_isLimitTrace {q : ℂ} {Tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ}
    (h : IsLimitTrace q Tr) (u u' x : Limit ℂ (q - 1) q) (hu : u' * u = 1) :
    Tr (u * x * u') = Tr x := by
  rw [h.2 (u * x) u', ← mul_assoc, hu, one_mul]

/-- For `q ≠ 0` the generators are invertible and neighbouring generators are conjugate, so a
trace takes the same value on them. -/
theorem apply_T_succ_of_isLimitTrace {q : ℂ} (hq : q ≠ 0) {Tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ}
    (h : IsLimitTrace q Tr) {n : ℕ} (i j : Fin (n - 1)) (hij : j.val = Nat.succ i.val) :
    Tr (toLimit (q - 1) q n (T (q - 1) q j)) = Tr (toLimit (q - 1) q n (T (q - 1) q i)) := by
  have inv : ∀ k : Fin (n - 1),
      (q⁻¹ • (T (q - 1) q k - (q - 1) • (1 : HeckeAlgebraB ℂ (q - 1) q n))) * T (q - 1) q k = 1 ∧
      T (q - 1) q k * (q⁻¹ • (T (q - 1) q k - (q - 1) • (1 : HeckeAlgebraB ℂ (q - 1) q n))) =
        1 := by
    intro k
    have hk := T_mul_self (q - 1) q k
    refine ⟨?_, ?_⟩
    · rw [smul_mul_assoc, sub_mul, smul_mul_assoc, one_mul, hk, add_sub_cancel_left,
        Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hq, one_smul]
    · rw [mul_smul_comm, mul_sub, mul_smul_comm, mul_one, hk, add_sub_cancel_left,
        Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hq, one_smul]
  have hbr : T (q - 1) q i * T (q - 1) q j * T (q - 1) q i =
      T (q - 1) q j * T (q - 1) q i * T (q - 1) q j := T_braid (q - 1) q i j hij
  revert hbr
  obtain ⟨a', ia, ai⟩ : ∃ a' : HeckeAlgebraB ℂ (q - 1) q n,
      a' * T (q - 1) q i = 1 ∧ T (q - 1) q i * a' = 1 := ⟨_, inv i⟩
  obtain ⟨b', ib, bi⟩ : ∃ b' : HeckeAlgebraB ℂ (q - 1) q n,
      b' * T (q - 1) q j = 1 ∧ T (q - 1) q j * b' = 1 := ⟨_, inv j⟩
  generalize T (q - 1) q i = a at ia ai ⊢
  generalize T (q - 1) q j = b at ib bi ⊢
  intro hbr
  have key : b = a' * b' * (a * (b * a)) := by
    have e : a * (b * a) = b * (a * b) := by rw [← mul_assoc, hbr, mul_assoc]
    rw [e, mul_assoc a' b', ← mul_assoc b' b, ib, one_mul, ← mul_assoc, ia, one_mul]
  have hu : b * a * (a' * b') = 1 := by
    rw [mul_assoc, ← mul_assoc a a' b', ai, one_mul, bi]
  calc Tr (toLimit (q - 1) q n b)
      = Tr (toLimit (q - 1) q n (a' * b') * toLimit (q - 1) q n (a * (b * a))) := by
        rw [← map_mul, ← key]
    _ = Tr (toLimit (q - 1) q n (a * (b * a)) * toLimit (q - 1) q n (a' * b')) := h.2 _ _
    _ = Tr (toLimit (q - 1) q n a) := by
        rw [← map_mul, mul_assoc, hu, mul_one]

end HeckeAlgebraB.Sanity.LimitTrace
