import Canon.Hecke.ComplexMarkovTrace
import Canon.Hecke.MarkovTrace.Sanity
import Canon.Lemmas.Homfly.SkeinLimit

/-!
# Tests for Markov traces on the tower of complex Hecke algebras

The notion is `HeckeAlgebraB.IsMarkovTrace` over the complex numbers, and it unfolds to the three
laws of a Markov trace.  In the presentation with a chosen root: for `r ≠ 0`, `q = r ^ (2 * N)`,
the group algebras of the braid groups modulo `r σ_i - r⁻¹ σ_i⁻¹ = r ^ N - r ^ (-N)` form a tower
whose limit is identified with the limit of the Hecke tower by `σ_i ↦ r ^ (-(N + 1)) g_i`, and
under this identification the Markov traces are the normalised traces with
`Tr (x e_n) = η Tr x` for `e_n = (q - r ^ (N + 1) σ_n) / (q + 1)`.

Examples: the two one-dimensional representations `g_i ↦ q` and `g_i ↦ -1`, with the values `0`
and `1` on the first idempotent; at `q = 1` the coefficient of the identity permutation, with the
value `1 / 2`; for `q ≠ -1` a Markov trace with any given value `η` on the first idempotent, and
exactly one, in particular for `η = (q - q ^ N) / ((1 + q) (1 - q ^ N))`.  Non-examples: the zero
functional; the mean of the two one-dimensional representations, a normalised trace without the
Markov property; a normalised functional with the Markov property that is not a trace.
Properties: the factor `η` is the value on the first idempotent, every idempotent generator has
this value, the product of the first two has the value `η ^ 2`, and inserting the last generator
multiplies the trace by `q - η (1 + q)`.
-/

namespace HeckeAlgebraB.Sanity.ComplexMarkovTrace

open HeckeAlgebraB.Sanity.MarkovTrace Hecke

/-! ### The notion unfolded, and the general notion -/

/-- The notion is the Markov trace of the Hecke tower over the field of complex numbers. -/
theorem isComplexMarkovTrace_iff_isMarkovTrace (q : ℂ) (Tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ) :
    IsComplexMarkovTrace q Tr ↔ IsMarkovTrace q Tr :=
  Iff.rfl

/-- The three laws: normalised, a trace, and the Markov property with respect to the idempotents
`e_n = (q - g_n) / (q + 1)` for some factor `η`. -/
theorem isComplexMarkovTrace_iff_laws (q : ℂ) (Tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ) :
    IsComplexMarkovTrace q Tr ↔
      Tr 1 = 1 ∧ (∀ x y : Limit ℂ (q - 1) q, Tr (x * y) = Tr (y * x)) ∧
        ∃ η : ℂ, ∀ (n : ℕ) (x : HeckeAlgebraB ℂ (q - 1) q (n + 1)),
          Tr (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2)
              ((q + 1)⁻¹ • (q • (1 : HeckeAlgebraB ℂ (q - 1) q (n + 2)) -
                T (q - 1) q (Fin.last n)))) =
            η * Tr (toLimit (q - 1) q (n + 1) x) := by
  rw [add_comm q 1]
  exact Iff.rfl

/-! ### The presentation with a chosen root -/

section Root

open Homfly Homfly.SkeinAlgebra

/-- For `r ≠ 0` and `q = r ^ (2 * N)`, the identification of the limit of the tower of the group
algebras of the braid groups modulo `r σ_i - r⁻¹ σ_i⁻¹ = r ^ N - r ^ (-N)` with the limit of the
Hecke tower with parameter `q`: the standard isomorphism with the scalar `r ^ (N + 1)`. -/
noncomputable def rootLimitEquiv (N : ℕ) (r : ℂ) (hr : r ≠ 0) :
    SkeinLimit ℂ r (r ^ N - (r ^ N)⁻¹) ≃ₐ[ℂ] Limit ℂ (r ^ (2 * N) - 1) (r ^ (2 * N)) :=
  limitEquiv
    (fun k => (heckeEquiv r (r ^ N - (r ^ N)⁻¹) hr (r ^ (N + 1)) (pow_ne_zero _ hr)
      (r ^ (2 * N) - 1) (r ^ (2 * N)) (by field_simp; ring) (by ring) k).symm)
    (fun _ _ h y => heckeEquiv_symm_incl r (r ^ N - (r ^ N)⁻¹) hr (r ^ (N + 1))
      (pow_ne_zero _ hr) (r ^ (2 * N) - 1) (r ^ (2 * N)) (by field_simp; ring) (by ring) h y)

/-- The identification sends the class of the braid generator `σ_i` on `k` strands to
`r ^ (-(N + 1)) g_i`: the Hecke generator is `g_i = q^((N+1)/(2N)) σ_i`. -/
theorem rootLimitEquiv_σ (N : ℕ) (r : ℂ) (hr : r ≠ 0) (k : ℕ) (i : Fin (k - 1)) :
    rootLimitEquiv N r hr (toSkeinLimit r (r ^ N - (r ^ N)⁻¹) k
        (ofBraid r (r ^ N - (r ^ N)⁻¹) (Braid.BraidGroup.σ i))) =
      (r ^ (N + 1))⁻¹ • toLimit (r ^ (2 * N) - 1) (r ^ (2 * N)) k
        (T (r ^ (2 * N) - 1) (r ^ (2 * N)) i) := by
  rw [rootLimitEquiv, limitEquiv_toSkeinLimit, heckeEquiv_symm_ofBraid_σ, map_smul]

/-- The relation of the presentation with a chosen root holds for the classes of the braid
generators: `r σ_i - r⁻¹ σ_i⁻¹ = r ^ N - r ^ (-N)`. -/
theorem ofBraid_root_relation (N : ℕ) (r : ℂ) (k : ℕ) (i : Fin (k - 1)) :
    r • ofBraid r (r ^ N - (r ^ N)⁻¹) (Braid.BraidGroup.σ i) -
        r⁻¹ • ofBraid r (r ^ N - (r ^ N)⁻¹) (Braid.BraidGroup.σ i)⁻¹ =
      (r ^ N - (r ^ N)⁻¹) • (1 : SkeinAlgebra ℂ r (r ^ N - (r ^ N)⁻¹) k) :=
  ofBraid_skein r (r ^ N - (r ^ N)⁻¹) i

/-- The notion in the presentation with a chosen root `r` of `q = r ^ (2 * N)`, `r ≠ 0`: a
linear functional `S` on the limit of the tower of the group algebras of the braid groups modulo
`r σ_i - r⁻¹ σ_i⁻¹ = r ^ N - r ^ (-N)` corresponds to a Markov trace exactly when `S 1 = 1`,
`S (x y) = S (y x)`, and some `η` has `S (x e_n) = η S x` for all `x` on `n` strands, `n ≥ 1`,
where `e_n = (q - r ^ (N + 1) σ_n) / (q + 1)`. -/
theorem isComplexMarkovTrace_comp_rootLimitEquiv_symm_iff (N : ℕ) (r : ℂ) (hr : r ≠ 0)
    (S : SkeinLimit ℂ r (r ^ N - (r ^ N)⁻¹) →ₗ[ℂ] ℂ) :
    IsComplexMarkovTrace (r ^ (2 * N)) (S ∘ₗ (rootLimitEquiv N r hr).symm.toLinearMap) ↔
      S 1 = 1 ∧ (∀ x y : SkeinLimit ℂ r (r ^ N - (r ^ N)⁻¹), S (x * y) = S (y * x)) ∧
        ∃ η : ℂ, ∀ (n : ℕ) (x : SkeinAlgebra ℂ r (r ^ N - (r ^ N)⁻¹) (n + 1)),
          S (toSkeinLimit r (r ^ N - (r ^ N)⁻¹) (n + 1) x *
              toSkeinLimit r (r ^ N - (r ^ N)⁻¹) (n + 2)
                ((r ^ (2 * N) + 1)⁻¹ • ((r ^ (2 * N)) •
                    (1 : SkeinAlgebra ℂ r (r ^ N - (r ^ N)⁻¹) (n + 2)) -
                  r ^ (N + 1) • ofBraid r (r ^ N - (r ^ N)⁻¹)
                    (Braid.BraidGroup.σ (Fin.last n))))) =
            η * S (toSkeinLimit r (r ^ N - (r ^ N)⁻¹) (n + 1) x) := by
  set Φ := rootLimitEquiv N r hr with hΦ
  have hsymm : ∀ (k : ℕ) (y : HeckeAlgebraB ℂ (r ^ (2 * N) - 1) (r ^ (2 * N)) k),
      Φ.symm (toLimit (r ^ (2 * N) - 1) (r ^ (2 * N)) k y) =
        toSkeinLimit r (r ^ N - (r ^ N)⁻¹) k
          (heckeEquiv r (r ^ N - (r ^ N)⁻¹) hr (r ^ (N + 1)) (pow_ne_zero _ hr)
            (r ^ (2 * N) - 1) (r ^ (2 * N)) (by field_simp; ring) (by ring) k y) := by
    intro k y
    rw [AlgEquiv.symm_apply_eq, hΦ, rootLimitEquiv, limitEquiv_toSkeinLimit,
      AlgEquiv.symm_apply_apply]
  have hidem : ∀ n : ℕ,
      heckeEquiv r (r ^ N - (r ^ N)⁻¹) hr (r ^ (N + 1)) (pow_ne_zero _ hr)
          (r ^ (2 * N) - 1) (r ^ (2 * N)) (by field_simp; ring) (by ring) (n + 2)
          (idem (r ^ (2 * N)) (Fin.last n)) =
        (r ^ (2 * N) + 1)⁻¹ • ((r ^ (2 * N)) •
            (1 : SkeinAlgebra ℂ r (r ^ N - (r ^ N)⁻¹) (n + 2)) -
          r ^ (N + 1) • ofBraid r (r ^ N - (r ^ N)⁻¹) (Braid.BraidGroup.σ (Fin.last n))) := by
    intro n
    rw [idem, map_smul, map_sub, map_smul, map_one, heckeEquiv_T, add_comm (1 : ℂ)]
  constructor
  · rintro ⟨h1, htr, η, hM⟩
    refine ⟨?_, fun x y => ?_, η, fun n x => ?_⟩
    · simpa using h1
    · have h := htr (Φ x) (Φ y)
      simpa using h
    · have h := hM n ((heckeEquiv r (r ^ N - (r ^ N)⁻¹) hr (r ^ (N + 1)) (pow_ne_zero _ hr)
          (r ^ (2 * N) - 1) (r ^ (2 * N)) (by field_simp; ring) (by ring) (n + 1)).symm x)
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, hsymm,
        AlgEquiv.apply_symm_apply, hidem] at h
      exact h
  · rintro ⟨h1, htr, η, hM⟩
    refine ⟨?_, fun x y => ?_, η, fun n x => ?_⟩
    · simpa using h1
    · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul]
      exact htr _ _
    · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, hsymm, hidem]
      exact hM n _

end Root

/-! ### Examples -/

/-- The one-dimensional representation `g_i ↦ q` is a Markov trace, with the value `0` on the
first idempotent generator. -/
theorem isComplexMarkovTrace_limitCharacter_self (q : ℂ) :
    IsComplexMarkovTrace q (limitCharacter (q - 1) q q (by ring)).toLinearMap ∧
      (limitCharacter (q - 1) q q (by ring)).toLinearMap (toLimit (q - 1) q 2 (idem q 0)) = 0 :=
  isMarkovTrace_limitCharacter_self q

/-- For `q ≠ -1` the one-dimensional representation `g_i ↦ -1` is a Markov trace, with the
value `1` on the first idempotent generator. -/
theorem isComplexMarkovTrace_limitCharacter_neg_one (q : ℂ) (hq : q ≠ -1) :
    IsComplexMarkovTrace q (limitCharacter (q - 1) q (-1) (by ring)).toLinearMap ∧
      (limitCharacter (q - 1) q (-1) (by ring)).toLinearMap
        (toLimit (q - 1) q 2 (idem q 0)) = 1 :=
  isMarkovTrace_limitCharacter_neg_one q fun h => hq (eq_neg_of_add_eq_zero_right h)

/-- At `q = 1` the Hecke tower maps to the group algebras of the symmetric groups, and the
coefficient of the identity permutation is a Markov trace, with the value `1 / 2` on the first
idempotent generator. -/
theorem isComplexMarkovTrace_regularTrace :
    IsComplexMarkovTrace 1 (regularTrace ((1 : ℂ) - 1) 1 (sub_self 1) rfl) ∧
      regularTrace ((1 : ℂ) - 1) 1 (sub_self 1) rfl
        (toLimit ((1 : ℂ) - 1) 1 2 (idem 1 0)) = 2⁻¹ :=
  isMarkovTrace_regularTrace

/-- For `q ≠ -1` and any complex `η` there is a Markov trace with the value `η` on the first
idempotent generator. -/
theorem exists_isComplexMarkovTrace (q η : ℂ) (hq : q ≠ -1) :
    ∃ Tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ,
      IsComplexMarkovTrace q Tr ∧ Tr (toLimit (q - 1) q 2 (idem q 0)) = η :=
  exists_isMarkovTrace q η fun h => hq (eq_neg_of_add_eq_zero_right h)

/-- For `q ≠ -1` a Markov trace is determined by its value on the first idempotent generator. -/
theorem isComplexMarkovTrace_unique {q : ℂ} (hq : q ≠ -1) {Tr Tr' : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ}
    (h : IsComplexMarkovTrace q Tr) (h' : IsComplexMarkovTrace q Tr')
    (he : Tr (toLimit (q - 1) q 2 (idem q 0)) = Tr' (toLimit (q - 1) q 2 (idem q 0))) :
    Tr = Tr' :=
  isMarkovTrace_unique (fun h0 => hq (eq_neg_of_add_eq_zero_right h0)) h h' he

/-- The parameter `(q - q ^ N) / ((1 + q) (1 - q ^ N))` of the source: for `q ≠ -1` exactly one
Markov trace has this value on the first idempotent generator. -/
theorem existsUnique_isComplexMarkovTrace_of_level (q : ℂ) (N : ℕ) (hq : q ≠ -1) :
    ∃! Tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ,
      IsComplexMarkovTrace q Tr ∧
        Tr (toLimit (q - 1) q 2 (idem q 0)) = (q - q ^ N) / ((1 + q) * (1 - q ^ N)) :=
  existsUnique_isMarkovTrace_of_level q N fun h => hq (eq_neg_of_add_eq_zero_right h)

/-! ### Non-examples -/

/-- The zero functional is not a Markov trace. -/
theorem not_isComplexMarkovTrace_zero (q : ℂ) :
    ¬ IsComplexMarkovTrace q (0 : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ) :=
  not_isMarkovTrace_zero q

/-- A normalised trace need not be a Markov trace: for `q ≠ -1` the mean of the two
one-dimensional representations has no Markov property. -/
theorem not_isComplexMarkovTrace_mean (q : ℂ) (hq : q ≠ -1) :
    ¬ IsComplexMarkovTrace q
      ((2 : ℂ)⁻¹ • ((limitCharacter (q - 1) q q (by ring)).toLinearMap +
        (limitCharacter (q - 1) q (-1) (by ring)).toLinearMap)) :=
  not_isMarkovTrace_mean q (fun h => hq (eq_neg_of_add_eq_zero_right h)) two_ne_zero

/-- At `q = 1`, the sum of the coefficients of the identity and of a `3`-cycle is normalised
and has the Markov property with the factor `1 / 2`, but it is not a trace, so it is not a
Markov trace. -/
theorem not_isComplexMarkovTrace_skewFunctional :
    ¬ IsComplexMarkovTrace 1 (skewFunctional ((1 : ℂ) - 1) 1 (sub_self 1) rfl) :=
  not_isMarkovTrace_skewFunctional

/-! ### Values and properties -/

/-- A Markov trace takes the value `1` at `1`. -/
theorem apply_one_of_isComplexMarkovTrace {q : ℂ} {Tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ}
    (h : IsComplexMarkovTrace q Tr) : Tr 1 = 1 :=
  h.1

/-- A Markov trace is a trace. -/
theorem apply_mul_comm_of_isComplexMarkovTrace {q : ℂ} {Tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ}
    (h : IsComplexMarkovTrace q Tr) (x y : Limit ℂ (q - 1) q) : Tr (x * y) = Tr (y * x) :=
  h.2.1 x y

/-- The factor in the Markov property is determined by the trace: it is the value on the first
idempotent generator. -/
theorem factor_eq_apply_idem {q η : ℂ} {Tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ}
    (h : IsComplexMarkovTrace q Tr)
    (hη : ∀ (n : ℕ) (x : HeckeAlgebraB ℂ (q - 1) q (n + 1)),
      Tr (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (idem q (Fin.last n))) =
        η * Tr (toLimit (q - 1) q (n + 1) x)) :
    η = Tr (toLimit (q - 1) q 2 (idem q 0)) :=
  parameter_unique h hη

/-- A Markov trace takes the same value on every idempotent generator. -/
theorem apply_idem_of_isComplexMarkovTrace {q : ℂ} {Tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ}
    (h : IsComplexMarkovTrace q Tr) (n : ℕ) :
    Tr (toLimit (q - 1) q (n + 2) (idem q (Fin.last n))) =
      Tr (toLimit (q - 1) q 2 (idem q 0)) :=
  apply_idem_of_isMarkovTrace h n

/-- A Markov trace with the value `η` on the first idempotent generator takes the value `η ^ 2`
on the product of the first two idempotent generators. -/
theorem apply_idem_mul_idem_of_isComplexMarkovTrace {q : ℂ} {Tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ}
    (h : IsComplexMarkovTrace q Tr) :
    Tr (toLimit (q - 1) q 3 (idem q 0 * idem q 1)) =
      Tr (toLimit (q - 1) q 2 (idem q 0)) ^ 2 :=
  apply_idem_mul_idem_of_isMarkovTrace h

/-- For `q ≠ -1`, the Markov property in terms of the generators: inserting the last generator
multiplies a Markov trace with the value `η` on the first idempotent generator by
`q - η (1 + q)`. -/
theorem apply_mul_T_of_isComplexMarkovTrace {q : ℂ} (hq : q ≠ -1)
    {Tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ} (h : IsComplexMarkovTrace q Tr) (n : ℕ)
    (x : HeckeAlgebraB ℂ (q - 1) q (n + 1)) :
    Tr (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (T (q - 1) q (Fin.last n))) =
      (q - Tr (toLimit (q - 1) q 2 (idem q 0)) * (1 + q)) *
        Tr (toLimit (q - 1) q (n + 1) x) :=
  apply_mul_T_of_isMarkovTrace (fun h0 => hq (eq_neg_of_add_eq_zero_right h0)) h n x

end HeckeAlgebraB.Sanity.ComplexMarkovTrace
