import Canon.FieldTheory.Finite.MinimalPolynomial
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.IsConjRoot

open Polynomial UniqueFactorizationMonoid

namespace FiniteField.Sanity

open FiniteField

variable (F : Type*) [Field F] [Fintype F]

/-- For `E = F` the Frobenius map of `F` over itself is the identity, since `a ^ q = a`
for every `a ∈ F`.
Catalogue: nt-def-frobenius-map-relative-to-a-finite-base-field-f. -/
theorem frobeniusAlgHom_self : frobeniusAlgHom F F = AlgHom.id F F :=
  AlgHom.ext fun a => by simp [FiniteField.pow_card]

section Conjugates

variable {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]

/-- Degenerate case `α ∈ F`: the only conjugate over `F` of an element of the base field is
itself (this fails for the absolute `p`-power Frobenius when `F ≠ F_p`).
Catalogue: nt-def-galois-conjugates-over-a-finite-field. -/
theorem frobeniusConjugates_algebraMap (a : F) :
    frobeniusConjugates F (algebraMap F E a) = {algebraMap F E a} := by
  ext β
  constructor
  · rintro ⟨i, rfl⟩
    exact AlgEquiv.commutes _ a
  · rintro rfl
    exact ⟨0, AlgEquiv.commutes _ a⟩

/-- The image `σ(α) = α ^ q` of `α` under the Frobenius map is a conjugate of `α`.
Catalogue: nt-def-galois-conjugates-over-a-finite-field. -/
theorem pow_card_mem_frobeniusConjugates (α : E) :
    α ^ Fintype.card F ∈ frobeniusConjugates F α :=
  ⟨1, by simp⟩

/-- Agreement with Mathlib's conjugate roots: every conjugate `β` of `α` over `F` has the same
minimal polynomial over `F` as `α`.
Catalogue: nt-def-galois-conjugates-over-a-finite-field. -/
theorem isConjRoot_of_mem_frobeniusConjugates {α β : E} (h : β ∈ frobeniusConjugates F α) :
    IsConjRoot F α β := by
  obtain ⟨i, rfl⟩ := h
  exact isConjRoot_of_algEquiv α _

private lemma mem_frobeniusConjugates_iff_isConjRoot [Finite E] {α β : E} :
    β ∈ frobeniusConjugates F α ↔ IsConjRoot F α β := by
  refine ⟨isConjRoot_of_mem_frobeniusConjugates F, fun h => ?_⟩
  obtain ⟨τ, hτ⟩ := isConjRoot_iff_exists_algEquiv.1 h
  obtain ⟨n, hn⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow F E).2 τ
  refine ⟨-(n.1 : ℤ), ?_⟩
  simp only at hn
  change (frobeniusAlgEquivOfAlgebraic F E ^ (-(n.1 : ℤ))) α = β
  rw [← hτ, zpow_neg, zpow_natCast, hn]
  exact τ.symm_apply_apply β

/-- Test (Shoup, Theorem 19.15): for `E` finite, `α` has exactly `k = deg (minpoly F α)`
conjugates over `F`.
Catalogue: nt-def-galois-conjugates-over-a-finite-field. -/
theorem ncard_frobeniusConjugates [Finite E] (α : E) :
    (frobeniusConjugates F α).ncard = (minpoly F α).natDegree := by
  have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hset : frobeniusConjugates F α = (minpoly F α).rootSet E := by
    ext β
    rw [mem_frobeniusConjugates_iff_isConjRoot, mem_rootSet]
    constructor
    · intro h
      refine ⟨minpoly.ne_zero hint, ?_⟩
      rw [show minpoly F α = minpoly F β from h]
      exact minpoly.aeval F β
    · rintro ⟨-, h⟩
      exact isConjRoot_of_aeval_eq_zero hint h
  rw [hset, Set.ncard_eq_toFinset_card', Set.toFinset_card,
    card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible (minpoly.irreducible hint))
      (Normal.splits inferInstance α)]

end Conjugates

section MinpolyByConjugates

variable {F}

/-- Degenerate case `α = a ∈ F` with `deg f ≥ 2`: `k = 1 < ℓ`, `φ(ξ) = ξ - a`, and the output is
the minimal polynomial `X - a`.
Catalogue: nt-con-computing-the-minimal-polynomial-of-f-x-f-via-finite-field-c. -/
theorem minpolyByConjugates_algebraMap {f : F[X]} (hf : f.Monic) (h2 : 2 ≤ f.natDegree) (a : F) :
    minpolyByConjugates F hf (algebraMap F (AdjoinRoot f) a) = X - C a := by
  have hk : Function.minimalPeriod (frobeniusAlgHom F (AdjoinRoot f))
      (algebraMap F (AdjoinRoot f) a) = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 (AlgHom.commutes _ a)
  have hφ : AdjoinRoot.root f - algebraMap F (AdjoinRoot f) a = AdjoinRoot.mk f (X - C a) := by
    rw [← AdjoinRoot.aeval_eq, map_sub, aeval_X, aeval_C]
  have hdeg : (X - C a).degree < f.degree := by
    rw [degree_X_sub_C, degree_eq_natDegree hf.ne_zero]
    exact_mod_cast (by omega : 1 < f.natDegree)
  simp only [minpolyByConjugates, hk, Finset.range_one, Finset.prod_singleton, pow_zero, pow_one,
    hφ, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hf).2 hdeg]
  rw [if_pos (by omega)]

/-- Degree one, `f = X - b`: here `k = ℓ = 1`, so the correction `φ = g + f` is taken; for `α = a`
the representative is `g = a - b` and the output is `X - a`.
Catalogue: nt-con-computing-the-minimal-polynomial-of-f-x-f-via-finite-field-c. -/
theorem minpolyByConjugates_X_sub_C (a b : F) :
    minpolyByConjugates F (monic_X_sub_C b) (algebraMap F (AdjoinRoot (X - C b)) a) = X - C a := by
  have hk : Function.minimalPeriod (frobeniusAlgHom F (AdjoinRoot (X - C b)))
      (algebraMap F (AdjoinRoot (X - C b)) a) = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 (AlgHom.commutes _ a)
  have hφ : AdjoinRoot.root (X - C b) - algebraMap F (AdjoinRoot (X - C b)) a =
      AdjoinRoot.mk (X - C b) (X - C a) := by
    rw [← AdjoinRoot.aeval_eq, map_sub, aeval_X, aeval_C]
  simp only [minpolyByConjugates, hk, Finset.range_one, Finset.prod_singleton, pow_zero, pow_one,
    hφ, AdjoinRoot.modByMonicHom_mk, modByMonic_X_sub_C_eq_C_eval, natDegree_X_sub_C,
    lt_irrefl, if_false]
  rw [eval_sub, eval_X, eval_C, C_sub]
  ring

end MinpolyByConjugates

section IrreducibleFactors

variable [DecidableEq F]

/-- Degenerate case `n = 0`: `X ^ (q ^ 0) - X = 0` has no irreducible factors.
Catalogue: nt-con-constructing-irreducible-polynomials-over-f-p-via-factoring. -/
theorem irreducibleFactorsXPowCardPowSubX_zero : irreducibleFactorsXPowCardPowSubX F 0 = ∅ := by
  simp [irreducibleFactorsXPowCardPowSubX, normalizedFactors_zero]

/-- For `n > 0`, `X` (the minimal polynomial of `0 ∈ F_{q^n}`) is among the factors.
Catalogue: nt-con-constructing-irreducible-polynomials-over-f-p-via-factoring. -/
theorem X_mem_irreducibleFactorsXPowCardPowSubX {n : ℕ} (hn : n ≠ 0) :
    X ∈ irreducibleFactorsXPowCardPowSubX F n := by
  rw [irreducibleFactorsXPowCardPowSubX, Multiset.mem_toFinset,
    mem_normalizedFactors_iff' (X_pow_card_pow_sub_X_ne_zero F hn Fintype.one_lt_card)]
  exact ⟨irreducible_X, monic_X.normalize_eq_self,
    dvd_sub (dvd_pow_self X (pow_ne_zero _ Fintype.card_ne_zero)) dvd_rfl⟩

/-- Every polynomial in the factor set is monic and irreducible.
Catalogue: nt-con-constructing-irreducible-polynomials-over-f-p-via-factoring. -/
theorem monic_irreducible_of_mem_irreducibleFactorsXPowCardPowSubX {n : ℕ} {g : F[X]}
    (hg : g ∈ irreducibleFactorsXPowCardPowSubX F n) : g.Monic ∧ Irreducible g := by
  rw [irreducibleFactorsXPowCardPowSubX, Multiset.mem_toFinset] at hg
  have hirr := irreducible_of_normalized_factor g hg
  refine ⟨?_, hirr⟩
  have := monic_normalize hirr.ne_zero
  rwa [normalize_normalized_factor g hg] at this

end IrreducibleFactors

end FiniteField.Sanity

namespace Polynomial.Sanity

variable {F : Type*} [Field F] [DecidableEq F]

private lemma normalizedFactors_X_sub_C_mul (a b : F) :
    normalizedFactors ((X - C a) * (X - C b)) = {X - C a, X - C b} := by
  rw [normalizedFactors_mul (X_sub_C_ne_zero a) (X_sub_C_ne_zero b),
    normalizedFactors_irreducible (irreducible_X_sub_C a),
    normalizedFactors_irreducible (irreducible_X_sub_C b),
    (monic_X_sub_C a).normalize_eq_self, (monic_X_sub_C b).normalize_eq_self,
    Multiset.singleton_add]
  rfl

/-- For `a ≠ b`, `{X}` is a separating set for `(X - a)(X - b)` over `F`, since
`X ≡ a (mod X - a)` and `X ≡ b (mod X - b)`.
Catalogue: nt-def-separating-set-for-a-polynomial-over-a-finite-field. -/
theorem isSeparatingSet_X {a b : F} (hab : a ≠ b) :
    IsSeparatingSet ⊤ ((X - C a) * (X - C b)) {X} := by
  refine ⟨?_, fun _ g => -g.coeff 0, ?_, ?_⟩
  · intro l hl
    rw [Finset.mem_singleton.1 hl, degree_X, degree_mul, degree_X_sub_C, degree_X_sub_C]
    decide
  · intro l hl g hg
    rw [Finset.mem_singleton.1 hl]
    rw [normalizedFactors_X_sub_C_mul] at hg
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hg
    refine ⟨Subfield.mem_top _, ?_⟩
    rcases hg with rfl | rfl <;> simp
  · intro g hg h hh hgh
    refine ⟨X, Finset.mem_singleton_self X, ?_⟩
    rw [normalizedFactors_X_sub_C_mul] at hg hh
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hg hh
    rcases hg with rfl | rfl <;> rcases hh with rfl | rfl <;> simp_all [eq_comm]

/-- Non-instance: the empty set does not separate the two factors of `(X - a)(X - b)`, `a ≠ b`.
Catalogue: nt-def-separating-set-for-a-polynomial-over-a-finite-field. -/
theorem not_isSeparatingSet_empty (F' : Subfield F) {a b : F} (hab : a ≠ b) :
    ¬ IsSeparatingSet F' ((X - C a) * (X - C b)) ∅ := by
  rintro ⟨-, c, -, hsep⟩
  obtain ⟨l, hl, -⟩ := hsep (X - C a) (by rw [normalizedFactors_X_sub_C_mul]; simp)
    (X - C b) (by rw [normalizedFactors_X_sub_C_mul]; simp)
    (fun h => hab (C_injective (sub_right_injective h)))
  simp at hl

/-- The constants are taken in `F'`: if `{X}` separates `(X - a)(X - b)` over `F'`, then `a ∈ F'`
(since `X ≡ c (mod X - a)` forces `c = a`).
Catalogue: nt-def-separating-set-for-a-polynomial-over-a-finite-field. -/
theorem mem_of_isSeparatingSet_X {F' : Subfield F} {a b : F}
    (h : IsSeparatingSet F' ((X - C a) * (X - C b)) {X}) : a ∈ F' := by
  obtain ⟨-, c, hc, -⟩ := h
  obtain ⟨hmem, hdvd⟩ := hc X (Finset.mem_singleton_self X) (X - C a)
    (by rw [normalizedFactors_X_sub_C_mul]; simp)
  have hroot := dvd_iff_isRoot.1 hdvd
  have : a = c X (X - C a) := by simpa [sub_eq_zero] using hroot
  rwa [this]

omit [DecidableEq F] in
/-- The Chinese remainder isomorphism is reduction modulo each factor: `θ([p]_f) = ([p]_g)_{g ∈ H}`.
Catalogue: nt-con-crt-isomorphism-e-e-1-e-r-for-equal-degree-factorization. -/
theorem chineseRemainder_mk {k : ℕ} {f : F[X]} {H : Finset F[X]}
    (hH : IsEqualDegreeFactorization k f H) (p : F[X]) (g : H) :
    hH.chineseRemainder (AdjoinRoot.mk f p) g = AdjoinRoot.mk (g : F[X]) p :=
  rfl

private lemma X_ne_X_add_C_one : (X : (ZMod 2)[X]) ≠ X + C 1 := fun h =>
  one_ne_zero (C_injective ((add_left_cancel ((add_zero X).trans h)).symm.trans C_0.symm))

private lemma isEqualDegreeFactorization_F2 :
    IsEqualDegreeFactorization 1 (X * (X + C 1) : (ZMod 2)[X]) {X, X + C 1} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [natDegree_mul X_ne_zero (X_add_C_ne_zero 1), natDegree_X, natDegree_X_add_C]
    omega
  · intro g hg
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact ⟨monic_X, irreducible_X, natDegree_X⟩
    · rw [Finset.mem_singleton.1 hg]
      exact ⟨monic_X_add_C 1, irreducible_of_degree_eq_one (degree_X_add_C 1),
        natDegree_X_add_C 1⟩
  · rw [Finset.prod_pair X_ne_X_add_C_one]

/-- Instance: for `f = X (X + 1)` over `F_2`, `θ(ξ)` has coordinate `1` at the factor `X + 1`
(where `ξ ≡ -1 = 1`).
Catalogue: nt-con-crt-isomorphism-e-e-1-e-r-for-equal-degree-factorization. -/
theorem chineseRemainder_root_F2 :
    isEqualDegreeFactorization_F2.chineseRemainder (AdjoinRoot.root _)
      ⟨X + C 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ = 1 := by
  have h : (-1 : ZMod 2) = 1 := by decide
  rw [← AdjoinRoot.mk_X, chineseRemainder_mk, ← map_one (AdjoinRoot.mk (X + C 1 : (ZMod 2)[X])),
    AdjoinRoot.mk_eq_mk]
  exact ⟨1, by rw [mul_one, sub_eq_add_neg, ← C_1, ← C_neg, h]⟩

end Polynomial.Sanity
