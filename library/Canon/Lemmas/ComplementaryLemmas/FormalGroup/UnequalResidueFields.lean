import Canon.Lemmas.ComplementaryLemmas.FormalGroup.LogarithmDescent
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
import Mathlib.Tactic.ComputeDegree

/-!
# A product of local logarithms that is the logarithm of no formal group law

`A` is a principal ideal domain with two places, over `3`, whose residue fields have `3` and `9`
elements: the localisation of `ℤ[α]`, `α³ + α + 3 = 0`, at the primes `α` and `α² + 1`. For the
generators `α` and `-(α² + 1)` the series `Σ aₙXⁿ`, `aₙ = ∏_v π_v^{-r_v(n)}`, is the logarithm of no
formal group law over `A`.
-/

noncomputable section

namespace ComplementaryLemmas.UnequalResidueFields

section Law

open PowerSeries

/-- The coefficients of a cube in characteristic `3`. -/
theorem coeff_pow_three {R : Type*} [CommRing R] [ExpChar R 3] (g : PowerSeries R) (n : ℕ) :
    coeff (3 * n) (g ^ 3) = coeff n g ^ 3 := by
  have h : PowerSeries.map (frobenius R 3) (PowerSeries.expand 3 three_ne_zero g) = g ^ 3 :=
    MvPowerSeries.map_frobenius_expand 3 three_ne_zero
  rw [← h, coeff_map, coeff_expand_mul, frobenius_def]

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K]

/-- The multiplication by `3` of a formal group law with logarithm `f`: a series `g` over `A` with
`f(g) = 3f`. -/
theorem exists_subst_eq_three_smul {f : PowerSeries K} {F : FormalGroup.FGL A}
    (hF : FormalGroup.IsLogarithm (F.toFormalGroup.map (algebraMap A K)) f) :
    ∃ g : PowerSeries A, g.constantCoeff = 0 ∧ f.subst (g.map (algebraMap A K)) = 3 * f := by
  have key (a b : PowerSeries A) (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) :
      f.subst (PowerSeries.map (algebraMap A K) (F.toFormalGroup.toPowerSeries.subst ![a, b])) =
        f.subst (a.map (algebraMap A K)) + f.subst (b.map (algebraMap A K)) := by
    have hab : MvPowerSeries.HasSubst ![a, b] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i; exacts [ha, hb]
    have hφ : MvPowerSeries.HasSubst fun i ↦ MvPowerSeries.map (algebraMap A K) (![a, b] i) :=
      hab.map _
    have hs : PowerSeries.HasSubst (F.toFormalGroup.map (algebraMap A K)).toPowerSeries :=
      .of_constantCoeff_zero (F.toFormalGroup.map (algebraMap A K)).zero_constantCoeff
    have h := congrArg (MvPowerSeries.subst fun i ↦ MvPowerSeries.map (algebraMap A K) (![a, b] i))
      hF.2.2
    rw [MvPowerSeries.subst_add hφ, PowerSeries.subst, PowerSeries.subst, PowerSeries.subst,
      MvPowerSeries.subst_comp_subst_apply hs.const hφ,
      MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X (S := K) 0).const hφ,
      MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X (S := K) 1).const hφ] at h
    simp only [MvPowerSeries.subst_X hφ] at h
    have hm : PowerSeries.map (algebraMap A K) (F.toFormalGroup.toPowerSeries.subst ![a, b]) =
        (F.toFormalGroup.map (algebraMap A K)).toPowerSeries.subst
          fun i ↦ MvPowerSeries.map (algebraMap A K) (![a, b] i) :=
      MvPowerSeries.map_subst hab _
    rw [hm]
    exact h
  have hX : (X : PowerSeries A).constantCoeff = 0 := constantCoeff_X
  have hc (a b : PowerSeries A) (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) :
      PowerSeries.constantCoeff (F.toFormalGroup.toPowerSeries.subst ![a, b]) = 0 := by
    have hab (i : Fin 2) : MvPowerSeries.constantCoeff (![a, b] i) = 0 := by
      fin_cases i; exacts [ha, hb]
    exact MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hab) hab F.toFormalGroup.zero_constantCoeff
  have hfX : f.subst (PowerSeries.map (algebraMap A K) X) = f := by
    rw [map_X]
    exact PowerSeries.X_subst f
  refine ⟨F.toFormalGroup.toPowerSeries.subst ![F.toFormalGroup.toPowerSeries.subst ![X, X], X],
    hc _ _ (hc _ _ hX hX) hX, ?_⟩
  rw [key _ _ (hc _ _ hX hX) hX, key _ _ hX hX, hfX]
  ring

/-- The coefficient of `Xⁿ` in `f(g)`, for `g(0) = 0`. -/
theorem coeff_subst_map {f : PowerSeries K} {g : PowerSeries A} (hg : g.constantCoeff = 0) (n : ℕ) :
    coeff n (f.subst (g.map (algebraMap A K))) =
      ∑ d ∈ Finset.range (n + 1), coeff d f * algebraMap A K (coeff n (g ^ d)) := by
  have hg' : (g.map (algebraMap A K)).constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hg,
      map_zero]
  have hs (d : ℕ) : coeff n (g.map (algebraMap A K) ^ d) = algebraMap A K (coeff n (g ^ d)) := by
    rw [← map_pow, coeff_map]
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg')]
  simp only [hs, smul_eq_mul]
  refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hlt
  refine hd ?_
  have h0 : coeff n (g ^ d) = 0 := by
    refine coeff_of_lt_order _ (lt_of_lt_of_le (Nat.cast_lt.2 (by omega : n < d)) ?_)
    exact le_order_pow_of_constantCoeff_eq_zero d hg
  simp only [h0, map_zero, mul_zero]

/-- Let `3 = αω` in `A` with `ω ≡ -1` modulo `α`, and `α` no unit. Then no formal group law over `A`
has a logarithm `f = Σ aₙXⁿ` with `aₙ = 1` for `n = 1, 2, 4, 5, 7, 8`, `a₃ = a₆ = α⁻¹` and
`a₉ = α⁻²ω⁻¹`. -/
theorem not_exists_isLogarithm (hA : Function.Injective (algebraMap A K)) {α ω : A}
    (h3 : α * ω = 3) (hω : α ∣ ω + 1) (hα : ¬ IsUnit α) {f : PowerSeries K}
    (hf : ∀ n ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ), coeff n f = 1)
    (hf3 : algebraMap A K α * coeff 3 f = 1) (hf6 : algebraMap A K α * coeff 6 f = 1)
    (hf9 : algebraMap A K (α ^ 2 * ω) * coeff 9 f = 1) :
    ¬ ∃ F : FormalGroup.FGL A,
      FormalGroup.IsLogarithm (F.toFormalGroup.map (algebraMap A K)) f := by
  rintro ⟨F, hF⟩
  obtain ⟨g, hg, hfg⟩ := exists_subst_eq_three_smul hF
  have hf1 := hf 1 (by simp)
  have hf2 := hf 2 (by simp)
  have hf4 := hf 4 (by simp)
  have hf5 := hf 5 (by simp)
  have hf7 := hf 7 (by simp)
  have hf8 := hf 8 (by simp)
  have hc (n : ℕ) := (coeff_subst_map (f := f) hg n).symm.trans (congrArg (coeff n) hfg)
  have h3' (n : ℕ) : coeff n (3 * f) = 3 * coeff n f := by
    rw [show (3 : PowerSeries K) = C 3 from (map_ofNat C 3).symm, coeff_C_mul]
  obtain ⟨u, rfl⟩ := X_dvd_iff.2 hg
  have hα0 : algebraMap A K α ≠ 0 := left_ne_zero_of_mul_eq_one hf3
  have h3K : algebraMap A K α * algebraMap A K ω = 3 := by rw [← map_mul, h3, map_ofNat]
  have hpow (n d : ℕ) (h : d ≤ n) : coeff n ((X * u) ^ d) = coeff (n - d) (u ^ d) := by
    rw [mul_pow, coeff_X_pow_mul', if_pos h]
  have u0 : coeff 0 u = 3 := hA <| by
    have := hc 1
    rw [h3', Finset.sum_range_succ, Finset.sum_range_one, pow_zero, coeff_one,
      if_neg one_ne_zero, map_zero, mul_zero, zero_add, hf1, one_mul, mul_one, hpow 1 1 le_rfl,
      pow_one] at this
    rw [this, map_ofNat]
  have hu (d : ℕ) : coeff 0 (u ^ d) = 3 ^ d := by
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, u0]
  have h2 : coeff 1 (u ^ 2) = 6 * coeff 1 u := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, u0]
    ring
  have u2 : coeff 2 u + 6 * coeff 1 u + 9 * ω = ω := hA <| mul_left_cancel₀ hα0 <| by
    have h := hc 3
    rw [h3', Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, coeff_one, if_neg three_ne_zero, map_zero, mul_zero, zero_add,
      hf1, one_mul, hf2, one_mul, hpow 3 1 (by norm_num), hpow 3 2 (by norm_num),
      hpow 3 3 le_rfl, hu, pow_one, show 3 - 2 = 1 from rfl, h2, show 3 - 1 = 2 from rfl] at h
    simp only [map_add, map_mul, map_ofNat, map_pow] at h ⊢
    linear_combination algebraMap A K α * h - 24 * hf3 + 8 * h3K
  have u8 : α * (coeff 8 u + coeff 7 (u ^ 2) + coeff 5 (u ^ 4) + coeff 4 (u ^ 5) + coeff 2 (u ^ 7) +
      coeff 1 (u ^ 8)) + coeff 6 (u ^ 3) + coeff 3 (u ^ 6) + 3 ^ 8 = 1 := hA <| by
    have h := hc 9
    rw [h3'] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, coeff_one,
      OfNat.ofNat_ne_zero, if_false, map_zero, mul_zero, hf1, hf2, hf4, hf5, hf7, hf8, one_mul] at h
    rw [hpow 9 1 (by norm_num), hpow 9 2 (by norm_num), hpow 9 3 (by norm_num),
      hpow 9 4 (by norm_num), hpow 9 5 (by norm_num), hpow 9 6 (by norm_num),
      hpow 9 7 (by norm_num), hpow 9 8 (by norm_num), hpow 9 9 le_rfl] at h
    norm_num only [hu, pow_one] at h
    simp only [map_add, map_mul, map_ofNat, map_pow, map_one] at h hf9 ⊢
    linear_combination algebraMap A K α * h - algebraMap A K (coeff 6 (u ^ 3)) * hf3 -
      algebraMap A K (coeff 3 (u ^ 6)) * hf6 +
      (1 - 3 ^ 8) * (hf9 - algebraMap A K α * coeff 9 f * h3K)
  have : Nontrivial (A ⧸ Ideal.span {α}) :=
    Ideal.Quotient.nontrivial_iff.2 fun h ↦ hα (Ideal.span_singleton_eq_top.1 h)
  let φ := Ideal.Quotient.mk (Ideal.span {α})
  have hφα : φ α = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self α)
  have hφ3 : (3 : A ⧸ Ideal.span {α}) = 0 := by
    rw [← map_ofNat φ 3, ← h3, map_mul, hφα, zero_mul]
  have hφω : φ ω = -1 := by
    rw [← sub_eq_zero, sub_neg_eq_add, ← map_one φ, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hω)
  have : CharP (A ⧸ Ideal.span {α}) 3 := by
    obtain ⟨c, hc⟩ := CharP.exists (A ⧸ Ideal.span {α})
    rcases (Nat.dvd_prime Nat.prime_three).1
      ((CharP.cast_eq_zero_iff (A ⧸ Ideal.span {α}) c 3).1 (by exact_mod_cast hφ3)) with rfl | rfl
    · exact absurd rfl (CharP.char_ne_one (A ⧸ Ideal.span {α}) 1)
    · exact hc
  have : ExpChar (A ⧸ Ideal.span {α}) 3 := .prime Nat.prime_three
  have h6 : φ (coeff 6 (u ^ 3)) = φ (coeff 2 u) ^ 3 := by
    rw [← coeff_map, map_pow, ← coeff_map, ← coeff_pow_three]
  have h3 : φ (coeff 3 (u ^ 6)) = 0 := by
    rw [← coeff_map, show 6 = 2 * 3 from rfl, pow_mul, map_pow, show 3 = 3 * 1 from rfl,
      coeff_pow_three, coeff_map, h2, map_mul, show (6 : A) = 3 * 2 by norm_num, map_mul,
      map_ofNat φ 3, hφ3, zero_mul, zero_mul, zero_pow (by norm_num)]
  have e8 := congrArg φ u8
  have e2 := congrArg φ u2
  simp only [map_add, map_mul, map_pow, map_ofNat, map_one, hφα, zero_mul, zero_add, h6, h3,
    add_zero, hφω] at e8 e2
  have hc : φ (coeff 2 u) = -1 := by
    linear_combination e2 + (3 - 2 * φ (coeff 1 u)) * hφ3
  rw [hc] at e8
  exact one_ne_zero (α := A ⧸ Ideal.span {α}) (by linear_combination e8 - (3 ^ 7 - 1) * hφ3)

end Law

section Semilocal

variable {S : Type*} [CommRing S] {a b : S}

/-- The elements divisible neither by the prime `a` nor by the prime `b`. -/
def primeCompl₂ (ha : Prime a) (hb : Prime b) : Submonoid S where
  carrier := {s | ¬ a ∣ s ∧ ¬ b ∣ s}
  one_mem' :=
    ⟨fun h ↦ ha.not_isUnit (isUnit_of_dvd_one h), fun h ↦ hb.not_isUnit (isUnit_of_dvd_one h)⟩
  mul_mem' h h' :=
    ⟨fun hd ↦ (ha.dvd_or_dvd hd).elim h.1 h'.1, fun hd ↦ (hb.dvd_or_dvd hd).elim h.2 h'.2⟩

variable [IsDomain S] (ha : Prime a) (hb : Prime b)

/-- The denominators are no zero divisors. -/
theorem primeCompl₂_le : primeCompl₂ ha hb ≤ nonZeroDivisors S := fun _ hs ↦
  mem_nonZeroDivisors_of_ne_zero fun h ↦ hs.1 (h ▸ dvd_zero a)

variable (A : Type*) [CommRing A] [Algebra S A] [IsLocalization (primeCompl₂ ha hb) A]

variable [Ring.HasFiniteQuotients S]

include ha hb

/-- The only nonzero primes of the localisation are those generated by `a` and `b`. -/
theorem eq_span_or_eq_span (p : Ideal A) [p.IsPrime] (hp : p ≠ ⊥) :
    p = Ideal.span {algebraMap S A a} ∨ p = Ideal.span {algebraMap S A b} := by
  have hmax : (p.under S).IsMaximal := by
    have : (p.under S).IsPrime := inferInstance
    exact this.isMaximal
      (IsLocalization.bot_lt_under_prime (primeCompl₂ ha hb) A (primeCompl₂_le ha hb) p hp).ne'
  have hsub : (p.under S : Set S) ⊆ Ideal.span {a} ∪ Ideal.span {b} := fun s hs ↦ by
    by_contra h
    simp only [Set.mem_union, SetLike.mem_coe, Ideal.mem_span_singleton, not_or] at h
    exact ‹p.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem _ hs
      (IsLocalization.map_units A (⟨s, h⟩ : primeCompl₂ ha hb)))
  have key {c : S} (hc : Prime c) (h : p.under S ≤ Ideal.span {c}) :
      p = Ideal.span {algebraMap S A c} := by
    rw [← IsLocalization.map_under (primeCompl₂ ha hb) A p, hmax.eq_of_le ?_ h, Ideal.map_span,
      Set.image_singleton]
    exact fun h ↦ hc.not_isUnit (Ideal.span_singleton_eq_top.1 h)
  exact (Ideal.subset_union.1 hsub).imp (key ha) (key hb)

/-- The localisation is a principal ideal ring. -/
theorem isPrincipalIdealRing_localization : IsPrincipalIdealRing A :=
  .of_prime_ne_bot fun p _ hp ↦
    (eq_span_or_eq_span ha hb A p hp).elim (fun h ↦ ⟨_, h⟩) fun h ↦ ⟨_, h⟩

omit [IsDomain S] in
/-- A prime `c` that divides no denominator generates a prime of the localisation with the same
residue field. -/
theorem isPrime_and_card {c : S} (hc : Prime c) (hd : ∀ s ∈ primeCompl₂ ha hb, ¬ c ∣ s) :
    (Ideal.span {algebraMap S A c}).IsPrime ∧
      Nat.card (A ⧸ Ideal.span {algebraMap S A c}) = Nat.card (S ⧸ Ideal.span {c}) := by
  have hP : (Ideal.span {c}).IsPrime := (Ideal.span_singleton_prime hc.ne_zero).2 hc
  have hdis : Disjoint (primeCompl₂ ha hb : Set S) (Ideal.span {c}) :=
    Set.disjoint_left.2 fun s hs h ↦ hd s hs (Ideal.mem_span_singleton.1 h)
  have hmap : Ideal.map (algebraMap S A) (Ideal.span {c}) = Ideal.span {algebraMap S A c} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hI := IsLocalization.isPrime_of_isPrime_disjoint (primeCompl₂ ha hb) A _ hP hdis
  have hu := IsLocalization.under_map_of_isPrime_disjoint (primeCompl₂ ha hb) A hP hdis
  rw [hmap] at hI hu
  refine ⟨hI, (Nat.card_congr (Equiv.ofBijective
    (Ideal.quotientMap (Ideal.span {algebraMap S A c}) (algebraMap S A) hu.ge) ⟨?_, ?_⟩)).symm⟩
  · exact Ideal.quotientMap_injective' hu.le
  · refine IsLocalization.surjective_quotientMap_of_maximal_of_localization (primeCompl₂ ha hb) A ?_
    rw [hu]
    exact hP.isMaximal (by simpa using hc.ne_zero)

end Semilocal

section Cubic

open Polynomial

/-- The polynomial `X³ + X + 3`. -/
def cubic : ℤ[X] := X ^ 3 + X + C 3

theorem natDegree_cubic : cubic.natDegree = 3 := by unfold cubic; compute_degree!

theorem monic_cubic : cubic.Monic := by unfold cubic; monicity!

theorem irreducible_cubic : Irreducible cubic := by
  rw [Monic.irreducible_iff_roots_eq_zero_of_degree_le_three monic_cubic
    (by rw [natDegree_cubic]; norm_num) (by rw [natDegree_cubic])]
  refine Multiset.eq_zero_of_forall_notMem fun n hn ↦ ?_
  have h : n ^ 3 + n + 3 = 0 := by
    have := (mem_roots'.1 hn).2
    simpa [cubic] using this
  have h2 : (2 : ℤ) ∣ n ^ 3 + n := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨4 * k ^ 3 + k, by ring⟩
    · exact ⟨4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1, by ring⟩
  omega

/-- The ring `ℤ[α]`, `α³ + α + 3 = 0`. -/
abbrev CubicOrder : Type := AdjoinRoot cubic

instance : IsDomain CubicOrder := AdjoinRoot.isDomain_of_prime irreducible_cubic.prime

instance : Module.Finite ℤ CubicOrder := monic_cubic.finite_adjoinRoot

instance : Ring.HasFiniteQuotients CubicOrder := inferInstance

/-- Let `g` be monic and irreducible modulo `3`, and let it divide `X³ + X + 3` modulo `3`, with
`g(α)` a divisor of `3`. Then `g(α)` is a prime of `ℤ[α]` whose residue field has `3 ^ deg g`
elements. -/
theorem prime_and_card {g : ℤ[X]} (hg : g.Monic)
    (hirr : Irreducible (g.map (Int.castRingHom (ZMod 3))))
    (hdvd : g.map (Int.castRingHom (ZMod 3)) ∣ cubic.map (Int.castRingHom (ZMod 3)))
    (h3 : AdjoinRoot.mk cubic g ∣ 3) (h0 : ¬ cubic ∣ g) : Prime (AdjoinRoot.mk cubic g) ∧
      Nat.card (CubicOrder ⧸ Ideal.span {AdjoinRoot.mk cubic g}) = 3 ^ g.natDegree := by
  have : Fact (Irreducible (g.map (Int.castRingHom (ZMod 3)))) := ⟨hirr⟩
  have heval (p : ℤ[X]) : p.eval₂ ((AdjoinRoot.of (g.map (Int.castRingHom (ZMod 3)))).comp
      (Int.castRingHom (ZMod 3))) (AdjoinRoot.root _) =
      AdjoinRoot.mk _ (p.map (Int.castRingHom (ZMod 3))) := by
    rw [← eval₂_map, ← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
  let φ : CubicOrder →+* AdjoinRoot (g.map (Int.castRingHom (ZMod 3))) :=
    AdjoinRoot.lift ((AdjoinRoot.of _).comp (Int.castRingHom (ZMod 3))) (AdjoinRoot.root _)
      ((heval cubic).trans (AdjoinRoot.mk_eq_zero.2 hdvd))
  have hlift := Polynomial.map_surjective _ (ZMod.ringHom_surjective (Int.castRingHom (ZMod 3)))
  have hφ (p : ℤ[X]) :
      φ (AdjoinRoot.mk cubic p) = AdjoinRoot.mk _ (p.map (Int.castRingHom (ZMod 3))) :=
    (AdjoinRoot.lift_mk _ _).trans (heval p)
  have hsurj : Function.Surjective φ := fun x ↦ by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨p, rfl⟩ := hlift p
    exact ⟨_, hφ p⟩
  have hker : RingHom.ker φ = Ideal.span {AdjoinRoot.mk cubic g} := by
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
      rw [RingHom.mem_ker, hφ, AdjoinRoot.mk_eq_zero] at hx
      obtain ⟨q, hq⟩ := hx
      obtain ⟨q, rfl⟩ := hlift q
      have h : (C (3 : ℤ)) ∣ p - g * q := by
        rw [C_dvd_iff_dvd_coeff]
        intro i
        rw [← Nat.cast_ofNat (R := ℤ), ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have := congrArg (coeff · i) hq
        simp only [← Polynomial.map_mul, coeff_map, eq_intCast] at this
        rw [coeff_sub, Int.cast_sub, this, sub_self]
      obtain ⟨r, hr⟩ := h
      rw [eq_add_of_sub_eq hr, map_add, map_mul, map_mul, Ideal.mem_span_singleton]
      refine dvd_add (Dvd.dvd.mul_right ?_ _) (dvd_mul_right _ _)
      rwa [show C (3 : ℤ) = 3 from map_ofNat C 3, map_ofNat]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hφ, AdjoinRoot.mk_self]
  have e := (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  constructor
  · rw [← Ideal.span_singleton_prime (mt AdjoinRoot.mk_eq_zero.1 h0), ← hker]
    exact RingHom.ker_isPrime φ
  · rw [Nat.card_congr e.toEquiv]
    have hm := hg.map (Int.castRingHom (ZMod 3))
    have := hm.finite_adjoinRoot
    have := Module.natCard_eq_pow_finrank (K := ZMod 3)
      (V := AdjoinRoot (g.map (Int.castRingHom (ZMod 3))))
    rw [this, Nat.card_zmod, (AdjoinRoot.powerBasis' hm).finrank, AdjoinRoot.powerBasis'_dim,
      hg.natDegree_map]

/-- `3 = α · (-(α² + 1))`. -/
theorem root_mul : AdjoinRoot.root cubic * -(AdjoinRoot.root cubic ^ 2 + 1) = 3 := by
  have h : AdjoinRoot.mk cubic (X ^ 3 + X + C 3) = 0 := AdjoinRoot.mk_self
  rw [map_add, map_add, map_pow, AdjoinRoot.mk_X, show C (3 : ℤ) = 3 from map_ofNat C 3,
    map_ofNat] at h
  linear_combination -h

/-- `X³ + X + 3 = X(X² + 1)` modulo `3`. -/
theorem map_cubic : cubic.map (Int.castRingHom (ZMod 3)) = X * (X ^ 2 + 1) := by
  have h : Int.castRingHom (ZMod 3) 3 = 0 := rfl
  rw [cubic, Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_C, h,
    map_zero]
  ring

/-- A monic polynomial of degree less than `3` is not zero in `ℤ[α]`. -/
theorem not_cubic_dvd {g : ℤ[X]} (hg : g.Monic) (h : g.natDegree < 3) : ¬ cubic ∣ g := fun hd ↦
  absurd (natDegree_le_of_dvd hd hg.ne_zero) (by rw [natDegree_cubic]; omega)

/-- `α` is a prime with residue field of `3` elements. -/
theorem prime_and_card_root : Prime (AdjoinRoot.root cubic) ∧
    Nat.card (CubicOrder ⧸ Ideal.span {AdjoinRoot.root cubic}) = 3 := by
  have h := prime_and_card (g := X) monic_X (by rw [map_X]; exact irreducible_X)
    (by rw [map_X, map_cubic]; exact dvd_mul_right _ _)
    (by rw [AdjoinRoot.mk_X]; exact Dvd.intro _ root_mul)
    (not_cubic_dvd monic_X (by rw [natDegree_X]; norm_num))
  rwa [AdjoinRoot.mk_X, natDegree_X, pow_one] at h

/-- `-(α² + 1)` is a prime with residue field of `9` elements. -/
theorem prime_and_card_sq : Prime (-(AdjoinRoot.root cubic ^ 2 + 1)) ∧
    Nat.card (CubicOrder ⧸ Ideal.span {-(AdjoinRoot.root cubic ^ 2 + 1)}) = 9 := by
  have hm : (X ^ 2 + 1 : ℤ[X]).Monic := by monicity!
  have hd : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have hmap : (X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 3)) = X ^ 2 + 1 := by simp
  have hmk : AdjoinRoot.mk cubic (X ^ 2 + 1) = AdjoinRoot.root cubic ^ 2 + 1 := by
    rw [map_add, map_pow, AdjoinRoot.mk_X, map_one]
  have hirr : Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := by
    refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x ↦ ?_
    · rw [show (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 by compute_degree!]
      decide
    · simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
      revert x
      decide
  have h := prime_and_card hm (by rwa [hmap]) (by rw [hmap, map_cubic]; exact dvd_mul_left _ _)
    (by rw [hmk, ← root_mul]; exact (dvd_neg.2 dvd_rfl).mul_left _)
    (not_cubic_dvd hm (by rw [hd]; norm_num))
  rw [hmk, hd] at h
  exact ⟨(Associated.refl _).neg_right.prime h.1, by rw [Ideal.span_singleton_neg]; exact h.2⟩

end Cubic

section Example

open IsDedekindDomain

/-- There are a Dedekind domain `A` with finite residue fields and generators `π_v` of its places
for which the series `Σ aₙXⁿ`, `aₙ = ∏_v π_v^{-r_v(n)}` (`r_v(n)` the multiplicity of the number of
elements of `A/P_v` in `n`), is the logarithm of no formal group law over `A`. -/
theorem exists_not_isLogarithm : ∃ (A K : Type) (_ : CommRing A) (_ : IsDedekindDomain A)
    (_ : Field K) (_ : Algebra A K) (_ : IsFractionRing A K) (π : HeightOneSpectrum A → A),
    (∀ v, Ideal.span {π v} = v.asIdeal) ∧ (∀ v : HeightOneSpectrum A, Finite (A ⧸ v.asIdeal)) ∧
      ¬ ∃ F : FormalGroup.FGL A, FormalGroup.IsLogarithm (F.toFormalGroup.map (algebraMap A K))
        (PowerSeries.mk fun n ↦ if n = 0 then 0 else
          ∏ᶠ v, (algebraMap A K (π v))⁻¹ ^ multiplicity (Nat.card (A ⧸ v.asIdeal)) n) := by
  classical
  obtain ⟨ha, ha3⟩ := prime_and_card_root
  obtain ⟨hb, hb9⟩ := prime_and_card_sq
  set a := AdjoinRoot.root cubic with hadef
  set b := -(a ^ 2 + 1) with hbdef
  let A := Localization (primeCompl₂ ha hb)
  have : IsDomain A := IsLocalization.isDomain_localization (primeCompl₂_le ha hb)
  have : IsPrincipalIdealRing A := isPrincipalIdealRing_localization ha hb A
  have hinj : Function.Injective (algebraMap CubicOrder A) :=
    IsLocalization.injective A (primeCompl₂_le ha hb)
  obtain ⟨hpa, hca⟩ := isPrime_and_card ha hb A ha fun s hs ↦ hs.1
  obtain ⟨hpb, hcb⟩ := isPrime_and_card ha hb A hb fun s hs ↦ hs.2
  rw [ha3] at hca
  rw [hb9] at hcb
  set α := algebraMap CubicOrder A a with hα
  set ω := algebraMap CubicOrder A b with hω
  have hα0 : α ≠ 0 := (map_ne_zero_iff _ hinj).2 ha.ne_zero
  have hω0 : ω ≠ 0 := (map_ne_zero_iff _ hinj).2 hb.ne_zero
  let va : HeightOneSpectrum A := ⟨Ideal.span {α}, hpa, by simpa using hα0⟩
  let vb : HeightOneSpectrum A := ⟨Ideal.span {ω}, hpb, by simpa using hω0⟩
  have hab : va ≠ vb := fun h ↦ by
    have : Ideal.span {α} = Ideal.span {ω} := congrArg HeightOneSpectrum.asIdeal h
    rw [this, hcb] at hca
    norm_num at hca
  have hall (v : HeightOneSpectrum A) : v = va ∨ v = vb := by
    have := v.isPrime
    exact (eq_span_or_eq_span ha hb A v.asIdeal v.ne_bot).imp HeightOneSpectrum.ext
      HeightOneSpectrum.ext
  let π (v : HeightOneSpectrum A) : A := if v = va then α else ω
  have hπa : π va = α := if_pos rfl
  have hπb : π vb = ω := if_neg hab.symm
  have hprod (n : ℕ) : (∏ᶠ v, (algebraMap A (FractionRing A) (π v))⁻¹ ^
      multiplicity (Nat.card (A ⧸ v.asIdeal)) n) =
      (algebraMap A (FractionRing A) α)⁻¹ ^ multiplicity 3 n *
        (algebraMap A (FractionRing A) ω)⁻¹ ^ multiplicity 9 n := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := {va, vb}) _ fun v _ ↦ by
      simpa using hall v, Finset.prod_pair hab, hπa, hπb]
    congr 3
  have hmul : α * ω = 3 := by rw [← map_mul, root_mul, map_ofNat]
  have hcoeff (n : ℕ) (hn : n ≠ 0) : PowerSeries.coeff n (PowerSeries.mk fun n ↦ if n = 0 then 0
      else ∏ᶠ v, (algebraMap A (FractionRing A) (π v))⁻¹ ^
        multiplicity (Nat.card (A ⧸ v.asIdeal)) n) =
      (algebraMap A (FractionRing A) α)⁻¹ ^ multiplicity 3 n *
        (algebraMap A (FractionRing A) ω)⁻¹ ^ multiplicity 9 n := by
    rw [PowerSeries.coeff_mk, if_neg hn, hprod]
  have hα' : algebraMap A (FractionRing A) α ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 hα0
  have hω' : algebraMap A (FractionRing A) ω ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 hω0
  have m3 (n k : ℕ) (h : 3 ^ k ∣ n) (h' : ¬ 3 ^ (k + 1) ∣ n) : multiplicity 3 n = k :=
    multiplicity_eq_of_dvd_of_not_dvd h h'
  have m9 (n k : ℕ) (h : 9 ^ k ∣ n) (h' : ¬ 9 ^ (k + 1) ∣ n) : multiplicity 9 n = k :=
    multiplicity_eq_of_dvd_of_not_dvd h h'
  refine ⟨A, FractionRing A, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, π, fun v ↦ ?_, fun v ↦ ?_, ?_⟩
  · obtain rfl | rfl := hall v
    · rw [hπa]
    · rw [hπb]
  · obtain rfl | rfl := hall v
    · exact Nat.finite_of_card_ne_zero (by rw [hca]; norm_num)
    · exact Nat.finite_of_card_ne_zero (by rw [hcb]; norm_num)
  · refine not_exists_isLogarithm (α := α) (ω := ω) (IsFractionRing.injective A (FractionRing A))
      hmul ⟨-α, ?_⟩ (fun h ↦ hpa.ne_top (Ideal.span_singleton_eq_top.2 h)) (fun n hn ↦ ?_) ?_ ?_ ?_
    · have h : ω = -(α ^ 2 + 1) :=
        (map_neg (algebraMap CubicOrder A) _).trans (by rw [map_add, map_pow, map_one])
      rw [h]
      ring
    · have h0 : multiplicity 3 n = 0 ∧ multiplicity 9 n = 0 := by
        constructor <;> refine multiplicity_eq_zero.2 ?_ <;> revert n <;> decide
      rw [hcoeff n (by rintro rfl; simp at hn), h0.1, h0.2, pow_zero, pow_zero, one_mul]
    · rw [hcoeff 3 (by norm_num), m3 3 1 (by norm_num) (by norm_num), m9 3 0 (by norm_num)
        (by norm_num), pow_one, pow_zero, mul_one, mul_inv_cancel₀ hα']
    · rw [hcoeff 6 (by norm_num), m3 6 1 (by norm_num) (by norm_num), m9 6 0 (by norm_num)
        (by norm_num), pow_one, pow_zero, mul_one, mul_inv_cancel₀ hα']
    · rw [hcoeff 9 (by norm_num), m3 9 2 (by norm_num) (by norm_num), m9 9 1 (by norm_num)
        (by norm_num), pow_one, map_mul, map_pow]
      field_simp

end Example

end ComplementaryLemmas.UnequalResidueFields
