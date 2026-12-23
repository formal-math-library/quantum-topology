/-
Plane algebraic sets that are stable under the field automorphisms of the complex numbers, and the
first lemmas on the A-polynomial: existence, uniqueness, transfer, the trefoil knot.
-/
import Canon.APolynomial
import Canon.Lemmas.APolynomial.Examples
import Canon.Lemmas.Algebra.ComplexAutomorphism
import Canon.Lemmas.AlgebraicSet.PurePart
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.TorusKnotFraming
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The A-polynomial: existence, uniqueness and transfer

A subset of the complex plane that is stable under every field automorphism of `ℂ`, applied to
both coordinates, behaves as a set defined over the rational numbers.  The first two parts of
this file prove what the A-polynomial needs of that principle, from the automorphisms of
`Canon/Lemmas/Algebra/ComplexAutomorphism.lean`; the last two apply it to the eigenvalue set of a
group with two marked elements and collect the lemmas by which A-polynomials are transferred and
computed.

* `PlaneLocus.comp_mem_purePart`: the parts of pure dimension of a stable set are stable.
* `PlaneLocus.exists_int_zeroLocus_eq_purePart_one`: the union of the one-dimensional components
  of the Zariski closure of a stable set is the zero set of a polynomial with integer
  coefficients without common divisor and without repeated factors over `ℂ`.
* `PlaneLocus.eq_or_eq_neg_of_zeroLocus_eq`: such a polynomial is determined up to sign by its
  complex zero set.
* `IsAPolynomial.exists_polynomial`, `APolynomial.eq_or_eq_neg_of_isAPolynomial`: every group with
  two marked elements has an A-polynomial, unique up to sign.
* `IsAPolynomial.congr`, `IsAPolynomial.mulEquiv_iff`, `IsAPolynomial.conj_iff`: the A-polynomials
  depend only on the eigenvalue set, so they are carried along isomorphisms and do not change
  under simultaneous conjugation.
* `APolynomial.isAPolynomial_of_eigenvalueSet_eq_trefoil`, its mirror variant and
  `APolynomial.isAPolynomial_of_eigenvalueSet_eq_figureEight`: the A-polynomial of a pair whose
  eigenvalue set is that of the trefoil, of its mirror image or of the figure-eight knot.
* `TrefoilKnot.isPeripheralPair`, `TrefoilKnot.eigenvalueSet_eq`: the meridian and parallel
  classes of the zero-framed tube of the trefoil knot `T(2, 3)` in the 3-sphere form a peripheral
  pair, and the eigenvalue set of the group of the knot with this pair.
-/

open MvPolynomial

namespace PlaneLocus

section Stable

/-!
## Sets stable under the automorphisms
-/

variable {ι : Type*}

/-- Evaluation commutes with a homomorphism of the coefficients applied to the polynomial and to
the point. -/
theorem aeval_comp_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R)
    (p : MvPolynomial ι R) : aeval (fun i => f (x i)) (map f p) = f (aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, map_X, aeval_X, hp]

/-- The vanishing ideal of a set of complex points that is stable under the field automorphisms
of `ℂ` is stable under them. -/
theorem map_mem_vanishingIdeal {V : Set (ι → ℂ)}
    (hV : ∀ σ : ℂ ≃+* ℂ, ∀ x ∈ V, (fun i => σ (x i)) ∈ V) (σ : ℂ ≃+* ℂ)
    {p : MvPolynomial ι ℂ} (hp : p ∈ vanishingIdeal ℂ V) :
    map (σ : ℂ →+* ℂ) p ∈ vanishingIdeal ℂ V := by
  intro x hx
  have h := aeval_comp_map (σ : ℂ →+* ℂ) (fun i => σ.symm (x i)) p
  simp only [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at h
  rw [h, hp _ (hV σ.symm x hx), map_zero]

/-- The part of pure dimension `d` of a set of complex points that is stable under the field
automorphisms of `ℂ` is stable under them. -/
theorem comp_mem_purePart {V : Set (ι → ℂ)}
    (hV : ∀ σ : ℂ ≃+* ℂ, ∀ x ∈ V, (fun i => σ (x i)) ∈ V) (σ : ℂ ≃+* ℂ) {d : ℕ}
    {x : ι → ℂ} (hx : x ∈ purePart ℂ d V) : (fun i => σ (x i)) ∈ purePart ℂ d V := by
  obtain ⟨P, hP, hdim, hxP⟩ := mem_purePart.1 hx
  set Φ : MvPolynomial ι ℂ ≃+* MvPolynomial ι ℂ := mapEquiv ι σ.symm with hΦ
  have hsurj : Function.Surjective (Φ : MvPolynomial ι ℂ →+* MvPolynomial ι ℂ) := Φ.surjective
  have hI : (vanishingIdeal ℂ V).comap (Φ : MvPolynomial ι ℂ →+* MvPolynomial ι ℂ) =
      vanishingIdeal ℂ V := by
    ext q
    rw [Ideal.mem_comap]
    constructor
    · intro hq
      have := map_mem_vanishingIdeal hV σ hq
      simpa [hΦ, MvPolynomial.map_map] using this
    · intro hq
      exact map_mem_vanishingIdeal hV σ.symm hq
  refine mem_purePart.2 ⟨P.comap (Φ : MvPolynomial ι ℂ →+* MvPolynomial ι ℂ), ?_, ?_, ?_⟩
  · rw [← hI]
    exact Ideal.minimalPrimes_comap_of_surjective hsurj hP
  · rw [← hdim]
    exact ringKrullDim_eq_of_ringEquiv
      (Ideal.quotientEquiv _ _ Φ (Ideal.map_comap_of_surjective _ hsurj P).symm)
  · intro q hq
    have h := aeval_comp_map (σ.symm : ℂ →+* ℂ) (fun i => σ (x i)) q
    simp only [RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at h
    have h0 : aeval x (map (σ.symm : ℂ →+* ℂ) q) = 0 := hxP _ hq
    rw [h0] at h
    exact (map_eq_zero_iff σ.symm σ.symm.injective).1 h.symm

end Stable

section Curves

/-!
## The equation of the one-dimensional part
-/

/-- The union of the one-dimensional irreducible components of a subset of the plane is the zero
set of one polynomial without repeated factors. -/
theorem exists_squarefree_purePart_one_eq_zeroLocus {K : Type*} [Field K]
    (V : Set (Fin 2 → K)) :
    ∃ f : MvPolynomial (Fin 2) K, Squarefree f ∧
      purePart K 1 V = zeroLocus K (Ideal.span {f}) := by
  classical
  set S : Set (Ideal (MvPolynomial (Fin 2) K)) :=
    {P ∈ (vanishingIdeal K V).minimalPrimes | ringKrullDim (MvPolynomial (Fin 2) K ⧸ P) = (1 : ℕ)}
    with hS
  have hfin : S.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal K V)).subset
      fun P hP => hP.1
  have hgen : ∀ P : Ideal (MvPolynomial (Fin 2) K), ∃ p : MvPolynomial (Fin 2) K,
      P ∈ S → Prime p ∧ P = Ideal.span {p} := by
    intro P
    by_cases hP : P ∈ S
    · obtain ⟨p, hp, hPp⟩ := exists_prime_span_singleton_eq_of_ringKrullDim_eq_one hP.1.1.1
        (by simpa using hP.2)
      exact ⟨p, fun _ => ⟨hp, hPp⟩⟩
    · exact ⟨1, fun h => absurd h hP⟩
  choose g hg using hgen
  refine ⟨∏ P ∈ hfin.toFinset, g P, ?_, ?_⟩
  · apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro P hP Q hQ hPQ
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hP hQ
      change IsRelPrime (g P) (g Q)
      rw [(hg P hP).1.irreducible.isRelPrime_iff_not_dvd]
      intro hdvd
      apply hPQ
      have hle : Q ≤ P := by
        rw [(hg P hP).2, (hg Q hQ).2, Ideal.span_singleton_le_span_singleton]
        exact hdvd
      exact le_antisymm (hP.1.2 hQ.1.1 hle) hle
    · intro P hP
      rw [Set.Finite.mem_toFinset] at hP
      exact (hg P hP).1.irreducible.squarefree
  · rw [zeroLocus_span_prod]
    ext x
    simp only [purePart, Set.mem_iUnion, Set.Finite.mem_toFinset, exists_prop]
    constructor
    · rintro ⟨P, hP, hx⟩
      exact ⟨P, hP, by rw [← (hg P hP).2]; exact hx⟩
    · rintro ⟨P, hP, hx⟩
      exact ⟨P, hP, by rw [(hg P hP).2]; exact hx⟩

/-- Two polynomials in finitely many variables over the complex numbers without repeated factors
and with the same zero set differ by a non-zero constant factor. -/
theorem exists_C_mul_eq_of_zeroLocus_eq {σ : Type*} [Finite σ] {f g : MvPolynomial σ ℂ}
    (hf : Squarefree f)
    (hg : Squarefree g) (h : zeroLocus ℂ (Ideal.span {f}) = zeroLocus ℂ (Ideal.span {g})) :
    ∃ c : ℂ, c ≠ 0 ∧ g = C c * f := by
  have h1 : (Ideal.span {f}).radical = (Ideal.span {g}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) (Ideal.span {f}),
      ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) (Ideal.span {g}), h]
  have hf' : (Ideal.span {f}).radical = Ideal.span {f} :=
    (isRadical_iff_span_singleton.1 hf.isRadical).radical
  have hg' : (Ideal.span {g}).radical = Ideal.span {g} :=
    (isRadical_iff_span_singleton.1 hg.isRadical).radical
  rw [hf', hg', Ideal.span_singleton_eq_span_singleton] at h1
  obtain ⟨u, hu⟩ := h1
  obtain ⟨c, hc, hcu⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  refine ⟨c, hc.ne_zero, ?_⟩
  rw [← hu, hcu, mul_comm]

/-- An isomorphism of commutative rings preserves the elements without repeated factors. -/
theorem squarefree_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {x : R}
    (hx : Squarefree x) : Squarefree (e x) := by
  intro d hd
  have h1 : e.symm d * e.symm d ∣ x := by
    have := map_dvd e.symm hd
    simpa using this
  simpa using (hx _ h1).map e

/-- A polynomial without repeated factors whose zero set in the complex plane is stable under
the field automorphisms of `ℂ` is multiplied by a non-zero constant when an automorphism is
applied to its coefficients. -/
theorem exists_map_eq_C_mul {f : MvPolynomial (Fin 2) ℂ} (hf : Squarefree f)
    (hW : ∀ σ : ℂ ≃+* ℂ, ∀ x ∈ zeroLocus ℂ (Ideal.span {f}),
      (fun i => σ (x i)) ∈ zeroLocus ℂ (Ideal.span {f})) (σ : ℂ ≃+* ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ map (σ : ℂ →+* ℂ) f = C c * f := by
  have hsq : Squarefree (map (σ : ℂ →+* ℂ) f) :=
    squarefree_ringEquiv (mapEquiv (Fin 2) σ) hf
  refine exists_C_mul_eq_of_zeroLocus_eq hf hsq ?_
  have key : ∀ (τ : ℂ ≃+* ℂ) (x : Fin 2 → ℂ),
      aeval x (map (τ : ℂ →+* ℂ) f) = τ (aeval (fun i => τ.symm (x i)) f) := by
    intro τ x
    have h := aeval_comp_map (τ : ℂ →+* ℂ) (fun i => τ.symm (x i)) f
    simpa using h
  ext x
  simp only [zeroLocus_span, Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
  rw [key σ x, map_eq_zero_iff σ σ.injective]
  constructor
  · intro h
    have h1 := hW σ.symm x (by simpa [zeroLocus_span] using h)
    simpa [zeroLocus_span] using h1
  · intro h
    have h1 := hW σ _ (by simpa [zeroLocus_span] using h)
    simpa [zeroLocus_span] using h1

/-- A polynomial without repeated factors whose zero set in the complex plane is stable under
the field automorphisms of `ℂ` is a non-zero constant multiple of a polynomial with rational
coefficients. -/
theorem exists_map_rat_eq_C_mul {f : MvPolynomial (Fin 2) ℂ} (hf : Squarefree f)
    (hW : ∀ σ : ℂ ≃+* ℂ, ∀ x ∈ zeroLocus ℂ (Ideal.span {f}),
      (fun i => σ (x i)) ∈ zeroLocus ℂ (Ideal.span {f})) :
    ∃ (g : MvPolynomial (Fin 2) ℚ) (c : ℂ), c ≠ 0 ∧ map (algebraMap ℚ ℂ) g = C c * f := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hf.ne_zero
  have hfix : ∀ (σ : ℂ ≃+* ℂ) (n : Fin 2 →₀ ℕ),
      σ ((coeff m f)⁻¹ * coeff n f) = (coeff m f)⁻¹ * coeff n f := by
    intro σ n
    obtain ⟨c, hc, hcf⟩ := exists_map_eq_C_mul hf hW σ
    have h1 : ∀ k, σ (coeff k f) = c * coeff k f := by
      intro k
      have := congrArg (coeff k) hcf
      simpa [coeff_map, coeff_C_mul] using this
    rw [map_mul, map_inv₀, h1 m, h1 n]
    field_simp
  have hrange : C (coeff m f)⁻¹ * f ∈ Set.range (map (algebraMap ℚ ℂ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    rw [Finset.mem_coe, mem_coeffs_iff] at ha
    obtain ⟨n, -, rfl⟩ := ha
    rw [coeff_C_mul]
    by_contra hnot
    obtain ⟨σ, hσ⟩ := Complex.exists_ringEquiv_apply_ne hnot
    exact hσ (hfix σ n)
  obtain ⟨g, hg⟩ := hrange
  exact ⟨g, (coeff m f)⁻¹, inv_ne_zero hm, hg⟩

/-- A polynomial in two variables with integer coefficients, not zero, is an integer multiple of
a polynomial whose coefficients have no common divisor other than `±1`. -/
theorem exists_primitive_factor {A₀ : MvPolynomial (Fin 2) ℤ} (h0 : A₀ ≠ 0) :
    ∃ (d : ℤ) (A : MvPolynomial (Fin 2) ℤ), d ≠ 0 ∧ A₀ = C d * A ∧
      ∀ e : ℤ, C e ∣ A → IsUnit e := by
  set d : ℤ := A₀.support.gcd fun m => coeff m A₀ with hd
  have hd0 : d ≠ 0 := by
    rw [hd, Ne, Finset.gcd_eq_zero_iff]
    intro h
    apply h0
    ext m
    by_cases hm : m ∈ A₀.support
    · simpa using h m hm
    · simpa using hm
  have hdvd : C d ∣ A₀ := by
    rw [C_dvd_iff_dvd_coeff]
    intro m
    by_cases hm : m ∈ A₀.support
    · exact Finset.gcd_dvd hm
    · rw [notMem_support_iff.1 hm]
      exact dvd_zero _
  obtain ⟨A, hA⟩ := hdvd
  refine ⟨d, A, hd0, hA, fun e he => ?_⟩
  have h1 : d * e ∣ d := by
    rw [hd]
    apply Finset.dvd_gcd
    intro m _
    rw [← hd, hA, coeff_C_mul]
    exact mul_dvd_mul_left d ((C_dvd_iff_dvd_coeff e A).1 he m)
  obtain ⟨k, hk⟩ := h1
  have h2 : e * k = 1 := by
    have h3 : d * (e * k) = d * 1 := by rw [mul_one, ← mul_assoc, ← hk]
    exact mul_left_cancel₀ hd0 h3
  exact IsUnit.of_mul_eq_one _ h2

/-- A non-zero polynomial in two variables with rational coefficients is a non-zero rational
multiple of a polynomial with integer coefficients that have no common divisor other than
`±1`. -/
theorem exists_int_primitive {g : MvPolynomial (Fin 2) ℚ} (hg : g ≠ 0) :
    ∃ (A : MvPolynomial (Fin 2) ℤ) (q : ℚ), q ≠ 0 ∧ map (Int.castRingHom ℚ) A = C q * g ∧
      ∀ e : ℤ, C e ∣ A → IsUnit e := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ) g.coeffs
  have hb0 : ((b : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero b.2
  have hrange : C ((b : ℤ) : ℚ) * g ∈ Set.range (map (Int.castRingHom ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    rw [Finset.mem_coe, mem_coeffs_iff] at ha
    obtain ⟨n, hn, rfl⟩ := ha
    rw [coeff_C_mul]
    have hmem : coeff n g ∈ g.coeffs := by
      rw [mem_coeffs_iff]
      refine ⟨n, ?_, rfl⟩
      rw [mem_support_iff] at hn ⊢
      intro h
      apply hn
      rw [coeff_C_mul, h, mul_zero]
    obtain ⟨z, hz⟩ := hb _ hmem
    refine ⟨z, ?_⟩
    rw [zsmul_eq_mul] at hz
    exact hz
  obtain ⟨A₀, hA₀⟩ := hrange
  have hA₀0 : A₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hA₀
    exact mul_ne_zero (C_ne_zero.2 hb0) hg hA₀.symm
  obtain ⟨d, A, hd0, hdA, hprim⟩ := exists_primitive_factor hA₀0
  refine ⟨A, ((b : ℤ) : ℚ) / d, div_ne_zero hb0 (by exact_mod_cast hd0), ?_, hprim⟩
  have h1 : C (d : ℚ) * map (Int.castRingHom ℚ) A = C ((b : ℤ) : ℚ) * g := by
    rw [← hA₀, hdA, map_mul, map_C]
    rfl
  have hd0' : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have h2 : map (Int.castRingHom ℚ) A =
      C ((d : ℚ)⁻¹) * (C (d : ℚ) * map (Int.castRingHom ℚ) A) := by
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hd0', C_1, one_mul]
  rw [h2, h1, ← mul_assoc, ← C_mul, div_eq_inv_mul]

/-- **Plane curves stable under the automorphisms of `ℂ` have integer equations.**  If a subset
of the complex plane is stable under the field automorphisms of `ℂ`, then the union of the
one-dimensional irreducible components of its Zariski closure is the zero set of a polynomial
with integer coefficients that have no common divisor other than `±1`, without repeated factors
over `ℂ`. -/
theorem exists_int_zeroLocus_eq_purePart_one {V : Set (Fin 2 → ℂ)}
    (hV : ∀ σ : ℂ ≃+* ℂ, ∀ x ∈ V, (fun i => σ (x i)) ∈ V) :
    ∃ A : MvPolynomial (Fin 2) ℤ, (∀ d : ℤ, C d ∣ A → IsUnit d) ∧
      Squarefree (map (Int.castRingHom ℂ) A) ∧
      zeroLocus ℂ (Ideal.span {map (Int.castRingHom ℂ) A}) = purePart ℂ 1 V := by
  obtain ⟨f, hf, hfW⟩ := exists_squarefree_purePart_one_eq_zeroLocus V
  have hW : ∀ σ : ℂ ≃+* ℂ, ∀ x ∈ zeroLocus ℂ (Ideal.span {f}),
      (fun i => σ (x i)) ∈ zeroLocus ℂ (Ideal.span {f}) := by
    intro σ x hx
    rw [← hfW] at hx ⊢
    exact comp_mem_purePart hV σ hx
  obtain ⟨g, c, hc, hg⟩ := exists_map_rat_eq_C_mul hf hW
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at hg
    exact mul_ne_zero (C_ne_zero.2 hc) hf.ne_zero hg.symm
  obtain ⟨A, q, hq, hA, hprim⟩ := exists_int_primitive hg0
  have hmap : map (Int.castRingHom ℂ) A = C ((q : ℂ) * c) * f := by
    have h1 : map (Int.castRingHom ℂ) A = map (algebraMap ℚ ℂ) (map (Int.castRingHom ℚ) A) := by
      rw [MvPolynomial.map_map]
      congr 1
    rw [h1, hA, map_mul, map_C, hg, ← mul_assoc, ← C_mul, eq_ratCast]
  have hu : IsUnit (C ((q : ℂ) * c) : MvPolynomial (Fin 2) ℂ) :=
    (IsUnit.mk0 _ (mul_ne_zero (by exact_mod_cast hq) hc)).map C
  refine ⟨A, hprim, ?_, ?_⟩
  · rw [hmap]
    exact squarefree_mul_iff.2 ⟨hu.isRelPrime_left, hu.squarefree, hf⟩
  · rw [hmap, Ideal.span_singleton_mul_left_unit hu, ← hfW]

/-- Two primitive polynomials with integer coefficients that differ by a complex constant factor
are equal up to sign. -/
theorem eq_or_eq_neg_of_map_eq_C_mul {σ : Type*} {A B : MvPolynomial σ ℤ}
    (hA : ∀ d : ℤ, C d ∣ A → IsUnit d) (hB : ∀ d : ℤ, C d ∣ B → IsUnit d) {c : ℂ}
    (h : map (Int.castRingHom ℂ) B = C c * map (Int.castRingHom ℂ) A) : B = A ∨ B = -A := by
  have hA0 : A ≠ 0 := by
    rintro rfl
    exact not_isUnit_zero (hA 0 (dvd_zero _))
  obtain ⟨i, hi⟩ := MvPolynomial.ne_zero_iff.1 hA0
  have hcoeff : ∀ j, ((coeff j B : ℤ) : ℂ) = c * ((coeff j A : ℤ) : ℂ) := by
    intro j
    have := congrArg (coeff j) h
    simpa [coeff_map, coeff_C_mul] using this
  have hcross : ∀ j, coeff j B * coeff i A = coeff j A * coeff i B := by
    intro j
    have h1 := hcoeff j
    have h2 := hcoeff i
    have h3 : ((coeff j B * coeff i A : ℤ) : ℂ) = ((coeff j A * coeff i B : ℤ) : ℂ) := by
      push_cast
      rw [h1, h2]
      ring
    exact_mod_cast h3
  have hgpos : 0 < Int.gcd (coeff i A) (coeff i B) := Int.gcd_pos_of_ne_zero_left _ hi
  obtain ⟨a', b', hcop, ha', hb'⟩ := Int.exists_gcd_one hgpos
  have hg0 : ((Int.gcd (coeff i A) (coeff i B) : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast hgpos.ne'
  have hcross' : ∀ j, coeff j B * a' = coeff j A * b' := by
    intro j
    have h2 : (coeff j B * a') * ((Int.gcd (coeff i A) (coeff i B) : ℕ) : ℤ) =
        (coeff j A * b') * ((Int.gcd (coeff i A) (coeff i B) : ℕ) : ℤ) := by
      linear_combination hcross j - coeff j B * ha' + coeff j A * hb'
    exact mul_right_cancel₀ hg0 h2
  have hcop' : IsCoprime a' b' := Int.isCoprime_iff_gcd_eq_one.2 hcop
  have ha'u : IsUnit a' := by
    apply hA
    rw [C_dvd_iff_dvd_coeff]
    intro j
    have h1 : a' ∣ coeff j A * b' := ⟨coeff j B, by rw [← hcross' j]; ring⟩
    exact hcop'.dvd_of_dvd_mul_right h1
  have hb'u : IsUnit b' := by
    apply hB
    rw [C_dvd_iff_dvd_coeff]
    intro j
    have h1 : b' ∣ coeff j B * a' := ⟨coeff j A, by rw [hcross' j]; ring⟩
    exact hcop'.symm.dvd_of_dvd_mul_right h1
  rcases Int.isUnit_iff.1 ha'u with ha1 | ha1 <;> rcases Int.isUnit_iff.1 hb'u with hb1 | hb1
  · left
    ext j
    have := hcross' j
    rw [ha1, hb1] at this
    linarith
  · right
    ext j
    have := hcross' j
    rw [ha1, hb1] at this
    rw [coeff_neg]
    linarith
  · right
    ext j
    have := hcross' j
    rw [ha1, hb1] at this
    rw [coeff_neg]
    linarith
  · left
    ext j
    have := hcross' j
    rw [ha1, hb1] at this
    linarith

/-- Two primitive polynomials with integer coefficients, without repeated factors over the
complex numbers and with the same complex zero set, are equal up to sign. -/
theorem eq_or_eq_neg_of_zeroLocus_eq {σ : Type*} [Finite σ] {A B : MvPolynomial σ ℤ}
    (hA : ∀ d : ℤ, C d ∣ A → IsUnit d) (hB : ∀ d : ℤ, C d ∣ B → IsUnit d)
    (sA : Squarefree (map (Int.castRingHom ℂ) A)) (sB : Squarefree (map (Int.castRingHom ℂ) B))
    (h : zeroLocus ℂ (Ideal.span {map (Int.castRingHom ℂ) A}) =
      zeroLocus ℂ (Ideal.span {map (Int.castRingHom ℂ) B})) : B = A ∨ B = -A := by
  obtain ⟨c, -, hc⟩ := exists_C_mul_eq_of_zeroLocus_eq sA sB h
  exact eq_or_eq_neg_of_map_eq_C_mul hA hB hc

end Curves

end PlaneLocus

section Transfer

/-!
## The eigenvalue set and the A-polynomial of a group with two marked elements
-/

namespace APolynomial

open Matrix SL2Triangular PlaneLocus

variable {G : Type*} [Group G]

/-- A point of the eigenvalue set of the images of two elements under a homomorphism of groups
lies in the eigenvalue set of the two elements: representations pull back. -/
theorem mem_eigenvalueSet_of_mem_map {H : Type*} [Group H] (φ : G →* H) {ℓ μ : G}
    {x : Fin 2 → ℂ} (hx : x ∈ eigenvalueSet H (φ ℓ) (φ μ)) : x ∈ eigenvalueSet G ℓ μ := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := hx
  exact ⟨ρ.comp φ, h1, h2, h3, h4⟩

/-- An isomorphism of groups carrying one pair of elements to the other preserves the eigenvalue
set. -/
theorem eigenvalueSet_map_mulEquiv {H : Type*} [Group H] (φ : G ≃* H) (ℓ μ : G) :
    eigenvalueSet H (φ ℓ) (φ μ) = eigenvalueSet G ℓ μ := by
  apply Set.Subset.antisymm
  · exact fun x hx => mem_eigenvalueSet_of_mem_map φ.toMonoidHom hx
  · intro x hx
    refine mem_eigenvalueSet_of_mem_map φ.symm.toMonoidHom ?_
    simpa using hx

/-- The eigenvalue set is stable under the field automorphisms of `ℂ`, applied to both
coordinates. -/
theorem comp_ringEquiv_mem_eigenvalueSet {ℓ μ : G} (σ : ℂ ≃+* ℂ) {x : Fin 2 → ℂ}
    (hx : x ∈ eigenvalueSet G ℓ μ) : (fun i => σ (x i)) ∈ eigenvalueSet G ℓ μ := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := hx
  refine ⟨(SpecialLinearGroup.map (σ : ℂ →+* ℂ)).comp ρ, ?_, ?_, ?_, ?_⟩
  · simp [SpecialLinearGroup.map_apply_coe, h1]
  · simp [SpecialLinearGroup.map_apply_coe, h2]
  · simp [SpecialLinearGroup.map_apply_coe, h3]
  · simp [SpecialLinearGroup.map_apply_coe, h4]

/-- Replacing the second element by its inverse inverts the second coordinate. -/
theorem mem_eigenvalueSet_inv_right_iff {ℓ μ : G} {x : Fin 2 → ℂ} :
    x ∈ eigenvalueSet G ℓ μ⁻¹ ↔ ![x 0, (x 1)⁻¹] ∈ eigenvalueSet G ℓ μ := by
  constructor
  · rintro ⟨ρ, h1, h2, h3, h4⟩
    rw [map_inv] at h2 h4
    have h2' : (ρ μ) 1 0 = 0 := by
      have := inv_apply_one_zero_eq_zero h2
      rwa [inv_inv] at this
    refine ⟨ρ, h1, h2', by simpa using h3, ?_⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← h4, inv_apply_zero_zero_eq_inv h2', inv_inv]
  · rintro ⟨ρ, h1, h2, h3, h4⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h3 h4
    refine ⟨ρ, h1, ?_, h3, ?_⟩
    · rw [map_inv]; exact inv_apply_one_zero_eq_zero h2
    · rw [map_inv, inv_apply_zero_zero_eq_inv h2, h4, inv_inv]

/-- If the eigenvalue set of a pair consists of the points with `m ≠ 0` of the curves `l = 1` and
`l * m ^ 6 = -1`, as for the trefoil knot, then with the second element inverted it consists of
the points with `m ≠ 0` of the curves `l = 1` and `l + m ^ 6 = 0`. -/
theorem eigenvalueSet_inv_right_of_eq_trefoil {ℓ μ : G}
    (h : eigenvalueSet G ℓ μ = {x | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 0 * x 1 ^ 6 = -1)}) :
    eigenvalueSet G ℓ μ⁻¹ = {x | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 0 + x 1 ^ 6 = 0)} := by
  ext x
  rw [mem_eigenvalueSet_inv_right_iff, h]
  simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, inv_eq_zero]
  refine and_congr_right fun hm => or_congr_right ?_
  rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero 6 hm), neg_one_mul,
    add_eq_zero_iff_eq_neg]

/-- Two A-polynomials of the same group and pair of elements are equal up to sign. -/
theorem eq_or_eq_neg_of_isAPolynomial {ℓ μ : G} {A B : MvPolynomial (Fin 2) ℤ}
    (hA : IsAPolynomial G ℓ μ A) (hB : IsAPolynomial G ℓ μ B) : B = A ∨ B = -A :=
  eq_or_eq_neg_of_zeroLocus_eq hA.1 hB.1 hA.2.1 hB.2.1 (hA.2.2.trans hB.2.2.symm)

/-- A pair whose eigenvalue set consists of the points with `m ≠ 0` of the curves `l = 1` and
`l * m ^ 6 = -1` has A-polynomial `(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)`. -/
theorem isAPolynomial_of_eigenvalueSet_eq_trefoil {ℓ μ : G}
    (h : eigenvalueSet G ℓ μ = {x | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 0 * x 1 ^ 6 = -1)}) :
    IsAPolynomial G ℓ μ ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1)) := by
  refine ⟨fun d hd => isUnit_of_C_dvd_trefoil hd, ?_, ?_⟩
  · rw [map_trefoil]
    exact squarefree_trefoil
  · rw [map_trefoil, deformationVariety, h, purePart_one_trefoil]

/-- A pair whose eigenvalue set consists of the points with `m ≠ 0` of the curves `l = 1` and
`l + m ^ 6 = 0` has A-polynomial `(X 0 - 1) * (X 0 + X 1 ^ 6)`. -/
theorem isAPolynomial_of_eigenvalueSet_eq_trefoil_mirror {ℓ μ : G}
    (h : eigenvalueSet G ℓ μ = {x | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 0 + x 1 ^ 6 = 0)}) :
    IsAPolynomial G ℓ μ ((X 0 - 1) * (X 0 + X 1 ^ 6)) := by
  refine ⟨fun d hd => isUnit_of_C_dvd_trefoil_mirror hd, ?_, ?_⟩
  · rw [map_trefoil_mirror]
    exact squarefree_trefoil_mirror
  · rw [map_trefoil_mirror, deformationVariety, h, purePart_one_trefoil_mirror]

/-- A pair whose eigenvalue set consists of the points with `m ≠ 0` of the line `l = 1` and of
the curve `m ^ 4 + l * (-1 + m ^ 2 + 2 * m ^ 4 + m ^ 6 - m ^ 8) + l ^ 2 * m ^ 4 = 0`, as for the
figure-eight knot, has A-polynomial `(X 0 - 1) * P` for the polynomial `P` of that curve. -/
theorem isAPolynomial_of_eigenvalueSet_eq_figureEight {ℓ μ : G}
    (h : eigenvalueSet G ℓ μ = {x | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 1 ^ 4 +
      x 0 * (-1 + x 1 ^ 2 + 2 * x 1 ^ 4 + x 1 ^ 6 - x 1 ^ 8) + x 0 ^ 2 * x 1 ^ 4 = 0)}) :
    IsAPolynomial G ℓ μ ((X 0 - 1) * (X 1 ^ 4 +
      X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) + X 0 ^ 2 * X 1 ^ 4)) := by
  refine ⟨fun d hd => isUnit_of_C_dvd_figureEight hd, ?_, ?_⟩
  · rw [map_figureEight]
    exact squarefree_figureEight
  · rw [map_figureEight, deformationVariety, h, purePart_one_figureEight]

end APolynomial

namespace IsAPolynomial

open APolynomial PlaneLocus

variable {G : Type*} [Group G] {ℓ μ : G} {A : MvPolynomial (Fin 2) ℤ}

/-- The A-polynomials of a pair depend only on its eigenvalue set. -/
theorem congr {H : Type*} [Group H] {ℓ' μ' : H}
    (h : eigenvalueSet G ℓ μ = eigenvalueSet H ℓ' μ') :
    IsAPolynomial G ℓ μ A ↔ IsAPolynomial H ℓ' μ' A := by
  rw [IsAPolynomial, IsAPolynomial, deformationVariety, deformationVariety, h]

/-- An isomorphism of groups carrying one pair of elements to the other preserves the
A-polynomials. -/
theorem mulEquiv_iff {H : Type*} [Group H] (φ : G ≃* H) :
    IsAPolynomial H (φ ℓ) (φ μ) A ↔ IsAPolynomial G ℓ μ A :=
  congr (eigenvalueSet_map_mulEquiv φ ℓ μ)

/-- Conjugating both elements by the same element of the group does not change the
A-polynomials. -/
theorem conj_iff (g : G) :
    IsAPolynomial G (g * ℓ * g⁻¹) (g * μ * g⁻¹) A ↔ IsAPolynomial G ℓ μ A := by
  have h := mulEquiv_iff (ℓ := ℓ) (μ := μ) (A := A) (MulAut.conj g)
  simpa [MulAut.conj_apply] using h

/-- Every group with two chosen elements has an A-polynomial: the eigenvalue set is stable under
the field automorphisms of `ℂ`, so the one-dimensional part of its Zariski closure is cut out by a
polynomial with rational coefficients, which is scaled to integer coefficients without common
divisor. -/
theorem exists_polynomial (ℓ μ : G) : ∃ A : MvPolynomial (Fin 2) ℤ, IsAPolynomial G ℓ μ A := by
  obtain ⟨A, h1, h2, h3⟩ := exists_int_zeroLocus_eq_purePart_one (V := eigenvalueSet G ℓ μ)
    fun σ x hx => comp_ringEquiv_mem_eigenvalueSet σ hx
  exact ⟨A, h1, h2, h3.trans (purePart_zeroLocus_vanishingIdeal 1 (eigenvalueSet G ℓ μ)).symm⟩

end IsAPolynomial

end Transfer

section Trefoil

/-!
## The trefoil knot `T(2, 3)` in the 3-sphere
-/

namespace TrefoilKnot

open APolynomial

/-- The meridian class and the parallel class of the tube of the trefoil knot `T(2, 3)` twisted
`-6` times relative to the Clifford torus form a peripheral pair: the tube is zero-framed. -/
theorem isPeripheralPair :
    Knot.IsPeripheralPair (Knot.torusKnot 2 3 (by decide))
      ((Knot.TorusKnotTube.tube 2 3 (by decide) (-6)).meridianClass 0)
      ((Knot.TorusKnotTube.tube 2 3 (by decide) (-6)).parallelClass 0) :=
  ⟨_, (Knot.TorusKnotTube.isZeroFramed_tube_iff 2 3 (by decide) (-6)).2 (by norm_num),
    Knot.TorusKnotTube.preservesOrientation_tube 2 3 (by decide) _, Path.refl _,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩

/-- The eigenvalue set of the group of the trefoil knot `T(2, 3)` with the parallel class and the
meridian class of its zero-framed tube: the points with `m ≠ 0` of the curves `l = 1` and
`l * m ^ 6 = -1`. -/
theorem eigenvalueSet_eq :
    eigenvalueSet
      (FundamentalGroup (Knot.torusKnot 2 3 (by decide)).complement
        ((Knot.TorusKnotTube.tube 2 3 (by decide) (-6)).basePoint 0))
      ((Knot.TorusKnotTube.tube 2 3 (by decide) (-6)).parallelClass 0)
      ((Knot.TorusKnotTube.tube 2 3 (by decide) (-6)).meridianClass 0) =
      {x | x 1 ≠ 0 ∧ (x 0 = 1 ∨ x 0 * x 1 ^ 6 = -1)} :=
  Set.ext (exists_hom_iff (by decide))

end TrefoilKnot

end Trefoil
