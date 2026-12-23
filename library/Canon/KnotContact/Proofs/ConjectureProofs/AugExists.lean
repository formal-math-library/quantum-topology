/-
Existence of the augmentation polynomial of a knot.
-/
import Canon.KnotContact.Augmentation
import Canon.Lemmas.APolynomial.Basic
import Canon.Lemmas.AlgebraicSet.Hypersurface
import Canon.Lemmas.KnotContact.AugmentationCurve
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-!
# The augmentation polynomial exists when the augmentation variety is proper

A background clause of `KnotContact.aenv_conjecture`: a word closing to a knot whose augmentation
set is not Zariski dense has an augmentation polynomial. The steps are those of
`PlaneLocus.exists_int_zeroLocus_eq_purePart_one`, here in any finite number of variables, and the
remark that a hyperplane `x i = 0` is no component of the closure of a subset of the torus.
-/

noncomputable section

namespace ConjectureProofs.AENV

open MvPolynomial

section Hypersurface

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K] {d : ℕ}

/-- In affine space of dimension `d + 1` a non-zero prime ideal with a quotient of dimension `d` is
principal. -/
theorem exists_prime_span_singleton_eq (hd : Fintype.card σ = d + 1)
    {P : Ideal (MvPolynomial σ K)} (hP : P.IsPrime) (hbot : P ≠ ⊥)
    (hdim : ringKrullDim (MvPolynomial σ K ⧸ P) = (d : ℕ)) :
    ∃ p : MvPolynomial σ K, Prime p ∧ P = Ideal.span {p} := by
  obtain ⟨g, hgP, hg⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨s, hs, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors g hg
  have hsP : s.prod ∈ P :=
    (hP.mem_or_mem (hu ▸ hgP)).resolve_right fun h => hP.ne_top (P.eq_top_of_isUnit_mem h u.isUnit)
  obtain ⟨p, hps, hpP⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem hP s).1 hsP
  have hp : Prime p := hs p hps
  have hle : Ideal.span {p} ≤ P := (Ideal.span_singleton_le_iff_mem P).2 hpP
  refine ⟨p, hp, le_antisymm ?_ hle⟩
  by_contra hnot
  obtain ⟨h, hhP, hh⟩ := Set.not_subset.1 hnot
  have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have hh0 : Ideal.Quotient.mk (Ideal.span {p}) h ≠ 0 := fun e =>
    hh (Ideal.Quotient.eq_zero_iff_mem.1 e)
  have h1 := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle) (mem_nonZeroDivisors_of_ne_zero hh0)
    (by rw [Ideal.Quotient.factor_mk]; exact Ideal.Quotient.eq_zero_iff_mem.2 hhP)
  have h2 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero hp.ne_zero)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    Nat.card_eq_fintype_card, hd, zero_add] at h2
  rw [hdim] at h1
  have h3 : ((d : ℕ) : WithBot ℕ∞) + 1 + 1 ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := le_trans (by gcongr) h2
  have h4 : d + 1 + 1 ≤ d + 1 := by exact_mod_cast h3
  omega

/-- If the closure of a subset of the torus is proper, the union of its components of codimension
one is the zero set of a square-free polynomial that no variable divides. -/
theorem exists_squarefree_purePart_eq_zeroLocus (hd : Fintype.card σ = d + 1) {V : Set (σ → K)}
    (hV : ∀ x ∈ V, ∀ i, x i ≠ 0) (hne : vanishingIdeal K V ≠ ⊥) :
    ∃ f : MvPolynomial σ K, Squarefree f ∧ (∀ i, ¬ X i ∣ f) ∧
      purePart K d V = zeroLocus K (Ideal.span {f}) := by
  classical
  set S : Set (Ideal (MvPolynomial σ K)) :=
    {P ∈ (vanishingIdeal K V).minimalPrimes | ringKrullDim (MvPolynomial σ K ⧸ P) = (d : ℕ)}
  have hfin : S.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal K V)).subset fun P hP => hP.1
  have hgen : ∀ P : Ideal (MvPolynomial σ K),
      ∃ p : MvPolynomial σ K, P ∈ S → Prime p ∧ P = Ideal.span {p} := fun P => by
    by_cases hP : P ∈ S
    · obtain ⟨p, hp⟩ := exists_prime_span_singleton_eq hd hP.1.1.1
        (fun h => hne (le_bot_iff.1 (h ▸ hP.1.1.2))) hP.2
      exact ⟨p, fun _ => hp⟩
    · exact ⟨1, fun h => absurd h hP⟩
  choose g hg using hgen
  refine ⟨∏ P ∈ hfin.toFinset, g P, Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_,
    fun i hi => ?_, ?_⟩
  · intro P hP Q hQ hPQ
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hP hQ
    change IsRelPrime (g P) (g Q)
    rw [(hg P hP).1.irreducible.isRelPrime_iff_not_dvd]
    intro hdvd
    have hle : Q ≤ P := by
      rw [(hg P hP).2, (hg Q hQ).2, Ideal.span_singleton_le_span_singleton]
      exact hdvd
    exact hPQ (le_antisymm (hP.1.2 hQ.1.1 hle) hle)
  · exact fun P hP => (hg P (hfin.mem_toFinset.1 hP)).1.irreducible.squarefree
  · obtain ⟨P, hP, hdvd⟩ := (MvPolynomial.X_prime (R := K) (i := i)).exists_mem_finset_dvd hi
    rw [Set.Finite.mem_toFinset] at hP
    have hXP : (X i : MvPolynomial σ K) ∈ P := by
      rw [(hg P hP).2, Ideal.mem_span_singleton]
      exact ((MvPolynomial.X_prime (R := K) (i := i)).associated_of_dvd (hg P hP).1 hdvd).symm.dvd
    obtain ⟨y, hy, hxy⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hP.1 hXP
    refine hy fun x hx => (mul_eq_zero.1 ?_).resolve_left (hV x hx i)
    simpa using hxy x hx
  · rw [zeroLocus_span_prod]
    ext x
    simp only [purePart, Set.mem_iUnion, Set.Finite.mem_toFinset, exists_prop]
    constructor
    · rintro ⟨P, hP, hx⟩
      exact ⟨P, hP, by rw [← (hg P hP).2]; exact hx⟩
    · rintro ⟨P, hP, hx⟩
      exact ⟨P, hP, by rw [(hg P hP).2]; exact hx⟩

end Hypersurface

section Rational

variable {ι : Type*} [Finite ι]

/-- An automorphism of `ℂ` multiplies a square-free polynomial with a stable zero set by a
constant. -/
theorem exists_map_eq_C_mul {f : MvPolynomial ι ℂ} (hf : Squarefree f)
    (hW : ∀ φ : ℂ ≃+* ℂ, ∀ x ∈ zeroLocus ℂ (Ideal.span {f}),
      (fun i => φ (x i)) ∈ zeroLocus ℂ (Ideal.span {f})) (φ : ℂ ≃+* ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ map (φ : ℂ →+* ℂ) f = C c * f := by
  refine PlaneLocus.exists_C_mul_eq_of_zeroLocus_eq hf
    (PlaneLocus.squarefree_ringEquiv (mapEquiv ι φ) hf) ?_
  ext x
  have key := PlaneLocus.aeval_comp_map (φ : ℂ →+* ℂ) (fun i => φ.symm (x i)) f
  simp only [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at key
  simp only [zeroLocus_span, Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
  change aeval x f = 0 ↔ aeval x (map (φ : ℂ →+* ℂ) f) = 0
  rw [key, map_eq_zero_iff φ φ.injective]
  constructor <;> intro h
  · simpa [zeroLocus_span] using hW φ.symm x (by simpa [zeroLocus_span] using h)
  · simpa [zeroLocus_span] using hW φ (fun i => φ.symm (x i)) (by simpa [zeroLocus_span] using h)

/-- A square-free polynomial with a zero set stable under the automorphisms of `ℂ` is a constant
times one with rational coefficients. -/
theorem exists_map_rat_eq_C_mul {f : MvPolynomial ι ℂ} (hf : Squarefree f)
    (hW : ∀ φ : ℂ ≃+* ℂ, ∀ x ∈ zeroLocus ℂ (Ideal.span {f}),
      (fun i => φ (x i)) ∈ zeroLocus ℂ (Ideal.span {f})) :
    ∃ (g : MvPolynomial ι ℚ) (c : ℂ), c ≠ 0 ∧ map (algebraMap ℚ ℂ) g = C c * f := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hf.ne_zero
  have hrange : C (coeff m f)⁻¹ * f ∈ Set.range (map (algebraMap ℚ ℂ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    rw [Finset.mem_coe, mem_coeffs_iff] at ha
    obtain ⟨n, -, rfl⟩ := ha
    by_contra hnot
    obtain ⟨φ, hφ⟩ := Complex.exists_ringEquiv_apply_ne hnot
    obtain ⟨c, hc, hcf⟩ := exists_map_eq_C_mul hf hW φ
    have h1 : ∀ k, φ (coeff k f) = c * coeff k f := fun k => by
      simpa [coeff_map, coeff_C_mul] using congrArg (coeff k) hcf
    apply hφ
    rw [coeff_C_mul, map_mul, map_inv₀, h1 m, h1 n]
    field_simp
  obtain ⟨g, hg⟩ := hrange
  exact ⟨g, (coeff m f)⁻¹, inv_ne_zero hm, hg⟩

omit [Finite ι] in
/-- A non-zero rational polynomial is a constant times a primitive integer polynomial. -/
theorem exists_int_primitive {g : MvPolynomial ι ℚ} (hg : g ≠ 0) :
    ∃ (A : MvPolynomial ι ℤ) (q : ℚ), q ≠ 0 ∧ map (Int.castRingHom ℚ) A = C q * g ∧
      ∀ e : ℤ, C e ∣ A → IsUnit e := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ) g.coeffs
  have hb0 : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero b.2
  obtain ⟨A₀, hA₀⟩ : C ((b : ℤ) : ℚ) * g ∈ Set.range (map (Int.castRingHom ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    rw [Finset.mem_coe, mem_coeffs_iff] at ha
    obtain ⟨n, hn, rfl⟩ := ha
    rw [coeff_C_mul]
    have hmem : coeff n g ∈ g.coeffs := by
      rw [mem_coeffs_iff]
      refine ⟨n, mem_support_iff.2 fun h => mem_support_iff.1 hn ?_, rfl⟩
      rw [coeff_C_mul, h, mul_zero]
    obtain ⟨z, hz⟩ := hb _ hmem
    exact ⟨z, by rw [zsmul_eq_mul] at hz; exact hz⟩
  set d : ℤ := A₀.support.gcd fun m => coeff m A₀ with hd
  have hd0 : d ≠ 0 := by
    rw [hd, Ne, Finset.gcd_eq_zero_iff]
    intro h
    have : A₀ = 0 := ext _ _ fun m => by
      by_cases hm : m ∈ A₀.support
      · simpa using h m hm
      · simpa using hm
    rw [this, map_zero] at hA₀
    exact mul_ne_zero (C_ne_zero.2 hb0) hg hA₀.symm
  obtain ⟨A, hA⟩ : C d ∣ A₀ := (C_dvd_iff_dvd_coeff _ _).2 fun m => by
    by_cases hm : m ∈ A₀.support
    · exact Finset.gcd_dvd hm
    · rw [notMem_support_iff.1 hm]
      exact dvd_zero _
  have hd0' : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  refine ⟨A, ((b : ℤ) : ℚ) / d, div_ne_zero hb0 hd0', ?_, fun e he => ?_⟩
  · refine mul_left_cancel₀ (C_ne_zero.2 hd0') ?_
    rw [← mul_assoc, ← C_mul, mul_div_cancel₀ _ hd0', ← hA₀, hA, map_mul, map_C]
    rfl
  · obtain ⟨k, hk⟩ : d * e ∣ d := by
      rw [hd]
      refine Finset.dvd_gcd fun m _ => ?_
      rw [← hd, hA, coeff_C_mul]
      exact mul_dvd_mul_left d ((C_dvd_iff_dvd_coeff e A).1 he m)
    refine IsUnit.of_mul_eq_one k (mul_left_cancel₀ hd0 ?_)
    rw [mul_one, ← mul_assoc, ← hk]

end Rational

open KnotContact

/-- A word closing to a knot whose augmentation set is not Zariski dense has an augmentation
polynomial. -/
theorem exists_isAugmentationPolynomial {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : IsKnotWord n w) (hne : vanishingIdeal ℂ (augmentationSet n w) ≠ ⊥) :
    ∃ A, IsAugmentationPolynomial n w A := by
  have htorus : ∀ x ∈ augmentationSet n w, ∀ i, x i ≠ 0 := by
    rintro x ⟨-, lam, μ, U, V, rfl, -⟩ i
    fin_cases i <;> simp
  have hstable : ∀ φ : ℂ ≃+* ℂ, ∀ x ∈ augmentationSet n w,
      (fun i => φ (x i)) ∈ augmentationSet n w := by
    intro φ x hx
    rw [mem_augmentationSet_iff] at hx ⊢
    obtain ⟨hw, lam, μ, U, V, rfl, h⟩ := hx
    refine ⟨hw, _, _, _, _, ?_, h.map φ.toRingHom⟩
    funext i
    fin_cases i <;> simp
  obtain ⟨f, hf, hX, hfW⟩ := exists_squarefree_purePart_eq_zeroLocus
    (d := 3) (Fintype.card_fin 4) htorus hne
  have hW : ∀ φ : ℂ ≃+* ℂ, ∀ x ∈ zeroLocus ℂ (Ideal.span {f}),
      (fun i => φ (x i)) ∈ zeroLocus ℂ (Ideal.span {f}) := fun φ x hx => by
    rw [← hfW] at hx ⊢
    exact PlaneLocus.comp_mem_purePart hstable φ hx
  obtain ⟨g, c, hc, hg⟩ := exists_map_rat_eq_C_mul hf hW
  obtain ⟨A, q, hq, hA, hprim⟩ := exists_int_primitive (g := g) fun h => by
    rw [h, map_zero] at hg
    exact mul_ne_zero (C_ne_zero.2 hc) hf.ne_zero hg.symm
  have hmap : map (Int.castRingHom ℂ) A = C ((q : ℂ) * c) * f := by
    have h1 : map (Int.castRingHom ℂ) A = map (algebraMap ℚ ℂ) (map (Int.castRingHom ℚ) A) := by
      rw [MvPolynomial.map_map]
      congr 1
    rw [h1, hA, map_mul, map_C, hg, ← mul_assoc, ← C_mul, eq_ratCast]
  have hu : IsUnit (C ((q : ℂ) * c) : MvPolynomial (Fin 4) ℂ) :=
    (IsUnit.mk0 _ (mul_ne_zero (by exact_mod_cast hq) hc)).map C
  refine ⟨A, hw, hprim, ?_, fun i hi => hX i ?_, ?_⟩
  · rw [hmap]
    exact squarefree_mul_iff.2 ⟨hu.isRelPrime_left, hu.squarefree, hf⟩
  · have h := map_dvd (map (Int.castRingHom ℂ)) hi
    rw [map_X, hmap] at h
    exact (hu.dvd_mul_left).1 h
  · rw [hmap, Ideal.span_singleton_mul_left_unit hu, ← hfW]

end ConjectureProofs.AENV
