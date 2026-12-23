import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Nakayama

/-!
# Functions off the zeros of two polynomials of unit content in separate variables

A polynomial whose coefficients generate the unit ideal is regular. Hence two fractions, with
denominators powers of two such polynomials in separate variables, that agree where both
denominators are invertible come from one polynomial.

## Main statements

* `DetCohomology.Weil.existsUnique_polynomial_of_away`: the common polynomial of two compatible
  fractions, `DetCohomology.Weil.isUnit_of_away`: it is a unit when both are.
-/

open MvPolynomial nonZeroDivisors

namespace DetCohomology.Weil

variable {R σ τ : Type*} [CommRing R]

/-- A polynomial whose coefficients generate the unit ideal is regular. -/
theorem mem_nonZeroDivisors_of_span_coeff {b : MvPolynomial σ R}
    (hb : Ideal.span (Set.range b.coeff) = ⊤) : b ∈ (MvPolynomial σ R)⁰ := by
  classical
  refine mem_nonZeroDivisors_iff_right.2 fun q hq ↦ ?_
  let J : Ideal R := Ideal.span (q.coeffs : Set R)
  have hJ : ∀ d, q.coeff d ∈ J := fun d ↦ by
    by_cases hd : q.coeff d = 0
    · rw [hd]; exact zero_mem _
    · exact Ideal.subset_span (coeff_mem_coeffs d hd)
  suffices hsub : ∀ m : Ideal R, m.IsMaximal → J ≤ m • J by
    have hJ0 : Submodule.annihilator J = ⊤ := by
      by_contra hne
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
      obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m J
        ⟨q.coeffs, rfl⟩ (hsub m hm)
      have hrm : r ∈ m := hle (Submodule.mem_annihilator.2 hr')
      exact hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa using m.sub_mem hrm hr))
    ext d
    rw [coeff_zero]
    simpa using Submodule.mem_annihilator.1 (hJ0 ▸ Submodule.mem_top : (1 : R) ∈ _) _ (hJ d)
  intro m hm
  let _ := Ideal.Quotient.field m
  let π := Ideal.Quotient.mk m
  have hb0 : MvPolynomial.map π b ≠ 0 := fun h ↦ hm.ne_top <| top_le_iff.1 <| hb ▸
    Ideal.span_le.2 (by
      rintro _ ⟨d, rfl⟩
      refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
      rw [← coeff_map, h, coeff_zero])
  have hmem : ∀ d, (⟨q.coeff d, hJ d⟩ : J) ∈ m • (⊤ : Submodule R J) := fun d ↦ by
    rw [← Submodule.Quotient.mk_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff (R ⧸ m) _).1 fun l ↦ ?_
    let f : J →ₗ[R] R ⧸ m := (l.restrictScalars R).comp (Submodule.mkQ _)
    let q' : MvPolynomial σ (R ⧸ m) :=
      ∑ e ∈ q.support, monomial e (f ⟨q.coeff e, hJ e⟩)
    have hq' : ∀ e, q'.coeff e = f ⟨q.coeff e, hJ e⟩ := fun e ↦ by
      simp only [q', coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
      split
      · rfl
      · rename_i he
        rw [show (⟨q.coeff e, hJ e⟩ : J) = 0 from Subtype.ext (not_not.1 he), map_zero]
    have h0 : q' * MvPolynomial.map π b = 0 := by
      ext n
      rw [coeff_zero, coeff_mul]
      have hn := congrArg (MvPolynomial.coeff n) hq
      rw [coeff_zero, coeff_mul] at hn
      calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
            q'.coeff x.1 * (MvPolynomial.map π b).coeff x.2
          = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
              f (b.coeff x.2 • ⟨q.coeff x.1, hJ x.1⟩) := Finset.sum_congr rfl fun x _ ↦ by
            rw [hq', coeff_map, map_smul, Algebra.smul_def, mul_comm]
            rfl
        _ = f 0 := by
            rw [← map_sum]
            congr 1
            refine Subtype.ext ?_
            rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hn]
            exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
        _ = 0 := map_zero f
    have := congrArg (MvPolynomial.coeff d) ((mul_eq_zero.1 h0).resolve_right hb0)
    rw [hq', coeff_zero] at this
    exact this
  refine Ideal.span_le.2 fun x hx ↦ ?_
  obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 hx
  simpa [Submodule.map_smul''] using Submodule.mem_map_of_mem (f := J.subtype) (hmem d)

/-- The coefficients of a polynomial with renamed variables generate the same ideal. -/
theorem span_coeff_rename {b : MvPolynomial σ R} (hb : Ideal.span (Set.range b.coeff) = ⊤)
    {g : σ → τ} (hg : Function.Injective g) :
    Ideal.span (Set.range (rename g b).coeff) = ⊤ := by
  refine top_le_iff.1 (hb ▸ Ideal.span_mono ?_)
  rintro _ ⟨d, rfl⟩
  exact ⟨Finsupp.mapDomain g d, coeff_rename_mapDomain g hg b d⟩

/-- A finite family of polynomials whose coefficients together generate the unit ideal has a
combination whose coefficients generate it. -/
theorem exists_sum_span_coeff_eq_top {k : Type*} [Fintype k] (g : k → MvPolynomial σ R)
    (hg : Ideal.span (Set.range fun x : k × (σ →₀ ℕ) ↦ (g x.1).coeff x.2) = ⊤) :
    ∃ c : k → MvPolynomial σ R, Ideal.span (Set.range (∑ l, c l * g l).coeff) = ⊤ := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨i⟩⟩
  · have h : (1 : R) ∈ Ideal.span (Set.range fun l ↦ (g l).coeff 0) := by
      refine Ideal.span_mono ?_ (hg ▸ Submodule.mem_top)
      rintro _ ⟨⟨l, d⟩, rfl⟩
      exact ⟨l, by rw [Subsingleton.elim (0 : σ →₀ ℕ) d]⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 h
    refine ⟨fun l ↦ C (c l), (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨0, ?_⟩)⟩
    simpa [coeff_sum, coeff_C_mul] using hc
  · let D := (Finset.univ.sup fun l ↦ (g l).totalDegree) + 1
    let e := Fintype.equivFin k
    let s : k → σ →₀ ℕ := fun l ↦ Finsupp.single i (D * (e l : ℕ))
    refine ⟨fun l ↦ monomial (s l) 1, top_le_iff.1 (hg ▸ Ideal.span_le.2 ?_)⟩
    rintro _ ⟨⟨l, d⟩, rfl⟩
    by_cases hd : (g l).coeff d = 0
    · dsimp only
      rw [hd]
      exact zero_mem _
    refine Ideal.subset_span ⟨s l + d, ?_⟩
    dsimp only
    rw [coeff_sum, Finset.sum_eq_single l, coeff_monomial_mul, one_mul]
    · intro l' _ hne
      rw [coeff_monomial_mul']
      split_ifs with hle
      swap; · rfl
      rw [one_mul]
      by_contra hne'
      have hlt : ∀ (j : k) (b : σ →₀ ℕ), (g j).coeff b ≠ 0 → b i < D := fun j b hb ↦ by
        refine Nat.lt_succ_of_le (le_trans ?_
          ((le_totalDegree (mem_support_iff.2 hb)).trans
            (Finset.le_sup (f := fun l ↦ (g l).totalDegree) (Finset.mem_univ j))))
        by_cases hi : i ∈ b.support
        · exact Finset.single_le_sum (fun x _ ↦ Nat.zero_le _) hi
        · simp [Finsupp.notMem_support_iff.1 hi]
      have h1 := hlt l d hd
      have h2 := hlt l' _ hne'
      have h3 := hle i
      simp only [s, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same] at h2 h3
      refine hne (e.injective (Fin.ext ?_))
      rcases lt_trichotomy (e l : ℕ) (e l' : ℕ) with h | h | h
      · have := Nat.mul_le_mul_left D (Nat.succ_le_of_lt h)
        rw [Nat.mul_succ] at this
        omega
      · exact h.symm
      · have := Nat.mul_le_mul_left D (Nat.succ_le_of_lt h)
        rw [Nat.mul_succ] at this
        omega
    · simp

section Separate

variable {a : MvPolynomial σ R} {b : MvPolynomial τ R}
  (ha : Ideal.span (Set.range a.coeff) = ⊤) (hb : Ideal.span (Set.range b.coeff) = ⊤)

include ha in
theorem dvd_of_mul_pow_eq_mul_pow {u v : MvPolynomial (σ ⊕ τ) R} {m n : ℕ}
    (h : v * rename Sum.inl a ^ m = u * rename Sum.inr b ^ n) :
    rename Sum.inr b ^ n ∣ v := by
  let e := sumAlgEquiv R σ τ
  have hel : e (rename Sum.inl a) = MvPolynomial.map C a :=
    congr($(MvPolynomial.ringHom_ext (f := e.toRingEquiv.toRingHom.comp (rename Sum.inl).toRingHom)
      (g := MvPolynomial.map C) (fun r ↦ by simp [e]) fun i ↦ by simp [e]) a)
  have her : e (rename Sum.inr b) = C b :=
    congr($(MvPolynomial.ringHom_ext (f := e.toRingEquiv.toRingHom.comp (rename Sum.inr).toRingHom)
      (g := C) (fun r ↦ by simp [e]) fun i ↦ by simp [e]) b)
  rw [← map_dvd_iff e, map_pow, her, ← C_pow, C_dvd_iff_dvd_coeff]
  let π := Ideal.Quotient.mk (Ideal.span {b ^ n})
  have hreg : MvPolynomial.map (π.comp C) a ∈
      (MvPolynomial σ (MvPolynomial τ R ⧸ Ideal.span {b ^ n}))⁰ := by
    refine mem_nonZeroDivisors_of_span_coeff (top_le_iff.1 ?_)
    rw [← Ideal.map_top (π.comp C), ← ha, Ideal.map_span, ← Set.range_comp]
    exact le_of_eq (congrArg _ (congrArg Set.range (funext fun d ↦ (coeff_map _ a d).symm)))
  have h0 : MvPolynomial.map π (e v) = 0 := by
    refine mem_nonZeroDivisors_iff_right.1 (pow_mem hreg m) _ ?_
    have h' := congrArg (fun x ↦ MvPolynomial.map π (e x)) h
    simp only [map_mul, map_pow, hel, her, map_map, map_C] at h'
    rw [h', ← C_pow, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self (b ^ n)),
      map_zero, mul_zero]
  intro i
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, h0, coeff_zero]

include ha in
theorem injective_algebraMap_away :
    Function.Injective
      (algebraMap (MvPolynomial (σ ⊕ τ) R) (Localization.Away (rename (Sum.inl : σ → σ ⊕ τ) a))) :=
  IsLocalization.injective _ (Submonoid.powers_le.2
    (mem_nonZeroDivisors_of_span_coeff (span_coeff_rename ha Sum.inl_injective)))

include ha hb in
/-- Compatible fractions off the zeros of two polynomials of unit content in separate variables
come from one polynomial. -/
theorem existsUnique_polynomial_of_away
    (x : Localization.Away (rename (Sum.inl : σ → σ ⊕ τ) a))
    (y : Localization.Away (rename (Sum.inr : τ → σ ⊕ τ) b))
    (hxy : IsLocalization.Away.awayToAwayRight
        (P := Localization.Away (rename (Sum.inl : σ → σ ⊕ τ) a * rename Sum.inr b))
        (rename Sum.inl a) (rename Sum.inr b) x =
      IsLocalization.Away.awayToAwayLeft (rename Sum.inr b) (rename Sum.inl a) y) :
    ∃! p : MvPolynomial (σ ⊕ τ) R, algebraMap _ _ p = x ∧ algebraMap _ _ p = y := by
  have hN₀ : rename Sum.inl a ∈ (MvPolynomial (σ ⊕ τ) R)⁰ :=
    mem_nonZeroDivisors_of_span_coeff (span_coeff_rename ha Sum.inl_injective)
  have hN₁ : rename Sum.inr b ∈ (MvPolynomial (σ ⊕ τ) R)⁰ :=
    mem_nonZeroDivisors_of_span_coeff (span_coeff_rename hb Sum.inr_injective)
  obtain ⟨m, u, hu⟩ := IsLocalization.Away.surj (rename (Sum.inl : σ → σ ⊕ τ) a) x
  obtain ⟨n, v, hv⟩ := IsLocalization.Away.surj (rename (Sum.inr : τ → σ ⊕ τ) b) y
  have huv : v * rename Sum.inl a ^ m = u * rename Sum.inr b ^ n := by
    refine IsLocalization.injective
      (Localization.Away (rename (Sum.inl : σ → σ ⊕ τ) a * rename Sum.inr b))
      (Submonoid.powers_le.2 (mul_mem hN₀ hN₁)) ?_
    have h1 := congrArg (IsLocalization.Away.awayToAwayRight
      (P := Localization.Away (rename (Sum.inl : σ → σ ⊕ τ) a * rename Sum.inr b))
      (rename Sum.inl a) (rename Sum.inr b)) hu
    have h2 := congrArg (IsLocalization.Away.awayToAwayLeft
      (P := Localization.Away (rename (Sum.inl : σ → σ ⊕ τ) a * rename Sum.inr b))
      (rename Sum.inr b) (rename Sum.inl a)) hv
    simp only [map_mul, map_pow, IsLocalization.Away.awayToAwayRight_eq,
      IsLocalization.Away.awayToAwayLeft_eq] at h1 h2
    rw [map_mul, map_mul, map_pow, map_pow, ← h1, ← h2, hxy, mul_right_comm]
  obtain ⟨p, rfl⟩ := dvd_of_mul_pow_eq_mul_pow ha huv
  have hup : u = p * (rename Sum.inl a) ^ m :=
    mul_cancel_right_mem_nonZeroDivisors (pow_mem hN₁ n) |>.1 (by rw [← huv]; ring)
  have hu₀ := (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (rename (Sum.inl : σ → σ ⊕ τ) a))
    (rename (Sum.inl : σ → σ ⊕ τ) a)).pow m
  have hu₁ := (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (rename (Sum.inr : τ → σ ⊕ τ) b))
    (rename (Sum.inr : τ → σ ⊕ τ) b)).pow n
  refine ⟨p, ⟨?_, ?_⟩, fun p' hp' ↦ ?_⟩
  · rw [← hu₀.mul_left_inj, hu, hup, map_mul, map_pow]
  · rw [← hu₁.mul_left_inj, hv, map_mul, map_pow, mul_comm]
  · refine injective_algebraMap_away ha (hp'.1.trans ?_)
    rw [← hu₀.mul_left_inj, hu, hup, map_mul, map_pow]

include ha hb in
/-- The polynomial of two compatible invertible fractions is a unit. -/
theorem isUnit_of_away {p : MvPolynomial (σ ⊕ τ) R}
    (h₀ : IsUnit (algebraMap _ (Localization.Away (rename (Sum.inl : σ → σ ⊕ τ) a)) p))
    (h₁ : IsUnit (algebraMap _ (Localization.Away (rename (Sum.inr : τ → σ ⊕ τ) b)) p)) :
    IsUnit p := by
  obtain ⟨x, hx⟩ := h₀.exists_right_inv
  obtain ⟨y, hy⟩ := h₁.exists_right_inv
  have hu : IsUnit (algebraMap _ (Localization.Away
      (rename (Sum.inl : σ → σ ⊕ τ) a * rename Sum.inr b)) p) := by
    have := h₀.map (IsLocalization.Away.awayToAwayRight
      (P := Localization.Away (rename (Sum.inl : σ → σ ⊕ τ) a * rename Sum.inr b))
      (rename (Sum.inl : σ → σ ⊕ τ) a) (rename Sum.inr b))
    rwa [IsLocalization.Away.awayToAwayRight_eq] at this
  obtain ⟨q, ⟨hqx, -⟩, -⟩ := existsUnique_polynomial_of_away ha hb x y (hu.mul_left_cancel (by
    have e1 := congrArg (IsLocalization.Away.awayToAwayRight
      (P := Localization.Away (rename (Sum.inl : σ → σ ⊕ τ) a * rename Sum.inr b))
      (rename (Sum.inl : σ → σ ⊕ τ) a) (rename Sum.inr b)) hx
    have e2 := congrArg (IsLocalization.Away.awayToAwayLeft
      (P := Localization.Away (rename (Sum.inl : σ → σ ⊕ τ) a * rename Sum.inr b))
      (rename (Sum.inr : τ → σ ⊕ τ) b) (rename Sum.inl a)) hy
    simp only [map_mul, map_one, IsLocalization.Away.awayToAwayRight_eq,
      IsLocalization.Away.awayToAwayLeft_eq] at e1 e2
    rw [e1, e2]))
  refine .of_mul_eq_one q (injective_algebraMap_away (τ := τ) ha ?_)
  rw [map_mul, hqx, hx, map_one]

end Separate

end DetCohomology.Weil
