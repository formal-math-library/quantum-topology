import Canon.Algebra.LaurentBreadth
import Canon.Lemmas.LaurentPolynomial.Units
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Tactic.NormNum.Basic

/-!
# Tests for monic Laurent polynomials and the breadth

General properties (values on monomials, invariance under the units `r * T i`, behaviour under
`T ↦ T⁻¹`), the link with Mathlib's monic polynomials, degrees and trailing degrees, and
computed examples: the Alexander polynomials of the trefoil and of the knot `5_2`.
-/

namespace LaurentPolynomial

open LaurentPolynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- Coefficients of `f * T k`. -/
theorem coeff_mul_T (f : R[T;T⁻¹]) (k n : ℤ) : (f * T k).coeff n = f.coeff (n - k) := by
  show (f * AddMonoidAlgebra.single k 1).coeff n = _
  rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg]

/-- Coefficients of `C a * f`. -/
theorem coeff_C_mul (a : R) (f : R[T;T⁻¹]) (n : ℤ) : (C a * f).coeff n = a * f.coeff n := by
  rw [← single_eq_C]
  show (AddMonoidAlgebra.single 0 a * f).coeff n = _
  rw [AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add]

/-- The zero polynomial has breadth `⊥`, that is `-∞`. -/
theorem breadth_zero : breadth (0 : R[T;T⁻¹]) = ⊥ := by
  simp [breadth]

/-- Only the zero polynomial has breadth `⊥`. -/
theorem breadth_eq_bot_iff {f : R[T;T⁻¹]} : breadth f = ⊥ ↔ f = 0 := by
  constructor
  · intro h
    unfold breadth at h
    split_ifs at h with hf
    · exact absurd h (WithBot.coe_ne_bot)
    · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hf
      exact AddMonoidAlgebra.coeff_injective (by simpa using hf)
  · rintro rfl
    exact breadth_zero

/-- The breadth from the extreme exponents: if the coefficients at `r` and at `s` are nonzero and
every exponent with a nonzero coefficient lies between `r` and `s`, the breadth is `s - r`. -/
theorem breadth_eq_of_coeff {f : R[T;T⁻¹]} {r s : ℤ} (hr : f.coeff r ≠ 0) (hs : f.coeff s ≠ 0)
    (h : ∀ n, f.coeff n ≠ 0 → r ≤ n ∧ n ≤ s) : breadth f = ((s - r).toNat : ℕ) := by
  have hne : f.coeff.support.Nonempty := ⟨r, Finsupp.mem_support_iff.mpr hr⟩
  have hmax : f.coeff.support.max' hne = s :=
    (Finset.max'_eq_iff _ _ _).mpr
      ⟨Finsupp.mem_support_iff.mpr hs, fun b hb => (h b (Finsupp.mem_support_iff.mp hb)).2⟩
  have hmin : f.coeff.support.min' hne = r :=
    (Finset.min'_eq_iff _ _ _).mpr
      ⟨Finsupp.mem_support_iff.mpr hr, fun b hb => (h b (Finsupp.mem_support_iff.mp hb)).1⟩
  rw [breadth, dif_pos hne, hmax, hmin]

/-- A nonzero polynomial has breadth `s - r` for its extreme exponents `r ≤ s`. -/
theorem exists_breadth_eq {f : R[T;T⁻¹]} (hf : f ≠ 0) :
    ∃ r s : ℤ, r ≤ s ∧ f.coeff r ≠ 0 ∧ f.coeff s ≠ 0 ∧ (∀ n, f.coeff n ≠ 0 → r ≤ n ∧ n ≤ s) ∧
      breadth f = ((s - r).toNat : ℕ) := by
  have hne : f.coeff.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    exact fun h => hf (AddMonoidAlgebra.coeff_injective (by simpa using h))
  have hr := Finsupp.mem_support_iff.mp (f.coeff.support.min'_mem hne)
  have hs := Finsupp.mem_support_iff.mp (f.coeff.support.max'_mem hne)
  have h : ∀ n, f.coeff n ≠ 0 → f.coeff.support.min' hne ≤ n ∧ n ≤ f.coeff.support.max' hne :=
    fun n hn => ⟨Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hn),
      Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hn)⟩
  exact ⟨_, _, (h _ hr).2, hr, hs, h, breadth_eq_of_coeff hr hs h⟩

/-- The breadth does not change under an injective change of coefficients, for instance from
integral to rational coefficients. -/
theorem breadth_mapRingHom_of_injective {S : Type*} [Semiring S] (g : R →+* S)
    (hg : Function.Injective g) (f : R[T;T⁻¹]) :
    breadth (AddMonoidAlgebra.mapRingHom ℤ g f) = breadth f := by
  by_cases hf : f = 0
  · rw [hf, map_zero, breadth_zero, breadth_zero]
  · obtain ⟨r, s, -, hr, hs, h, hb⟩ := exists_breadth_eq hf
    rw [hb]
    refine breadth_eq_of_coeff ?_ ?_ fun n hn => h n fun h0 => hn ?_
    · rwa [AddMonoidAlgebra.coeff_mapRingHom, Ne, map_eq_zero_iff g hg]
    · rwa [AddMonoidAlgebra.coeff_mapRingHom, Ne, map_eq_zero_iff g hg]
    · rw [AddMonoidAlgebra.coeff_mapRingHom, h0, map_zero]

/-- A monomial with nonzero coefficient has breadth `0`. -/
theorem breadth_C_mul_T {a : R} (ha : a ≠ 0) (n : ℤ) : breadth (C a * T n) = 0 := by
  have hc : ∀ m, (C a * T n).coeff m = if n = m then a else 0 := by
    intro m; rw [coeff_C_mul, T_apply]; split_ifs <;> simp
  have h := breadth_eq_of_coeff (f := C a * T n) (r := n) (s := n) (by simpa [hc] using ha)
    (by simpa [hc] using ha) (fun m hm => by
      rw [hc] at hm
      have : n = m := by by_contra hnm; simp [hnm] at hm
      omega)
  simpa using h

/-- The monomial `T n` has breadth `0`. -/
theorem breadth_T [Nontrivial R] (n : ℤ) : breadth (T n : R[T;T⁻¹]) = 0 := by
  simpa using breadth_C_mul_T (R := R) one_ne_zero n

/-- The breadth does not change under multiplication by the unit `T k`. -/
theorem breadth_mul_T (f : R[T;T⁻¹]) (k : ℤ) : breadth (f * T k) = breadth f := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨r, s, -, hr, hs, h, hb⟩ := exists_breadth_eq hf
  rw [hb, breadth_eq_of_coeff (f := f * T k) (r := r + k) (s := s + k)
    (by simpa [coeff_mul_T] using hr) (by simpa [coeff_mul_T] using hs)
    (fun n hn => by
      rw [coeff_mul_T] at hn
      have := h _ hn
      omega)]
  congr 2
  omega

/-- The breadth does not change under multiplication by a unit constant. -/
theorem breadth_C_mul_of_isUnit {u : R} (hu : IsUnit u) (f : R[T;T⁻¹]) :
    breadth (C u * f) = breadth f := by
  have key : ∀ n, (C u * f).coeff n ≠ 0 ↔ f.coeff n ≠ 0 := by
    intro n; rw [coeff_C_mul]; exact not_congr hu.mul_right_eq_zero
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨r, s, -, hr, hs, h, hb⟩ := exists_breadth_eq hf
  rw [hb, breadth_eq_of_coeff ((key r).mpr hr) ((key s).mpr hs) (fun n hn => h n ((key n).mp hn))]

/-- Monic polynomials from the top exponent: if the coefficient at `s` is nonzero and no higher
exponent occurs, then `f` is monic exactly when that coefficient is a unit. -/
theorem isMonic_iff_of_coeff {f : R[T;T⁻¹]} {s : ℤ} (hs : f.coeff s ≠ 0)
    (h : ∀ n, f.coeff n ≠ 0 → n ≤ s) : IsMonic f ↔ IsUnit (f.coeff s) := by
  have hne : f.coeff.support.Nonempty := ⟨s, Finsupp.mem_support_iff.mpr hs⟩
  have hdeg : f.degree = (s : WithBot ℤ) := by
    rw [degree, ← Finset.coe_max' hne]
    congr 1
    exact (Finset.max'_eq_iff _ _ _).mpr
      ⟨Finsupp.mem_support_iff.mpr hs, fun b hb => h b (Finsupp.mem_support_iff.mp hb)⟩
  constructor
  · rintro ⟨n, hn, hu⟩
    rw [hdeg] at hn
    rwa [← WithBot.coe_injective hn] at hu
  · exact fun hu => ⟨s, hdeg, hu⟩

/-- The zero polynomial is not monic. -/
theorem not_isMonic_zero : ¬ IsMonic (0 : R[T;T⁻¹]) := by
  rintro ⟨n, hn, -⟩
  rw [degree_zero] at hn
  exact WithBot.bot_ne_coe hn

/-- A monomial `a * T n` with `a ≠ 0` is monic exactly when `a` is a unit. -/
theorem isMonic_C_mul_T_iff {a : R} (ha : a ≠ 0) (n : ℤ) : IsMonic (C a * T n) ↔ IsUnit a := by
  have hc : ∀ m, (C a * T n).coeff m = if n = m then a else 0 := by
    intro m; rw [coeff_C_mul, T_apply]; split_ifs <;> simp
  have := isMonic_iff_of_coeff (f := C a * T n) (s := n) (by simpa [hc] using ha) (fun m hm => by
    rw [hc] at hm
    have : n = m := by by_contra hnm; simp [hnm] at hm
    omega)
  simpa [hc] using this

/-- The monomial `T n` is monic. -/
theorem isMonic_T [Nontrivial R] (n : ℤ) : IsMonic (T n : R[T;T⁻¹]) := by
  simpa using (isMonic_C_mul_T_iff (R := R) one_ne_zero n).mpr isUnit_one

/-- Being monic does not change under multiplication by the unit `T k`. -/
theorem isMonic_mul_T_iff (f : R[T;T⁻¹]) (k : ℤ) : IsMonic (f * T k) ↔ IsMonic f := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨r, s, -, hr, hs, h, -⟩ := exists_breadth_eq hf
  rw [isMonic_iff_of_coeff hs (fun n hn => (h n hn).2),
    isMonic_iff_of_coeff (f := f * T k) (s := s + k) (by simpa [coeff_mul_T] using hs)
      (fun n hn => by
        rw [coeff_mul_T] at hn
        have := h _ hn
        omega)]
  simp [coeff_mul_T]

/-- Being monic does not change under multiplication by a unit constant. -/
theorem isMonic_C_mul_iff_of_isUnit {u : R} (hu : IsUnit u) (f : R[T;T⁻¹]) :
    IsMonic (C u * f) ↔ IsMonic f := by
  have key : ∀ n, (C u * f).coeff n ≠ 0 ↔ f.coeff n ≠ 0 := by
    intro n; rw [coeff_C_mul]; exact not_congr hu.mul_right_eq_zero
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨r, s, -, hr, hs, h, -⟩ := exists_breadth_eq hf
  rw [isMonic_iff_of_coeff hs (fun n hn => (h n hn).2),
    isMonic_iff_of_coeff ((key s).mpr hs) (fun n hn => (h n ((key n).mp hn)).2), coeff_C_mul]
  obtain ⟨v, rfl⟩ := hu
  exact Units.isUnit_units_mul v _

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The breadth is symmetric under `T ↦ T⁻¹`. -/
theorem breadth_invert (f : R[T;T⁻¹]) : breadth (invert f) = breadth f := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨r, s, -, hr, hs, h, hb⟩ := exists_breadth_eq hf
  rw [hb, breadth_eq_of_coeff (f := invert f) (r := -s) (s := -r)
    (by simpa using hs) (by simpa using hr)
    (fun n hn => by
      rw [invert_apply] at hn
      have := h _ hn
      omega)]
  congr 2
  omega

end CommSemiring

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over a domain, multiplying by any unit of `R[T;T⁻¹]` does not change the breadth. -/
theorem breadth_mul_of_isUnit {u : R[T;T⁻¹]} (hu : IsUnit u) (f : R[T;T⁻¹]) :
    breadth (f * u) = breadth f := by
  obtain ⟨n, a, ha, rfl⟩ := isUnit_iff_exists_C_mul_T.mp hu
  rw [← mul_assoc, breadth_mul_T, mul_comm, breadth_C_mul_of_isUnit ha]

/-- Over a domain, Laurent polynomials that differ by a unit have the same breadth: the breadth
of a polynomial that is only defined up to units, such as an Alexander polynomial, is well
defined. -/
theorem breadth_eq_of_associated {f g : R[T;T⁻¹]} (h : Associated f g) :
    breadth f = breadth g := by
  obtain ⟨u, rfl⟩ := h
  exact (breadth_mul_of_isUnit u.isUnit f).symm

/-- Over a domain, multiplying by any unit of `R[T;T⁻¹]` does not change being monic. -/
theorem isMonic_mul_iff_of_isUnit {u : R[T;T⁻¹]} (hu : IsUnit u) (f : R[T;T⁻¹]) :
    IsMonic (f * u) ↔ IsMonic f := by
  obtain ⟨n, a, ha, rfl⟩ := isUnit_iff_exists_C_mul_T.mp hu
  rw [← mul_assoc, isMonic_mul_T_iff, mul_comm, isMonic_C_mul_iff_of_isUnit ha]

/-- Over a domain, being monic is well defined for Laurent polynomials up to units. -/
theorem isMonic_iff_of_associated {f g : R[T;T⁻¹]} (h : Associated f g) :
    IsMonic f ↔ IsMonic g := by
  obtain ⟨u, rfl⟩ := h
  exact (isMonic_mul_iff_of_isUnit u.isUnit f).symm

end Domain

section Polynomial

open Polynomial

variable {R : Type*} [Semiring R]

/-- The coefficient of a polynomial, seen as a Laurent polynomial, at a natural number. -/
theorem coeff_toLaurent_natCast (p : R[X]) (n : ℕ) : (toLaurent p).coeff (n : ℤ) = p.coeff n := by
  rw [coeff_toLaurent]
  exact Finsupp.mapDomain_apply Nat.cast_injective _ n

/-- A polynomial, seen as a Laurent polynomial, has no negative exponents. -/
theorem coeff_toLaurent_of_neg (p : R[X]) {n : ℤ} (hn : n < 0) : (toLaurent p).coeff n = 0 := by
  rw [coeff_toLaurent]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨m, rfl⟩
  exact absurd hn (by simp)

/-- Link with Mathlib's polynomials: a nonzero polynomial is monic as a Laurent polynomial
exactly when its leading coefficient is a unit. -/
theorem isMonic_toLaurent_iff {p : R[X]} (hp : p ≠ 0) :
    IsMonic (toLaurent p) ↔ IsUnit p.leadingCoeff := by
  have hs : (toLaurent p).coeff (p.natDegree : ℤ) ≠ 0 := by
    rw [coeff_toLaurent_natCast]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  rw [isMonic_iff_of_coeff hs, coeff_toLaurent_natCast, Polynomial.leadingCoeff]
  intro n hn
  rcases lt_or_ge n 0 with h | h
  · exact absurd (coeff_toLaurent_of_neg p h) hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [coeff_toLaurent_natCast] at hn
    exact_mod_cast Polynomial.le_natDegree_of_ne_zero hn

/-- Link with Mathlib's polynomials: a monic polynomial is monic as a Laurent polynomial. -/
theorem isMonic_toLaurent_of_monic [Nontrivial R] {p : R[X]} (hp : p.Monic) :
    IsMonic (toLaurent p) := by
  rw [isMonic_toLaurent_iff hp.ne_zero, hp.leadingCoeff]
  exact isUnit_one

/-- Link with Mathlib's polynomials: the breadth of a nonzero polynomial is its degree minus the
order to which `X` divides it. -/
theorem breadth_toLaurent {p : R[X]} (hp : p ≠ 0) :
    breadth (toLaurent p) = ((p.natDegree - p.natTrailingDegree : ℕ) : WithBot ℕ) := by
  have hr : (toLaurent p).coeff (p.natTrailingDegree : ℤ) ≠ 0 := by
    rw [coeff_toLaurent_natCast]
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hp
  have hs : (toLaurent p).coeff (p.natDegree : ℤ) ≠ 0 := by
    rw [coeff_toLaurent_natCast]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  rw [breadth_eq_of_coeff hr hs]
  · congr 1
    omega
  · intro n hn
    rcases lt_or_ge n 0 with h | h
    · exact absurd (coeff_toLaurent_of_neg p h) hn
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
      rw [coeff_toLaurent_natCast] at hn
      exact ⟨by exact_mod_cast Polynomial.natTrailingDegree_le_of_ne_zero hn,
        by exact_mod_cast Polynomial.le_natDegree_of_ne_zero hn⟩

/-- Link with Mathlib's polynomials: a polynomial with nonzero constant coefficient has breadth
equal to its degree. -/
theorem breadth_toLaurent_of_coeff_zero_ne_zero {p : R[X]} (h0 : p.coeff 0 ≠ 0) :
    breadth (toLaurent p) = (p.natDegree : WithBot ℕ) := by
  have hp : p ≠ 0 := fun h => h0 (by simp [h])
  rw [breadth_toLaurent hp, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h0), Nat.sub_zero]

/-- Link with Mathlib's degree of a Laurent polynomial: the degree of a nonzero Laurent polynomial
is its lowest exponent plus its breadth. -/
theorem exists_degree_eq_add_breadth {f : R[T;T⁻¹]} (hf : f ≠ 0) :
    ∃ (r : ℤ) (b : ℕ), f.coeff r ≠ 0 ∧ (∀ n, f.coeff n ≠ 0 → r ≤ n) ∧ breadth f = b ∧
      f.degree = ((r + b : ℤ) : WithBot ℤ) := by
  obtain ⟨r, s, hrs, hr, hs, h, hb⟩ := exists_breadth_eq hf
  refine ⟨r, (s - r).toNat, hr, fun n hn => (h n hn).1, hb, ?_⟩
  have hne : f.coeff.support.Nonempty := ⟨s, Finsupp.mem_support_iff.mpr hs⟩
  rw [degree, ← Finset.coe_max' hne]
  congr 1
  rw [(Finset.max'_eq_iff _ _ _).mpr
    ⟨Finsupp.mem_support_iff.mpr hs, fun b hb => (h b (Finsupp.mem_support_iff.mp hb)).2⟩]
  omega

end Polynomial

section Examples

/-- Over `ℤ` a polynomial is monic exactly when its top coefficient is `1` or `-1`. -/
theorem isMonic_int_iff (f : ℤ[T;T⁻¹]) :
    IsMonic f ↔ ∃ n : ℤ, f.degree = n ∧ (f.coeff n = 1 ∨ f.coeff n = -1) := by
  simp only [IsMonic, Int.isUnit_iff]

/-- The coefficients of `T 2 - T 1 + 1`, the Alexander polynomial of the trefoil. -/
theorem coeff_trefoil (n : ℤ) : (T 2 - T 1 + 1 : ℤ[T;T⁻¹]).coeff n =
    if n = 2 then 1 else if n = 1 then -1 else if n = 0 then 1 else 0 := by
  rw [← T_zero]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, T_apply]
  split_ifs <;> omega

/-- The Alexander polynomial of the trefoil, a fibred knot of genus one, has breadth `2`. -/
theorem breadth_trefoil : breadth (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) = 2 := by
  have h := breadth_eq_of_coeff (f := (T 2 - T 1 + 1 : ℤ[T;T⁻¹])) (r := 0) (s := 2)
    (by rw [coeff_trefoil]; norm_num) (by rw [coeff_trefoil]; norm_num)
    (fun n hn => by rw [coeff_trefoil] at hn; split_ifs at hn <;> omega)
  simpa using h

/-- The Alexander polynomial of the trefoil is monic. -/
theorem isMonic_trefoil : IsMonic (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) := by
  rw [isMonic_iff_of_coeff (s := 2) (by rw [coeff_trefoil]; norm_num)
    (fun n hn => by rw [coeff_trefoil] at hn; split_ifs at hn <;> omega)]
  rw [coeff_trefoil]
  norm_num

/-- The coefficients of `2 T² - 3 T + 2`, the Alexander polynomial of the knot `5_2`. -/
theorem coeff_fiveTwo (n : ℤ) : (C 2 * T 2 - C 3 * T 1 + C 2 : ℤ[T;T⁻¹]).coeff n =
    if n = 2 then 2 else if n = 1 then -3 else if n = 0 then 2 else 0 := by
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, coeff_C_mul, T_apply, C_apply]
  split_ifs <;> omega

/-- The Alexander polynomial of `5_2`, a knot of genus one that is not fibred, has breadth `2`. -/
theorem breadth_fiveTwo : breadth (C 2 * T 2 - C 3 * T 1 + C 2 : ℤ[T;T⁻¹]) = 2 := by
  have h := breadth_eq_of_coeff (f := (C 2 * T 2 - C 3 * T 1 + C 2 : ℤ[T;T⁻¹])) (r := 0) (s := 2)
    (by rw [coeff_fiveTwo]; norm_num) (by rw [coeff_fiveTwo]; norm_num)
    (fun n hn => by rw [coeff_fiveTwo] at hn; split_ifs at hn <;> omega)
  simpa using h

/-- The Alexander polynomial of `5_2` is not monic: its top coefficient is `2`. -/
theorem not_isMonic_fiveTwo : ¬ IsMonic (C 2 * T 2 - C 3 * T 1 + C 2 : ℤ[T;T⁻¹]) := by
  rw [isMonic_iff_of_coeff (s := 2) (by rw [coeff_fiveTwo]; norm_num)
    (fun n hn => by rw [coeff_fiveTwo] at hn; split_ifs at hn <;> omega)]
  rw [coeff_fiveTwo, Int.isUnit_iff]
  norm_num

/-- The coefficients of `2 + T`. -/
theorem coeff_two_add_T (n : ℤ) : (C 2 + T 1 : ℤ[T;T⁻¹]).coeff n =
    if n = 1 then 1 else if n = 0 then 2 else 0 := by
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, T_apply, C_apply]
  split_ifs <;> omega

/-- `2 + T` is monic: only the top coefficient matters. -/
theorem isMonic_two_add_T : IsMonic (C 2 + T 1 : ℤ[T;T⁻¹]) := by
  rw [isMonic_iff_of_coeff (s := 1) (by rw [coeff_two_add_T]; norm_num)
    (fun n hn => by rw [coeff_two_add_T] at hn; split_ifs at hn <;> omega)]
  rw [coeff_two_add_T]
  norm_num

/-- `2 + T⁻¹`, the image of `2 + T` under `T ↦ T⁻¹`, is not monic: monicity is about the top
coefficient, not the bottom one, and is not symmetric. -/
theorem not_isMonic_invert_two_add_T : ¬ IsMonic (invert (C 2 + T 1 : ℤ[T;T⁻¹])) := by
  have hc : ∀ n : ℤ, (invert (C 2 + T 1 : ℤ[T;T⁻¹])).coeff n =
      if n = -1 then 1 else if n = 0 then 2 else 0 := by
    intro n
    rw [invert_apply, coeff_two_add_T]
    split_ifs <;> omega
  rw [isMonic_iff_of_coeff (s := 0) (by rw [hc]; norm_num)
    (fun n hn => by rw [hc] at hn; split_ifs at hn <;> omega)]
  rw [hc, Int.isUnit_iff]
  norm_num

/-- A polynomial with a negative exponent: `T³ - T⁻²` has breadth `5`. -/
theorem breadth_T_three_sub_T_neg_two : breadth (T 3 - T (-2) : ℤ[T;T⁻¹]) = 5 := by
  have hc : ∀ n : ℤ, (T 3 - T (-2) : ℤ[T;T⁻¹]).coeff n =
      if n = 3 then 1 else if n = -2 then -1 else 0 := by
    intro n
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T_apply]
    split_ifs <;> omega
  have h := breadth_eq_of_coeff (f := (T 3 - T (-2) : ℤ[T;T⁻¹])) (r := -2) (s := 3)
    (by rw [hc]; norm_num) (by rw [hc]; norm_num)
    (fun n hn => by rw [hc] at hn; split_ifs at hn <;> omega)
  simpa using h

/-- The constant `-1` is monic: the top coefficient has to be a unit, not necessarily `1`. -/
theorem isMonic_C_neg_one : IsMonic (C (-1) : ℤ[T;T⁻¹]) := by
  have h := (isMonic_C_mul_T_iff (R := ℤ) (a := -1) (by norm_num) 0).mpr (by norm_num)
  simpa using h

/-- The zero polynomial over `ℤ` has breadth `⊥`. -/
theorem breadth_zero_int : breadth (0 : ℤ[T;T⁻¹]) = ⊥ :=
  breadth_zero

/-- The monomial `T` over `ℤ` has breadth `0`: the breadth is not the top exponent, and not the
number of exponents between the lowest and the highest. -/
theorem breadth_T_one_int : breadth (T 1 : ℤ[T;T⁻¹]) = 0 :=
  breadth_T 1

end Examples

end LaurentPolynomial
