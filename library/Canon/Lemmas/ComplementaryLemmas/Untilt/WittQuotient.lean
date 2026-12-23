/-
Untilts of perfect valuation rings of characteristic `p`.
-/
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Mathlib.RingTheory.WittVector.Complete

/-!
# The untilt of a perfect valuation ring

Let `κ` be a perfect valuation ring of characteristic `p` and `t` an element of its maximal ideal.
In the quotient of the Witt vectors of `κ` by `p - [t]` every element is a Teichmüller element times
a unit. If no element of `κ` other than zero is divisible by all powers of `t`, then divisibility of
Teichmüller elements in the quotient is divisibility in `κ`.

## Main results

* `ComplementaryLemmas.Untilt.exists_teichmuller_mul_unit`: elements of the quotient.
* `ComplementaryLemmas.Untilt.dvd_of_dvd_sub`: divisibility of Teichmüller elements.
-/

open WittVector

namespace ComplementaryLemmas.Untilt

variable {p : ℕ} [Fact p.Prime] {κ : Type*} [CommRing κ]

/-- The element `p - [t]` of the Witt vectors. -/
noncomputable def xi (p : ℕ) [Fact p.Prime] (t : κ) : WittVector p κ := p - teichmuller p t

variable [CharP κ p]

/-- The zeroth coefficient of `p - [t]` is `-t`. -/
theorem coeff_zero_xi (t : κ) : (xi p t).coeff 0 = -t := by
  rw [xi, ← constantCoeff_apply, map_sub, map_natCast, CharP.cast_eq_zero, constantCoeff_apply,
    teichmuller_coeff_zero, zero_sub]

variable [PerfectRing κ p]

/-- A Witt vector is divisible by `p` when its zeroth coefficient is zero. -/
theorem p_dvd_iff {x : WittVector p κ} : (p : WittVector p κ) ∣ x ↔ x.coeff 0 = 0 := by
  rw [← Ideal.mem_span_singleton, mem_span_p_iff_coeff_zero_eq_zero]

/-- A Witt vector is the Teichmüller element of its zeroth coefficient up to a multiple of `p`. -/
theorem exists_eq_teichmuller_add (x : WittVector p κ) :
    ∃ y, x = teichmuller p (x.coeff 0) + p * y := by
  have h : (x - teichmuller p (x.coeff 0)).coeff 0 = 0 := by
    rw [← constantCoeff_apply, map_sub, constantCoeff_apply, constantCoeff_apply,
      teichmuller_coeff_zero, sub_self]
  obtain ⟨y, hy⟩ := p_dvd_iff.2 h
  exact ⟨y, by rw [← hy, add_sub_cancel]⟩

/-- A Witt vector is a unit when its zeroth coefficient is. -/
theorem isUnit_of_coeff_zero {x : WittVector p κ} (h : IsUnit (x.coeff 0)) : IsUnit x := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  have hx : (x * teichmuller p b - 1).coeff 0 = 0 := by
    rw [← constantCoeff_apply, map_sub, map_mul, map_one, constantCoeff_apply, constantCoeff_apply,
      teichmuller_coeff_zero, hb, sub_self]
  have hj := IsAdicComplete.le_jacobson_bot (Ideal.span {(p : WittVector p κ)})
    (Ideal.mem_span_singleton.2 (p_dvd_iff.2 hx))
  have := Ideal.mem_jacobson_bot.1 hj 1
  rw [mul_one, sub_add_cancel] at this
  exact isUnit_of_mul_isUnit_left this

variable [IsDomain κ] {t : κ}

/-- The Witt vectors have no `p`-torsion. -/
theorem p_ne_zero : (p : WittVector p κ) ≠ 0 := fun h =>
  one_ne_zero (α := WittVector p κ) (eq_zero_of_p_mul_eq_zero 1 (by rw [h, mul_zero]))

/-- If `p ^ n` divides `(p - [t]) x` for `t ≠ 0`, then it divides `x`. -/
theorem p_pow_dvd_of_dvd_xi_mul (ht : t ≠ 0) {n : ℕ} {x : WittVector p κ}
    (h : (p : WittVector p κ) ^ n ∣ xi p t * x) : (p : WittVector p κ) ^ n ∣ x := by
  induction n generalizing x with
  | zero => rw [pow_zero]; exact one_dvd x
  | succ n ih =>
    obtain ⟨a, ha⟩ := h
    have h0 : (xi p t * x).coeff 0 = 0 := p_dvd_iff.1 ⟨p ^ n * a, by rw [ha, pow_succ']; ring⟩
    rw [← constantCoeff_apply, map_mul, constantCoeff_apply, constantCoeff_apply, coeff_zero_xi,
      neg_mul, neg_eq_zero, mul_eq_zero] at h0
    obtain ⟨y, rfl⟩ := p_dvd_iff.2 (h0.resolve_left ht)
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih ⟨a, mul_left_cancel₀ (p_ne_zero (κ := κ)) ?_⟩)
    rw [mul_left_comm, ha, pow_succ', mul_assoc]

/-- The quotient by `p - [t]` is separated for the powers of `p`. -/
theorem xi_dvd_of_forall (ht : t ≠ 0) {f : WittVector p κ}
    (h : ∀ n : ℕ, ∃ g, (p : WittVector p κ) ^ n ∣ f - xi p t * g) : xi p t ∣ f := by
  choose g hg using h
  have hp : ∀ n : ℕ, Ideal.span {(p : WittVector p κ)} ^ n • (⊤ : Ideal (WittVector p κ)) =
      Ideal.span {(p : WittVector p κ) ^ n} := fun n => by
    rw [Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top]
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : WittVector p κ)}) g
    fun {m n} hmn => by
      rw [SModEq.sub_mem, hp, Ideal.mem_span_singleton]
      refine p_pow_dvd_of_dvd_xi_mul ht ?_
      have h1 := (dvd_sub ((pow_dvd_pow _ hmn).trans (hg n)) (hg m))
      convert h1 using 1
      ring
  refine ⟨L, sub_eq_zero.1 ?_⟩
  refine IsHausdorff.haus' (I := Ideal.span {(p : WittVector p κ)}) _ fun n => ?_
  rw [SModEq.sub_mem, hp, sub_zero, Ideal.mem_span_singleton]
  have h2 := hL n
  rw [SModEq.sub_mem, hp, Ideal.mem_span_singleton] at h2
  have h3 := dvd_add (hg n) (h2.mul_left (xi p t))
  convert h3 using 1
  ring

/-- If `p - [t]` divides a power of `p`, then `t` is a unit or zero. -/
theorem isUnit_of_xi_dvd_p_pow (ht : t ≠ 0) {n : ℕ} (h : xi p t ∣ (p : WittVector p κ) ^ n) :
    IsUnit t := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, rfl⟩ := p_pow_dvd_of_dvd_xi_mul ht (dvd_of_eq hx)
  have h1 : xi p t * y = 1 := by
    refine mul_left_cancel₀ (pow_ne_zero n (p_ne_zero (κ := κ))) ?_
    rw [mul_left_comm, ← hx, mul_one]
  have h2 := congrArg constantCoeff h1
  rw [map_mul, map_one, constantCoeff_apply, coeff_zero_xi, neg_mul_comm] at h2
  exact .of_mul_eq_one _ h2

omit [CharP κ p] [PerfectRing κ p] [IsDomain κ] in
/-- Powers of `p` are powers of `[t]` up to multiples of `p - [t]`. -/
theorem xi_dvd_p_pow_sub (t : κ) (n : ℕ) :
    xi p t ∣ (p : WittVector p κ) ^ n - teichmuller p (t ^ n) := by
  rw [map_pow]
  exact sub_dvd_pow_sub_pow _ _ n

omit [CharP κ p] [PerfectRing κ p] [IsDomain κ] in
/-- Modulo `p - [t]` the element `p ^ n [c]` is the Teichmüller element of `t ^ n c`. -/
theorem xi_dvd_p_pow_mul_sub (t c : κ) (n : ℕ) :
    xi p t ∣ (p : WittVector p κ) ^ n * teichmuller p c - teichmuller p (t ^ n * c) := by
  rw [map_mul, ← sub_mul]
  exact (xi_dvd_p_pow_sub t n).mul_right _

variable [ValuationRing κ]

/-- In the quotient of the Witt vectors of a perfect valuation ring by `p - [t]` every element is a
Teichmüller element times a unit. -/
theorem exists_teichmuller_mul_unit (t : κ) (f : WittVector p κ) :
    ∃ (c : κ) (u : WittVector p κ), IsUnit u ∧ xi p t ∣ f - teichmuller p c * u := by
  by_cases h0 : t = 0
  · obtain ⟨y, hy⟩ := exists_eq_teichmuller_add f
    refine ⟨f.coeff 0, 1, isUnit_one, y, ?_⟩
    rw [mul_one, xi, h0, teichmuller_zero, sub_zero, sub_eq_iff_eq_add', ← hy]
  by_cases hf : xi p t ∣ f
  · exact ⟨0, 1, isUnit_one, by rwa [teichmuller_zero, zero_mul, sub_zero]⟩
  have hn : ∃ n : ℕ, ¬∃ g, (p : WittVector p κ) ^ n ∣ f - xi p t * g := by
    by_contra! h
    exact hf (xi_dvd_of_forall h0 h)
  classical
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hn = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h =>
    Nat.find_spec hn ⟨0, by rw [h, pow_zero]; exact one_dvd _⟩
  obtain ⟨g, a, ha⟩ := not_not.1 (Nat.find_min hn (m := m) (by omega))
  have hspec := Nat.find_spec hn
  rw [hm] at hspec
  obtain ⟨y, hy⟩ := exists_eq_teichmuller_add a
  have hta : ¬t ∣ a.coeff 0 := by
    rintro ⟨b, hb⟩
    refine hspec ⟨g - p ^ m * teichmuller p b, teichmuller p b + y, ?_⟩
    rw [mul_sub, ← sub_add, ha, hy, hb, map_mul, xi, pow_succ]
    ring
  obtain ⟨d, hd⟩ := (ValuationRing.dvd_total t (a.coeff 0)).resolve_left hta
  have hdu : ¬IsUnit d := fun hu => hta (hu.dvd_mul_right.1 (dvd_of_eq hd))
  refine ⟨t ^ m * a.coeff 0, 1 + teichmuller p d * y, isUnit_of_coeff_zero ?_, ?_⟩
  · rw [← constantCoeff_apply, map_add, map_mul, map_one, constantCoeff_apply,
      teichmuller_coeff_zero]
    refine (IsLocalRing.isUnit_or_isUnit_of_add_one (a := 1 + d * constantCoeff y)
      (b := -(d * constantCoeff y)) (by ring)).resolve_right ?_
    rw [IsUnit.neg_iff]
    exact fun h => hdu (isUnit_of_mul_isUnit_left h)
  · obtain ⟨q, hq⟩ := xi_dvd_p_pow_sub (p := p) t m
    refine ⟨g + q * a + teichmuller p (t ^ m) * y, ?_⟩
    have e : teichmuller p t = teichmuller p (a.coeff 0) * teichmuller p d := by
      rw [← map_mul, ← hd]
    have e2 : (p : WittVector p κ) = xi p t + teichmuller p t := by rw [xi, sub_add_cancel]
    rw [map_mul]
    linear_combination ha + a * hq + teichmuller p (t ^ m) * hy +
      teichmuller p (t ^ m) * y * e2 + teichmuller p (t ^ m) * y * e

/-- If no element other than zero is divisible by all powers of `t`, then divisibility of
Teichmüller elements modulo `p - [t]` is divisibility. -/
theorem dvd_of_dvd_sub (ht : ¬IsUnit t) (hsep : ∀ c : κ, (∀ n : ℕ, t ^ n ∣ c) → c = 0) {c d : κ}
    {g : WittVector p κ} (h : xi p t ∣ teichmuller p d - teichmuller p c * g) : c ∣ d := by
  by_contra hcd
  obtain ⟨m, hm⟩ := (ValuationRing.dvd_total c d).resolve_left hcd
  have hmu : ¬IsUnit m := fun hu => hcd (hu.dvd_mul_right.1 (dvd_of_eq hm))
  have hu : IsUnit (1 - teichmuller p m * g) := by
    refine isUnit_of_coeff_zero ?_
    rw [← constantCoeff_apply, map_sub, map_mul, map_one, constantCoeff_apply,
      teichmuller_coeff_zero]
    refine (IsLocalRing.isUnit_or_isUnit_of_add_one (a := 1 - m * constantCoeff g)
      (b := m * constantCoeff g) (by ring)).resolve_right ?_
    exact fun h => hmu (isUnit_of_mul_isUnit_left h)
  have hd : xi p t ∣ teichmuller p d := by
    rw [← hu.dvd_mul_right]
    convert h using 1
    rw [hm, map_mul]
    ring
  refine hcd (hsep d (fun n => ?_) ▸ dvd_zero c)
  by_contra hn
  obtain ⟨e, he⟩ := (ValuationRing.dvd_total (t ^ n) d).resolve_left hn
  by_cases h0 : t = 0
  · rw [xi, h0, teichmuller_zero, sub_zero, p_dvd_iff, teichmuller_coeff_zero] at hd
    exact hn (hd ▸ dvd_zero _)
  refine ht (isUnit_of_xi_dvd_p_pow h0 (n := n) ?_)
  rw [← sub_add_cancel ((p : WittVector p κ) ^ n) (teichmuller p (t ^ n))]
  refine dvd_add (xi_dvd_p_pow_sub t n) ?_
  rw [he, map_mul]
  exact hd.mul_right _

section Valuation

variable (ht : ¬IsUnit t) (hsep : ∀ c : κ, (∀ n : ℕ, t ^ n ∣ c) → c = 0)
include ht hsep

/-- A Teichmüller element is divisible by `p - [t]` only when it is zero. -/
theorem eq_zero_of_xi_dvd {c : κ} (h : xi p t ∣ teichmuller p c) : c = 0 :=
  zero_dvd_iff.1 (dvd_of_dvd_sub ht hsep (c := 0) (g := 0) (by rwa [mul_zero, sub_zero]))

/-- The element `p - [t]` of the Witt vectors of a perfect valuation ring is prime. -/
theorem xi_dvd_or_dvd {f g : WittVector p κ} (h : xi p t ∣ f * g) : xi p t ∣ f ∨ xi p t ∣ g := by
  obtain ⟨c, u, hu, a, ha⟩ := exists_teichmuller_mul_unit t f
  obtain ⟨d, v, hv, b, hb⟩ := exists_teichmuller_mul_unit t g
  obtain ⟨q, hq⟩ := h
  have h0 : c * d = 0 := by
    refine eq_zero_of_xi_dvd ht hsep ((hu.mul hv).dvd_mul_right.1
      ⟨q - a * g - teichmuller p c * u * b, ?_⟩)
    rw [map_mul]
    linear_combination hq - g * ha - teichmuller p c * u * hb
  refine (mul_eq_zero.1 h0).imp (fun h => ⟨a, ?_⟩) fun h => ⟨b, ?_⟩
  · rw [← ha, h, teichmuller_zero, zero_mul, sub_zero]
  · rw [← hb, h, teichmuller_zero, zero_mul, sub_zero]

/-- The valuation of the Witt vectors of a perfect valuation ring that comes from the quotient by
`p - [t]`: the value of `f` is at most that of `g` when `g` divides `f` in the quotient. -/
@[instance_reducible]
def valuativeRel : ValuativeRel (WittVector p κ) where
  vle f g := ∃ h, xi p t ∣ f - g * h
  vle_total f g := by
    obtain ⟨c, u, hu, hc⟩ := exists_teichmuller_mul_unit t f
    obtain ⟨d, v, hv, hd⟩ := exists_teichmuller_mul_unit t g
    have key : ∀ {f g u v : WittVector p κ} {c d : κ}, IsUnit v →
        xi p t ∣ f - teichmuller p c * u → xi p t ∣ g - teichmuller p d * v → d ∣ c →
          ∃ h, xi p t ∣ f - g * h := by
      rintro f g u _ _ d ⟨v, rfl⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨e, rfl⟩
      refine ⟨↑v⁻¹ * teichmuller p e * u, a - b * (↑v⁻¹ * teichmuller p e * u), ?_⟩
      rw [map_mul] at ha
      linear_combination ha - (↑v⁻¹ * teichmuller p e * u) * hb -
        teichmuller p d * teichmuller p e * u * v.mul_inv
    exact (ValuationRing.dvd_total d c).imp (key hv hc hd) (key hu hd hc)
  vle_trans := by
    rintro h g f ⟨a, b, hb⟩ ⟨c, d, hd⟩
    exact ⟨c * a, b + d * a, by linear_combination hb + a * hd⟩
  vle_add := by
    rintro f g h ⟨a, b, hb⟩ ⟨c, d, hd⟩
    exact ⟨a + c, b + d, by linear_combination hb + hd⟩
  mul_vle_mul_left := by
    rintro f g ⟨a, b, hb⟩ z
    exact ⟨a, b * z, by linear_combination z * hb⟩
  vle_mul_cancel := by
    rintro f g z hz ⟨a, b, hb⟩
    refine ⟨a, (xi_dvd_or_dvd ht hsep (f := z) ⟨b, ?_⟩).resolve_left fun h =>
      hz ⟨0, by rwa [mul_zero, sub_zero]⟩⟩
    linear_combination hb
  not_vle_one_zero := by
    rintro ⟨a, ha⟩
    rw [zero_mul, sub_zero, ← map_one (teichmuller p)] at ha
    exact one_ne_zero (eq_zero_of_xi_dvd ht hsep ha)
  vle_mul_comm := ⟨1, by rw [mul_one, mul_comm, sub_self]; exact dvd_zero _⟩

/-- The values of Teichmüller elements are compared by divisibility. -/
theorem vle_teichmuller_iff {c d : κ} :
    (valuativeRel ht hsep).vle (teichmuller p c) (teichmuller p d) ↔ d ∣ c :=
  ⟨fun ⟨_, h⟩ => dvd_of_dvd_sub ht hsep h,
    fun ⟨e, he⟩ => ⟨teichmuller p e, by rw [he, map_mul, sub_self]; exact dvd_zero _⟩⟩

/-- The value of a Witt vector depends only on its class modulo `p - [t]`. -/
theorem vle_congr {f f' g g' : WittVector p κ} (hf : xi p t ∣ f - f') (hg : xi p t ∣ g - g') :
    (valuativeRel ht hsep).vle f g ↔ (valuativeRel ht hsep).vle f' g' := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  constructor
  · rintro ⟨h, c, hc⟩
    exact ⟨h, c - a + b * h, by linear_combination hc - ha + h * hb⟩
  · rintro ⟨h, c, hc⟩
    exact ⟨h, c + a - b * h, by linear_combination hc + ha - h * hb⟩

end Valuation

end ComplementaryLemmas.Untilt
