import Canon.AlgebraicGeometry.GromovWitten.GopakumarVafa
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.LowGenus
import Canon.Lemmas.GopakumarVafa.ConifoldInvariants
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Gopakumar–Vafa invariants: values, examples and non-examples

A rigid rational curve contributes `1 / d ^ 3` in genus zero and `1 / (12 d)` in genus one to
its degree `d` covers, an elliptic curve only `1 / d` in genus one. Every family of numbers has
unique invariants.
-/

noncomputable section

namespace GromovWitten.GopakumarVafaSanity

open Finset PowerSeries

/-- A single invariant equal to one in genus `h` and degree one. -/
def single (h : ℕ) : ℕ → ℕ → ℚ := fun i e => if i = h ∧ e = 1 then 1 else 0

/-- The series starts with `kλ - k³λ³ / 24`. -/
theorem coeff_one_twoSinHalf (k : ℕ) : (twoSinHalf k).coeff 1 = k := by
  have h : (twoSinHalf k).coeff ((1 : ℕ) : ℤ) = k := by
    rw [twoSinHalf, HahnSeries.ofPowerSeries_apply_coeff]
    simp [PowerSeries.sin]
    ring
  exact h

/-- The third coefficient of `2 sin (kλ / 2)`. -/
theorem coeff_three_twoSinHalf (k : ℕ) : (twoSinHalf k).coeff 3 = -(k : ℚ) ^ 3 / 24 := by
  have h : (twoSinHalf k).coeff ((3 : ℕ) : ℤ) = -(k : ℚ) ^ 3 / 24 := by
    rw [twoSinHalf, HahnSeries.ofPowerSeries_apply_coeff]
    simp [PowerSeries.sin, Nat.factorial, Nat.even_iff]
    ring
  exact h

/-- The fifth coefficient of `2 sin (kλ / 2)` is `k⁵ / 1920`. -/
theorem coeff_five_twoSinHalf (k : ℕ) : (twoSinHalf k).coeff 5 = (k : ℚ) ^ 5 / 1920 := by
  have h : (twoSinHalf k).coeff ((5 : ℕ) : ℤ) = (k : ℚ) ^ 5 / 1920 := by
    rw [twoSinHalf, HahnSeries.ofPowerSeries_apply_coeff]
    simp [PowerSeries.sin, Nat.factorial, Nat.even_iff]
    ring
  exact h

/-- The constant term of `(2 sin (kλ / 2))⁻²` is `1 / 12`. -/
theorem coeff_zero_twoSinHalf_inv_sq {k : ℕ} (hk : k ≠ 0) :
    (twoSinHalf k ^ (-2 : ℤ)).coeff 0 = 1 / 12 := by
  have hk' : constantCoeff (sinRatio k) ≠ 0 := by
    rw [constantCoeff_sinRatio]; exact_mod_cast hk
  obtain ⟨v, hv0, -, hv⟩ := exists_twoSinHalf_zpow k hk (-2)
  have hne : (HahnSeries.single (1 : ℤ) (1 : ℚ) * HahnSeries.ofPowerSeries ℤ ℚ (sinRatio k)) ^ 2
      ≠ 0 := by
    refine pow_ne_zero _ (mul_ne_zero (by simp) ?_)
    intro h
    rw [← (HahnSeries.ofPowerSeries ℤ ℚ).map_zero] at h
    exact hk' (by rw [HahnSeries.ofPowerSeries_injective h, map_zero])
  have hmul : sinRatio k ^ 2 * v = 1 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_mul, map_pow, (HahnSeries.ofPowerSeries ℤ ℚ).map_one,
      ← mul_inv_cancel₀ hne, ← twoSinHalf_eq,
      show (twoSinHalf k ^ 2)⁻¹ = twoSinHalf k ^ (-2 : ℤ) by rw [zpow_neg]; rfl, hv,
      twoSinHalf_eq, mul_pow, mul_mul_mul_comm, HahnSeries.single_pow,
      HahnSeries.single_mul_single]
    simp
  have hw1 : PowerSeries.coeff 1 (sinRatio k) = 0 := by
    simp [sinRatio, PowerSeries.sin]
  have h2 := congrArg (PowerSeries.coeff 2) hmul
  simp [pow_two, PowerSeries.coeff_mul, show antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} from rfl,
    show antidiagonal 1 = {(0, 1), (1, 0)} from rfl, hw1, hv0, constantCoeff_sinRatio,
    coeff_two_sinRatio] at h2
  rw [hv, HahnSeries.coeff_single_mul, one_mul]
  change (HahnSeries.ofPowerSeries ℤ ℚ v).coeff ((2 : ℕ) : ℤ) = _
  rw [HahnSeries.ofPowerSeries_apply_coeff]
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  field_simp at h2 ⊢
  nlinarith [sq_pos_of_ne_zero hk0]

/-- Covers of a single curve of genus `h`. -/
theorem apply_of_single {N : ℕ → ℕ → ℚ} {h : ℕ} (hN : IsGopakumarVafaFamily N (single h))
    {g d : ℕ} (hd : 0 < d) :
    N g d = (twoSinHalf d ^ (2 * (h : ℤ) - 2)).coeff (2 * (g : ℤ) - 2) / d := by
  rw [← coeff_genusSeries (fun j => N j d) g, hN d hd,
    finsum_eq_single _ h (fun j hj => by
      rw [coeff_multipleCoverTerm]
      exact sum_eq_zero fun k _ => by simp [single, hj]),
    coeff_multipleCoverTerm, sum_eq_single d]
  · rw [Nat.div_self hd]
    simp [single, div_eq_inv_mul]
  · intro k hk hkd
    rw [single, if_neg, zero_div, zero_mul]
    rintro ⟨-, he⟩
    exact hkd (Nat.eq_of_dvd_of_div_eq_one (Nat.dvd_of_mem_divisors hk) he)
  · intro hd'
    exact absurd (Nat.mem_divisors_self d hd.ne') hd'

/-- The Aspinwall–Morrison value of a rigid rational curve in genus zero. -/
theorem apply_zero_of_single_zero {N : ℕ → ℕ → ℚ} (hN : IsGopakumarVafaFamily N (single 0))
    {d : ℕ} (hd : 0 < d) : N 0 d = 1 / (d : ℚ) ^ 3 := by
  rw [apply_of_single hN hd, coeff_twoSinHalf_zpow_self hd.ne']
  norm_num [zpow_neg]
  ring

/-- A rigid rational curve contributes `1 / (12 d)` in genus one. -/
theorem apply_one_of_single_zero {N : ℕ → ℕ → ℚ} (hN : IsGopakumarVafaFamily N (single 0))
    {d : ℕ} (hd : 0 < d) : N 1 d = 1 / (12 * (d : ℚ)) := by
  rw [apply_of_single hN hd, show (2 * ((0 : ℕ) : ℤ) - 2) = -2 from rfl,
    show (2 * ((1 : ℕ) : ℤ) - 2) = 0 from rfl, coeff_zero_twoSinHalf_inv_sq hd.ne']
  ring

/-- The covers of an elliptic curve contribute `1 / d`, in genus one alone. -/
theorem isGopakumarVafaFamily_elliptic :
    IsGopakumarVafaFamily (fun g d => if g = 1 then 1 / (d : ℚ) else 0) (single 1) := by
  rw [isGopakumarVafaFamily_iff]
  intro d hd g
  rw [sum_product, sum_eq_single 1 (fun j _ hj => sum_eq_zero fun k _ => by simp [single, hj])
    (fun h1 => ?_), sum_eq_single d]
  · rw [Nat.div_self hd]
    by_cases hg : g = 1
    · subst hg; simp [single, coverCoeff]
    · have : (2 * (g : ℤ) - 2) ≠ 0 := by omega
      simp [single, coverCoeff, hg, this]
  · intro k hk hkd
    rw [single, if_neg, zero_div, zero_mul]
    rintro ⟨-, he⟩
    exact hkd (Nat.eq_of_dvd_of_div_eq_one (Nat.dvd_of_mem_divisors hk) he)
  · intro hd'
    exact absurd (Nat.mem_divisors_self d hd.ne') hd'
  · refine sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_range, not_lt] at h1
    rw [coverCoeff, coeff_twoSinHalf_zpow_of_lt (Nat.pos_of_mem_divisors hk).ne' (by omega),
      mul_zero]

/-- A curve of degree two is seen first in degree two and its double covers in degree four. -/
theorem apply_of_degree_two {N : ℕ → ℕ → ℚ}
    (hN : IsGopakumarVafaFamily N fun h e => if h = 0 ∧ e = 2 then 1 else 0) :
    N 0 1 = 0 ∧ N 0 2 = 1 ∧ N 0 4 = 1 / 8 := by
  rw [isGopakumarVafaFamily_iff] at hN
  have h4 : (4 : ℕ).divisors = {1, 2, 4} := by decide
  have h2 : (2 : ℕ).divisors = {1, 2} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [hN 1 (by norm_num) 0, sum_product]; simp
  · rw [hN 2 (by norm_num) 0, sum_product]
    simp [h2, coverCoeff_one]
  · rw [hN 4 (by norm_num) 0, sum_product]
    simp [h4, coverCoeff, -zpow_neg, coeff_twoSinHalf_zpow_self]
    norm_num

/-- In degree one the only cover of a rational curve is the curve itself. -/
theorem multipleCoverTerm_single_one :
    multipleCoverTerm (single 0) 1 0 = twoSinHalf 1 ^ (-2 : ℤ) := by
  simp [multipleCoverTerm, single]

/-- The expansion of `(1 / d) (2 sin (dλ / 2))⁻²` has the invariants of a rigid rational curve. -/
theorem isGopakumarVafaFamily_rationalCurve :
    IsGopakumarVafaFamily
      (fun g d => (twoSinHalf d ^ (-2 : ℤ)).coeff (2 * (g : ℤ) - 2) / (d : ℚ)) (single 0) := by
  rw [isGopakumarVafaFamily_iff]
  intro d hd g
  rw [sum_product, sum_eq_single 0 (fun j _ hj => sum_eq_zero fun k _ => by simp [single, hj])
    (fun h0 => absurd (Finset.mem_range.2 g.succ_pos) h0), sum_eq_single d]
  · rw [Nat.div_self hd]
    simp [single, coverCoeff, div_eq_inv_mul]
  · intro k hk hkd
    rw [single, if_neg, zero_div, zero_mul]
    rintro ⟨-, he⟩
    exact hkd (Nat.eq_of_dvd_of_div_eq_one (Nat.dvd_of_mem_divisors hk) he)
  · intro hd'
    exact absurd (Nat.mem_divisors_self d hd.ne') hd'

/-- A genus series begins with the genus zero number at `λ⁻²`, then genus one at `λ⁰`. -/
theorem coeff_genusSeries_low (N : ℕ → ℚ) :
    (genusSeries N).coeff (-2) = N 0 ∧ (genusSeries N).coeff (-1) = 0 ∧
      (genusSeries N).coeff 0 = N 1 := by
  refine ⟨?_, coeff_genusSeries_of_ne N fun g => by omega, ?_⟩
  · simpa using coeff_genusSeries N 0
  · simpa using coeff_genusSeries N 1

/-- Free energies in any ring of coefficients: that of genus `g` stands at `λ ^ (2g - 2)`, and odd
powers of `λ` do not occur. -/
theorem coeff_freeEnergy {R : Type*} [Semiring R] (F : ℕ → R) (g : ℕ) :
    (genusSeries F).coeff (2 * (g : ℤ) - 2) = F g ∧
      (genusSeries F).coeff (2 * (g : ℤ) - 1) = 0 := by
  constructor
  · rw [genusSeries, HahnSeries.coeff_single_mul, one_mul,
      show 2 * (g : ℤ) - 2 - -2 = ((2 * g : ℕ) : ℤ) by push_cast; ring,
      HahnSeries.ofPowerSeries_apply_coeff]
    simp
  · rw [genusSeries, HahnSeries.coeff_single_mul, one_mul,
      show 2 * (g : ℤ) - 1 - -2 = ((2 * g + 1 : ℕ) : ℤ) by push_cast; ring,
      HahnSeries.ofPowerSeries_apply_coeff]
    simp

/-- For one curve class and its multiples, with `F g = ∑ d, N g d * Q ^ d`, the coefficient of
`Q ^ d` in the free energy is the series of the numbers of degree `d`. -/
theorem coeff_coeff_freeEnergy (N : ℕ → ℕ → ℚ) (d : ℕ) (m : ℤ) :
    PowerSeries.coeff d ((genusSeries fun g => PowerSeries.mk (N g)).coeff m) =
      (genusSeries fun g => N g d).coeff m := by
  simp only [genusSeries, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split
  · rfl
  · rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split <;> simp

/-- The zero numbers are not those of a rigid rational curve. -/
theorem not_isGopakumarVafaFamily_zero : ¬ IsGopakumarVafaFamily 0 (single 0) := fun h => by
  simpa using apply_zero_of_single_zero h one_pos

/-- The genus series of the Gromov–Witten invariants of the resolved conifold in degree `d` is
`d⁻¹ (2 sin (dλ / 2))⁻²`.  The hypothesis, that the Hodge integrals are the numbers of the
recursions, is proved in `Canon.Lemmas.GromovWitten.Proofs.HodgeValues`. -/
theorem genusSeries_resolvedConifold (H : ∀ g, HasHodgeNumbers g) {N : ℕ → ℕ → ℚ}
    (hN : ∀ g d : ℕ, 0 < d → resolvedConifold.gwInvariant g (conifoldClass d) =
      algebraMap ℚ EquivariantField (N g d)) {d : ℕ} (hd : 0 < d) :
    (genusSeries fun g => N g d) = HahnSeries.C ((d : ℚ)⁻¹) * twoSinHalf d ^ (-2 : ℤ) := by
  have h : ∀ g, N g d = GopakumarVafa.conifoldNumber g d := fun g =>
    (algebraMap ℚ EquivariantField).injective
      ((hN g d hd).symm.trans (GopakumarVafa.gwInvariant_conifoldClass (H g) hd))
  rw [funext h, GopakumarVafa.genusSeries_conifoldNumber hd.ne']

/-- The free energy of the resolved conifold, leaving constant maps aside, begins with
`λ⁻² * ∑ d, Q ^ d / d ^ 3 + ∑ d, Q ^ d / (12 d)`. -/
theorem freeEnergy_resolvedConifold {N : ℕ → ℕ → ℚ}
    (hN : ∀ g d : ℕ, 0 < d → resolvedConifold.gwInvariant g (conifoldClass d) =
      algebraMap ℚ EquivariantField (N g d)) (h0 : ∀ g, N g 0 = 0) :
    (genusSeries fun g => PowerSeries.mk (N g)).coeff (-2) =
        PowerSeries.mk (fun d => 1 / (d : ℚ) ^ 3) ∧
      (genusSeries fun g => PowerSeries.mk (N g)).coeff 0 =
        PowerSeries.mk fun d => 1 / (12 * (d : ℚ)) := by
  have h : ∀ g d, g ≤ 1 → 0 < d → N g d = GopakumarVafa.conifoldNumber g d := fun g d hg hd =>
    (algebraMap ℚ EquivariantField).injective ((hN g d hd).symm.trans
      (GopakumarVafa.gwInvariant_conifoldClass (hasHodgeNumbers_one.mono hg) hd))
  have hs := fun {d : ℕ} (hd : 0 < d) => GopakumarVafa.genusSeries_conifoldNumber hd.ne'
  constructor <;> ext d <;> rw [coeff_coeff_freeEnergy, PowerSeries.coeff_mk] <;>
    rcases d.eq_zero_or_pos with rfl | hd
  · simpa [h0] using (coeff_genusSeries_low fun g => N g 0).1
  · rw [(coeff_genusSeries_low _).1, h 0 d zero_le_one hd, ← (coeff_genusSeries_low fun g =>
      GopakumarVafa.conifoldNumber g d).1, hs hd, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      coeff_twoSinHalf_zpow_self hd.ne', smul_eq_mul]
    norm_num [zpow_neg]
    ring
  · simpa [h0] using (coeff_genusSeries_low fun g => N g 0).2.2
  · rw [(coeff_genusSeries_low _).2.2, h 1 d le_rfl hd, ← (coeff_genusSeries_low fun g =>
      GopakumarVafa.conifoldNumber g d).2.2, hs hd, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, coeff_zero_twoSinHalf_inv_sq hd.ne', smul_eq_mul]
    ring

/-- Connected curves give nothing below `λ⁻²`, but two disjoint rational curves of degree one give
`N₀² / 2` at `λ⁻⁴`, so the exponential of the free energy is not a genus series. -/
theorem coeff_neg_four_disconnected (N : ℕ → ℕ → ℚ) :
    (genusSeries fun g => N g 2).coeff (-4) = 0 ∧
      (exponentialCoeff N 2).coeff (-4) = N 0 1 ^ 2 / 2 := by
  have h0 : (genusSeries fun g => N g 2).coeff (-4) = 0 :=
    coeff_genusSeries_of_ne _ fun g => by omega
  refine ⟨h0, ?_⟩
  have hlen : ∀ l : List ℕ, (0 : ℕ) ∉ l → l.length ≤ l.sum := fun l h =>
    l.length_le_sum_of_one_le fun a ha => Nat.one_le_iff_ne_zero.2 fun h' => h (h' ▸ ha)
  have h2 : {l : List ℕ | (0 : ℕ) ∉ l ∧ l.sum = 2} = ({[2], [1, 1]} : Finset (List ℕ)) := by
    ext l
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨h, hs⟩ => ?_, fun h => by rcases h with rfl | rfl <;> simp⟩
    have := hlen l h
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp_all
    omega
  rw [exponentialCoeff, h2, finsum_mem_coe_finset, Finset.sum_pair (by decide)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.length_cons,
    List.length_nil, mul_one, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_add,
    HahnSeries.coeff_smul, smul_eq_mul, h0]
  have e : (genusSeries fun g => N g 1) = HahnSeries.single (-2) 1 *
      HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk fun m => if Even m then N (m / 2) 1 else 0) :=
    rfl
  rw [e, mul_mul_mul_comm, HahnSeries.single_mul_single, ← map_mul, HahnSeries.coeff_single_mul,
    show (-4 : ℤ) - (-2 + -2) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff]
  simp [PowerSeries.coeff_mul]
  ring

/-- In every degree only finitely many genera meet a given power of `λ`. -/
theorem finite_support_multipleCoverTerm (n : ℕ → ℕ → ℚ) (d : ℕ) (m : ℤ) :
    (Function.support fun h => (multipleCoverTerm n d h).coeff m).Finite := by
  refine (Set.finite_le_nat (m + 2).toNat).subset fun h hh => ?_
  simp only [Function.mem_support, coeff_multipleCoverTerm] at hh
  by_contra hlt
  refine hh (sum_eq_zero fun k hk => ?_)
  simp only [Set.mem_setOf_eq, not_le] at hlt
  rw [coeff_twoSinHalf_zpow_of_lt (Nat.pos_of_mem_divisors hk).ne' (by omega), mul_zero]

/-- The sine is odd: there are no even powers of `λ`. -/
theorem coeff_twoSinHalf_of_even (k i : ℕ) (hi : Even i) : (twoSinHalf k).coeff i = 0 := by
  rw [twoSinHalf, HahnSeries.ofPowerSeries_apply_coeff]
  simp [PowerSeries.sin, hi]

/-- Every family of numbers has invariants, unique in positive degree. -/
theorem exists_unique_invariants (N : ℕ → ℕ → ℚ) :
    ∃ n, IsGopakumarVafaFamily N n ∧
      ∀ n', IsGopakumarVafaFamily N n' → ∀ g d, 0 < d → n' g d = n g d :=
  ⟨_, isGopakumarVafaFamily_solution N,
    fun _ h g d hd => h.eq (isGopakumarVafaFamily_solution N) g d hd⟩

end GromovWitten.GopakumarVafaSanity

end
