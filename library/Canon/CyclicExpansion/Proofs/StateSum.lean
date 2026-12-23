import Canon.CyclicExpansion.Proofs.CotProductSum

/-!
# Cyclic expansions of one-variable state sums

For an even number `h ≥ 2` of shifts `c` in a finite set `E` and an integer `B` let
`N(E, c, B) = ∑_{s < 2r} A ^ (2Bs) ∏_c 1/(A ^ (2(s+c)) - A ^ (-2(s+c)))`, the `s` with `r ∣ s + e`
for some `e ∈ E` left out.  These are the state sums to which Marché and Santharoubane's traces of
links without crossings in a surface times a circle reduce, the count `h` being minus the Euler
characteristic of the surface.  A family `X` with `X · N({0}, 0, 0) = N(E, c, B)` is cyclic up to a
Laurent polynomial in `A`.

## Main results

* `CyclicExpansion.exists_isCyclic_sub_of_stateSum`: the expansion.
-/

noncomputable section

namespace CyclicExpansion

open Finset Polynomial Filter Closure

variable {R : Type*} [CommRing R]

/-- The factor `1/(A ^ (2x) - A ^ (-2x))`, zero where that difference is not invertible. -/
def stateFactor (A : Rˣ) (x : ℤ) : R :=
  Ring.inverse (((A ^ (2 * x) : Rˣ) : R) - ((A ^ (-(2 * x)) : Rˣ) : R))

open scoped Classical in
/-- The state sum `N(E, c, B)` over a period `2r`. -/
def stateSum (A : Rˣ) (r : ℕ) (E : Finset ℤ) (cs : Multiset ℤ) (B : ℤ) : R :=
  ∑ s ∈ (range (2 * r)).filter (fun s : ℕ => ∀ e ∈ E, ¬(r : ℤ) ∣ (s : ℤ) + e),
    ((A ^ (2 * B * (s : ℤ)) : Rˣ) : R) * (cs.map fun c => stateFactor A ((s : ℤ) + c)).prod

/-- `Y ^ x = A ^ (4x)`. -/
theorem fourthUnit_zpow (r : ℕ) (x : ℤ) : fourthUnit r ^ x = rootUnit (2 * r) ^ (4 * x) := by
  rw [fourthUnit, ← zpow_natCast, ← zpow_mul, Nat.cast_ofNat]

/-- The factor is `A ^ (2x) (cot x - 1/2)`. -/
theorem stateFactor_eq {r : ℕ} (hr : r ≠ 0) {x : ℤ} (h : ¬(r : ℤ) ∣ x) :
    stateFactor (rootUnit (2 * r)) x = ((rootUnit (2 * r) ^ (2 * x) : _ˣ) : LevelRing r) *
      (cotTerm r x - algebraMap ℝ (LevelRing r) (1 / 2)) := by
  rw [cotTerm_eq_half_add hr h, add_sub_cancel_left, stateFactor]
  have e : ((rootUnit (2 * r) ^ (2 * x) : _ˣ) : LevelRing r) -
      ((rootUnit (2 * r) ^ (-(2 * x)) : _ˣ) : LevelRing r) =
      ((rootUnit (2 * r) ^ (-(2 * x)) : _ˣ) : LevelRing r) *
        (((fourthUnit r ^ x : _ˣ) : LevelRing r) - 1) := by
    rw [mul_sub, mul_one, ← Units.val_mul, fourthUnit_zpow, ← zpow_add,
      show -(2 * x) + 4 * x = 2 * x by ring]
  rw [e]
  refine ((rootUnit (2 * r) ^ (-(2 * x))).isUnit.mul
    (isUnit_fourthUnit_zpow_sub_one hr h)).mul_left_cancel ?_
  rw [Ring.mul_inverse_cancel _ ((rootUnit (2 * r) ^ (-(2 * x))).isUnit.mul
    (isUnit_fourthUnit_zpow_sub_one hr h))]
  have h1 := congrArg Units.val (zpow_add (rootUnit (2 * r)) (-(2 * x)) (2 * x))
  rw [neg_add_cancel, zpow_zero, Units.val_one, Units.val_mul] at h1
  linear_combination h1 -
    ((rootUnit (2 * r) ^ (-(2 * x)) : _ˣ) : LevelRing r) * ((rootUnit (2 * r) ^ (2 *
      x) : _ˣ) : LevelRing r) *
      Ring.mul_inverse_cancel _ (isUnit_fourthUnit_zpow_sub_one hr h)

/-- The factor vanishes at the poles. -/
theorem stateFactor_of_dvd {r : ℕ} (hr : r ≠ 0) {x : ℤ} (h : (r : ℤ) ∣ x) :
    stateFactor (rootUnit (2 * r)) x = 0 := by
  have := nontrivial_adjoinRoot_cyclotomic hr
  have e := fourthUnit_zpow_of_dvd hr h
  rw [fourthUnit_zpow, show 4 * x = 2 * x - -(2 * x) by ring, zpow_sub, mul_inv_eq_one] at e
  rw [stateFactor, e, sub_self, Ring.inverse_zero]

/-- `A ^ (2r) = -1`. -/
theorem rootUnit_zpow_two_mul_eq {r : ℕ} (hr : r ≠ 0) :
    rootUnit (2 * r) ^ (2 * (r : ℤ)) = -1 := by
  ext
  rw [show 2 * (r : ℤ) = ((2 * r : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    Units.val_pow_eq_pow_val]
  exact root_pow_eq_neg_one (2 * r) (by omega)

/-- The factor changes sign after `r` steps. -/
theorem stateFactor_add_self {r : ℕ} (hr : r ≠ 0) (x : ℤ) :
    stateFactor (rootUnit (2 * r)) ((r : ℤ) + x) = -stateFactor (rootUnit (2 * r)) x := by
  by_cases h : (r : ℤ) ∣ x
  · rw [stateFactor_of_dvd hr h, stateFactor_of_dvd hr (dvd_add (dvd_refl _) h), neg_zero]
  have h' : ¬(r : ℤ) ∣ (r : ℤ) + x := fun h' => h ((dvd_add_right (dvd_refl _)).1 h')
  rw [stateFactor_eq hr h, stateFactor_eq hr h',
    cotTerm_congr hr (x := x) (by simp), mul_add, zpow_add, rootUnit_zpow_two_mul_eq hr,
    neg_one_mul, Units.val_neg, neg_mul]

/-- A product of powers of one unit. -/
theorem prod_map_zpow {M : Type*} [CommGroup M] (u : M) (g : ℤ → ℤ) (cs : Multiset ℤ) :
    (cs.map fun c => u ^ g c).prod = u ^ (cs.map g).sum := by
  induction cs using Multiset.induction_on with
  | empty => simp
  | cons c cs ih => simp [ih, zpow_add]

open scoped Classical in
/-- For an odd `B` the two halves of the period cancel, for an even one they agree. -/
theorem stateSum_eq {r : ℕ} (hr : r ≠ 0) {E : Finset ℤ} {cs : Multiset ℤ}
    (hE : ∀ c ∈ cs, c ∈ E) (hcs : Even cs.card) {m : ℕ} (hm : cs.card = 2 * m) (D : ℤ) :
    stateSum (rootUnit (2 * r)) r E cs (2 * D + 1) = 0 ∧
      stateSum (rootUnit (2 * r)) r E cs (2 * D) =
      2 * (((rootUnit (2 * r) ^ (2 * cs.sum) : _ˣ) : LevelRing r) *
        ∑ s ∈ (range r).filter (fun s : ℕ => ∀ e ∈ E, ¬(r : ℤ) ∣ (s : ℤ) + e),
          ((fourthUnit r ^ ((D + m) * (s : ℤ)) : _ˣ) : LevelRing r) *
            (cs.map fun c => cotTerm r ((s : ℤ) + c) -
              algebraMap ℝ (LevelRing r) (1 / 2)).prod) := by
  have hper : ∀ s : ℕ, (∀ e ∈ E, ¬(r : ℤ) ∣ ((r + s : ℕ) : ℤ) + e) ↔
      ∀ e ∈ E, ¬(r : ℤ) ∣ (s : ℤ) + e := fun s => by
    simp only [Nat.cast_add, add_assoc, dvd_add_right (dvd_refl (r : ℤ))]
  have hhalf : ∀ B : ℤ, stateSum (rootUnit (2 * r)) r E cs B =
      (1 + (((-1 : (LevelRing r)ˣ) ^ B : _ˣ) : LevelRing r)) *
        ∑ s ∈ (range r).filter (fun s : ℕ => ∀ e ∈ E, ¬(r : ℤ) ∣ (s : ℤ) + e),
          ((rootUnit (2 * r) ^ (2 * B * (s : ℤ)) : _ˣ) : LevelRing r) *
            (cs.map fun c => stateFactor (rootUnit (2 * r)) ((s : ℤ) + c)).prod := fun B => by
    rw [stateSum, sum_filter, show range (2 * r) = range (r + r) by rw [two_mul], sum_range_add,
      sum_filter, one_add_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    simp only [hper s]
    split_ifs
    · rw [← mul_assoc (((-1 : (LevelRing r)ˣ) ^ B : _ˣ) : LevelRing r), ← Units.val_mul,
        ← rootUnit_zpow_two_mul_eq hr, ← zpow_mul, ← zpow_add,
        show 2 * (r : ℤ) * B + 2 * B * (s : ℤ) = 2 * B * ((r + s : ℕ) : ℤ) by push_cast; ring]
      congr 1
      simp only [Nat.cast_add, add_assoc, stateFactor_add_self hr]
      rw [show (cs.map fun x => -stateFactor (rootUnit (2 * r)) ((s : ℤ) + x)) =
          (cs.map fun x => stateFactor (rootUnit (2 * r)) ((s : ℤ) + x)).map Neg.neg from
          (Multiset.map_map Neg.neg _ cs).symm,
        Multiset.prod_map_neg, Multiset.card_map, hcs.neg_one_pow, one_mul]
    · rw [mul_zero]
  refine ⟨?_, ?_⟩
  · rw [hhalf, Odd.neg_one_zpow ⟨D, rfl⟩, Units.val_neg, Units.val_one, add_neg_cancel, zero_mul]
  rw [hhalf, (even_two_mul D).neg_one_zpow, Units.val_one, one_add_one_eq_two]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hs' := (mem_filter.1 hs).2
  rw [Multiset.map_congr rfl fun c hc => stateFactor_eq hr (hs' c (hE c hc)),
    Multiset.prod_map_mul]
  rw [show (cs.map fun c => ((rootUnit (2 * r) ^ (2 * ((s : ℤ) + c)) : _ˣ) : LevelRing r)).prod =
    (((cs.map fun c => rootUnit (2 * r) ^ (2 * ((s : ℤ) + c))).prod : _ˣ) : LevelRing r) from by
      rw [← Units.coeHom_apply, map_multiset_prod, Multiset.map_map]; rfl,
    prod_map_zpow (rootUnit (2 * r)), fourthUnit_zpow]
  rw [← mul_assoc (((rootUnit (2 * r) ^ (2 * (2 * D) * (s : ℤ))) : _ˣ) : LevelRing r),
    ← mul_assoc (((rootUnit (2 * r) ^ (2 * cs.sum)) : _ˣ) : LevelRing r), ← Units.val_mul,
    ← Units.val_mul, ← zpow_add, ← zpow_add]
  congr 3
  rw [Multiset.sum_map_mul_left, Multiset.sum_map_add, Multiset.map_const',
    Multiset.sum_replicate, Multiset.map_id', hm, nsmul_eq_mul]
  push_cast
  ring

/-- With all shifts zero the sum is a scalar. -/
theorem exists_stateSum_replicate_zero (m : ℕ) :
    ∀ᶠ r in atTop, ∃ τ : ℝ, stateSum (rootUnit (2 * r)) r {0} (Multiset.replicate (2 * m) 0) 0 =
      algebraMap ℝ (LevelRing r) τ := by
  refine (eventually_ge_atTop 1).mono fun r hr => ?_
  classical
  have hr0 : r ≠ 0 := by omega
  have h := (stateSum_eq hr0 (E := {0}) (cs := Multiset.replicate (2 * m) 0)
    (fun c hc => mem_singleton.2 (Multiset.eq_of_mem_replicate hc)) (by simp) (m := m)
    (by simp) 0).2
  rw [mul_zero, Multiset.sum_replicate, smul_zero, mul_zero, zpow_zero, Units.val_one,
    one_mul] at h
  have hpow : ∀ k, ∃ q : ℝ, ∑ s ∈ range r, cotTerm r (s : ℤ) ^ k = algebraMap ℝ (LevelRing r) q :=
    fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨r, by simp⟩
    · obtain ⟨_, _, -, -, hq⟩ := exists_sum_cotTerm_pow (k := k) hk
      obtain ⟨q, -, hq⟩ := hq r hr0
      exact ⟨q, hq⟩
  choose q hq using hpow
  set W := algebraMap ℝ (LevelRing r) (-1 / 4)
  refine ⟨2 * ((∑ j ∈ range (m + 1), q (2 * j) * (-1 / 4) ^ (m - j) * (m.choose j : ℝ)) -
    (-1 / 4) ^ m), ?_⟩
  rw [h, map_mul, map_sub, map_sum, map_pow, map_ofNat]
  congr 1
  have hsq : ∀ s ∈ (range r).filter (fun s : ℕ =>
      ∀ e ∈ ({0} : Finset ℤ), ¬(r : ℤ) ∣ (s : ℤ) + e),
      ((fourthUnit r ^ ((0 + (m : ℤ)) * (s : ℤ)) : _ˣ) : LevelRing r) *
        ((Multiset.replicate (2 * m) (0 : ℤ)).map fun c =>
          cotTerm r ((s : ℤ) + c) - algebraMap ℝ (LevelRing r) (1 / 2)).prod =
        (cotTerm r (s : ℤ) ^ 2 + W) ^ m := fun s hs => by
    have hd : ¬(r : ℤ) ∣ (s : ℤ) := by
      simpa using (mem_filter.1 hs).2 0 (mem_singleton_self 0)
    rw [Multiset.map_replicate, Multiset.prod_replicate, zero_add, add_zero, mul_comm (m : ℤ),
      zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul, ← mul_pow]
    congr 1
    have e := two_mul_sub_one_mul_cotTerm hr0 hd
    have h2 : (2 : LevelRing r) * algebraMap ℝ (LevelRing r) (1 / 2) = 1 := by
      rw [← map_ofNat (algebraMap ℝ (LevelRing r)) 2, ← map_mul]
      norm_num
    have hW : W = -algebraMap ℝ (LevelRing r) (1 / 2) ^ 2 := by
      rw [← map_pow, ← map_neg]
      norm_num [W]
    rw [hW]
    linear_combination (algebraMap ℝ (LevelRing r) (1 / 2) *
        (cotTerm r (s : ℤ) - algebraMap ℝ (LevelRing r) (1 / 2))) * e -
      ((((fourthUnit r ^ (s : ℤ) : _ˣ) : LevelRing r) - 1) * cotTerm r (s : ℤ) *
        (cotTerm r (s : ℤ) - algebraMap ℝ (LevelRing r) (1 / 2))) * h2
  rw [sum_congr rfl hsq]
  have hset : (range r).filter (fun s : ℕ =>
      ∀ e ∈ ({0} : Finset ℤ), ¬(r : ℤ) ∣ (s : ℤ) + e) = Ico 1 r := by
    ext s
    simp only [mem_filter, mem_range, mem_singleton, mem_Ico, forall_eq]
    refine ⟨fun ⟨h1, h2⟩ => ⟨Nat.pos_of_ne_zero fun h3 => h2 (by simp [h3]), h1⟩,
      fun ⟨h1, h2⟩ => ⟨h2, fun hd => ?_⟩⟩
    rw [add_zero, Int.natCast_dvd_natCast] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  rw [hset, eq_sub_iff_add_eq, add_comm]
  have h0 : (cotTerm r ((0 : ℕ) : ℤ) ^ 2 + W) ^ m = W ^ m := by
    rw [Nat.cast_zero, cotTerm_of_dvd hr0 (dvd_zero _), zero_pow two_ne_zero, zero_add]
  rw [show algebraMap ℝ (LevelRing r) (-1 / 4) ^ m = W ^ m from rfl, ← h0,
    ← sum_eq_sum_Ico_succ_bot (f := fun s : ℕ => (cotTerm r (s : ℤ) ^ 2 + W) ^ m)
    hr, ← range_eq_Ico]
  simp only [add_pow, map_mul, map_pow, map_natCast, ← hq]
  rw [sum_comm]
  simp only [← pow_mul, ← sum_mul]
  rfl

/-- Replacing `cot - 1/2` by `cot` costs lower order. -/
theorem isOrder_sum_prod_sub_prodSum {E : Finset ℤ} (cs : Multiset ℤ) (hcs : ∀ c ∈ cs, c ∈ E)
    (n : ℤ) : IsOrder (fun r => (open scoped Classical in
      ∑ s ∈ (range r).filter (fun s : ℕ => ∀ e ∈ E, ¬(r : ℤ) ∣ (s : ℤ) + e),
        ((fourthUnit r ^ (n * (s : ℤ)) : _ˣ) : LevelRing r) *
          (cs.map fun c => cotTerm r ((s : ℤ) + c) - algebraMap ℝ (LevelRing r) (1 / 2)).prod) -
      prodSum E cs n r) (max (cs.card - 1) 1) := by
  classical
  suffices key : ∀ ds es : Multiset ℤ, (∀ c ∈ es, c ∈ E) → (∀ c ∈ ds, c ∈ E) → IsOrder (fun r =>
      (∑ s ∈ (range r).filter (fun s : ℕ => ∀ e ∈ E, ¬(r : ℤ) ∣ (s : ℤ) + e),
        ((fourthUnit r ^ (n * (s : ℤ)) : _ˣ) : LevelRing r) *
          (es.map fun c => cotTerm r ((s : ℤ) + c)).prod *
          (ds.map fun c => cotTerm r ((s : ℤ) + c) - algebraMap ℝ (LevelRing r) (1 / 2)).prod) -
      prodSum E (es + ds) n r) (max (es.card + ds.card - 1) 1) by
    simpa using key cs 0 (by simp) hcs
  intro ds
  induction ds using Multiset.induction_on with
  | empty =>
    intro es _ _
    exact ⟨0, Eventually.of_forall fun r => by simp [prodSum, coeffNorm_zero]⟩
  | cons d ds ih =>
    intro es hes hds
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hds
    have h1 := ih (d ::ₘ es) (by simpa using ⟨hds.1, hes⟩) hds.2
    have hle : max (es.card + ds.card - 1) 1 ≤ max (es.card + (d ::ₘ ds).card - 1) 1 ∧
        max (es + ds).card 1 ≤ max (es.card + (d ::ₘ ds).card - 1) 1 := by
      simp only [Multiset.card_add, Multiset.card_cons]
      omega
    have hmem : ∀ c ∈ es + ds, c ∈ E := fun c hc => (Multiset.mem_add.1 hc).elim (hes c) (hds.2 c)
    have h2 := ((ih es hes hds.2).mono hle.1).add ((isOrder_prodSum (es + ds) hmem n).mono hle.2)
    refine ((h1.mono (by simp)).sub (h2.const_mul (1 / 2))).congr
      (Eventually.of_forall fun r => ?_)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.cons_add, Multiset.add_cons,
      sub_add_cancel]
    rw [sub_right_comm, mul_sum, ← sum_sub_distrib]
    exact congrArg (fun S => S - _) (sum_congr rfl fun x _ => by ring)

/-- The sum to top order: a power of `A` times the sum without exponent. -/
theorem exists_isOrder_stateSum_sub {E : Finset ℤ} {a : ℤ} (cs : Multiset ℤ)
    (hE : ∀ c ∈ a ::ₘ cs, c ∈ E) {m : ℕ} (hm : (a ::ₘ cs).card = 2 * m) (D : ℤ) :
    ∃ e : ℤ, (a = 0 → (∀ c ∈ cs, c = 0) → D = 0 → e = 0) ∧
      IsOrder (fun r => stateSum (rootUnit (2 * r)) r E (a ::ₘ cs) (2 * D) -
        2 * (((rootUnit (2 * r) ^ e : _ˣ) : LevelRing r) * prodSum E (a ::ₘ cs) 0 r))
        ((a ::ₘ cs).card - 1) := by
  classical
  have hk : 1 ≤ cs.card := by simp at hm; omega
  refine ⟨2 * (a ::ₘ cs).sum + 4 * -(a * (D + m)), fun ha hc hD => ?_, ?_⟩
  · rw [Multiset.sum_cons, Multiset.sum_eq_zero hc, ha, hD]
    ring
  have h1 := (isOrder_sum_prod_sub_prodSum (a ::ₘ cs) hE (D + m)).mono
    (show max ((a ::ₘ cs).card - 1) 1 ≤ (a ::ₘ cs).card - 1 by simp; omega)
  have h2 := (isOrder_prodSum_sub (hE a (Multiset.mem_cons_self a cs)) cs
    (fun c hc => hE c (Multiset.mem_cons_of_mem hc)) hk (D + m)).mono
    (show cs.card ≤ (a ::ₘ cs).card - 1 by simp)
  have h3 : IsOrder (fun r => ((rootUnit (2 * r) ^ (2 * (a ::ₘ cs).sum) : _ˣ) : LevelRing r)) 0 :=
    ⟨1, (eventually_ge_atTop 1).mono fun r hr => by
      rw [pow_zero, mul_one]
      exact (coeffNorm_zpow _ (by omega) _).le⟩
  have h4 := ((isOrder_const 2).mul (h3.mul (h1.add h2))).mono
    (show 0 + (0 + ((a ::ₘ cs).card - 1)) ≤ (a ::ₘ cs).card - 1 by omega)
  refine h4.congr ((eventually_ge_atTop 1).mono fun r hr => ?_)
  rw [(stateSum_eq (by omega : r ≠ 0) hE (by rw [hm]; exact even_two_mul m) hm D).2, map_ofNat,
    zpow_add (rootUnit (2 * r)), ← fourthUnit_zpow, Units.val_mul]
  ring

/-- From a cyclic family to an expansion at the even levels. -/
theorem hasCyclicExpansion_of_isCyclic {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    (P : LaurentPolynomial ℤ)
    (h : IsCyclic fun r => toReal (2 * r) (x (2 * r)) -
      LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit (2 * r)) P) :
    HasCyclicExpansion x := by
  obtain ⟨β, f, C, hf, hC⟩ := h
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hC
  refine ⟨P, β, f, 2 * C, 2 * r₀, hf, fun p hp hev => ?_⟩
  obtain ⟨r, rfl⟩ := hev.two_dvd
  refine (hr₀ r (by omega)).trans (le_of_eq ?_)
  push_cast
  rw [mul_div_mul_left _ _ two_ne_zero]

/-- **Cyclic expansions of state sums.** If `X · N({0}, 0, 0) = N(E, c, B)` at all large levels,
for an even positive number of shifts in `E`, then `X` is a Laurent polynomial in `A` up to a
cyclic family. -/
theorem exists_isCyclic_sub_of_stateSum {E : Finset ℤ} {cs : Multiset ℤ} (hE : ∀ c ∈ cs, c ∈ E)
    (heven : Even cs.card) (hpos : 0 < cs.card) (B : ℤ) {X : (r : ℕ) → LevelRing r}
    (hX : ∀ᶠ r in atTop, X r * stateSum (rootUnit (2 * r)) r {0}
      (Multiset.replicate cs.card 0) 0 = stateSum (rootUnit (2 * r)) r E cs B) :
    ∃ P : LaurentPolynomial ℤ, IsCyclic fun r =>
      X r - LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit (2 * r)) P := by
  classical
  obtain ⟨m, hm⟩ := heven.two_dvd
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 hpos
  obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem ha
  set k := (a ::ₘ rest).card with hk
  have hk2 : 2 ≤ k := by omega
  obtain ⟨κ, C, hκ, -, hq⟩ := exists_sum_cotTerm_pow (k := k) (by omega)
  replace hκ := hκ heven
  -- the denominator is a scalar close to `2 κ r ^ k`
  have hrep : Multiset.replicate k (0 : ℤ) = 0 ::ₘ Multiset.replicate (k - 1) 0 := by
    rw [← Multiset.replicate_succ, show k - 1 + 1 = k by omega]
  obtain ⟨e₀, he₀, hlow₀⟩ := exists_isOrder_stateSum_sub (E := {0}) (a := (0 : ℤ))
    (Multiset.replicate (k - 1) 0)
    (fun c hc => mem_singleton.2 (Multiset.eq_of_mem_replicate (hrep ▸ hc)))
    (m := m) (by simp; omega) 0
  rw [he₀ rfl (fun c hc => Multiset.eq_of_mem_replicate hc) rfl] at hlow₀
  rw [mul_zero, ← hrep, Multiset.card_replicate] at hlow₀
  have hσ0 : IsOrder (fun r => stateSum (rootUnit (2 * r)) r {0} (Multiset.replicate k 0) 0 -
      algebraMap ℝ (LevelRing r) 2 * ∑ s ∈ range r, cotTerm r (s : ℤ) ^ k) (k - 1) := by
    refine hlow₀.congr ?_
    filter_upwards [prodSum_replicate (E := ({0} : Finset ℤ)) 0 k, eventually_ge_atTop 1]
      with r h hr
    rw [zpow_zero, Units.val_one, one_mul, h, sum_singleton, sub_self,
      cotTerm_of_dvd (by omega) (dvd_zero _), zero_pow (by omega), sub_zero, map_ofNat]
  obtain ⟨C₀, hC₀⟩ := hσ0
  have hτ : ∃ C', ∀ᶠ r in atTop, ∃ τ : ℝ,
      stateSum (rootUnit (2 * r)) r {0} (Multiset.replicate k 0) 0 =
      algebraMap ℝ (LevelRing r) τ ∧ |τ - 2 * κ * (r : ℝ) ^ k| ≤ C' * (r : ℝ) ^ (k - 1) ∧
        |κ| * (r : ℝ) ^ k ≤ |τ| := by
    refine ⟨C₀ + 2 * C, ?_⟩
    rw [hm]
    filter_upwards [exists_stateSum_replicate_zero m, hm ▸ hC₀,
      eventually_ge_atTop 1,
      eventually_ge_atTop ⌈(C₀ + 2 * C) / |κ|⌉₊] with r ⟨τ, hτ⟩ hC₀r hr hbig
    obtain ⟨q, hqb, hqe⟩ := hq r (by omega)
    rw [← hm] at hτ hC₀r ⊢
    rw [hqe, hτ, ← map_mul, ← map_sub, coeffNorm_algebraMap _ (by omega)] at hC₀r
    have hb : |τ - 2 * κ * (r : ℝ) ^ k| ≤ (C₀ + 2 * C) * (r : ℝ) ^ (k - 1) := by
      rw [show τ - 2 * κ * (r : ℝ) ^ k = (τ - 2 * q) + 2 * (q - κ * (r : ℝ) ^ k) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two]
      nlinarith
    refine ⟨τ, hτ, hb, ?_⟩
    have hκ' : 0 < |κ| := abs_pos.2 hκ
    have h1 : C₀ + 2 * C ≤ |κ| * r := by
      rw [mul_comm |κ|, ← div_le_iff₀ hκ']
      exact (Nat.le_ceil _).trans (by exact_mod_cast hbig)
    have h2 : (C₀ + 2 * C) * (r : ℝ) ^ (k - 1) ≤ |κ| * (r : ℝ) ^ k := by
      refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
      rw [mul_assoc, ← pow_succ', show k - 1 + 1 = k by omega]
    have h3 : |2 * κ * (r : ℝ) ^ k| ≤ |τ| + |τ - 2 * κ * (r : ℝ) ^ k| := by
      have := abs_sub_abs_le_abs_sub (2 * κ * (r : ℝ) ^ k) τ
      rw [abs_sub_comm _ τ] at this
      linarith
    rw [abs_mul, abs_mul, abs_two, abs_pow, Nat.abs_cast] at h3
    linarith
  obtain ⟨C', hτ⟩ := hτ
  rcases Int.even_or_odd' B with ⟨D, rfl | rfl⟩
  swap
  · -- the numerator is zero
    refine ⟨0, isCyclic_of_le ⟨0, ?_⟩⟩
    filter_upwards [hX, hτ, eventually_ge_atTop 1] with r hxr ⟨τ, hτe, _, hτb⟩ hr
    rw [(stateSum_eq (by omega : r ≠ 0) hE heven hm D).1, hτe, mul_comm (X r),
      ← Algebra.smul_def] at hxr
    have : τ ≠ 0 := fun h => by
      rw [h, abs_zero] at hτb
      have : (0 : ℝ) < |κ| * (r : ℝ) ^ k := by positivity
      linarith
    rw [(smul_eq_zero_iff_right this).1 hxr, map_zero, sub_zero, coeffNorm_zero, zero_div]
  obtain ⟨e, -, hlow⟩ := exists_isOrder_stateSum_sub (E := E) (a := a) rest hE (m := m) hm D
  -- the sum of cotangents over `κ r ^ k` is cyclic, up to `1` if there is one shift only
  obtain ⟨j, hmain⟩ : ∃ j : ℤ, IsCyclic fun r =>
      algebraMap ℝ (LevelRing r) (κ⁻¹ * ((r : ℝ) ^ k)⁻¹) *
      prodSum E (a ::ₘ rest) 0 r - (j : LevelRing r) := by
    by_cases hall : ∀ b, a ::ₘ rest ≠ Multiset.replicate k b
    · have hZ := isCyclic_prod_cotTerm_mul_prodSum (E := E) (a ::ₘ rest) hE (by omega) 0
        (by rwa [Multiset.card_zero, zero_add]) (Or.inr hall)
      refine ⟨0, (hZ.const_mul κ⁻¹).congr (Eventually.of_forall fun r => ?_)⟩
      simp only [Multiset.map_zero, Multiset.prod_zero, one_mul, Multiset.card_zero, zero_add,
        ← hk, Int.cast_zero, sub_zero, map_mul]
      ring
    simp only [not_forall, not_not] at hall
    obtain ⟨b, hb⟩ := hall
    have herr : IsCyclic fun r => algebraMap ℝ (LevelRing r) ((r : ℝ) ^ k)⁻¹ *
        (∑ s ∈ range r, cotTerm r (s : ℤ) ^ k - algebraMap ℝ (LevelRing r) (κ * (r : ℝ) ^ k)) := by
      have h : IsOrder (fun r => ∑ s ∈ range r, cotTerm r (s : ℤ) ^ k -
          algebraMap ℝ (LevelRing r) (κ * (r : ℝ) ^ k)) (k - 1) := by
        refine ⟨C, (eventually_ge_atTop 1).mono fun r hr => ?_⟩
        obtain ⟨q, hqb, hqe⟩ := hq r (by omega)
        beta_reduce
        rw [hqe, ← map_sub]
        exact (coeffNorm_algebraMap_le (by omega) _).trans hqb
      have h' := h.isCyclic
      rwa [show k - 1 + 1 = k by omega] at h'
    have hfin : ∀ c ∈ E, IsCyclic fun r => algebraMap ℝ (LevelRing r) ((r : ℝ) ^ k)⁻¹ *
        cotTerm r (b - c) ^ k := fun c _ => by
      refine (isCyclic_prod_cotTerm (Multiset.replicate k (b - c)) (by simp; omega)).congr
        (Eventually.of_forall fun r => ?_)
      simp
    refine ⟨1, ((herr.add (IsCyclic.sum E hfin).neg).const_mul κ⁻¹).congr ?_⟩
    filter_upwards [prodSum_replicate (E := E) b k, eventually_ge_atTop 1] with r hrep hr
    have hone : algebraMap ℝ (LevelRing r) κ⁻¹ * algebraMap ℝ (LevelRing r) ((r : ℝ) ^ k)⁻¹ *
        algebraMap ℝ (LevelRing r) (κ * (r : ℝ) ^ k) = 1 := by
      rw [← map_mul, ← map_mul, show κ⁻¹ * ((r : ℝ) ^ k)⁻¹ * (κ * (r : ℝ) ^ k) = 1 by
        field_simp, map_one]
    rw [show prodSum E (a ::ₘ rest) 0 r = prodSum E (Multiset.replicate k b) 0 r from
      congrArg (fun l => prodSum E l 0 r) hb, hrep, ← mul_sum, Int.cast_one]
    simp only [map_mul] at hone ⊢
    linear_combination -hone
  refine ⟨(j : LaurentPolynomial ℤ) * LaurentPolynomial.T e, ?_⟩
  obtain ⟨CN, hCN⟩ : IsOrder (fun r => stateSum (rootUnit (2 * r)) r E (a ::ₘ rest) (2 * D)) k := by
    have hS : IsOrder (prodSum E (a ::ₘ rest) 0) k :=
      (isOrder_prodSum _ hE 0).mono (by rw [← hk]; omega)
    have h3 : IsOrder (fun r => ((rootUnit (2 * r) ^ e : _ˣ) : LevelRing r)) 0 :=
      ⟨1, (eventually_ge_atTop 1).mono fun r hr => by
        rw [pow_zero, mul_one]
        exact (coeffNorm_zpow _ (by omega) _).le⟩
    refine ((hlow.mono (by omega)).add (((isOrder_const 2).mul (h3.mul hS)).mono
      (by omega : 0 + (0 + k) ≤ k))).congr (Eventually.of_forall fun r => ?_)
    rw [map_ofNat]
    ring
  refine (((hmain.zpow_mul e).add ((hlow.isCyclic).const_mul (2 * κ)⁻¹)).add
    (isCyclic_of_le (X := fun r => X r - algebraMap ℝ (LevelRing r) ((2 * κ)⁻¹ * ((r : ℝ) ^ k)⁻¹) *
      stateSum (rootUnit (2 * r)) r E (a ::ₘ rest) (2 * D))
      ⟨|C'| * |CN| / (|κ| * (2 * |κ|)), ?_⟩)).congr ?_
  · filter_upwards [hX, hτ, hCN, eventually_ge_atTop 1] with r hxr ⟨τ, hτe, hτd, hτb⟩ hCr hr
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    have hκ' : 0 < |κ| := abs_pos.2 hκ
    have hτ0 : τ ≠ 0 := fun h => by
      rw [h, abs_zero] at hτb
      have : (0 : ℝ) < |κ| * (r : ℝ) ^ k := by positivity
      linarith
    have hsolve : X r = algebraMap ℝ (LevelRing r) τ⁻¹ *
        stateSum (rootUnit (2 * r)) r E (a ::ₘ rest) (2 * D) := by
      rw [← hxr, hτe, mul_left_comm (algebraMap ℝ (LevelRing r) τ⁻¹), ← map_mul,
        inv_mul_cancel₀ hτ0, map_one, mul_one]
    rw [hsolve, ← sub_mul, ← map_sub, ← Algebra.smul_def, coeffNorm_smul]
    have hd : |τ⁻¹ - (2 * κ)⁻¹ * ((r : ℝ) ^ k)⁻¹| ≤
        |C'| * (r : ℝ) ^ (k - 1) / (|κ| * (r : ℝ) ^ k * (2 * |κ| * (r : ℝ) ^ k)) := by
      rw [← mul_inv, inv_sub_inv hτ0 (by positivity), abs_div, abs_sub_comm, abs_mul τ,
        abs_mul (2 * κ), abs_mul 2, abs_two, abs_pow, Nat.abs_cast]
      exact div_le_div₀ (by positivity)
        (hτd.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) (by positivity)
        (mul_le_mul_of_nonneg_right hτb (by positivity))
    refine (mul_le_mul hd
      (hCr.trans (mul_le_mul_of_nonneg_right (le_abs_self CN) (by positivity)))
      (coeffNorm_nonneg _ _) (by positivity)).trans (le_of_eq ?_)
    rw [show k = k - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel]
    field_simp
  · refine (eventually_ge_atTop 1).mono fun r hr => ?_
    simp only [← hk, show k - 1 + 1 = k by omega, map_mul, map_intCast, LaurentPolynomial.eval₂_T]
    have h2 : algebraMap ℝ (LevelRing r) (2 * κ)⁻¹ * 2 = algebraMap ℝ (LevelRing r) κ⁻¹ := by
      rw [← map_ofNat (algebraMap ℝ (LevelRing r)) 2, ← map_mul]
      congr 1
      field_simp
    linear_combination (-(algebraMap ℝ (LevelRing r) ((r : ℝ) ^ k)⁻¹ *
      ((rootUnit (2 * r) ^ e : _ˣ) : LevelRing r) * prodSum E (a ::ₘ rest) 0 r)) * h2

end CyclicExpansion
