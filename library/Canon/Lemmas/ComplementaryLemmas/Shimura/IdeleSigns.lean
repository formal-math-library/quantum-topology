/-
The finite idèles of the rational numbers have a quadratic character that is trivial on the
rational numbers.
-/
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.ZMod.Basic

/-!
# A quadratic character of the finite idèles of `ℚ`

Every finite idèle of `ℚ` is a rational number times an idèle of units. The idèles whose unit part
is `±1` modulo `5` form a subgroup that contains all rational numbers and all squares, and it is not
everything. So the quotient of the finite idèles by the rational numbers and the squares is not
trivial.

* `ComplementaryLemmas.IdeleSigns.exists_valued_mul_eq_one`: the class number of `ℚ` is one.
* `ComplementaryLemmas.IdeleSigns.signs`: the subgroup.
* `ComplementaryLemmas.IdeleSigns.rational_mem_signs`, `mul_self_mem_signs`, `mem_signs_of_valued`: what it
  contains.
* `ComplementaryLemmas.IdeleSigns.twoAtFive_notMem_signs`: the idèle `2` at the place `5`, and `1`
  elsewhere, is not in it.
-/

open IsDedekindDomain HeightOneSpectrum
open scoped FiniteAdeleRing

noncomputable section

namespace ComplementaryLemmas.IdeleSigns

/-- The valuation of a rational number in the completion at `v`. -/
theorem valued_algebraMap (v : HeightOneSpectrum ℤ) (r : ℚ) :
    Valued.v (algebraMap ℚ (v.adicCompletion ℚ) r) = v.valuation ℚ r :=
  valuedAdicCompletion_eq_valuation' v r

/-- The maximal ideal of the completion at `v` is open. -/
theorem isOpen_valued_lt_one (v : HeightOneSpectrum ℤ) :
    IsOpen {y : v.adicCompletion ℚ | Valued.v y < 1} := by
  have h := Valued.isOpen_ball (v.adicCompletion ℚ) 1
  simpa only [Valuation.restrict_lt_one_iff] using h

/-- The finite adèles that are integral at every place form an open set. -/
theorem isOpen_integral : IsOpen {a : 𝔸ᶠ[ℤ, ℚ] | ∀ v : HeightOneSpectrum ℤ, Valued.v (a v) ≤ 1} :=
  RestrictedProduct.isOpen_forall_mem (R := fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
    (A := fun v => (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)))
    fun _ => Valued.isOpen_valuationSubring _

/-- The component of a finite adèle at `v` is continuous. -/
theorem continuous_component (v : HeightOneSpectrum ℤ) : Continuous fun a : 𝔸ᶠ[ℤ, ℚ] => a v :=
  RestrictedProduct.continuous_eval (R := fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
    (A := fun v => (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))) v

/-- An integral element of the completion at `v` is an integer modulo the maximal ideal. -/
theorem exists_int_sub_lt (v : HeightOneSpectrum ℤ) {x : v.adicCompletion ℚ}
    (hx : Valued.v x ≤ 1) : ∃ a : ℤ, Valued.v (x - a) < 1 := by
  have hopen : IsOpen {y : v.adicCompletion ℚ | Valued.v (x - y) < 1} :=
    (isOpen_valued_lt_one v).preimage (continuous_const.sub continuous_id)
  obtain ⟨k, hk⟩ := (denseRange_algebraMap (K := ℚ) (v := v)).exists_mem_open hopen
    ⟨x, by simp⟩
  have hk1 : v.valuation ℚ k ≤ 1 := by
    rw [← valued_algebraMap, show algebraMap ℚ (v.adicCompletion ℚ) k =
      x - (x - algebraMap ℚ (v.adicCompletion ℚ) k) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hx hk.le)
  obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer v hk1 1
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap ℚ (v.adicCompletion ℚ) ((a : ℚ) - k)) < 1 := by
    rw [valued_algebraMap]
    exact ha
  rw [show x - (a : v.adicCompletion ℚ) = (x - algebraMap ℚ (v.adicCompletion ℚ) k) -
    algebraMap ℚ (v.adicCompletion ℚ) ((a : ℚ) - k) by rw [map_sub, map_intCast]; ring]
  exact (Valuation.map_sub _ _ _).trans_lt (max_lt hk ha')

/-- A prime of `ℤ` has a generator, which is a unit at every other prime. -/
theorem exists_uniformiser (v : HeightOneSpectrum ℤ) :
    ∃ π : ℚˣ, v.valuation ℚ (π : ℚ) = WithZero.exp (-1 : ℤ) ∧
      ∀ w ≠ v, w.valuation ℚ (π : ℚ) = 1 := by
  obtain ⟨n, hn⟩ := (IsPrincipalIdealRing.principal v.asIdeal).principal
  have hspan : v.asIdeal = Ideal.span {n} := hn
  have h0 : n ≠ 0 := fun h => v.ne_bot (by rw [hspan, h, Ideal.span_singleton_eq_bot])
  refine ⟨Units.mk0 (algebraMap ℤ ℚ n) (by simpa using h0), ?_, fun w hw => ?_⟩
  · rw [Units.val_mk0, valuation_of_algebraMap, v.intValuation_singleton h0 hspan]
  · rw [Units.val_mk0, valuation_eq_one_iff_notMem]
    exact fun hm => hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top
      (by rwa [hspan, Ideal.span_singleton_le_iff_mem])).symm)

/-- The class number of `ℚ` is one: a finite idèle becomes a unit at every place after
multiplication by a rational number. -/
theorem exists_valued_mul_eq_one (u : 𝔸ᶠ[ℤ, ℚ]ˣ) : ∃ q : ℚˣ, ∀ v : HeightOneSpectrum ℤ,
    Valued.v (algebraMap ℚ (v.adicCompletion ℚ) q * (u : 𝔸ᶠ[ℤ, ℚ]) v) = 1 := by
  classical
  choose π hπ hπ' using exists_uniformiser
  obtain ⟨h0, hfin⟩ := FiniteAdeleRing.isUnit_iff.1 u.isUnit
  let n : HeightOneSpectrum ℤ → ℤ := fun v => WithZero.log (Valued.v ((u : 𝔸ᶠ[ℤ, ℚ]) v))
  have hn : {v | ¬ Valued.v ((u : 𝔸ᶠ[ℤ, ℚ]) v) = 1}.Finite := Filter.eventually_cofinite.1 hfin
  refine ⟨∏ v ∈ hn.toFinset, π v ^ n v, fun w => ?_⟩
  have hw : w.valuation ℚ ((∏ v ∈ hn.toFinset, π v ^ n v : ℚˣ) : ℚ) = WithZero.exp (-n w) := by
    rw [Units.coe_prod, map_prod, Finset.prod_eq_single w]
    · rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hπ, ← WithZero.exp_zsmul]
      simp
    · intro v _ hv
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hπ' v w hv.symm, one_zpow]
    · intro hw
      have h1 : Valued.v ((u : 𝔸ᶠ[ℤ, ℚ]) w) = 1 := by simpa using hw
      simp [n, h1]
  have hu := (Valuation.ne_zero_iff Valued.v).2 (h0 w)
  rw [map_mul, valued_algebraMap, hw, WithZero.exp_neg, WithZero.exp_log hu, inv_mul_cancel₀ hu]

/-- The place `5` of `ℚ`. -/
def placeFive : HeightOneSpectrum ℤ :=
  ⟨Ideal.span {5}, (Ideal.span_singleton_prime (by norm_num)).2
    (Nat.prime_iff_prime_int.1 Nat.prime_five), by
      rw [Ne, Ideal.span_singleton_eq_bot]; norm_num⟩

/-- An integer is in the maximal ideal at the place `5` when it is divisible by `5`. -/
theorem valued_intCast_lt_one_iff (m : ℤ) :
    Valued.v (m : placeFive.adicCompletion ℚ) < 1 ↔ (5 : ℤ) ∣ m := by
  rw [show (m : placeFive.adicCompletion ℚ) = algebraMap ℚ (placeFive.adicCompletion ℚ)
    (algebraMap ℤ ℚ m) by simp, valued_algebraMap, valuation_of_algebraMap,
    intValuation_lt_one_iff_mem]
  exact Ideal.mem_span_singleton

/-- The fourth power of a unit is `1` modulo `5`. -/
theorem valued_pow_four_sub_one_lt {x : placeFive.adicCompletion ℚ} (hx : Valued.v x = 1) :
    Valued.v (x ^ 4 - 1) < 1 := by
  obtain ⟨a, ha⟩ := exists_int_sub_lt placeFive hx.le
  have h1 : ¬ (5 : ℤ) ∣ a := fun h => by
    refine (ne_of_lt ?_) hx
    rw [show x = (x - a) + a by ring]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt ha ((valued_intCast_lt_one_iff a).2 h))
  have h2 : (5 : ℤ) ∣ a ^ 4 - 1 := by
    have h (m : ℤ) : (5 : ℤ) ∣ m ↔ (m : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m 5).symm
    rw [h] at h1 ⊢
    rw [Int.cast_sub, Int.cast_pow, Int.cast_one]
    exact (show ∀ z : ZMod 5, z ≠ 0 → z ^ 4 - 1 = 0 by decide) _ h1
  have hax : Valued.v (a : placeFive.adicCompletion ℚ) ≤ 1 := by
    rw [show (a : placeFive.adicCompletion ℚ) = x - (x - a) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hx.le ha.le)
  have h3 : Valued.v ((x - a) * (x ^ 3 + x ^ 2 * a + x * a ^ 2 + a ^ 3)) < 1 := by
    have hO : x ^ 3 + x ^ 2 * a + x * a ^ 2 + a ^ 3 ∈ placeFive.adicCompletionIntegers ℚ := by
      have h1 : x ∈ placeFive.adicCompletionIntegers ℚ := hx.le
      have h2 : (a : placeFive.adicCompletion ℚ) ∈ placeFive.adicCompletionIntegers ℚ := hax
      exact add_mem (add_mem (add_mem (pow_mem h1 3) (mul_mem (pow_mem h1 2) h2))
        (mul_mem h1 (pow_mem h2 2))) (pow_mem h2 3)
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le ha hO
  rw [show x ^ 4 - 1 = (x - a) * (x ^ 3 + x ^ 2 * a + x * a ^ 2 + a ^ 3) +
    ((a ^ 4 - 1 : ℤ) : placeFive.adicCompletion ℚ) by push_cast; ring]
  exact (Valuation.map_add _ _ _).trans_lt (max_lt h3 ((valued_intCast_lt_one_iff _).2 h2))

/-- The idèles whose unit part is `±1` modulo `5`: those `u` for which some rational multiple `q u`
is a unit at every place, with square `1` modulo `5`. -/
def signs : Subgroup 𝔸ᶠ[ℤ, ℚ]ˣ where
  carrier := {u | ∃ q : ℚˣ, (∀ v : HeightOneSpectrum ℤ,
    Valued.v (algebraMap ℚ (v.adicCompletion ℚ) q * (u : 𝔸ᶠ[ℤ, ℚ]) v) = 1) ∧
      Valued.v ((algebraMap ℚ (placeFive.adicCompletion ℚ) q *
        (u : 𝔸ᶠ[ℤ, ℚ]) placeFive) ^ 2 - 1) < 1}
  one_mem' := by
    have h : ∀ v : HeightOneSpectrum ℤ,
        algebraMap ℚ (v.adicCompletion ℚ) (1 : ℚˣ) *
          ((1 : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) v = 1 := fun v => by
      rw [Units.val_one, map_one, one_mul]
      rfl
    exact ⟨1, fun v => by rw [h, map_one], by rw [h, one_pow, sub_self, map_zero]; exact one_pos⟩
  mul_mem' := by
    rintro u w ⟨q, hq, hq'⟩ ⟨r, hr, hr'⟩
    have h : ∀ v : HeightOneSpectrum ℤ,
        algebraMap ℚ (v.adicCompletion ℚ) (q * r : ℚˣ) * ((u * w : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) v =
          (algebraMap ℚ (v.adicCompletion ℚ) q * (u : 𝔸ᶠ[ℤ, ℚ]) v) *
            (algebraMap ℚ (v.adicCompletion ℚ) r * (w : 𝔸ᶠ[ℤ, ℚ]) v) := fun v => by
      rw [Units.val_mul, Units.val_mul, map_mul]
      exact mul_mul_mul_comm _ _ _ _
    refine ⟨q * r, fun v => by rw [h, map_mul, hq, hr, one_mul], ?_⟩
    rw [h, mul_pow]
    set x := algebraMap ℚ (placeFive.adicCompletion ℚ) q * (u : 𝔸ᶠ[ℤ, ℚ]) placeFive
    set y := algebraMap ℚ (placeFive.adicCompletion ℚ) r * (w : 𝔸ᶠ[ℤ, ℚ]) placeFive
    rw [show x ^ 2 * y ^ 2 - 1 = x ^ 2 * (y ^ 2 - 1) + (x ^ 2 - 1) by ring]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ hq')
    rw [map_mul, map_pow, hq, one_pow, one_mul]
    exact hr'
  inv_mem' := by
    rintro u ⟨q, hq, hq'⟩
    have h : ∀ v : HeightOneSpectrum ℤ,
        algebraMap ℚ (v.adicCompletion ℚ) (q⁻¹ : ℚˣ) * ((u⁻¹ : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) v *
          (algebraMap ℚ (v.adicCompletion ℚ) q * (u : 𝔸ᶠ[ℤ, ℚ]) v) = 1 := fun v => by
      rw [mul_mul_mul_comm, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one,
        one_mul]
      exact congrArg (fun z : 𝔸ᶠ[ℤ, ℚ] => z v) u.inv_mul
    have h1 : ∀ v : HeightOneSpectrum ℤ,
        Valued.v (algebraMap ℚ (v.adicCompletion ℚ) (q⁻¹ : ℚˣ) *
          ((u⁻¹ : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) v) = 1 :=
      fun v => by
        have hv := congrArg Valued.v (h v)
        rwa [map_mul, hq, mul_one, map_one] at hv
    refine ⟨q⁻¹, h1, ?_⟩
    have h5 := h placeFive
    set x := algebraMap ℚ (placeFive.adicCompletion ℚ) q * (u : 𝔸ᶠ[ℤ, ℚ]) placeFive
    set y := algebraMap ℚ (placeFive.adicCompletion ℚ) (q⁻¹ : ℚˣ) *
      ((u⁻¹ : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) placeFive
    rw [show y ^ 2 - 1 = -(y ^ 2 * (x ^ 2 - 1)) by linear_combination (y * x + 1) * h5,
      Valuation.map_neg, map_mul, map_pow, h1, one_pow, one_mul]
    exact hq'

/-- Rational numbers are in `signs`. -/
theorem rational_mem_signs (q : ℚˣ) : FiniteAdeleRing.unitEmbedding ℤ ℚ q ∈ signs := by
  have h : ∀ v : HeightOneSpectrum ℤ, algebraMap ℚ (v.adicCompletion ℚ) (q⁻¹ : ℚˣ) *
      ((FiniteAdeleRing.unitEmbedding ℤ ℚ q : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) v = 1 := fun v => by
    change _ * algebraMap ℚ (v.adicCompletion ℚ) q = 1
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  exact ⟨q⁻¹, fun v => by rw [h, map_one], by rw [h, one_pow, sub_self, map_zero]; exact one_pos⟩

/-- Squares are in `signs`. -/
theorem mul_self_mem_signs (u : 𝔸ᶠ[ℤ, ℚ]ˣ) : u * u ∈ signs := by
  obtain ⟨q, hq⟩ := exists_valued_mul_eq_one u
  have h : ∀ v : HeightOneSpectrum ℤ,
      algebraMap ℚ (v.adicCompletion ℚ) (q * q : ℚˣ) * ((u * u : 𝔸ᶠ[ℤ, ℚ]ˣ) : 𝔸ᶠ[ℤ, ℚ]) v =
        (algebraMap ℚ (v.adicCompletion ℚ) q * (u : 𝔸ᶠ[ℤ, ℚ]) v) ^ 2 := fun v => by
    rw [Units.val_mul, Units.val_mul, map_mul, pow_two]
    exact mul_mul_mul_comm _ _ _ _
  refine ⟨q * q, fun v => by rw [h, map_pow, hq, one_pow], ?_⟩
  rw [h, ← pow_mul]
  exact valued_pow_four_sub_one_lt (hq _)

/-- An idèle of units with square `1` modulo `5` is in `signs`. -/
theorem mem_signs_of_valued (u : 𝔸ᶠ[ℤ, ℚ]ˣ)
    (hu : ∀ v : HeightOneSpectrum ℤ, Valued.v ((u : 𝔸ᶠ[ℤ, ℚ]) v) = 1)
    (h5 : Valued.v (((u : 𝔸ᶠ[ℤ, ℚ]) placeFive) ^ 2 - 1) < 1) : u ∈ signs :=
  ⟨1, fun v => by simpa using hu v, by simpa using h5⟩

open scoped Classical in
/-- The idèle `2` at the place `5`, and `1` elsewhere. -/
def twoAtFive : 𝔸ᶠ[ℤ, ℚ] :=
  ⟨fun v => if v = placeFive then 2 else 1, Filter.Eventually.of_forall fun v => by
    show (if v = placeFive then (2 : v.adicCompletion ℚ) else 1) ∈ v.adicCompletionIntegers ℚ
    split_ifs
    · exact ofNat_mem _ 2
    · exact one_mem _⟩

/-- The number `2` is a unit at the place `5`. -/
theorem valued_two : Valued.v (2 : placeFive.adicCompletion ℚ) = 1 := by
  refine le_antisymm (ofNat_mem (placeFive.adicCompletionIntegers ℚ) 2) (not_lt.1 fun h => ?_)
  have := (valued_intCast_lt_one_iff 2).1 (by exact_mod_cast h)
  norm_num at this

/-- The idèle `2` at the place `5`, and `1` elsewhere, is a unit. -/
theorem isUnit_twoAtFive : IsUnit twoAtFive := by
  have h : ∀ v, Valued.v (twoAtFive v) = 1 := fun v => by
    by_cases hv : v = placeFive
    · subst hv
      exact (congrArg Valued.v (if_pos rfl)).trans valued_two
    · exact (congrArg Valued.v (if_neg hv)).trans (map_one _)
  exact FiniteAdeleRing.isUnit_iff.2
    ⟨fun v => (Valuation.ne_zero_iff Valued.v).1 (by rw [h]; exact one_ne_zero), .of_forall h⟩

/-- The idèle `2` at the place `5`, and `1` elsewhere, is not in `signs`. -/
theorem twoAtFive_notMem_signs : isUnit_twoAtFive.unit ∉ signs := by
  rintro ⟨q, hq, hq'⟩
  set u := isUnit_twoAtFive.unit
  have hu : (u : 𝔸ᶠ[ℤ, ℚ]) = twoAtFive := isUnit_twoAtFive.unit_spec
  have h5 : (u : 𝔸ᶠ[ℤ, ℚ]) placeFive = 2 := by rw [hu]; exact if_pos rfl
  have hval : ∀ v : HeightOneSpectrum ℤ, v.valuation ℚ (q : ℚ) = 1 := fun v => by
    have hv := hq v
    rw [map_mul, valued_algebraMap] at hv
    by_cases h : v = placeFive
    · subst h
      rwa [h5, valued_two, mul_one] at hv
    · rwa [show (u : 𝔸ᶠ[ℤ, ℚ]) v = 1 by rw [hu]; exact if_neg h, map_one, mul_one] at hv
  obtain ⟨m, hm⟩ := mem_integers_of_valuation_le_one ℚ (q : ℚ) fun v => (hval v).le
  obtain ⟨n, hn⟩ := mem_integers_of_valuation_le_one ℚ ((q⁻¹ : ℚˣ) : ℚ) fun v => by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hval, inv_one]
  have hmn : m * n = 1 := by
    have h1 : algebraMap ℤ ℚ (m * n) = 1 := by
      rw [map_mul, hm, hn, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact_mod_cast (by simpa using h1 : (m : ℚ) * n = 1)
  have hm2 : m ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hmn with rfl | rfl <;> norm_num
  have h3 : ((algebraMap ℚ (placeFive.adicCompletion ℚ) q * (u : 𝔸ᶠ[ℤ, ℚ]) placeFive) ^ 2 - 1) =
      ((3 : ℤ) : placeFive.adicCompletion ℚ) := by
    rw [h5, ← hm, show algebraMap ℚ (placeFive.adicCompletion ℚ) (algebraMap ℤ ℚ m) =
      (m : placeFive.adicCompletion ℚ) by simp, mul_pow, ← Int.cast_pow, hm2]
    norm_num
  rw [h3, valued_intCast_lt_one_iff] at hq'
  norm_num at hq'

end ComplementaryLemmas.IdeleSigns
