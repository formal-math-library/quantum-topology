/-
Cotangents with different slopes or shifts are linearly independent modulo the constants.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Separation of cotangents

Let finitely many pairs `(m i, q i)` with `q i > 0` be given, those with equal `q` differing in
`m` by non-integers.  If for every integer `k` some combination of the functions
`x ↦ cot (π (m i k + q i x))` with coefficients independent of `k` is constant on a dense set,
the coefficients vanish.  After clearing the denominators the lowest positive frequency isolates
the pairs of least slope, with phases that are characters in `k`.

## Main results

* `Goldman.CompactErgodicity.eq_zero_of_sum_cot_eq_const`: the separation.
-/

open Finset AddMonoidAlgebra Complex

noncomputable section

namespace Goldman.CompactErgodicity

/-- Exponential sums with distinct real frequencies are zero only trivially. -/
theorem eq_zero_of_forall_expSum_eq_zero (p : AddMonoidAlgebra ℂ ℝ)
    (h : ∀ x : ℝ, p.coeff.sum (fun μ a => a * exp (μ * x * I)) = 0) : p = 0 := by
  have hli : LinearIndependent ℂ fun μ : ℝ => (fun x : ℝ => exp (μ * x * I)) := by
    let χ : ℝ → (Multiplicative ℝ →* ℂ) := fun μ =>
      { toFun := fun x => exp (μ * (Multiplicative.toAdd x : ℝ) * I)
        map_one' := by simp
        map_mul' := fun x y => by
          rw [← Complex.exp_add, toAdd_mul]
          push_cast
          ring_nf }
    have hinj : Function.Injective χ := fun μ ν hμν => by
      by_contra hne
      have h1 := DFunLike.congr_fun hμν (Multiplicative.ofAdd (Real.pi / (μ - ν)))
      simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at h1
      have h2 : exp ((μ - ν : ℝ) * (Real.pi / (μ - ν) : ℝ) * I) = 1 := by
        rw [ofReal_sub, sub_mul, sub_mul, Complex.exp_sub, h1, div_self (exp_ne_zero _)]
      rw [← ofReal_mul, mul_div_cancel₀ _ (sub_ne_zero.2 hne), exp_pi_mul_I] at h2
      norm_num at h2
    exact (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp χ hinj |>.map'
      ({ toFun := fun f x => f (Multiplicative.ofAdd x), map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : (Multiplicative ℝ → ℂ) →ₗ[ℂ] ℝ → ℂ)
      (LinearMap.ker_eq_bot.2 fun f g hfg => funext fun x => by
        simpa using congrFun hfg (Multiplicative.toAdd x))
  refine (linearIndependent_iff.1 hli p.coeff ?_) |> fun h' => AddMonoidAlgebra.coeff_injective h'
  funext x
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] using h x

/-- The low coefficients of a product of binomials `e_l X^(q_l) - 1`. -/
theorem prod_binomial_coeff {ι : Type*} (s : Finset ι) (e : ι → ℂ) (q : ι → ℝ) {q₀ : ℝ}
    (hq₀ : 0 < q₀) (hq : ∀ l ∈ s, q₀ ≤ q l) :
    (∀ μ < q₀, μ ≠ 0 → (∏ l ∈ s, (single (q l) (e l) - 1)).coeff μ = 0) ∧
      (∏ l ∈ s, (single (q l) (e l) - 1)).coeff 0 = (-1) ^ s.card ∧
      (∏ l ∈ s, (single (q l) (e l) - 1)).coeff q₀ =
        -(-1) ^ s.card * ∑ l ∈ s with q l = q₀, e l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun μ _ hμ => ?_, ?_, ?_⟩ <;> simp [AddMonoidAlgebra.one_def, hq₀.ne', *]
  | @insert a s ha ih =>
    obtain ⟨h1, h0, hq0⟩ := ih fun l hl => hq l (mem_insert_of_mem hl)
    have hqa := hq a (mem_insert_self a s)
    have hstep : ∀ μ, (∏ l ∈ insert a s, (single (q l) (e l) - 1)).coeff μ =
        e a * (∏ l ∈ s, (single (q l) (e l) - 1)).coeff (μ - q a) -
          (∏ l ∈ s, (single (q l) (e l) - 1)).coeff μ := fun μ => by
      rw [prod_insert ha, sub_mul, one_mul]
      simp [coeff_single_mul_apply, sub_eq_neg_add]
    refine ⟨fun μ hμ hμ0 => ?_, ?_, ?_⟩
    · rw [hstep, h1 μ hμ hμ0, h1 (μ - q a) (by linarith) (by intro hc; linarith)]
      simp
    · rw [hstep, h0, h1 (0 - q a) (by linarith) (by intro hc; linarith),
        card_insert_of_notMem ha]
      ring
    · rw [hstep, hq0, card_insert_of_notMem ha, filter_insert]
      rcases eq_or_lt_of_le hqa with hqa | hqa
      · rw [if_pos hqa.symm, sum_insert (by simp [ha]), ← hqa, sub_self, h0]
        ring
      · rw [if_neg hqa.ne', h1 (q₀ - q a) (by linarith) (by intro hc; linarith)]
        ring

/-- The lowest frequency of a combination of cotangents that is constant on a dense set. -/
theorem sum_exp_eq_zero_of_cot {ι : Type*} (s : Finset ι) (φ : ι → ℝ) (q : ι → ℝ) (g : ι → ℝ)
    {q₀ : ℝ} (hq₀ : 0 < q₀) (hq : ∀ i ∈ s, q₀ ≤ q i) (C : ℝ)
    (h : Dense {x : ℝ | ∑ i ∈ s, g i * Real.cot (φ i + q i * x) = C}) :
    ∑ i ∈ s with q i = q₀, (g i : ℂ) * exp (2 * φ i * I) = 0 := by
  classical
  -- clear the denominators
  let b : ι → AddMonoidAlgebra ℂ ℝ := fun i => single (q i) (exp (2 * φ i * I))
  let P : AddMonoidAlgebra ℂ ℝ :=
    ∑ i ∈ s, single 0 ((g i : ℂ) * I) * (b i + 1) * ∏ l ∈ s.erase i, (b l - 1) -
      single 0 (C : ℂ) * ∏ l ∈ s, (b l - 1)
  let ev : ℝ → (AddMonoidAlgebra ℂ ℝ →ₐ[ℂ] ℂ) := fun x => AddMonoidAlgebra.lift ℂ ℂ ℝ
    { toFun := fun μ => exp ((Multiplicative.toAdd μ : ℝ) * (2 * x : ℝ) * I)
      map_one' := by simp
      map_mul' := fun μ ν => by
        rw [← Complex.exp_add, toAdd_mul]
        push_cast
        ring_nf }
  have hev : ∀ x μ a, ev x (single μ a) = a * exp (μ * (2 * x : ℝ) * I) := fun x μ a => by
    simp [ev]
  have hb : ∀ i x, ev x (b i) = exp (2 * (φ i + q i * x : ℝ) * I) := fun i x => by
    rw [hev, ← Complex.exp_add]
    push_cast
    ring_nf
  have hzero : ∀ x, ev x P = 0 := by
    have hc : Continuous fun x => ev x P := by
      simp only [P, map_sub, map_sum, map_mul, map_prod, map_add, map_one, hb, hev]
      fun_prop
    have hd : Dense ({x : ℝ | ∑ i ∈ s, g i * Real.cot (φ i + q i * x) = C} ∩
        ⋂ i ∈ s, {x | Real.sin (φ i + q i * x) ≠ 0}) := by
      refine h.inter_of_isOpen_right ?_ (isOpen_biInter_finset fun i _ =>
        isOpen_ne_fun (by fun_prop) continuous_const)
      refine Set.Countable.dense_compl ℝ (s := ⋃ i ∈ s, {x | Real.sin (φ i + q i * x) = 0})
        (s.countable_toSet.biUnion fun i hi => ?_) |>.mono fun x hx => ?_
      · refine (Set.countable_range fun n : ℤ => (n * Real.pi - φ i) / q i).mono fun x hx => ?_
        obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hx
        exact ⟨n, by field_simp [(hq₀.trans_le (hq i hi)).ne']; linarith⟩
      · simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hx
        exact Set.mem_iInter₂.2 fun i hi => hx i hi
    refine fun x => isClosed_eq hc continuous_const |>.closure_subset_iff.2 (fun y hy => ?_) (hd x)
    obtain ⟨hy, hsin⟩ := hy
    simp only [Set.mem_iInter] at hsin
    have hcot : ∀ i ∈ s, (Real.cot (φ i + q i * y) : ℂ) * (ev y (b i) - 1) =
        I * (ev y (b i) + 1) := fun i hi => by
      have hne : (Real.sin (φ i + q i * y) : ℂ) ≠ 0 := ofReal_ne_zero.2 (hsin i hi)
      have e : ev y (b i) = ((Real.cos (φ i + q i * y) : ℂ) +
          Real.sin (φ i + q i * y) * I) ^ 2 := by
        rw [hb, ofReal_cos, ofReal_sin, ← exp_mul_I, ← Complex.exp_nat_mul]
        push_cast
        ring_nf
      have h1 : (Real.cos (φ i + q i * y) : ℂ) ^ 2 + (Real.sin (φ i + q i * y) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq _
      rw [e, Real.cot_eq_cos_div_sin, ofReal_div, div_mul_eq_mul_div, div_eq_iff hne]
      linear_combination ((Real.cos (φ i + q i * y) : ℂ) + (Real.sin (φ i + q i * y) : ℂ) * I) *
        h1 - ((Real.cos (φ i + q i * y) : ℂ) * (Real.sin (φ i + q i * y) : ℂ) ^ 2 +
        (Real.sin (φ i + q i * y) : ℂ) ^ 3 * I) * I_sq
    show ev y P = 0
    simp only [P, map_sub, map_sum, map_mul, map_prod, map_add, map_one, hev]
    simp only [ofReal_zero, zero_mul, exp_zero, mul_one]
    have hC : (C : ℂ) = ∑ i ∈ s, (g i : ℂ) * Real.cot (φ i + q i * y) := by
      rw [← hy]
      push_cast
      rfl
    rw [hC, sum_mul, ← sum_sub_distrib]
    refine sum_eq_zero fun i hi => ?_
    rw [← mul_prod_erase s _ hi, mul_assoc ((g i : ℂ) * I), mul_assoc (g i : ℂ),
      mul_assoc (g i : ℂ), ← mul_sub, ← mul_assoc (Real.cot _ : ℂ), hcot i hi]
    ring
  have hP : P = 0 := by
    refine eq_zero_of_forall_expSum_eq_zero P fun x => ?_
    have h2 := hzero (x / 2)
    convert h2 using 1
    simp [ev, AddMonoidAlgebra.lift_apply, show (2 * (x / 2) : ℂ) = x by ring, Finsupp.sum]
  -- its coefficients at the two lowest frequencies
  have hcoe : ∀ μ, P.coeff μ = ∑ i ∈ s, ((g i : ℂ) * I) *
      (exp (2 * φ i * I) * (∏ l ∈ s.erase i, (b l - 1)).coeff (μ - q i) +
        (∏ l ∈ s.erase i, (b l - 1)).coeff μ) - C * (∏ l ∈ s, (b l - 1)).coeff μ := fun μ => by
    simp [P, b, add_mul, mul_assoc, mul_add, coeff_single_mul_apply, sub_eq_neg_add,
      Finset.sum_add_distrib]
  obtain ⟨-, hs0, hs1⟩ := prod_binomial_coeff s (fun i => exp (2 * φ i * I)) q hq₀ hq
  have hi : ∀ i ∈ s, (∏ l ∈ s.erase i, (b l - 1)).coeff (0 - q i) = 0 ∧
      (∏ l ∈ s.erase i, (b l - 1)).coeff 0 = -(-1) ^ s.card ∧
      (∏ l ∈ s.erase i, (b l - 1)).coeff (q₀ - q i) =
        (if q i = q₀ then -(-1) ^ s.card else 0) ∧
      (∏ l ∈ s.erase i, (b l - 1)).coeff q₀ = (-1) ^ s.card *
        ((∑ l ∈ s with q l = q₀, exp (2 * φ l * I)) -
          if q i = q₀ then exp (2 * φ i * I) else 0) := by
    intro i hi
    obtain ⟨h1, h0, h2⟩ := prod_binomial_coeff (s.erase i) (fun i => exp (2 * φ i * I)) q hq₀
      fun l hl => hq l (mem_of_mem_erase hl)
    have hcard : ((-1 : ℂ)) ^ (s.erase i).card = -(-1) ^ s.card := by
      rw [← card_erase_add_one hi, pow_succ]
      ring
    refine ⟨h1 _ (by linarith [hq i hi]) (by intro hc; linarith [hq i hi]), h0.trans hcard, ?_, ?_⟩
    · split_ifs with hqi
      · rw [hqi, sub_self]
        exact h0.trans hcard
      · exact h1 _ (by linarith [hq i hi]) (sub_ne_zero.2 (Ne.symm hqi))
    · rw [show (∏ l ∈ s.erase i, (b l - 1)).coeff q₀ = _ from h2, hcard, neg_neg, filter_erase]
      congr 1
      split_ifs with hqi
      · exact sum_erase_eq_sub (mem_filter.2 ⟨hi, hqi⟩)
      · rw [erase_eq_of_notMem (by simp [hqi]), sub_zero]
  have e0 := hcoe 0
  have e1 := hcoe q₀
  rw [hP, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hs0, sum_congr rfl fun i h =>
    by rw [(hi i h).1, (hi i h).2.1, mul_zero, zero_add]] at e0
  rw [hP, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hs1, sum_congr rfl fun i h =>
    by rw [(hi i h).2.2.1, (hi i h).2.2.2]] at e1
  set N : ℂ := (-1) ^ s.card
  set S : ℂ := ∑ l ∈ s with q l = q₀, exp (2 * φ l * I)
  have hN : N ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [← sum_mul, mul_neg, sum_neg_distrib] at e0
  have hterm : ∀ i, ((g i : ℂ) * I) * (exp (2 * φ i * I) * (if q i = q₀ then -N else 0) +
      N * (S - if q i = q₀ then exp (2 * φ i * I) else 0)) =
      N * S * ((g i : ℂ) * I) -
        2 * N * I * (if q i = q₀ then (g i : ℂ) * exp (2 * φ i * I) else 0) := fun i => by
    split_ifs <;> ring
  rw [sum_congr rfl fun i _ => hterm i, sum_sub_distrib, ← mul_sum, ← mul_sum, ← sum_filter,
    ← sum_mul] at e1
  have h3 : 2 * N * I * ∑ i ∈ s with q i = q₀, (g i : ℂ) * exp (2 * φ i * I) = 0 := by
    linear_combination e1 + S * e0
  simpa [hN, I_ne_zero] using h3

/-- **Separation of cotangents.**  If for every integer `k` the combination
`∑ g i * cot (π (m i k + q i x))` is constant on a dense set, and pairs of equal slope differ in
`m` by non-integers, then all `g i` vanish. -/
theorem eq_zero_of_sum_cot_eq_const {ι : Type*} (s : Finset ι) (m q g : ι → ℝ)
    (hq : ∀ i ∈ s, 0 < q i)
    (hm : ∀ i ∈ s, ∀ l ∈ s, q i = q l → (∃ n : ℤ, m i - m l = n) → i = l)
    (h : ∀ k : ℤ, ∃ C, Dense {x : ℝ |
      ∑ i ∈ s, g i * Real.cot (Real.pi * (m i * k + q i * x)) = C}) :
    ∀ i ∈ s, g i = 0 := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨i₀, hi₀, hmin⟩ := s.exists_min_image q hne
    set q₀ := q i₀
    have hclass : ∀ i ∈ s, q i = q₀ → g i = 0 := by
      have hk : ∀ k : ℤ, ∑ i ∈ s with q i = q₀,
          (g i : ℂ) * exp (2 * Real.pi * m i * I) ^ k = 0 := fun k => by
        obtain ⟨C, hC⟩ := h k
        have h1 := sum_exp_eq_zero_of_cot s (fun i => Real.pi * (m i * k))
          (fun i => Real.pi * q i) g (mul_pos Real.pi_pos (hq i₀ hi₀))
          (fun i hi => mul_le_mul_of_nonneg_left (hmin i hi) Real.pi_pos.le) C
          (hC.mono fun x hx => by
            simp only [Set.mem_ofPred_eq] at hx ⊢
            rw [← hx]
            exact sum_congr rfl fun i _ => by ring_nf)
        refine Eq.trans (sum_congr (filter_congr fun i _ => ?_) fun i _ => ?_) h1
        · exact ⟨fun hi => by rw [hi], fun hi => mul_left_cancel₀ Real.pi_ne_zero hi⟩
        · rw [← Complex.exp_int_mul]
          push_cast
          ring_nf
      let χ : {i // i ∈ s ∧ q i = q₀} → (Multiplicative ℤ →* ℂ) := fun i =>
        { toFun := fun k => exp (2 * Real.pi * m i * I) ^ Multiplicative.toAdd k
          map_one' := by simp
          map_mul' := fun k l => by rw [toAdd_mul, zpow_add₀ (exp_ne_zero _)] }
      have hinj : Function.Injective χ := fun i l hil => by
        have h1 := DFunLike.congr_fun hil (Multiplicative.ofAdd 1)
        simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zpow_one] at h1
        obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
        refine Subtype.ext (hm i i.2.1 l l.2.1 (i.2.2.trans l.2.2.symm) ⟨n, ?_⟩)
        have h2 : ((m i - m l : ℝ) : ℂ) * (2 * Real.pi * I) =
            ((n : ℝ) : ℂ) * (2 * Real.pi * I) := by
          push_cast
          linear_combination hn
        exact_mod_cast mul_right_cancel₀ (by simp [Real.pi_ne_zero]) h2
      have hli := (linearIndependent_monoidHom (Multiplicative ℤ) ℂ).comp χ hinj
      have : Fintype {i // i ∈ s ∧ q i = q₀} :=
        Fintype.subtype (s.filter fun i => q i = q₀) (by simp)
      intro i hi hqi
      have h0 := Fintype.linearIndependent_iff.1 hli (fun i => (g i : ℂ)) (funext fun k => by
        simp only [Finset.sum_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, χ, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [← hk (Multiplicative.toAdd k)]
        exact (Finset.sum_subtype (s.filter fun i => q i = q₀) (by simp)
          (fun i => (g i : ℂ) * exp (2 * Real.pi * m i * I) ^ Multiplicative.toAdd k)).symm)
        ⟨i, hi, hqi⟩
      exact_mod_cast h0
    intro i hi
    by_cases hqi : q i = q₀
    · exact hclass i hi hqi
    refine ih (s.filter fun i => q i ≠ q₀) (filter_ssubset.2 ⟨i₀, hi₀, by simp [q₀]⟩)
      (fun l hl => hq l (mem_filter.1 hl).1)
      (fun l hl l' hl' => hm l (mem_filter.1 hl).1 l' (mem_filter.1 hl').1) (fun k => ?_) i
      (mem_filter.2 ⟨hi, hqi⟩)
    obtain ⟨C, hC⟩ := h k
    refine ⟨C, hC.mono fun x hx => ?_⟩
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [← hx]
    refine sum_subset (filter_subset _ _) fun l hl hl' => ?_
    rw [hclass l hl (by simpa [hl] using hl'), zero_mul]

end Goldman.CompactErgodicity
