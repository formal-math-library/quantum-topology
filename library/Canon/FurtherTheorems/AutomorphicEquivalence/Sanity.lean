import Canon.FurtherTheorems.AutomorphicEquivalence
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Topology.Instances.Int

/-!
# Tests for the decay functions and the decay of the generator

* The bounds in terms of sums over all sites; the source's function on `ℤ ^ ν` with its constant;
  the factors that keep a decay function, among them the exponentials.
* Non-examples: constants, increasing functions, an exponent that is too small, the Gaussian, and a
  function with the convolution bound whose sums are not bounded.
* The decay of the generator: its two branches, a value, its logarithmic rate, and its being a
  decay function on `ℤ ^ ν`.
-/

namespace FurtherTheorems.AutomorphicEquivalence.Sanity

open Filter Set Topology

variable {Γ : Type*} [PseudoMetricSpace Γ] {F g : ℝ → ℝ} {C μ κ : ℝ}

/-- The bounds are bounds of the sums over all sites. -/
theorem isDecayFunction_iff_hasSum :
    IsDecayFunction Γ F C ↔ (∀ r, 0 ≤ r → 0 < F r) ∧ AntitoneOn F (Ici 0) ∧
      (∃ M, ∀ x : Γ, ∃ a ≤ M, HasSum (fun y => F (dist x y)) a) ∧ 0 < C ∧
      ∀ x y : Γ, ∃ a ≤ C * F (dist x y), HasSum (fun z => F (dist x z) * F (dist z y)) a := by
  have key : ∀ (f : Γ → ℝ) (M : ℝ), (∀ y, 0 ≤ f y) →
      ((∀ S : Finset Γ, ∑ y ∈ S, f y ≤ M) ↔ ∃ a ≤ M, HasSum f a) := fun f M hf =>
    ⟨fun h => ⟨∑' y, f y, (summable_of_sum_le hf h).tsum_le_of_sum_le h,
      (summable_of_sum_le hf h).hasSum⟩,
      fun ⟨a, ha, h⟩ S => (sum_le_hasSum S (fun y _ => hf y) h).trans ha⟩
  constructor
  · rintro ⟨h₁, h₂, ⟨M, h₃⟩, h₄, h₅⟩
    exact ⟨h₁, h₂, ⟨M, fun x => (key _ _ fun y => (h₁ _ dist_nonneg).le).1 (h₃ x)⟩, h₄,
      fun x y => (key _ _ fun z => (mul_pos (h₁ _ dist_nonneg) (h₁ _ dist_nonneg)).le).1 (h₅ x y)⟩
  · rintro ⟨h₁, h₂, ⟨M, h₃⟩, h₄, h₅⟩
    exact ⟨h₁, h₂, ⟨M, fun x => (key _ _ fun y => (h₁ _ dist_nonneg).le).2 (h₃ x)⟩, h₄,
      fun x y => (key _ _ fun z => (mul_pos (h₁ _ dist_nonneg) (h₁ _ dist_nonneg)).le).2 (h₅ x y)⟩

/-- The powers `(1 + κ ‖x‖) ^ (-(ν + 1))` are summable over `ℤ ^ ν`. -/
theorem summable_lattice (ν : ℕ) (hκ : 0 < κ) :
    Summable fun x : Fin ν → ℤ => ((1 + κ * ‖x‖) ^ (ν + 1))⁻¹ := by
  let L : Submodule ℤ (Fin ν → ℝ) := Submodule.span ℤ (range (Pi.basisFun ℝ (Fin ν)))
  have hL : Module.finrank ℤ L = ν := by
    simpa using ZLattice.rank ℝ L
  have h := ZLattice.summable_norm_pow_inv L (ν + 1) (by omega)
  let g : (Fin ν → ℤ) → L := fun x => ⟨fun i => (x i : ℝ), by
    have : (fun i => (x i : ℝ)) = ∑ i, x i • Pi.basisFun ℝ (Fin ν) i := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hg : Function.Injective g := fun x y hxy => by
    ext i
    simpa [g] using congrFun (congrArg Subtype.val hxy) i
  have hn : ∀ x, ‖g x‖ = ‖x‖ := fun x => by
    simp only [g, Submodule.coe_norm, Pi.norm_def]
    congr 1
  refine Summable.of_norm_bounded_eventually
    ((h.comp_injective hg).mul_left ((κ ^ (ν + 1))⁻¹)) ?_
  refine (Set.finite_singleton (0 : Fin ν → ℤ)).subset fun x hx => ?_
  by_contra hx0
  refine hx ?_
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  simp only [Function.comp_apply, hn, Real.norm_eq_abs]
  rw [mem_ofPred_eq, abs_of_pos (by positivity), inv_pow, ← mul_inv, ← mul_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)

/-- The powers `(1 + κ r) ^ (-(ν + 1))` are decay functions on `ℤ ^ ν`. -/
theorem isDecayFunction_lattice_mul (ν : ℕ) (hκ : 0 < κ) :
    IsDecayFunction (Fin ν → ℤ) (fun r => ((1 + κ * r) ^ (ν + 1))⁻¹)
      (2 ^ (ν + 1) * ∑' x : Fin ν → ℤ, ((1 + κ * ‖x‖) ^ (ν + 1))⁻¹) := by
  have hs := summable_lattice ν hκ
  set T := ∑' x : Fin ν → ℤ, ((1 + κ * ‖x‖) ^ (ν + 1))⁻¹ with hT
  have hnn : ∀ x : Fin ν → ℤ, 0 ≤ ((1 + κ * ‖x‖) ^ (ν + 1))⁻¹ := fun x => by positivity
  have hsum : ∀ (x : Fin ν → ℤ) (S : Finset (Fin ν → ℤ)),
      ∑ y ∈ S, ((1 + κ * dist x y) ^ (ν + 1))⁻¹ ≤ T := fun x S => by
    have := (hs.comp_injective (Equiv.subLeft x).injective).sum_le_tsum S fun y _ => hnn _
    rw [(Equiv.subLeft x).tsum_eq (fun x => ((1 + κ * ‖x‖) ^ (ν + 1))⁻¹)] at this
    simpa [dist_eq_norm] using this
  refine ⟨fun r hr => by positivity, fun r hr s _ hrs => ?_, ⟨T, hsum⟩, ?_, fun x y S => ?_⟩
  · have : 0 ≤ κ * r := mul_nonneg hκ.le hr
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by gcongr) _)
  · refine mul_pos (by positivity) (hs.tsum_pos hnn 0 ?_)
    simp
  · have h1 : ∀ z, ((1 + κ * dist x z) ^ (ν + 1))⁻¹ * ((1 + κ * dist z y) ^ (ν + 1))⁻¹ ≤
        (2 ^ ν * ((1 + κ * dist x y) ^ (ν + 1))⁻¹) *
          (((1 + κ * dist x z) ^ (ν + 1))⁻¹ + ((1 + κ * dist y z) ^ (ν + 1))⁻¹) := fun z => by
      have ha : 0 < 1 + κ * dist x z := by positivity
      have hb : 0 < 1 + κ * dist z y := by positivity
      have hc : 0 < 1 + κ * dist x y := by positivity
      have h := (pow_le_pow_left₀ hc.le (show 1 + κ * dist x y ≤
        (1 + κ * dist x z) + (1 + κ * dist z y) by
          nlinarith [dist_triangle x z y]) (ν + 1)).trans (add_pow_le ha.le hb.le (ν + 1))
      rw [dist_comm y z]
      generalize 1 + κ * dist x z = a at *
      generalize 1 + κ * dist z y = b at *
      generalize 1 + κ * dist x y = c at *
      simp only [Nat.add_sub_cancel] at h
      rw [← mul_inv, inv_le_iff_one_le_mul₀ (by positivity)]
      field_simp
      linarith
    refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h2 := add_le_add (hsum x S) (hsum y S)
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    ring

/-- The source's decay function on `ℤ ^ ν`, with its constant. -/
theorem isDecayFunction_lattice (ν : ℕ) :
    IsDecayFunction (Fin ν → ℤ) (fun r => ((1 + r) ^ (ν + 1))⁻¹)
      (2 ^ (ν + 1) * ∑' x : Fin ν → ℤ, ((1 + ‖x‖) ^ (ν + 1))⁻¹) := by
  simpa using isDecayFunction_lattice_mul ν one_pos

/-- A positive, non-increasing, logarithmically superadditive factor keeps a decay function and its
constant. -/
theorem isDecayFunction_mul (hF : IsDecayFunction Γ F C) (hg : ∀ r, 0 ≤ r → 0 < g r)
    (hg' : AntitoneOn g (Ici 0)) (hmul : ∀ r s, 0 ≤ r → 0 ≤ s → g r * g s ≤ g (r + s)) :
    IsDecayFunction Γ (fun r => g r * F r) C := by
  have h0 : ∀ x y : Γ, 0 < F (dist x y) := fun _ _ => hF.pos _ dist_nonneg
  obtain ⟨M, hM⟩ := hF.exists_sum_le
  refine ⟨fun r hr => mul_pos (hg r hr) (hF.pos r hr), fun r hr s hs hrs =>
    mul_le_mul (hg' hr hs hrs) (hF.antitoneOn hr hs hrs) (hF.pos s hs).le (hg r hr).le,
    ⟨g 0 * M, fun x S => ?_⟩, hF.const_pos, fun x y S => ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hM x S) (hg 0 le_rfl).le)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
      (hg' self_mem_Ici dist_nonneg dist_nonneg) (h0 x y).le
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hF.sum_mul_le x y S)
      (hg (dist x y) dist_nonneg).le).trans_eq (by ring))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have h := (hmul _ _ (dist_nonneg (x := x) (y := z)) (dist_nonneg (x := z) (y := y))).trans
      (hg' dist_nonneg (add_nonneg dist_nonneg dist_nonneg) (dist_triangle x z y))
    calc g (dist x z) * F (dist x z) * (g (dist z y) * F (dist z y))
        = g (dist x z) * g (dist z y) * (F (dist x z) * F (dist z y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (mul_pos (h0 x z) (h0 z y)).le

/-- The functions `F_a` of the source. -/
theorem isDecayFunction_exp_mul (hF : IsDecayFunction Γ F C) {a : ℝ} (ha : 0 ≤ a) :
    IsDecayFunction Γ (fun r => Real.exp (-a * r) * F r) C :=
  isDecayFunction_mul hF (fun _ _ => Real.exp_pos _)
    (fun r _ s _ h => Real.exp_le_exp.2 (by nlinarith))
    fun r s _ _ => le_of_eq (by rw [← Real.exp_add]; ring_nf)

/-- The constant is at least the value at `0`. -/
theorem apply_zero_le [Nonempty Γ] (hF : IsDecayFunction Γ F C) : F 0 ≤ C := by
  obtain ⟨x⟩ := ‹Nonempty Γ›
  have h := hF.sum_mul_le x x {x}
  simp only [Finset.sum_singleton, dist_self] at h
  exact le_of_mul_le_mul_right h (hF.pos 0 le_rfl)

/-- A function that vanishes somewhere is not one. -/
theorem not_isDecayFunction_zero : ¬IsDecayFunction Γ (fun _ => 0) C := fun h =>
  (h.pos 0 le_rfl).false

/-- An increasing function is not one, not even on a single site. -/
theorem not_isDecayFunction_one_add : ¬IsDecayFunction Γ (fun r => 1 + r) C := fun h => by
  have := h.antitoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_le_one
  norm_num at this

/-- On infinitely many sites a constant is not one. -/
theorem not_isDecayFunction_const [Infinite Γ] (c : ℝ) : ¬IsDecayFunction Γ (fun _ => c) C :=
  fun h => by
  obtain ⟨M, hM⟩ := h.exists_sum_le
  obtain ⟨x⟩ := (inferInstance : Nonempty Γ)
  obtain ⟨n, hn⟩ := exists_nat_gt (M / c)
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq Γ n
  have := hM x S
  rw [Finset.sum_const, hS, nsmul_eq_mul] at this
  have hc : 0 < c := h.pos 0 le_rfl
  rw [div_lt_iff₀ hc] at hn
  linarith

/-- On the integers the exponent `1` is not enough: the sums are harmonic. -/
theorem not_isDecayFunction_inv_int : ¬IsDecayFunction ℤ (fun r => (1 + r)⁻¹) C := fun h => by
  obtain ⟨-, -, ⟨M, hM⟩, -⟩ := isDecayFunction_iff_hasSum.1 h
  obtain ⟨a, -, ha⟩ := hM 0
  have := ha.summable.comp_injective (Nat.cast_injective (R := ℤ))
  refine Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 (this.congr fun n => ?_))
  simp [Int.dist_eq, add_comm]

/-- On the integers the Gaussian is summable but its convolution has a larger width. -/
theorem not_isDecayFunction_gaussian_int : ¬IsDecayFunction ℤ (fun r => Real.exp (-r ^ 2)) C :=
  fun h => by
  have h1 : ∀ n : ℕ, Real.exp (2 * (n : ℝ) ^ 2) ≤ C := fun n => by
    have := h.sum_mul_le (-n) n {0}
    simp only [Finset.sum_singleton, Int.dist_eq] at this
    rw [← Real.exp_add, ← div_le_iff₀ (Real.exp_pos _), ← Real.exp_sub] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    push_cast
    simp only [sq_abs]
    ring
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h2 := Real.add_one_le_exp (2 * (n : ℝ) ^ 2)
  have h3 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  nlinarith [h1 n]

/-- The convolution bound does not give summability: on the natural numbers with the distances
`log ((i + 1) (j + 1))` the function `exp (-r)` has the bound, but its sums are harmonic. -/
theorem exists_not_isDecayFunction_exp : ∃ (Γ : Type) (_ : PseudoMetricSpace Γ),
    (∃ C > 0, ∀ (x y : Γ) (S : Finset Γ),
      ∑ z ∈ S, Real.exp (-dist x z) * Real.exp (-dist z y) ≤ C * Real.exp (-dist x y)) ∧
    ∀ C, ¬IsDecayFunction Γ (fun r => Real.exp (-r)) C := by
  have hl : ∀ i : ℕ, 0 ≤ Real.log (i + 1) := fun i => Real.log_nonneg (by simp)
  let m : PseudoMetricSpace ℕ :=
    { dist := fun i j => if i = j then 0 else Real.log (i + 1) + Real.log (j + 1)
      dist_self := fun i => if_pos rfl
      dist_comm := fun i j => by simp only [eq_comm (a := i), add_comm (Real.log ((i : ℝ) + 1))]
      dist_triangle := fun i j k => by
        have := hl i
        have := hl j
        have := hl k
        split_ifs <;> subst_vars <;> first | linarith | simp_all }
  have hd : ∀ i j : ℕ, Real.exp (-m.dist i j) =
      if i = j then 1 else ((i : ℝ) + 1)⁻¹ * ((j : ℝ) + 1)⁻¹ := fun i j => by
    change Real.exp (-(if i = j then 0 else Real.log (i + 1) + Real.log (j + 1))) = _
    split_ifs
    · simp
    · rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity),
        Real.exp_log (by positivity)]
  have hs : Summable fun n : ℕ => (((n : ℝ) + 1)⁻¹) ^ 2 := by
    refine ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)).congr fun n => ?_
    push_cast
    rw [inv_pow]
  refine ⟨ℕ, m, ⟨2 + ∑' n : ℕ, (((n : ℝ) + 1)⁻¹) ^ 2, ?_, fun i j S => ?_⟩, fun C hF => ?_⟩
  · have : 0 ≤ ∑' n : ℕ, (((n : ℝ) + 1)⁻¹) ^ 2 := tsum_nonneg fun n => by positivity
    positivity
  · have h1 : ∀ z ∈ S, Real.exp (-m.dist i z) * Real.exp (-m.dist z j) ≤
        ((if z = i then 1 else 0) + (if z = j then 1 else 0) + (((z : ℝ) + 1)⁻¹) ^ 2) *
          Real.exp (-m.dist i j) := fun z _ => by
      have hp : ∀ n : ℕ, 0 < ((n : ℝ) + 1)⁻¹ ∧ ((n : ℝ) + 1)⁻¹ ≤ 1 := fun n =>
        ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩
      obtain ⟨hi, hi'⟩ := hp i
      obtain ⟨hj, hj'⟩ := hp j
      obtain ⟨hz, hz'⟩ := hp z
      rw [hd, hd, hd]
      rcases eq_or_ne z i with rfl | hzi
      · rcases eq_or_ne z j with rfl | hzj
        · simp only [if_true]
          nlinarith
        · simp only [if_true, if_neg hzj]
          nlinarith [mul_pos hz hj, mul_pos (pow_pos hz 2) (mul_pos hz hj)]
      · rcases eq_or_ne z j with rfl | hzj
        · simp only [if_true, if_neg hzi, if_neg hzi.symm]
          nlinarith [mul_pos hi hz, mul_pos (pow_pos hz 2) (mul_pos hi hz)]
        · rcases eq_or_ne i j with rfl | hij
          · simp only [if_true, if_neg hzi, if_neg hzi.symm]
            have : ((i : ℝ) + 1)⁻¹ * ((i : ℝ) + 1)⁻¹ ≤ 1 := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_right this (pow_pos hz 2).le]
          · simp only [if_neg hzi, if_neg hzi.symm, if_neg hzj, if_neg hij]
            exact le_of_eq (by ring)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h2 := hs.sum_le_tsum S fun n _ => by positivity
    have h3 : ∀ i : ℕ, ∑ z ∈ S, (if z = i then (1 : ℝ) else 0) ≤ 1 := fun i => by
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    linarith [h3 i, h3 j]
  · obtain ⟨-, -, ⟨M, hM⟩, -⟩ := isDecayFunction_iff_hasSum.1 hF
    obtain ⟨a, -, ha⟩ := hM 0
    refine Real.not_summable_natCast_inv ((summable_nat_add_iff 2).1
      (((summable_nat_add_iff 1).2 ha.summable).congr fun n => ?_))
    rw [hd, if_neg (by omega)]
    push_cast
    ring

/-- Up to `κ r = e ^ 2` the exponential factor is constant. -/
theorem flowDecay_of_le {r : ℝ} (h : κ * r ≤ Real.exp 2) :
    flowDecay F μ κ r = Real.exp (-μ * Real.exp 2 / 4) * F (κ * r) := by
  rw [flowDecay, max_eq_right h, Real.log_exp]
  norm_num

/-- From `κ r = e ^ 2` on the exponent is `-μ x / log x ^ 2` for `x = κ r`. -/
theorem flowDecay_of_ge {r : ℝ} (h : Real.exp 2 ≤ κ * r) :
    flowDecay F μ κ r = Real.exp (-μ * (κ * r) / Real.log (κ * r) ^ 2) * F (κ * r) := by
  rw [flowDecay, max_eq_left h]

/-- The value at `κ r = e ^ 3`. -/
theorem flowDecay_exp_three : flowDecay F μ 1 (Real.exp 3) =
    Real.exp (-μ * Real.exp 3 / 9) * F (Real.exp 3) := by
  rw [flowDecay_of_ge (by rw [one_mul]; exact Real.exp_le_exp.2 (by norm_num)), one_mul,
    Real.log_exp]
  norm_num

/-- The exponents `max x (e ^ 2) / log (max x (e ^ 2)) ^ 2` are non-decreasing, and their quotients
by `x` are non-increasing. -/
theorem exponent_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    max x (Real.exp 2) / Real.log (max x (Real.exp 2)) ^ 2 ≤
      max y (Real.exp 2) / Real.log (max y (Real.exp 2)) ^ 2 ∧
    x * (max y (Real.exp 2) / Real.log (max y (Real.exp 2)) ^ 2) ≤
      y * (max x (Real.exp 2) / Real.log (max x (Real.exp 2)) ^ 2) := by
  have he := Real.exp_pos 2
  have hm : max x (Real.exp 2) ≤ max y (Real.exp 2) := max_le_max hxy le_rfl
  have hl : ∀ z, 2 ≤ Real.log (max z (Real.exp 2)) := fun z => by
    rw [Real.le_log_iff_exp_le (lt_max_of_lt_right he)]
    exact le_max_right _ _
  have hlm : Real.log (max x (Real.exp 2)) ≤ Real.log (max y (Real.exp 2)) :=
    Real.log_le_log (lt_max_of_lt_right he) hm
  constructor
  · have h := Real.log_div_sqrt_antitoneOn (mem_Ici.2 (le_max_right x (Real.exp 2)))
      (mem_Ici.2 (le_max_right y (Real.exp 2))) hm
    have h2 := pow_le_pow_left₀ (div_nonneg (by linarith [hl y]) (Real.sqrt_nonneg _)) h 2
    rw [div_pow, div_pow, Real.sq_sqrt (lt_max_of_lt_right he).le,
      Real.sq_sqrt (lt_max_of_lt_right he).le] at h2
    rw [← inv_div, ← inv_div (Real.log (max y (Real.exp 2)) ^ 2)]
    exact inv_anti₀ (div_pos (pow_pos (by linarith [hl y]) 2) (lt_max_of_lt_right he)) h2
  · have h1 : x * max y (Real.exp 2) ≤ y * max x (Real.exp 2) := by
      rcases max_cases y (Real.exp 2) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        rcases max_cases x (Real.exp 2) with ⟨k, k'⟩ | ⟨k, k'⟩ <;> rw [h, k] <;> nlinarith
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div₀ (mul_nonneg (hx.trans hxy) (lt_max_of_lt_right he).le) h1
      (pow_pos (by linarith [hl x]) 2) (pow_le_pow_left₀ (by linarith [hl x]) hlm 2)

/-- The exponential factor is logarithmically superadditive. -/
theorem flowDecay_one_mul_le (hμ : 0 ≤ μ) (hκ : 0 ≤ κ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    flowDecay 1 μ κ r * flowDecay 1 μ κ s ≤ flowDecay 1 μ κ (r + s) := by
  have h0 : ∀ x : ℝ, 0 ≤ max x (Real.exp 2) / Real.log (max x (Real.exp 2)) ^ 2 := fun x =>
    div_nonneg ((Real.exp_pos 2).le.trans (le_max_right _ _)) (sq_nonneg _)
  simp only [flowDecay, Pi.one_apply, mul_one, ← Real.exp_add, mul_div_assoc]
  refine Real.exp_le_exp.2 ?_
  rw [← mul_add, neg_mul, neg_mul, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ hμ
  have hr' := mul_nonneg hκ hr
  have hs' := mul_nonneg hκ hs
  rw [mul_add]
  have h1 := (exponent_mono hr' (le_add_of_nonneg_right hs')).2
  have h2 := (exponent_mono hs' (le_add_of_nonneg_left hr')).2
  rcases (add_nonneg hr' hs').eq_or_lt with h | h
  · have h3 : κ * r = 0 := by linarith
    rw [← h, h3]
    exact le_add_of_nonneg_right (h0 _)
  · exact le_of_mul_le_mul_left (by linarith) h

/-- If `F(κ r)` is a decay function, then so is the decay of the generator, with its constant. -/
theorem isDecayFunction_flowDecay (hF : IsDecayFunction Γ (fun r => F (κ * r)) C) (hμ : 0 ≤ μ)
    (hκ : 0 ≤ κ) : IsDecayFunction Γ (flowDecay F μ κ) C := by
  have h : flowDecay F μ κ = fun r => flowDecay 1 μ κ r * F (κ * r) := by
    ext r
    simp [flowDecay]
  rw [h]
  refine isDecayFunction_mul hF (fun r _ => ?_) (fun r hr s _ hrs => ?_) fun r s hr hs =>
    flowDecay_one_mul_le hμ hκ hr hs
  · simpa [flowDecay] using Real.exp_pos _
  · simp only [flowDecay, Pi.one_apply, mul_one, neg_mul, neg_div, mul_div_assoc]
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
      (exponent_mono (mul_nonneg hκ hr) (mul_le_mul_of_nonneg_left hrs hκ)).1 hμ))

/-- For the source's `F` on `ℤ ^ ν` the decay of the generator is a decay function. -/
theorem isDecayFunction_flowDecay_lattice (ν : ℕ) (hμ : 0 ≤ μ) (hκ : 0 < κ) :
    IsDecayFunction (Fin ν → ℤ) (flowDecay (fun r => ((1 + r) ^ (ν + 1))⁻¹) μ κ)
      (2 ^ (ν + 1) * ∑' x : Fin ν → ℤ, ((1 + κ * ‖x‖) ^ (ν + 1))⁻¹) :=
  isDecayFunction_flowDecay (isDecayFunction_lattice_mul ν hκ) hμ hκ.le

/-- The rate of the exponential factor. -/
theorem tendsto_log_flowDecay (hκ : 0 < κ) : Tendsto
    (fun r => Real.log r ^ 2 / r * Real.log (flowDecay 1 μ κ r)) atTop (𝓝 (-μ * κ)) := by
  have h1 : Tendsto (fun r => Real.log r / (Real.log κ + Real.log r)) atTop (𝓝 1) := by
    have h : Tendsto (fun r => 1 - Real.log κ / (Real.log κ + Real.log r)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left _ _ Real.tendsto_log_atTop))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [(tendsto_atTop_add_const_left atTop (Real.log κ)
      Real.tendsto_log_atTop).eventually_gt_atTop 0] with r hr
    rw [eq_div_iff hr.ne', sub_mul, div_mul_cancel₀ _ hr.ne']
    ring
  have h2 := ((h1.pow 2).const_mul (-μ * κ))
  rw [one_pow, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (Real.exp 2 / κ), eventually_gt_atTop 0] with r hr hr0
  rw [div_le_iff₀' hκ] at hr
  rw [flowDecay_of_ge hr, Pi.one_apply, mul_one, Real.log_exp, Real.log_mul hκ.ne' hr0.ne', div_pow]
  field_simp

end FurtherTheorems.AutomorphicEquivalence.Sanity
