import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Canon.Lemmas.FundamentalGroup.CocycleTransport
import Canon.Lemmas.Disproofs.FactorizationHomology.Trochoid
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# A loop around the trochoid

Some loop in the complement of the trochoid (`Disproofs.Trochoid.knot`) in the solid torus is
not null-homotopic, even in the complement in the one-point compactification.  To see this we write
down a homomorphism from the fundamental group of that complement to the alternating group of
degree five: a cocycle on the paths, patched from functions on four open sets with locally constant
quotients.  The sets are: the points with no point of the trochoid above them, those with no point
of it below them, the points between the two rows, and a neighbourhood of infinity.

## Main definitions

* `Disproofs.Trochoid.chart`, `Disproofs.Trochoid.chartFun`: the first three open sets,
  and the functions on them.

## Main results

* `Disproofs.Trochoid.exists_isCocycleOn`: the cocycle, for any two elements `p`, `q` of a
  group with `p q p = q p p q` and `q p q = p q q p` and periodic functions.
* `Disproofs.Trochoid.exists_not_homotopic_refl`: the loop.
-/

open Set Real Topology Filter OnePoint

namespace Disproofs.Trochoid

section Sequences

variable {G : Type*} [Group G] {p q : G}

/-- The product `⋯ q p q` with `k` alternating factors, continued to negative numbers `k`. -/
def word (p q : G) (k : ℤ) : G :=
  if Even k then (p * q) ^ (k / 2) else q * (p * q) ^ (k / 2)

/-- The product `⋯ (p q)⁻¹ (q p)⁻¹` with `k` alternating factors, continued to negative numbers `k`,
for elements with `(q p) (p q) = p q p`. -/
def pairWord (p q : G) (k : ℤ) : G :=
  if Even k then (p * q * p) ^ (-(k / 2)) else (q * p)⁻¹ * (p * q * p) ^ (-(k / 2))

/-- An even number of factors. -/
theorem word_two_mul (p q : G) (j : ℤ) : word p q (2 * j) = (p * q) ^ j := by
  rw [word, if_pos (even_two_mul j), Int.mul_ediv_cancel_left _ two_ne_zero]

/-- An odd number of factors. -/
theorem word_two_mul_add_one (p q : G) (j : ℤ) :
    word p q (2 * j + 1) = q * (p * q) ^ j := by
  rw [word, if_neg (by simp [parity_simps])]
  congr 2
  omega

/-- An even number of factors. -/
theorem pairWord_two_mul (p q : G) (j : ℤ) : pairWord p q (2 * j) = (p * q * p) ^ (-j) := by
  rw [pairWord, if_pos (even_two_mul j), Int.mul_ediv_cancel_left _ two_ne_zero]

/-- An odd number of factors. -/
theorem pairWord_two_mul_add_one (p q : G) (j : ℤ) :
    pairWord p q (2 * j + 1) = (q * p)⁻¹ * (p * q * p) ^ (-j) := by
  rw [pairWord, if_neg (by simp [parity_simps])]
  congr 3
  omega

/-- The relation of the two sequences at a point with one strand between the rows. -/
theorem pairWord_sub_one_mul_inv (h₁ : p * q * p = q * p * p * q) (k : ℤ) :
    pairWord p q (k - 1) * (pairWord p q k)⁻¹ = word p q k * (word p q (k - 2))⁻¹ := by
  obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
  · have h : (q * p)⁻¹ * (p * q * p) = p * q := by
      rw [h₁]
      group
    rw [show 2 * j - 1 = 2 * (j - 1) + 1 by ring, show 2 * j - 2 = 2 * (j - 1) by ring,
      pairWord_two_mul_add_one, pairWord_two_mul, word_two_mul, word_two_mul,
      show -(j - 1) = 1 + -j by ring, zpow_add, zpow_one, zpow_sub_one, ← mul_assoc, h]
    group
  · rw [show 2 * j + 1 - 1 = 2 * j by ring, show 2 * j + 1 - 2 = 2 * (j - 1) + 1 by ring,
      pairWord_two_mul_add_one, pairWord_two_mul, word_two_mul_add_one, word_two_mul_add_one]
    group

/-- The relation of the two sequences at a point with two strands between the rows. -/
theorem pairWord_sub_two_mul_inv (h₁ : p * q * p = q * p * p * q) (h₂ : q * p * q = p * q * q * p)
    (k : ℤ) :
    pairWord p q (k - 2) * (pairWord p q k)⁻¹ = word p q k * (word p q (k - 3))⁻¹ := by
  obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
  · rw [show 2 * j - 2 = 2 * (j - 1) by ring, show 2 * j - 3 = 2 * (j - 2) + 1 by ring,
      pairWord_two_mul, pairWord_two_mul, word_two_mul, word_two_mul_add_one]
    group
    rw [zpow_two]
    group
  · have h : (q * p)⁻¹ * (p * q * p) * (q * p) = q * p * q := by
      rw [h₁, h₂]
      group
    rw [show 2 * j + 1 - 2 = 2 * (j - 1) + 1 by ring, show 2 * j + 1 - 3 = 2 * (j - 1) by ring,
      pairWord_two_mul_add_one, pairWord_two_mul_add_one, word_two_mul_add_one, word_two_mul,
      show -(j - 1) = 1 + -j by ring, zpow_add, zpow_one, zpow_sub_one]
    group at h ⊢
    exact h

/-- The first sequence has period `30`. -/
theorem word_add_thirty (h : (p * q) ^ 5 = 1) (k : ℤ) : word p q (k + 30) = word p q k := by
  have h' : (p * q) ^ (k / 2 + 15) = (p * q) ^ (k / 2) := by
    rw [zpow_add, show (15 : ℤ) = (5 : ℕ) * 3 from rfl, zpow_mul, zpow_natCast, h, one_zpow,
      mul_one]
  rw [word, word, show (k + 30) / 2 = k / 2 + 15 by omega, h']
  simp [parity_simps, show Even (30 : ℤ) by decide]

/-- The second sequence has period `30`. -/
theorem pairWord_add_thirty (h : (p * q * p) ^ 3 = 1) (k : ℤ) :
    pairWord p q (k + 30) = pairWord p q k := by
  have h' : (p * q * p) ^ (-(k / 2 + 15)) = (p * q * p) ^ (-(k / 2)) := by
    rw [neg_add, zpow_add, show (-15 : ℤ) = (3 : ℕ) * -5 from rfl, zpow_mul, zpow_natCast, h,
      one_zpow, mul_one]
  rw [pairWord, pairWord, show (k + 30) / 2 = k / 2 + 15 by omega, h']
  simp [parity_simps, show Even (30 : ℤ) by decide]

end Sequences

/-- The distance of the rows from the integers is continuous. -/
theorem continuous_shift : Continuous shift := by
  unfold shift
  fun_prop

/-- The height of the rows is continuous. -/
theorem continuous_height : Continuous height := by
  unfold height
  fun_prop

/-- The integral part of a continuous function is locally constant off the integral values. -/
theorem eventually_floor_eq {α : Type*} [TopologicalSpace α] {f : α → ℝ} {a : α}
    (hf : ContinuousAt f a) (h : ∀ k : ℤ, f a ≠ k) : ∀ᶠ b in 𝓝 a, ⌊f b⌋ = ⌊f a⌋ := by
  have h₁ : (⌊f a⌋ : ℝ) < f a := lt_of_le_of_ne (Int.floor_le _) (h _).symm
  filter_upwards [hf.eventually (Ioo_mem_nhds h₁ (Int.lt_floor_add_one _))] with b hb
  exact Int.floor_eq_iff.2 ⟨hb.1.le, hb.2⟩

section Sheet

variable {G : Type*} [Group G] {p q : G}

/-- The transition function between the points seen from above and the points seen from below.  It
depends on the numbers of the intervals between the points of the two rows. -/
noncomputable def transition (p q : G) (y x : ℝ) : G :=
  if y < 0 then pairWord p q ⌊x + shift y⌋ * (pairWord p q ⌊x - shift y⌋)⁻¹
  else word p q ⌊x - shift y⌋ * (word p q (⌊x + shift y⌋ - 1))⁻¹

/-- The function on the points between the two rows. -/
noncomputable def middle (p q : G) (y x : ℝ) : G :=
  if y < 0 then (pairWord p q ⌊x - shift y⌋)⁻¹ else (word p q (⌊x + shift y⌋ - 1))⁻¹

/-- Before the trochoid the rows coincide. -/
theorem shift_of_le_neg_one {y : ℝ} (hy : y ≤ -1) : shift y = 0 := by
  rw [shift, arccos_of_one_le (by linarith), sqrt_eq_zero_of_nonpos (by nlinarith)]
  simp

/-- Behind the trochoid the rows coincide. -/
theorem shift_of_one_le {y : ℝ} (hy : 1 ≤ y) : shift y = 1 / 2 := by
  rw [shift, arccos_of_le_neg_one (by linarith), sqrt_eq_zero_of_nonpos (by nlinarith), sub_zero,
    div_mul_cancel_right₀ pi_ne_zero, one_div]

/-- The rows at `y = 0`. -/
theorem shift_zero : shift 0 = -3 / 4 := by
  rw [shift, neg_zero, arccos_zero]
  have := pi_ne_zero
  field_simp
  norm_num

/-- The transition function is trivial before and behind the trochoid. -/
theorem transition_of_one_le_abs (p q : G) {y : ℝ} (hy : 1 ≤ |y|) (x : ℝ) :
    transition p q y x = 1 := by
  rcases le_abs'.1 hy with hy | hy
  · rw [transition, if_pos (by linarith), shift_of_le_neg_one hy, add_zero, sub_zero,
      mul_inv_cancel]
  · rw [transition, if_neg (by linarith), shift_of_one_le hy]
    have : x + 1 / 2 = x - 1 / 2 + 1 := by ring
    rw [this, Int.floor_add_one, add_sub_cancel_right, mul_inv_cancel]

/-- The transition function is locally constant off the projection of the trochoid. -/
theorem eventually_transition_eq (h₁ : p * q * p = q * p * p * q) (h₂ : q * p * q = p * q * q * p)
    {a : (ℝ × ℝ) × ℝ}
    (h : |a.1.1| ≤ 1 → ∀ k : ℤ, a.2 - shift a.1.1 ≠ k ∧ a.2 + shift a.1.1 ≠ k) :
    ∀ᶠ b in 𝓝 a, transition p q b.1.1 b.2 = transition p q a.1.1 a.2 := by
  have hy : ContinuousAt (fun b : (ℝ × ℝ) × ℝ => b.1.1) a := by fun_prop
  by_cases ha : |a.1.1| ≤ 1
  · have hs := continuous_shift
    have hm := eventually_floor_eq (f := fun b : (ℝ × ℝ) × ℝ => b.2 + shift b.1.1) (a := a)
      (by fun_prop) fun k => (h ha k).2
    have hn := eventually_floor_eq (f := fun b : (ℝ × ℝ) × ℝ => b.2 - shift b.1.1) (a := a)
      (by fun_prop) fun k => (h ha k).1
    rcases lt_trichotomy a.1.1 0 with h0 | h0 | h0
    · filter_upwards [hm, hn, hy.eventually (gt_mem_nhds h0)] with b hbm hbn hb
      rw [transition, transition, if_pos hb, if_pos h0, hbm, hbn]
    · filter_upwards [hm, hn] with b hbm hbn
      have key : pairWord p q ⌊a.2 + shift a.1.1⌋ * (pairWord p q ⌊a.2 - shift a.1.1⌋)⁻¹ =
          word p q ⌊a.2 - shift a.1.1⌋ * (word p q (⌊a.2 + shift a.1.1⌋ - 1))⁻¹ := by
        rw [h0, shift_zero]
        have : ⌊a.2 + -3 / 4⌋ = ⌊a.2 - -3 / 4⌋ - 1 ∨ ⌊a.2 + -3 / 4⌋ = ⌊a.2 - -3 / 4⌋ - 2 := by
          have e₁ := Int.floor_le (a.2 - -3 / 4)
          have e₂ := Int.lt_floor_add_one (a.2 - -3 / 4)
          have e₃ := Int.floor_le (a.2 + -3 / 4)
          have e₄ := Int.lt_floor_add_one (a.2 + -3 / 4)
          have e₅ : ⌊a.2 + -3 / 4⌋ < ⌊a.2 - -3 / 4⌋ := by
            have : (⌊a.2 + -3 / 4⌋ : ℝ) < ⌊a.2 - -3 / 4⌋ := by linarith
            exact_mod_cast this
          have e₆ : ⌊a.2 - -3 / 4⌋ - 3 < ⌊a.2 + -3 / 4⌋ := by
            have : (⌊a.2 - -3 / 4⌋ - 3 : ℝ) < ⌊a.2 + -3 / 4⌋ := by linarith
            exact_mod_cast this
          omega
        rcases this with h | h
        · rw [h, pairWord_sub_one_mul_inv h₁, sub_sub]
          rfl
        · rw [h, pairWord_sub_two_mul_inv h₁ h₂, sub_sub]
          rfl
      rw [transition, transition, if_neg h0.not_lt, hbm, hbn]
      split_ifs
      · exact key
      · rfl
    · filter_upwards [hm, hn, hy.eventually (lt_mem_nhds h0)] with b hbm hbn hb
      rw [transition, transition, if_neg hb.not_gt, if_neg h0.not_gt, hbm, hbn]
  · filter_upwards [hy.abs.eventually (lt_mem_nhds (not_le.1 ha))] with b hb
    rw [transition_of_one_le_abs p q hb.le, transition_of_one_le_abs p q (not_le.1 ha).le]

end Sheet

/-- The parametrisation of the trochoid has period `30`. -/
theorem periodic_param : Function.Periodic param 30 := fun t => by
  have h : 2 * π * (t + 30) = 2 * π * t + (30 : ℕ) * (2 * π) := by
    push_cast
    ring
  rw [param, param, h, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi, add_sub_right_comm,
    AddCircle.coe_add_period]

/-- The parametrisation of the trochoid is continuous. -/
theorem continuous_param : Continuous param := by
  unfold param
  exact Continuous.prodMk (by fun_prop) ((AddCircle.continuous_mk' 30).comp (by fun_prop))

/-- The trochoid is compact. -/
theorem isCompact_knot : IsCompact knot := by
  rw [knot, ← periodic_param.image_Icc (by norm_num) 0]
  exact isCompact_Icc.image continuous_param

/-- The points from which no vertical shift by a number in `T` leads to the trochoid. -/
def clear (T : Set ℝ) : Set SolidTorus :=
  {v | ∀ t ∈ T, ((v.1.1, v.1.2 + t), v.2) ∉ knot}

/-- If the set `T` is closed, `clear T` is open. -/
theorem isOpen_clear {T : Set ℝ} (hT : IsClosed T) : IsOpen (clear T) := by
  have h : IsClosed {v : SolidTorus | v.1.1 = 0 ∧ -v.1.2 ∈ T ∧ v.2 = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).inter
      ((hT.preimage (by fun_prop)).inter (isClosed_eq (by fun_prop) continuous_const))
  convert (h.add_left_of_isCompact isCompact_knot).isOpen_compl using 1
  rw [eq_compl_comm]
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro - ⟨v, hv, w, ⟨h₁, h₂, h₃⟩, rfl⟩ h
    refine h _ h₂ ?_
    convert hv using 1
    exact Prod.ext (Prod.ext (by simp [h₁]) (by simp)) (by simp [h₃])
  · obtain ⟨t, ht, h⟩ := not_forall₂.1 hv
    exact ⟨_, not_not.1 h, ((0, -t), 0), ⟨rfl, by simpa using ht, rfl⟩, by simp⟩

section Cocycle

variable {G : Type*} [Group G] {p q : G}

/-- The functions on the three charts, in the coordinates `((y, z), x)` of the universal covering of
the solid torus. -/
noncomputable def chartFun (p q : G) : Fin 3 → (ℝ × ℝ) × ℝ → G :=
  ![fun a => transition p q a.1.1 a.2, fun _ => 1, fun a => middle p q a.1.1 a.2]

/-- The points with no point of the trochoid above them, the points with no point of it below them,
and the points between the two rows. -/
def chart : Fin 3 → Set SolidTorus :=
  ![clear (Ici 0), clear (Iic 0), {v | |v.1.2| < |height v.1.1|}]

/-- The charts are open. -/
theorem isOpen_chart (i : Fin 3) : IsOpen (chart i) := by
  have := continuous_height
  fin_cases i
  exacts [isOpen_clear isClosed_Ici, isOpen_clear isClosed_Iic,
    isOpen_lt (by fun_prop) (by fun_prop)]

/-- The points between the rows: for negative `y` the second row is the upper one, and for positive
`y` the first. -/
theorem abs_le_one_and_of_abs_lt_height {y z : ℝ} (h : |z| < |height y|) :
    |y| ≤ 1 ∧ (y < 0 ∧ |z| < height y ∨ 0 < y ∧ |z| < -height y) := by
  have hs := sqrt_nonneg (1 - y ^ 2)
  have hh : height y = -(y * √(1 - y ^ 2)) := rfl
  refine ⟨not_lt.1 fun hy => ?_, ?_⟩
  · have : 1 - y ^ 2 ≤ 0 := by nlinarith [sq_abs y]
    rw [hh, sqrt_eq_zero_of_nonpos this, mul_zero, neg_zero, abs_zero] at h
    exact (abs_nonneg z).not_gt h
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · have h0 : 0 ≤ height y := by nlinarith
      exact .inl ⟨hy, by rwa [abs_of_nonneg h0] at h⟩
    · rw [hh, zero_mul, neg_zero, abs_zero] at h
      exact absurd h (abs_nonneg z).not_gt
    · have h0 : height y ≤ 0 := by nlinarith
      exact .inr ⟨hy, by rwa [abs_of_nonpos h0] at h⟩

/-- If the second row can be reached by a vertical shift in `T`, a point of `clear T` is not over
it. -/
theorem add_ne_of_mem_clear {T : Set ℝ} {a : (ℝ × ℝ) × ℝ}
    (h : (a.1, (a.2 : AddCircle (30 : ℝ))) ∈ clear T) (hy : |a.1.1| ≤ 1)
    (hT : height a.1.1 - a.1.2 ∈ T) (k : ℤ) : a.2 + shift a.1.1 ≠ k := fun hk =>
  h _ hT (mk_mem_knot_iff.2 ⟨hy, k, .inr ⟨by linarith, by ring⟩⟩)

/-- If the first row can be reached by a vertical shift in `T`, a point of `clear T` is not over
it. -/
theorem sub_ne_of_mem_clear {T : Set ℝ} {a : (ℝ × ℝ) × ℝ}
    (h : (a.1, (a.2 : AddCircle (30 : ℝ))) ∈ clear T) (hy : |a.1.1| ≤ 1)
    (hT : -height a.1.1 - a.1.2 ∈ T) (k : ℤ) : a.2 - shift a.1.1 ≠ k := fun hk =>
  h _ hT (mk_mem_knot_iff.2 ⟨hy, k, .inl ⟨by linarith, by ring⟩⟩)

/-- The quotient of the functions of two charts is locally constant on the intersection. -/
theorem eventually_chartFun (h₁ : p * q * p = q * p * p * q) (h₂ : q * p * q = p * q * q * p)
    {i j : Fin 3} {a : (ℝ × ℝ) × ℝ} (hi : (a.1, (a.2 : AddCircle (30 : ℝ))) ∈ chart i)
    (hj : (a.1, (a.2 : AddCircle (30 : ℝ))) ∈ chart j) :
    ∀ᶠ b in 𝓝 a, chartFun p q j b * (chartFun p q i b)⁻¹ =
      chartFun p q j a * (chartFun p q i a)⁻¹ := by
  wlog hij : i ≤ j
  · filter_upwards [this h₁ h₂ hj hi (le_of_not_ge hij)] with b hb
    rw [← inv_inj, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, hb]
  rcases hij.eq_or_lt with rfl | hij
  · exact .of_forall fun b => by rw [mul_inv_cancel, mul_inv_cancel]
  have hs := continuous_shift
  have hy : ContinuousAt (fun b : (ℝ × ℝ) × ℝ => b.1.1) a := by fun_prop
  have hm := eventually_floor_eq (f := fun b : (ℝ × ℝ) × ℝ => b.2 + shift b.1.1) (a := a)
    (by fun_prop)
  have hn := eventually_floor_eq (f := fun b : (ℝ × ℝ) × ℝ => b.2 - shift b.1.1) (a := a)
    (by fun_prop)
  obtain ⟨rfl, rfl⟩ | ⟨hi', rfl⟩ : (i = 0 ∧ j = 1) ∨ ((i = 0 ∨ i = 1) ∧ j = 2) := by omega
  · have h : ∀ᶠ b in 𝓝 a, transition p q b.1.1 b.2 = transition p q a.1.1 a.2 := by
      refine eventually_transition_eq h₁ h₂ fun h k => ⟨?_, ?_⟩
      · exact (le_total 0 (-height a.1.1 - a.1.2)).elim (fun h0 => sub_ne_of_mem_clear hi h h0 k)
          fun h0 => sub_ne_of_mem_clear hj h h0 k
      · exact (le_total 0 (height a.1.1 - a.1.2)).elim (fun h0 => add_ne_of_mem_clear hi h h0 k)
          fun h0 => add_ne_of_mem_clear hj h h0 k
    filter_upwards [h] with b hb
    change 1 * (transition p q _ _)⁻¹ = 1 * (transition p q _ _)⁻¹
    rw [hb]
  · obtain ⟨h, ⟨h0, hz⟩ | ⟨h0, hz⟩⟩ := abs_le_one_and_of_abs_lt_height hj
    · have hz' := abs_lt.1 hz
      rcases hi' with rfl | rfl
      · filter_upwards [hy.eventually (gt_mem_nhds h0), hm (add_ne_of_mem_clear hi h (by
          rw [mem_Ici]; linarith))] with b hb hb'
        change middle p q _ _ * (transition p q _ _)⁻¹ = middle p q _ _ * (transition p q _ _)⁻¹
        rw [middle, middle, transition, transition, if_pos hb, if_pos hb, if_pos h0, if_pos h0, hb']
        group
      · filter_upwards [hy.eventually (gt_mem_nhds h0), hn (sub_ne_of_mem_clear hi h (by
          rw [mem_Iic]; linarith))] with b hb hb'
        change middle p q _ _ * 1⁻¹ = middle p q _ _ * 1⁻¹
        rw [middle, middle, if_pos hb, if_pos h0, hb']
    · have hz' := abs_lt.1 hz
      rcases hi' with rfl | rfl
      · filter_upwards [hy.eventually (lt_mem_nhds h0), hn (sub_ne_of_mem_clear hi h (by
          rw [mem_Ici]; linarith))] with b hb hb'
        change middle p q _ _ * (transition p q _ _)⁻¹ = middle p q _ _ * (transition p q _ _)⁻¹
        rw [middle, middle, transition, transition, if_neg hb.not_gt, if_neg hb.not_gt,
          if_neg h0.not_gt, if_neg h0.not_gt, hb']
        group
      · filter_upwards [hy.eventually (lt_mem_nhds h0), hm (add_ne_of_mem_clear hi h (by
          rw [mem_Iic]; linarith))] with b hb hb'
        change middle p q _ _ * 1⁻¹ = middle p q _ _ * 1⁻¹
        rw [middle, middle, if_neg hb.not_gt, if_neg h0.not_gt, hb']

/-- The trochoid lies in the product of a square and the circle. -/
theorem abs_le_one_of_mem_knot {v : SolidTorus} (h : v ∈ knot) : |v.1.1| ≤ 1 ∧ |v.1.2| ≤ 1 := by
  obtain ⟨t, rfl⟩ := h
  simp only [param, abs_neg, abs_mul]
  exact ⟨abs_cos_le_one _, mul_le_one₀ (abs_sin_le_one _) (abs_nonneg _) (abs_cos_le_one _)⟩

/-- The height of the points of the trochoid, up to the sign. -/
theorem abs_eq_of_mem_knot {v : SolidTorus} (h : v ∈ knot) : |v.1.2| = |height v.1.1| := by
  obtain ⟨⟨y, z⟩, x⟩ := v
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨-, k, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := mk_mem_knot_iff.1 h
  · exact abs_neg _
  · rfl

/-- The charts cover the complement of the trochoid. -/
theorem exists_mem_chart {v : SolidTorus} (hv : v ∉ knot) : ∃ i, v ∈ chart i := by
  by_contra! h
  obtain ⟨t, ht, h₁⟩ := not_forall₂.1 (h 0)
  obtain ⟨s, hs, h₂⟩ := not_forall₂.1 (h 1)
  rw [not_not] at h₁ h₂
  have ht' : t ≠ 0 := by
    rintro rfl
    simp [hv] at h₁
  have hs' : s ≠ 0 := by
    rintro rfl
    simp [hv] at h₂
  have h₃ : |v.1.2 + t| = |height v.1.1| := abs_eq_of_mem_knot h₁
  have h₄ : |v.1.2 + s| = |height v.1.1| := abs_eq_of_mem_knot h₂
  have h₅ : |v.1.2| < |height v.1.1| := abs_lt.2 ⟨?_, ?_⟩
  · exact h 2 h₅
  · linarith [(abs_le.1 h₄.le).1, lt_of_le_of_ne hs hs']
  · linarith [(abs_le.1 h₃.le).2, lt_of_le_of_ne ht ht'.symm]

/-- The function on the neighbourhood of infinity. -/
noncomputable def farFun (p q : G) (a : (ℝ × ℝ) × ℝ) : G :=
  if a.1.2 ≤ 0 then 1 else transition p q a.1.1 a.2

/-- Far from the trochoid the function on the neighbourhood of infinity is locally the function of
one of the charts. -/
theorem exists_eventually_farFun (p q : G) {a : (ℝ × ℝ) × ℝ} (ha : 1 < |a.1.1| ∨ 1 < |a.1.2|) :
    ∃ i, (a.1, (a.2 : AddCircle (30 : ℝ))) ∈ chart i ∧
      ∀ᶠ b in 𝓝 a, farFun p q b = chartFun p q i b := by
  have hy : ContinuousAt (fun b : (ℝ × ℝ) × ℝ => b.1.1) a := by fun_prop
  have hz : ContinuousAt (fun b : (ℝ × ℝ) × ℝ => b.1.2) a := by fun_prop
  rcases ha with ha | ha
  · refine ⟨1, fun t _ h => ha.not_ge (abs_le_one_of_mem_knot h).1, ?_⟩
    filter_upwards [hy.abs.eventually (lt_mem_nhds ha)] with b hb
    rw [farFun, transition_of_one_le_abs p q hb.le, ite_self]
    rfl
  · rcases lt_abs.1 ha with ha | ha
    · refine ⟨0, fun t (ht : 0 ≤ t) h => ?_, ?_⟩
      · have : a.1.2 + t ≤ 1 := (abs_le.1 (abs_le_one_of_mem_knot h).2).2
        linarith
      · filter_upwards [hz.eventually (lt_mem_nhds (one_pos.trans ha))] with b hb
        exact if_neg hb.not_ge
    · refine ⟨1, fun t (ht : t ≤ 0) h => ?_, ?_⟩
      · have : -1 ≤ a.1.2 + t := (abs_le.1 (abs_le_one_of_mem_knot h).2).1
        linarith
      · filter_upwards [hz.eventually (gt_mem_nhds (show a.1.2 < 0 by linarith))] with b hb
        exact if_pos hb.le

/-- The universal covering of the solid torus, as a map to the one-point compactification. -/
def toInfty (a : (ℝ × ℝ) × ℝ) : OnePoint SolidTorus :=
  ((a.1, (a.2 : AddCircle (30 : ℝ))) : SolidTorus)

/-- The covering is open. -/
theorem isOpenMap_toInfty : IsOpenMap toInfty :=
  isOpenEmbedding_coe.isOpenMap.comp (IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe)

/-- A periodic function on the covering comes from a function on the compactification. -/
theorem exists_forall_toInfty_eq {f : (ℝ × ℝ) × ℝ → G} (hf : ∀ w x, f (w, x + 30) = f (w, x)) :
    ∃ φ : OnePoint SolidTorus → G, ∀ a, φ (toInfty a) = f a :=
  ⟨fun v => v.elim 1 fun v => Function.Periodic.lift (f := fun x => f (v.1, x)) (hf v.1) v.2,
    fun _ => rfl⟩

/-- **The cocycle of the trochoid.**  For elements `p` and `q` of a group with `p q p = q p p q` and
`q p q = p q q p` such that the functions on the charts have period `30`, there is a cocycle on the
paths in the complement of the trochoid in the one-point compactification whose value on a path in
a chart is the increment of the function of the chart. -/
theorem exists_isCocycleOn (h₁ : p * q * p = q * p * p * q) (h₂ : q * p * q = p * q * q * p)
    (hf : ∀ i w x, chartFun p q i (w, x + 30) = chartFun p q i (w, x)) :
    ∃ Ψ : ∀ v w : OnePoint SolidTorus, Path v w → G,
      VanKampen.IsCocycleOn ((↑) '' knot : Set (OnePoint SolidTorus))ᶜ Ψ ∧
        ∀ i a b (γ : Path (toInfty a) (toInfty b)),
          (∀ t, γ t ∈ ((↑) '' chart i : Set (OnePoint SolidTorus))) →
            Ψ _ _ γ = (chartFun p q i a)⁻¹ * chartFun p q i b := by
  have hf' : ∀ w x, farFun p q (w, x + 30) = farFun p q (w, x) := fun w x =>
    ite_congr rfl (fun _ => rfl) fun _ => hf 0 w x
  choose φ hφ using fun i => exists_forall_toInfty_eq (hf i)
  obtain ⟨φ', hφ'⟩ := exists_forall_toInfty_eq hf'
  let B : Set SolidTorus := Metric.closedBall 0 1 ×ˢ univ
  have hB : IsCompact B := (isCompact_closedBall _ _).prod isCompact_univ
  have hmemB : ∀ {v : SolidTorus}, v ∉ B → 1 < |v.1.1| ∨ 1 < |v.1.2| := fun {v} hv => by
    by_contra! h
    exact hv ⟨mem_closedBall_zero_iff.2 (max_le h.1 h.2), trivial⟩
  let U : Option (Fin 3) → Set (OnePoint SolidTorus) := fun i =>
    i.elim ((↑) '' B)ᶜ fun i => (↑) '' chart i
  have hU : ∀ i, IsOpen (U i) := by
    rintro (_ | i)
    · exact isOpen_compl_image_coe.2 ⟨hB.isClosed, hB⟩
    · exact isOpen_image_coe.2 (isOpen_chart i)
  let f : Option (Fin 3) → OnePoint SolidTorus → G := fun i => i.elim φ' φ
  have key : ∀ i j, ∀ v ∈ U i ∩ U j, ∀ᶠ w in 𝓝 v, f j w * (f i w)⁻¹ = f j v * (f i v)⁻¹ := by
    have hloc : ∀ i a, toInfty a ∈ U i → ∃ j, (a.1, (a.2 : AddCircle (30 : ℝ))) ∈ chart j ∧
        ∀ᶠ b in 𝓝 a, f i (toInfty b) = chartFun p q j b := by
      rintro (_ | i) a ha
      · obtain ⟨j, hj, h⟩ := exists_eventually_farFun p q (a := a)
          (hmemB fun h => ha (mem_image_of_mem _ h))
        exact ⟨j, hj, h.mono fun b hb => (hφ' b).trans hb⟩
      · exact ⟨i, coe_injective.mem_set_image.1 ha, .of_forall fun b => hφ i b⟩
    rintro i j v ⟨hi, hj⟩
    induction v using OnePoint.rec with
    | infty =>
      obtain rfl : i = j := by
        rcases i with - | i
        · rcases j with - | j
          · rfl
          · exact absurd hj infty_notMem_image_coe
        · exact absurd hi infty_notMem_image_coe
      exact .of_forall fun w => by rw [mul_inv_cancel, mul_inv_cancel]
    | coe v =>
      obtain ⟨w, x⟩ := v
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨i', hi', hi⟩ := hloc i (w, x) hi
      obtain ⟨j', hj', hj⟩ := hloc j (w, x) hj
      refine isOpenMap_toInfty.nhds_le (w, x) (eventually_map.2 ?_)
      filter_upwards [hi, hj, eventually_chartFun h₁ h₂ hi' hj'] with b hib hjb hb
      change f j (toInfty b) * (f i (toInfty b))⁻¹ = f j (toInfty (w, x)) * (f i (toInfty (w, x)))⁻¹
      rw [hib, hjb, hb, hi.self_of_nhds, hj.self_of_nhds]
  obtain ⟨Ψ, hΨ, h⟩ := VanKampen.exists_isCocycleOn_iUnion hU f key
  refine ⟨Ψ, hΨ.mono fun v hv => ?_, fun i a b γ hγ => ?_⟩
  · induction v using OnePoint.rec with
    | infty => exact mem_iUnion.2 ⟨none, infty_notMem_image_coe⟩
    | coe v =>
      obtain ⟨i, hi⟩ := exists_mem_chart fun h => hv (mem_image_of_mem _ h)
      exact mem_iUnion.2 ⟨Option.some i, mem_image_of_mem _ hi⟩
  · rw [h (Option.some i) γ hγ]
    exact congr_arg₂ _ (congr_arg _ (hφ i a)) (hφ i b)

/-- The functions on the charts have period `30` if `p q` has order five and `p q p` order three. -/
theorem chartFun_add_thirty (h₃ : (p * q) ^ 5 = 1) (h₄ : (p * q * p) ^ 3 = 1) (i : Fin 3)
    (w : ℝ × ℝ) (x : ℝ) : chartFun p q i (w, x + 30) = chartFun p q i (w, x) := by
  have h₅ : ∀ s : ℝ, ⌊x + 30 + s⌋ = ⌊x + s⌋ + 30 := fun s => by
    rw [add_right_comm, ← Int.floor_add_ofNat]
  have h₆ : ∀ s : ℝ, ⌊x + 30 - s⌋ = ⌊x - s⌋ + 30 := fun s => h₅ (-s)
  have h₇ : ∀ k : ℤ, word p q (k + 30 - 1) = word p q (k - 1) := fun k => by
    rw [← word_add_thirty h₃ (k - 1)]
    congr 1
    ring
  fin_cases i
  · change transition p q w.1 (x + 30) = transition p q w.1 x
    rw [transition, transition, h₅, h₆, h₇, word_add_thirty h₃, pairWord_add_thirty h₄,
      pairWord_add_thirty h₄]
  · rfl
  · change middle p q w.1 (x + 30) = middle p q w.1 x
    rw [middle, middle, h₅, h₆, h₇, pairWord_add_thirty h₄]

/-- The covering is continuous. -/
theorem continuous_toInfty : Continuous toInfty :=
  continuous_coe.comp (continuous_id.prodMap (AddCircle.continuous_mk' 30))

/-- The value of the transition function at one point over the trochoid. -/
theorem transition_zero_zero (p q : G) : transition p q 0 0 = p * q := by
  rw [transition, if_neg (lt_irrefl _), shift_zero,
    show ⌊(0 : ℝ) - -3 / 4⌋ = 2 * 0 by rw [Int.floor_eq_iff]; norm_num,
    show ⌊(0 : ℝ) + -3 / 4⌋ - 1 = 2 * -1 by rw [sub_eq_iff_eq_add, Int.floor_eq_iff]; norm_num,
    word_two_mul, word_two_mul, zpow_zero, one_mul, zpow_neg_one, inv_inv]

/-- A segment above the trochoid, from a point over it to a point before it. -/
theorem joinedIn_chart_zero :
    JoinedIn {a : (ℝ × ℝ) × ℝ | (a.1, (a.2 : AddCircle (30 : ℝ))) ∈ chart 0}
      ((0, 2), 0) ((-2, 2), 0) := by
  have h : Convex ℝ {a : (ℝ × ℝ) × ℝ | a.1.2 = 2} :=
    convex_hyperplane (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ (ℝ × ℝ) ℝ).isLinear 2
  refine .of_segment_subset ((h.segment_subset rfl rfl).trans fun a ha t ht hk => ?_)
  have h₁ : a.1.2 + t ≤ 1 := (abs_le.1 (abs_le_one_of_mem_knot hk).2).2
  have h₂ : a.1.2 = 2 := ha
  have h₃ : 0 ≤ t := ht
  linarith

/-- Three segments with nothing below them: down before the trochoid, along below it, and up between
its strands. -/
theorem joinedIn_chart_one :
    JoinedIn {a : (ℝ × ℝ) × ℝ | (a.1, (a.2 : AddCircle (30 : ℝ))) ∈ chart 1}
      ((-2, 2), 0) ((0, 2), 0) := by
  have h₁ : Convex ℝ {a : (ℝ × ℝ) × ℝ | a.1.1 = -2} :=
    convex_hyperplane (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ (ℝ × ℝ) ℝ).isLinear (-2)
  have h₂ : Convex ℝ {a : (ℝ × ℝ) × ℝ | a.1.2 = -2} :=
    convex_hyperplane (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ (ℝ × ℝ) ℝ).isLinear (-2)
  have h₃ : Convex ℝ {a : (ℝ × ℝ) × ℝ | a.1.1 = 0} :=
    convex_hyperplane (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ (ℝ × ℝ) ℝ).isLinear 0
  have h₄ : Convex ℝ {a : (ℝ × ℝ) × ℝ | a.2 = 0} :=
    convex_hyperplane (LinearMap.snd ℝ (ℝ × ℝ) ℝ).isLinear 0
  have e₁ : JoinedIn {a : (ℝ × ℝ) × ℝ | (a.1, (a.2 : AddCircle (30 : ℝ))) ∈ chart 1}
      ((-2, 2), 0) ((-2, -2), 0) := by
    refine .of_segment_subset ((h₁.segment_subset rfl rfl).trans fun a ha t _ hk => ?_)
    have h₅ : -1 ≤ a.1.1 := (abs_le.1 (abs_le_one_of_mem_knot hk).1).1
    have h₆ : a.1.1 = -2 := ha
    linarith
  have e₂ : JoinedIn {a : (ℝ × ℝ) × ℝ | (a.1, (a.2 : AddCircle (30 : ℝ))) ∈ chart 1}
      ((-2, -2), 0) ((0, -2), 0) := by
    refine .of_segment_subset ((h₂.segment_subset rfl rfl).trans fun a ha t ht hk => ?_)
    have h₅ : -1 ≤ a.1.2 + t := (abs_le.1 (abs_le_one_of_mem_knot hk).2).1
    have h₆ : a.1.2 = -2 := ha
    have h₇ : t ≤ 0 := ht
    linarith
  refine e₁.trans (e₂.trans (.of_segment_subset (((h₃.inter h₄).segment_subset ⟨rfl, rfl⟩
    ⟨rfl, rfl⟩).trans fun a ⟨(h₅ : a.1.1 = 0), (h₆ : a.2 = 0)⟩ t _ hk => ?_)))
  obtain ⟨-, k, ⟨hk, -⟩ | ⟨hk, -⟩⟩ := mk_mem_knot_iff.1 hk
  · rw [h₅, h₆, shift_zero] at hk
    have : (4 * k : ℝ) = 3 := by linarith
    have : 4 * k = 3 := by exact_mod_cast this
    omega
  · rw [h₅, h₆, shift_zero] at hk
    have : (4 * k : ℝ) = -3 := by linarith
    have : 4 * k = -3 := by exact_mod_cast this
    omega

end Cocycle

/-- **A loop around strands of the trochoid** that is not null-homotopic in the complement of the
trochoid in the one-point compactification of the solid torus. -/
theorem exists_not_homotopic_refl :
    ∃ (x : ↥((↑) '' knot : Set (OnePoint SolidTorus))ᶜ) (γ : Path x x),
      (∀ s, (γ s : OnePoint SolidTorus) ≠ ∞) ∧ ¬γ.Homotopic (.refl x) := by
  let p : Equiv.Perm (Fin 5) := c[0, 1, 2, 3, 4]
  let q : Equiv.Perm (Fin 5) := c[0, 1, 3, 4, 2]
  obtain ⟨Ψ, hΨ, h⟩ := exists_isCocycleOn (p := p) (q := q) (by decide) (by decide)
    (chartFun_add_thirty (by decide +kernel) (by decide +kernel))
  obtain ⟨γ₀, h₀⟩ := joinedIn_chart_zero
  obtain ⟨γ₁, h₁⟩ := joinedIn_chart_one
  have hk : ∀ {T : Set ℝ}, 0 ∈ T → ∀ a : (ℝ × ℝ) × ℝ,
      (a.1, (a.2 : AddCircle (30 : ℝ))) ∈ clear T →
      toInfty a ∈ ((↑) '' knot : Set (OnePoint SolidTorus))ᶜ := fun hT a ha h => by
    have h0 := ha 0 hT
    rw [add_zero] at h0
    exact h0 (coe_injective.mem_set_image.1 h)
  have h₀' : ∀ t, γ₀.map continuous_toInfty t ∈ ((↑) '' knot : Set (OnePoint SolidTorus))ᶜ :=
    fun t => hk (mem_Ici.2 le_rfl) _ (h₀ t)
  have h₁' : ∀ t, γ₁.map continuous_toInfty t ∈ ((↑) '' knot : Set (OnePoint SolidTorus))ᶜ :=
    fun t => hk (mem_Iic.2 le_rfl) _ (h₁ t)
  refine ⟨_, ((γ₀.map continuous_toInfty).subtypeMk h₀').trans
    ((γ₁.map continuous_toInfty).subtypeMk h₁'), fun s => ?_, fun H => ?_⟩
  · rw [Path.trans_apply]
    split_ifs
    exacts [coe_ne_infty _, coe_ne_infty _]
  · have e := hΨ.toPathTransport.map_homotopic H
    rw [hΨ.toPathTransport.map_trans, hΨ.toPathTransport_subtypeMk, hΨ.toPathTransport_subtypeMk,
      h 0 _ _ _ fun t => ⟨_, h₀ t, rfl⟩, h 1 _ _ _ fun t => ⟨_, h₁ t, rfl⟩,
      PathTransport.map_refl] at e
    change (transition p q 0 0)⁻¹ * transition p q (-2) 0 * (1⁻¹ * 1) = 1 at e
    rw [transition_zero_zero, transition_of_one_le_abs p q (by norm_num)] at e
    revert e
    decide

end Disproofs.Trochoid

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
