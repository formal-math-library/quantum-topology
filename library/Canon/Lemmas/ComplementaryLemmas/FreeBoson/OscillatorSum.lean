import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Finsupp.Basic
import Mathlib.NumberTheory.ModularForms.DedekindEta

/-!
# The character of the states of the oscillators

A state of the oscillators `a_{-1}, a_{-2}, …` is a finitely supported family `n : ℕ →₀ ℕ`, with
`n k` the number of oscillators `a_{-(k + 1)}`.  A weight `x k` for each oscillator gives the
state the weight `∏ k, x k ^ n k`, and the sum of the weights of all states is the product of the
geometric series, `∏ k, (1 - x k)⁻¹`.
-/

namespace ComplementaryLemmas.OscillatorSum

open Filter Finset Topology
open scoped Real

/-- The weight of a state of the oscillators. -/
noncomputable def weight (x : ℕ → ℂ) (n : ℕ →₀ ℕ) : ℂ := n.prod fun k j => x k ^ j

/-- The states of the oscillators below `K`. -/
def below (K : ℕ) : Set (ℕ →₀ ℕ) := {n | ∀ k, K ≤ k → n k = 0}

/-- A state below `K + 1` is a state below `K` and a number of oscillators `K`. -/
noncomputable def belowSucc (K : ℕ) : below K × ℕ ≃ below (K + 1) where
  toFun p := ⟨p.1.1 + Finsupp.single K p.2, fun k hk => by
    rw [Finsupp.add_apply, p.1.2 k (by omega), Finsupp.single_eq_of_ne (by omega), add_zero]⟩
  invFun n := (⟨n.1.erase K, fun k hk => by
    rcases eq_or_ne k K with rfl | h
    · exact Finsupp.erase_same
    · rw [Finsupp.erase_ne h, n.2 k (by omega)]⟩, n.1 K)
  left_inv p := by
    refine Prod.ext (Subtype.ext (Finsupp.ext fun k => ?_)) ?_
    · rcases eq_or_ne k K with rfl | h
      · simp only [Finsupp.erase_same, p.1.2 k le_rfl]
      · simp only [Finsupp.erase_ne h, Finsupp.add_apply, Finsupp.single_eq_of_ne h, add_zero]
    · simp only [Finsupp.add_apply, p.1.2 K le_rfl, Finsupp.single_eq_same, zero_add]
  right_inv n := Subtype.ext (Finsupp.erase_add_single K n.1)

theorem weight_belowSucc (x : ℕ → ℂ) (K : ℕ) (p : below K × ℕ) :
    weight x (belowSucc K p) = weight x p.1 * x K ^ p.2 := by
  classical
  rw [belowSucc, Equiv.coe_fn_mk, weight, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun k j => x k ^ j) (pow_zero _), weight]

theorem hasSum_below {x : ℕ → ℂ} (hx : ∀ k, ‖x k‖ < 1) (K : ℕ) :
    Summable (fun n : below K => ‖weight x n‖) ∧
      HasSum (fun n : below K => weight x n) (∏ k ∈ range K, (1 - x k)⁻¹) := by
  induction K with
  | zero =>
    let _ : Unique (below 0) :=
      ⟨⟨⟨0, fun _ _ => rfl⟩⟩, fun n => Subtype.ext (Finsupp.ext fun k => n.2 k (Nat.zero_le k))⟩
    refine ⟨(hasSum_unique _).summable, ?_⟩
    have h : weight x (0 : ℕ →₀ ℕ) = 1 := Finsupp.prod_zero_index
    rw [prod_range_zero, ← h]
    exact hasSum_unique fun n : below 0 => weight x n
  | succ K ih =>
    have hg := hasSum_geometric_of_norm_lt_one (hx K)
    have hn : Summable fun j : ℕ => ‖x K ^ j‖ := by
      simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hx K)
    constructor
    · rw [← (belowSucc K).summable_iff]
      refine (ih.1.mul_norm hn).congr fun p => ?_
      rw [Function.comp_apply, weight_belowSucc]
    · rw [← (belowSucc K).hasSum_iff, prod_range_succ]
      have h1 : Summable fun p : below K × ℕ => weight x p.1 * x K ^ p.2 :=
        summable_mul_of_summable_norm (f := fun n : below K => weight x n) (g := fun j => x K ^ j)
          ih.1 hn
      have h2 := ih.2.mul hg h1
      simpa only [Function.comp_def, weight_belowSucc] using h2

theorem mem_below_iff {n : ℕ →₀ ℕ} {K : ℕ} : n ∈ below K ↔ ∀ k ∈ n.support, k < K :=
  ⟨fun h k hk => by
    by_contra hK
    exact Finsupp.mem_support_iff.1 hk (h k (by omega)),
  fun h k hk => by
    by_contra hn
    exact absurd (h k (Finsupp.mem_support_iff.2 hn)) (by omega)⟩

/-- Every finite set of states lies below some oscillator. -/
theorem exists_subset_below (s : Finset (ℕ →₀ ℕ)) : ∃ K, ∀ n ∈ s, n ∈ below K := by
  refine ⟨(s.sup fun n => n.support).sup id + 1, fun n hn => mem_below_iff.2 fun k hk => ?_⟩
  exact Nat.lt_succ_of_le (le_sup (f := id) (mem_sup.2 ⟨n, hn, hk⟩))

theorem norm_weight (x : ℕ → ℂ) (n : ℕ →₀ ℕ) :
    (‖weight x n‖ : ℂ) = weight (fun k => (‖x k‖ : ℂ)) n := by
  simp only [weight, Finsupp.prod, norm_prod, norm_pow, Complex.ofReal_prod, Complex.ofReal_pow]

/-- The weights of all states are summable. -/
theorem summable_norm_weight {x : ℕ → ℂ} {r : ℝ} (hr : r < 1) (hx : ∀ k, ‖x k‖ ≤ r)
    (hs : Summable fun k => ‖x k‖) : Summable fun n : ℕ →₀ ℕ => ‖weight x n‖ := by
  have h1 : 0 < 1 - r := sub_pos.2 hr
  have h2 : ∀ k, 0 < 1 - ‖x k‖ := fun k => sub_pos.2 ((hx k).trans_lt hr)
  refine summable_of_sum_le (c := Real.exp (∑' k, ‖x k‖ / (1 - r))) (fun _ => norm_nonneg _)
    fun s => ?_
  obtain ⟨K, hK⟩ := exists_subset_below s
  have h3 : HasSum (fun n : below K => ‖weight x n‖) (∏ k ∈ range K, (1 - ‖x k‖)⁻¹) := by
    rw [← Complex.hasSum_ofReal]
    simpa only [norm_weight, Complex.ofReal_prod, Complex.ofReal_inv, Complex.ofReal_sub,
      Complex.ofReal_one] using (hasSum_below (x := fun k => (‖x k‖ : ℂ)) (fun k => by
        rw [Complex.norm_real, norm_norm]; exact (hx k).trans_lt hr) K).2
  let φ : {n // n ∈ s} ↪ below K := ⟨fun n => ⟨n.1, hK n.1 n.2⟩, fun a b h =>
    Subtype.ext (congrArg (fun c : below K => (c : ℕ →₀ ℕ)) h)⟩
  calc ∑ n ∈ s, ‖weight x n‖ = ∑ n ∈ s.attach.map φ, ‖weight x n‖ := by
        rw [sum_map]; exact (sum_attach s fun n => ‖weight x n‖).symm
    _ ≤ ∏ k ∈ range K, (1 - ‖x k‖)⁻¹ := sum_le_hasSum _ (fun _ _ => norm_nonneg _) h3
    _ ≤ ∏ k ∈ range K, Real.exp (‖x k‖ / (1 - r)) := by
        refine prod_le_prod (fun k _ => (inv_pos.2 (h2 k)).le) fun k _ => ?_
        refine le_trans ?_ (Real.add_one_le_exp _)
        rw [inv_eq_one_div, div_le_iff₀ (h2 k)]
        have := div_mul_cancel₀ ‖x k‖ h1.ne'
        have h4 : 0 ≤ ‖x k‖ / (1 - r) := div_nonneg (norm_nonneg _) h1.le
        nlinarith [hx k, mul_nonneg h4 (sub_nonneg.2 (hx k))]
    _ = Real.exp (∑ k ∈ range K, ‖x k‖ / (1 - r)) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 ((hs.div_const _).sum_le_tsum _ fun k _ =>
        div_nonneg (norm_nonneg _) h1.le)

/-- The sum of the weights of all states is the product of the geometric series. -/
theorem hasSum_weight {x : ℕ → ℂ} {r : ℝ} (hr : r < 1) (hx : ∀ k, ‖x k‖ ≤ r)
    (hs : Summable fun k => ‖x k‖) : HasSum (weight x) (∏' k, (1 - x k))⁻¹ := by
  have hsum := summable_norm_weight hr hx hs
  have h1 : Tendsto (fun K => ∑' n, (below K).indicator (weight x) n) atTop
      (𝓝 (∑' n, weight x n)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun n => ?_) (.of_forall fun K n => ?_)
    · obtain ⟨K, hK⟩ := exists_subset_below {n}
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨K, fun L hL => ?_⟩)
      have hn : n ∈ below L := fun k hk => hK n (mem_singleton_self n) k (hL.trans hk)
      exact (Set.indicator_of_mem hn _).symm
    · exact norm_indicator_le_norm_self _ _
  have h2 : Summable fun k => ‖-x k‖ := by simpa only [norm_neg] using hs
  have h3 : Multipliable fun k => 1 - x k := by
    simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable h2
  have h4 : ∏' k, (1 - x k) ≠ 0 := by
    simp only [sub_eq_add_neg]
    refine tprod_one_add_ne_zero_of_summable (fun k h => ?_) h2
    have h5 : x k = 1 := by linear_combination -h
    exact absurd (hx k) (by rw [h5, norm_one]; exact not_le.2 hr)
  have h5 := h3.hasProd.tendsto_prod_nat.inv₀ h4
  have h6 : ∑' n, weight x n = (∏' k, (1 - x k))⁻¹ := by
    refine tendsto_nhds_unique h1 (h5.congr fun K => ?_)
    rw [← _root_.tsum_subtype, (hasSum_below (fun k => (hx k).trans_lt hr) K).2.tsum_eq,
      prod_inv_distrib]
  exact h6 ▸ hsum.of_norm.hasSum

/-- The level of a state: an oscillator `a_{-(k + 1)}` has level `k + 1`. -/
def level (n : ℕ →₀ ℕ) : ℕ := n.sum fun k j => (k + 1) * j

theorem weight_eta_q (τ : ℂ) (n : ℕ →₀ ℕ) :
    weight (fun k => ModularForm.eta_q k τ) n = Complex.exp (2 * π * Complex.I * τ * level n) := by
  simp only [weight, Finsupp.prod, level, Finsupp.sum, ModularForm.eta_q_eq_cexp, Nat.cast_sum,
    mul_sum, Complex.exp_sum, ← Complex.exp_nat_mul]
  refine prod_congr rfl fun k _ => congrArg Complex.exp ?_
  push_cast
  ring

/-- The character of the states of the oscillators is `q^{1/24} / η`. -/
theorem hasSum_level (τ : UpperHalfPlane) :
    Summable (fun n : ℕ →₀ ℕ => ‖Complex.exp (2 * π * Complex.I * τ * level n)‖) ∧
      HasSum (fun n : ℕ →₀ ℕ => Complex.exp (2 * π * Complex.I * τ * level n))
        (Complex.exp (2 * π * Complex.I * τ / 24) * (ModularForm.eta τ)⁻¹) := by
  have hr : ‖Function.Periodic.qParam 1 τ‖ < 1 := mod_cast UpperHalfPlane.norm_qParam_lt_one 1 τ
  have hx : ∀ k, ‖ModularForm.eta_q k τ‖ ≤ ‖Function.Periodic.qParam 1 τ‖ := fun k => by
    rw [norm_pow]
    exact pow_le_of_le_one (norm_nonneg _) hr.le k.succ_ne_zero
  have hs : Summable fun k => ‖ModularForm.eta_q k τ‖ := by
    simpa only [norm_neg] using ModularForm.summable_eta_q τ
  have h1 := summable_norm_weight hr hx hs
  have h2 := hasSum_weight hr hx hs
  simp only [weight_eta_q] at h1
  refine ⟨h1, ?_⟩
  rw [show (fun n : ℕ →₀ ℕ => Complex.exp (2 * π * Complex.I * τ * level n)) =
    weight fun k => ModularForm.eta_q k τ from funext fun n => (weight_eta_q τ n).symm]
  convert h2 using 1
  rw [ModularForm.eta, mul_inv, ← mul_assoc, Function.Periodic.qParam]
  norm_num

end ComplementaryLemmas.OscillatorSum
