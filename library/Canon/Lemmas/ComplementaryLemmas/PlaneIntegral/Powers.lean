import Canon.Lemmas.ComplementaryLemmas.PlaneIntegral.FinitePart
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Expansions in negative powers and a logarithm

The constant term of an expansion in a logarithm and finitely many negative powers is unique.
-/

open Filter Topology

noncomputable section

namespace ComplementaryLemmas.PlaneIntegral

/-- An expansion in a logarithm and negative powers that converges tends to zero. -/
theorem eq_zero_of_tendsto_powers {a c : ℂ} {s : Finset ℝ} {b : ℝ → ℂ} (hs : ∀ x ∈ s, 0 < x)
    (h : Tendsto (fun δ : ℝ => a * ((Real.log δ : ℝ) : ℂ) + ∑ x ∈ s, b x * ((δ ^ (-x) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 c)) : c = 0 := by
  induction s using Finset.induction_on_max with
  | empty =>
    refine (eq_zero_of_tendsto (a := a) (b := 0) (c := c) (h.congr fun δ => ?_)).2.2
    simp
  | insert m s hm ih =>
    have hm0 : 0 < m := hs m (Finset.mem_insert_self m s)
    have hms : m ∉ s := fun h' => (hm m h').false
    have hpow : ∀ y : ℝ, 0 < y → Tendsto (fun δ : ℝ => ((δ ^ y : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      fun y hy => by
        have h1 := (Real.continuousAt_rpow_const 0 y (Or.inr hy.le)).tendsto
        rw [Real.zero_rpow hy.ne'] at h1
        exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp
          (h1.mono_left nhdsWithin_le_nhds)
    have h1 := (hpow m hm0).mul h
    have h2 : Tendsto (fun δ : ℝ => a * ((Real.log δ * δ ^ m : ℝ) : ℂ) + (b m +
        ∑ x ∈ s, b x * ((δ ^ (m - x) : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 (a * 0 + (b m + ∑ x ∈ s, b x * 0))) :=
      Tendsto.add (Tendsto.const_mul a ((Complex.continuous_ofReal.tendsto' 0 0
        Complex.ofReal_zero).comp (tendsto_log_mul_rpow_nhdsGT_zero hm0))) (Tendsto.const_add _
          (tendsto_finsetSum s fun x hx => (hpow _ (sub_pos.2 (hm x hx))).const_mul _))
    have hbm : b m = 0 := by
      have h3 := tendsto_nhds_unique (h1.congr' ?_) h2
      · simpa using h3.symm
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        have h4 : ∀ x, ((δ ^ m : ℝ) : ℂ) * (b x * ((δ ^ (-x) : ℝ) : ℂ)) =
            b x * ((δ ^ (m - x) : ℝ) : ℂ) := fun x => by
          rw [sub_eq_add_neg, Real.rpow_add hδ]
          push_cast
          ring
        rw [Finset.sum_insert hms, mul_add, mul_add, Finset.mul_sum]
        simp only [h4, sub_self, Real.rpow_zero]
        push_cast
        ring
    refine ih (fun x hx => hs x (Finset.mem_insert_of_mem hx)) (h.congr fun δ => ?_)
    rw [Finset.sum_insert hms, hbm, zero_mul, zero_add]

/-- **The constant term is unique.** -/
theorem constantTerm_unique {F : ℝ → ℂ} {a a' c c' : ℂ} {s s' : Finset ℝ} {b b' : ℝ → ℂ}
    (hs : ∀ x ∈ s, 0 < x) (hs' : ∀ x ∈ s', 0 < x)
    (h : Tendsto (fun δ : ℝ => F δ - a * ((Real.log δ : ℝ) : ℂ) -
      ∑ x ∈ s, b x * ((δ ^ (-x) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 c))
    (h' : Tendsto (fun δ : ℝ => F δ - a' * ((Real.log δ : ℝ) : ℂ) -
      ∑ x ∈ s', b' x * ((δ ^ (-x) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 c')) : c = c' := by
  refine sub_eq_zero.1 (eq_zero_of_tendsto_powers (a := a' - a) (s := s ∪ s')
    (b := fun x => (if x ∈ s' then b' x else 0) - if x ∈ s then b x else 0)
    (fun x hx => (Finset.mem_union.1 hx).elim (hs x) (hs' x)) ((h.sub h').congr fun δ => ?_))
  simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_mem,
    Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
  ring

end ComplementaryLemmas.PlaneIntegral

end
