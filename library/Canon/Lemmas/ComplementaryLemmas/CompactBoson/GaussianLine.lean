import Canon.Lemmas.ComplementaryLemmas.CompactBoson.Derivative
import Canon.Lemmas.ComplementaryLemmas.CompactBoson.TwoPoint
import Mathlib.Topology.Order.Monotone

/-!
# The line of free bosons on circles

On a circle of radius at least `√2` the lowest power of the distance in the two-point functions of
the free boson gives the radius.  The topology of the line of radii is that of the convergence of the
correlators.
-/

open Filter Topology

noncomputable section

namespace ComplementaryLemmas.CompactBoson

variable {R R' : ℝ} {z w : ℂ}

/-- The modulus of the two-point function of a vertex operator and its inverse. -/
theorem norm_correlator_vertex (R : ℝ) (n : ℤ × ℤ) (hzw : z ≠ w) :
    ‖correlator R [(some n, z), (some (-n), w)]‖ =
      ‖z - w‖ ^ (-((momenta R (some n)).1 ^ 2 + (momenta R (some n)).2 ^ 2)) := by
  have h : marginalPoints [(some n, z), (some (-n), w)] = ∅ := by
    ext a
    simp [mem_marginalPoints]
  have h0 : ‖z - w‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hzw)
  have h1 : momenta R (some (-n)) = -momenta R (some n) := by
    simp [momenta, charge]
  have h2 : correlator R [(some n, z), (some (-n), w)] =
      pairFactor R (some n, z) (some (-n), w) := by
    simp [correlator, currentPart, h, charge, pairProd]
  rw [h2, pairFactor, h1]
  simp only [norm_mul, norm_zpow, norm_div, norm_neg, norm_one, one_zpow, mul_one,
    Complex.norm_real, norm_norm, div_self h0, Prod.fst_neg, Prod.snd_neg]
  rw [Real.norm_of_nonneg (by positivity)]
  congr 1
  ring

/-- The sum of the squares of the momenta. -/
theorem momenta_sq_add_sq (hR : R ≠ 0) (n : ℤ × ℤ) :
    (momenta R (some n)).1 ^ 2 + (momenta R (some n)).2 ^ 2 =
      2 * ((n.1 : ℝ) ^ 2 / R ^ 2 + (n.2 : ℝ) ^ 2 * R ^ 2 / 4) := by
  simp only [momenta, charge, Option.getD_some, FreeBoson.momentumWinding, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk]
  field_simp
  ring

/-- The lowest weight of a charged vertex operator on a circle of radius at least `√2`. -/
theorem le_momenta_sq (hR : 2 ≤ R ^ 2) {n : ℤ × ℤ} (hn : n ≠ 0) :
    2 / R ^ 2 ≤ (momenta R (some n)).1 ^ 2 + (momenta R (some n)).2 ^ 2 := by
  have h0 : 0 < R ^ 2 := by linarith
  have hsq : ∀ k : ℤ, k ≠ 0 → (1 : ℝ) ≤ (k : ℝ) ^ 2 := fun k hk =>
    (one_le_sq_iff_one_le_abs _).2 (mod_cast Int.one_le_abs hk)
  rw [momenta_sq_add_sq (fun h => by simp [h] at h0)]
  rw [show 2 / R ^ 2 = 2 * (1 / R ^ 2) by ring]
  gcongr
  by_cases h1 : n.1 = 0
  · have h2 : n.2 ≠ 0 := fun h2 => hn (Prod.ext h1 h2)
    have h3 := hsq n.2 h2
    rw [h1, div_le_iff₀ h0, Int.cast_zero, zero_pow two_ne_zero, zero_div, zero_add]
    calc (1 : ℝ) ≤ R ^ 2 * R ^ 2 / 4 := by nlinarith
      _ ≤ (n.2 : ℝ) ^ 2 * (R ^ 2 * R ^ 2 / 4) := le_mul_of_one_le_left (by positivity) h3
      _ = (n.2 : ℝ) ^ 2 * R ^ 2 / 4 * R ^ 2 := by ring
  · have h3 := hsq n.1 h1
    calc 1 / R ^ 2 ≤ (n.1 : ℝ) ^ 2 / R ^ 2 := by gcongr
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

/-- Two-point functions of the product of the currents with vertex operators vanish. -/
theorem correlator_none_some (R : ℝ) (n : ℤ × ℤ) (z w : ℂ) :
    correlator R [(none, z), (some n, w)] = 0 := by
  by_cases hn : n = 0
  · subst hn
    have h1 : marginalPoints [((some 0 : Label), w)] = ∅ := by
      ext a
      simp [mem_marginalPoints]
    have h2 := currentPart_cons_none (p := fun f => (momenta R f).1) (l := [(some 0, w)]) (z := z)
      (by simp [momenta, charge]) (by simp)
    rw [h1, Finset.sum_empty, add_zero] at h2
    rw [correlator_cons_none R z (by simp [charge]), h2]
    simp [current, momenta, charge]
  · simp [correlator, charge, hn]

/-- The lowest power of the distance in the two-point functions. -/
theorem le_of_norm_correlator_eq (hR : 2 ≤ R ^ 2) {e : ℝ} (he : 0 < e) (he' : e < 4) {a b : Label}
    (h : ‖correlator R [(a, 1), (b, 3)]‖ = 2 ^ (-e)) : 2 / R ^ 2 ≤ e := by
  have h13 : (1 : ℂ) ≠ 3 := by norm_num
  have h2 : ‖(1 : ℂ) - 3‖ = 2 := by norm_num
  have h0 : ‖correlator R [(a, 1), (b, 3)]‖ ≠ 0 := h ▸ (by positivity)
  rcases a with _ | n <;> rcases b with _ | k
  · have h3 : (2 : ℝ) ^ (-e) = 2 ^ (-4 : ℝ) := by
      rw [← h, correlator_none_none R h13, h2, norm_inv, Complex.norm_real,
        Real.rpow_neg two_pos.le]
      norm_num
    exact (he'.ne (neg_injective ((Real.rpow_right_inj two_pos (by norm_num)).1 h3))).elim
  · exact (h0 (by rw [correlator_none_some, norm_zero])).elim
  · exact (h0 (by rw [correlator_perm R (List.Perm.swap _ _ _), correlator_none_some,
      norm_zero])).elim
  · by_cases hnk : k = -n
    · subst hnk
      rw [norm_correlator_vertex R n h13, h2, Real.rpow_right_inj two_pos (by norm_num),
        neg_inj] at h
      refine h ▸ le_momenta_sq hR fun hn => he.ne' ?_
      rw [← h, hn]
      simp [momenta, charge]
    · refine (h0 ?_).elim
      have h3 : n + k ≠ 0 := fun h3 => hnk (eq_neg_of_add_eq_zero_right h3)
      simp [correlator, charge, h3]

/-- The modulus of the two-point function of the first electric vertex operator. -/
theorem norm_correlator_electric (hR : R ≠ 0) :
    ‖correlator R [(some (1, 0), 1), (some (-(1, 0)), 3)]‖ = 2 ^ (-(2 / R ^ 2)) := by
  rw [norm_correlator_vertex R _ (by norm_num : (1 : ℂ) ≠ 3), momenta_sq_add_sq hR,
    show ‖(1 : ℂ) - 3‖ = 2 by norm_num]
  congr 2
  simp
  ring

/-- The correlators are continuous in the radius. -/
theorem continuousOn_correlator {l : List (Label × ℂ)} (hl : l.Pairwise fun q r => q.2 ≠ r.2) :
    ContinuousOn (fun R => correlator R l) (Set.Ioi 0) := by
  have h : Continuous fun t => correlator (Real.exp t) l :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_correlator hl t).continuousAt
  refine (h.comp_continuousOn
    (Real.continuousOn_log.mono fun R hR => (ne_of_gt hR : R ≠ 0))).congr fun R hR => ?_
  rw [Function.comp_apply, Real.exp_log hR]

/-- **The topology of the line of radii is that of the convergence of the correlators**, tested on
any set of configurations with the two-point function of the first electric vertex operator. -/
theorem isInducing_correlator {C : Set (List (Label × ℂ))}
    (hC : ∀ l ∈ C, l.Pairwise fun q r => q.2 ≠ r.2)
    (h0 : [(some (1, 0), 1), (some (-(1, 0)), 3)] ∈ C) :
    IsInducing fun (R : Set.Ici √2) (l : C) => correlator R l := by
  have hpos : ∀ R : Set.Ici √2, (0 : ℝ) < R := fun R => lt_of_lt_of_le (by positivity) R.2
  have h1 : Continuous fun (R : Set.Ici √2) (l : C) => correlator R l :=
    continuous_pi fun l => (continuousOn_correlator (hC l l.2)).comp_continuous
      continuous_subtype_val hpos
  have h2 : Continuous fun F : C → ℂ => ‖F ⟨_, h0⟩‖ := by fun_prop
  refine IsInducing.of_comp h1 h2 ?_
  have h3 : StrictMono ((fun F : C → ℂ => ‖F ⟨_, h0⟩‖) ∘
      fun (R : Set.Ici √2) (l : C) => correlator R l) := fun R S hRS => by
    simp only [Function.comp_apply]
    rw [norm_correlator_electric (hpos R).ne', norm_correlator_electric (hpos S).ne']
    have := hpos R
    have hRS' : (R : ℝ) < S := hRS
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg (by gcongr))
  have : PreconnectedSpace (Set.Ici √2) := Subtype.preconnectedSpace isPreconnected_Ici
  exact (h3.isEmbedding_of_ordConnected (isPreconnected_range (h2.comp h1)).ordConnected).isInducing

end ComplementaryLemmas.CompactBoson
