/-
The exponential decay of the energy of a holomorphic curve near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.EnergyTail
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Gap

/-!
# The decay of the energy

If the covers of a closed orbit are nondegenerate, the energy of a holomorphic curve above a slice
is bounded by that of the slice. So the energy decays exponentially.

## Main results

* `EmbeddedContact.Ends.IsSheeted.exists_integral_le_slice`: the energy is bounded by that of a
  slice.
* `EmbeddedContact.Ends.IsSheeted.exists_integral_le`: the energy decays exponentially.
-/

open Complex Filter Topology Function Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace EmbeddedContact.Ends

/-- **Exponential decay** of a function whose integral far out is bounded by that over the interval
of length one before. -/
theorem exists_integral_le_exp {U : ℝ → ℝ} {a C : ℝ} (hC : 0 < C) (h0 : ∀ s, 0 ≤ U s)
    (hi : ∀ b c, a ≤ b → b ≤ c → IntervalIntegrable U volume b c)
    (h : ∀ s T, a + 1 ≤ s → s ≤ T → ∫ t in s..T, U t ≤ C * ∫ t in (s - 1)..s, U t) :
    ∃ B κ : ℝ, 0 < κ ∧ ∀ s, a + 1 ≤ s → ∫ t in s..(s + 1), U t ≤ B * Real.exp (-κ * s) := by
  set q := C / (1 + C) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have h1 (s T : ℝ) (hs : a + 1 ≤ s) (hT : s ≤ T) :
      ∫ t in s..T, U t ≤ q * ∫ t in (s - 1)..T, U t := by
    have h2 := h s T hs hT
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hi (s - 1) s (by linarith)
      (by linarith)) (hi s T (by linarith) hT)
    rw [hq, div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← h3]
    linarith
  have h2 (n : ℕ) (T : ℝ) (hT : a + 1 + n ≤ T) :
      ∫ t in (a + 1 + n)..T, U t ≤ q ^ n * (C * ∫ t in a..(a + 1), U t) := by
    induction n with
    | zero => simpa using h (a + 1) T le_rfl (by simpa using hT)
    | succ n ih =>
      push_cast at hT ⊢
      have h4 := h1 (a + 1 + (n + 1)) T (by linarith [n.cast_nonneg (α := ℝ)]) hT
      rw [show a + 1 + ((n : ℝ) + 1) - 1 = a + 1 + n by ring] at h4
      refine h4.trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (by linarith)) hq0.le
  have hI : 0 ≤ ∫ t in a..(a + 1), U t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => h0 t
  refine ⟨C * (∫ t in a..(a + 1), U t) * Real.exp (-Real.log q * (a + 2)), -Real.log q,
    neg_pos.2 (Real.log_neg hq0 hq1), fun s hs => ?_⟩
  set n := ⌊s - (a + 1)⌋₊
  have hn : (n : ℝ) ≤ s - (a + 1) := Nat.floor_le (by linarith)
  have hn' : s - (a + 1) < n + 1 := Nat.lt_floor_add_one _
  have h3 : ∫ t in s..(s + 1), U t ≤ ∫ t in (a + 1 + n)..(s + 1), U t :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
      (Filter.Eventually.of_forall h0) (hi _ _ (by linarith [n.cast_nonneg (α := ℝ)]) (by linarith))
  refine (h3.trans (h2 n _ (by linarith))).trans ?_
  rw [mul_comm, mul_assoc (C * _), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0]
  gcongr
  nlinarith [Real.log_neg hq0 hq1]

/-- Integrals over a part of the cylinder by slices. -/
theorem intervalIntegrable_slices {G : ℝ × ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hG : IntegrableOn G (Icc a b ×ˢ Icc 0 1)) :
    IntervalIntegrable (fun s => ∫ t in (0 : ℝ)..1, G (s, t)) volume a b ∧
      ∫ x in Icc a b ×ˢ Icc 0 1, G x = ∫ s in a..b, ∫ t in (0 : ℝ)..1, G (s, t) := by
  have h1 (s : ℝ) : ∫ t in (0 : ℝ)..1, G (s, t) = ∫ t in Icc (0 : ℝ) 1, G (s, t) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  simp only [h1]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hG
    exact hG.integral_prod_left
  · rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_prod G hG

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s₀ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
  {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

/-- Integrals are compared on the slices without singular points. -/
theorem IsSheeted.integral_mono_slices (h : IsSheeted K s₀ y y') {a b : ℝ} (ha : s₀ < a)
    (hab : a ≤ b) {F G : ℝ × ℝ → ℝ} (hF : IntegrableOn F (Icc a b ×ˢ Icc 0 1))
    (hG : IntegrableOn G (Icc a b ×ˢ Icc 0 1))
    (hFG : ∀ s ∈ Icc a b, (∀ t, Injective (y (s, t))) →
      ∫ t in (0 : ℝ)..1, F (s, t) ≤ ∫ t in (0 : ℝ)..1, G (s, t)) :
    ∫ x in Icc a b ×ˢ Icc 0 1, F x ≤ ∫ x in Icc a b ×ˢ Icc 0 1, G x := by
  obtain ⟨h1, h2⟩ := intervalIntegrable_slices hab hF
  obtain ⟨h3, h4⟩ := intervalIntegrable_slices hab hG
  rw [h2, h4]
  refine intervalIntegral.integral_mono_ae_restrict hab h1 h3
    ((ae_restrict_iff' measurableSet_Icc).2 ?_)
  filter_upwards [(h.countable_singular.image Prod.fst).ae_notMem volume] with s hs hI
  exact hFG s hI fun t => by_contra fun ht => hs ⟨(s, t), ⟨ha.trans_le hI.1, ht⟩, rfl⟩

/-- A bound for the slices without singular points. -/
theorem IsSheeted.le_integral_of_slices (h : IsSheeted K s₀ y y') {a c : ℝ} (ha : s₀ < a)
    {G : ℝ × ℝ → ℝ} (hG : IntegrableOn G (Icc a (a + 1) ×ˢ Icc 0 1))
    (hc : ∀ s ∈ Icc a (a + 1), (∀ t, Injective (y (s, t))) → c ≤ ∫ t in (0 : ℝ)..1, G (s, t)) :
    c ≤ ∫ x in Icc a (a + 1) ×ˢ Icc 0 1, G x := by
  have h1 := h.integral_mono_slices (F := fun _ => c) ha (by linarith)
    (continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)) hG
      fun s hs hi => by simpa using hc s hs hi
  rwa [setIntegral_const, volume_real_strip (by linarith), add_sub_cancel_left, one_smul] at h1

/-- **The energy is bounded by that of a slice.** -/
theorem IsSheeted.exists_integral_le_slice (hK : IsFibredTube K) (hn : IsNondegenerateTube n K)
    (h : IsSheeted K s₀ y y') : ∃ C > 0, ∃ a > s₀, ∀ s T, a ≤ s → s ≤ T →
      (∀ t, Injective (y (s, t))) →
        ∫ x in Icc s T ×ˢ Icc (0 : ℝ) 1, ∑ i, (‖y x i‖ ^ 2 + ‖y' x i (0, 1)‖ ^ 2) ≤
          C * ∫ t in (0 : ℝ)..1, ∑ i, (‖y (s, t) i‖ ^ 2 + ‖y' (s, t) i (0, 1)‖ ^ 2) := by
  obtain ⟨g, hg, hgap⟩ := exists_gap hK.toIsTubeStructure n hn
  obtain ⟨C, hC0, hC⟩ := hK.exists_slope_bounds
  obtain ⟨ε, hε, hC⟩ := hC (g / 4) (by positivity)
  obtain ⟨M, hM⟩ := exists_norm_le_of_periodic hK.isSymmetricLoop.contDiff.continuous
    hK.isSymmetricLoop.periodic
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hS (t : ℝ) (z : ℂ) : ‖normalTerm K t z‖ ≤ M * ‖z‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ (hM t) z
  obtain ⟨a, ha, hy⟩ := h.exists_forall_norm_le hε
  let u (x : ℝ × ℝ) : ℝ := ∑ i, (‖y x i‖ ^ 2 + ‖y' x i (0, 1)‖ ^ 2)
  let A (x : ℝ × ℝ) : ℝ := ∑ i, ‖-I * y' x i (0, 1) - normalTerm K x.2 (y x i)‖ ^ 2
  let W (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, ∑ i, (1 * ⟪I * y (s, t) i, y' (s, t) i (0, 1)⟫ -
    1 * ⟪normalTerm K t (y (s, t) i), y (s, t) i⟫)
  have hu0 (x : ℝ × ℝ) : 0 ≤ u x := by positivity
  have hW {s : ℝ} (hs : s₀ < s) (hi : ∀ t, Injective (y (s, t))) :
      |W s| ≤ (1 + M) * ∫ t in (0 : ℝ)..1, u (s, t) := by
    obtain ⟨φ, hφ, hσ⟩ := h.exists_slices hs hi
    have hc : Continuous fun t => u (s, t) := by
      have h1 : (fun t => u (s, t)) = fun t => ∑ i, (‖φ i t‖ ^ 2 + ‖deriv (φ i) t‖ ^ 2) :=
        funext fun t => by
          obtain ⟨σ, hσ⟩ := hσ t
          simp only [u, ← Equiv.sum_comp σ fun i => ‖y (s, t) i‖ ^ 2 + _, hσ]
      have h2 (i : Fin n) := (hφ i).continuous
      have h3 (i : Fin n) := (hφ i).continuous_deriv (by simp)
      rw [h1]
      fun_prop
    rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ fun t _ => ?_)
      ((hc.const_mul (1 + M)).intervalIntegrable 0 1)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [one_mul, one_mul]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
      (norm_inner_le_norm _ _)).trans ?_)
    rw [norm_mul, norm_I, one_mul]
    have h2 := mul_le_mul_of_nonneg_right (hS t (y (s, t) i)) (norm_nonneg (y (s, t) i))
    linarith [sq_nonneg (‖y (s, t) i‖ - ‖y' (s, t) i (0, 1)‖), sq_nonneg ‖y (s, t) i‖,
      sq_nonneg ‖y' (s, t) i (0, 1)‖, mul_nonneg hM0 (sq_nonneg ‖y' (s, t) i (0, 1)‖)]
  have h1 {s₁ s₂ : ℝ} (hs₁ : a ≤ s₁) (hs : s₁ ≤ s₂) :
      g / 2 * ∫ x in Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1, u x ≤ W s₂ - W s₁ := by
    have hs₀ := ha.trans_le hs₁
    have hA : IntegrableOn A (Icc s₁ s₂ ×ˢ Icc 0 1) := by
      refine h.integrableOn_sum (F := fun x z L => ‖-I * L (0, 1) - normalTerm K x.2 z‖ ^ 2)
        (C := 2 + 2 * M ^ 2) ?_ (fun x z L => ?_) (isCompact_Icc.prod isCompact_Icc)
          fun x hx => hs₀.trans_le hx.1.1
      · have := hK.isSymmetricLoop.contDiff.continuous
        fun_prop
      · rw [abs_of_nonneg (by positivity)]
        have h2 : ‖-I * L (0, 1) - normalTerm K x.2 z‖ ≤ ‖L‖ + M * ‖z‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ (hS _ _))
          simpa using L.le_opNorm (0, 1)
        refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
        linarith [sq_nonneg (‖L‖ - M * ‖z‖), sq_nonneg ‖z‖, sq_nonneg (M * ‖L‖)]
    have hu : IntegrableOn u (Icc s₁ s₂ ×ˢ Icc 0 1) := h.integrableOn_energy hs₀
    have h2 := h.integral_le_action (φ := fun _ => 1) (c := 1) hK.isSymmetricLoop contDiff_const
      hs₀ hs (g := fun x => A x - g / 2 * u x) (fun s t => ?_) (hA.sub (hu.const_mul _))
        fun x hx hi => ?_
    · have h3 := h.integral_mono_slices hs₀ hs (hu.const_mul g) hA fun s hs hi => by
        rw [intervalIntegral.integral_const_mul]
        exact hgap s₀ y y' h s (hs₀.trans_le hs.1) hi
      rw [integral_sub hA (hu.const_mul _), integral_const_mul] at h2
      rw [integral_const_mul] at h3
      linarith
    · simp only [A, u, h.map_add_one s t, hK.isSymmetricLoop.periodic t]
    · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h3 := (hC x.2 (y x i) (y' x i) (hy x (hs₁.trans hx.1) i)
        (h.isComplexSlope x i (hs₀.trans_le hx.1) hi)).2.2
      rw [inner_sub_right, real_inner_comm (normalTerm K x.2 (y x i))] at h3
      rw [deriv_const]
      linarith [mul_nonneg hg.le (sq_nonneg ‖y' x i (0, 1)‖)]
  refine ⟨2 * (1 + M) / g, by positivity, a, ha, fun s T hs hT hi => ?_⟩
  suffices h2 : g / 2 * ∫ x in Icc s T ×ˢ Icc (0 : ℝ) 1, u x ≤
      (1 + M) * ∫ t in (0 : ℝ)..1, u (s, t) by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]
    linarith
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨b, hb, hTb⟩ := ((h.eventually_integral_le hK (η := η / (1 + M)) (by positivity)).and
    (eventually_ge_atTop T)).exists
  rw [le_div_iff₀' (by positivity), ← integral_const_mul] at hb
  rw [← sub_le_iff_le_add']
  refine le_trans (h.le_integral_of_slices ?_ ((h.integrableOn_energy ?_).const_mul (1 + M))
    fun s₂ hs₂ hi₂ => ?_) hb
  · linarith
  · linarith
  · rw [intervalIntegral.integral_const_mul]
    have h2 := h1 hs (hT.trans (hTb.trans hs₂.1))
    have h3 := (abs_le.1 (hW (by linarith) hi)).1
    have h4 := (abs_le.1 (hW (by linarith [hs₂.1]) hi₂)).2
    have h5 : ∫ x in Icc s T ×ˢ Icc (0 : ℝ) 1, u x ≤ ∫ x in Icc s s₂ ×ˢ Icc (0 : ℝ) 1, u x :=
      setIntegral_mono_set (h.integrableOn_energy (ha.trans_le hs)) (ae_of_all _ hu0)
        (prod_mono_left (Icc_subset_Icc_right (hTb.trans hs₂.1))).eventuallyLE
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ g / 2 by positivity)
    linarith

/-- **The energy decays** exponentially. -/
theorem IsSheeted.exists_integral_le (hK : IsFibredTube K) (hn : IsNondegenerateTube n K)
    (h : IsSheeted K s₀ y y') : ∃ C κ s₁ : ℝ, 0 < κ ∧ s₀ < s₁ ∧ ∀ s, s₁ ≤ s →
      IntegrableOn (fun x => ∑ i, (‖y x i‖ ^ 2 + ‖y' x i‖ ^ 2)) (Icc s (s + 1) ×ˢ Icc 0 1) ∧
      ∫ x in Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1, ∑ i, (‖y x i‖ ^ 2 + ‖y' x i‖ ^ 2) ≤
        C * Real.exp (-κ * s) := by
  obtain ⟨C, hC0, hC⟩ := hK.exists_slope_bounds
  obtain ⟨ε, hε, hC⟩ := hC 1 one_pos
  obtain ⟨a, ha, hy⟩ := h.exists_forall_norm_le hε
  obtain ⟨D, hD0, b, hb, hD⟩ := h.exists_integral_le_slice hK hn
  let u (x : ℝ × ℝ) : ℝ := ∑ i, (‖y x i‖ ^ 2 + ‖y' x i (0, 1)‖ ^ 2)
  have hu0 (x : ℝ × ℝ) : 0 ≤ u x := by positivity
  have hu {r s : ℝ} (hr : b ≤ r) (hrs : r ≤ s) := intervalIntegrable_slices hrs
    (h.integrableOn_energy (hb.trans_le hr))
  obtain ⟨B, κ, hκ, hB⟩ := exists_integral_le_exp (U := fun s => ∫ t in (0 : ℝ)..1, u (s, t))
    (a := b) hD0 (fun s => intervalIntegral.integral_nonneg zero_le_one fun t _ => hu0 _)
    (fun r s hr hrs => (hu hr hrs).1) fun s T hs hT => by
      have h1 := h.le_integral_of_slices (a := s - 1) (G := fun x => D * u x)
        (c := ∫ x in Icc s T ×ˢ Icc (0 : ℝ) 1, u x) (by linarith)
        ((h.integrableOn_energy (by linarith)).const_mul D) fun s₁ hs₁ hi => by
          rw [intervalIntegral.integral_const_mul]
          refine le_trans ?_ (hD s₁ T (by linarith [hs₁.1]) (by linarith [hs₁.2]) hi)
          exact setIntegral_mono_set (h.integrableOn_energy (by linarith [hs₁.1]))
            (ae_of_all _ hu0) (prod_mono_left (Icc_subset_Icc_left
              (by linarith [hs₁.2]))).eventuallyLE
      rwa [sub_add_cancel, integral_const_mul, (hu (by linarith) hT).2,
        (hu (by linarith) (by linarith)).2] at h1
  refine ⟨(1 + 2 * C ^ 2) * B, κ, max a (b + 1), hκ, by simp [ha], fun s hs => ?_⟩
  rw [max_le_iff] at hs
  have hE := h.integrableOn_sum (F := fun _ z L => ‖z‖ ^ 2 + ‖L‖ ^ 2) (by fun_prop) (C := 1)
    (fun _ z L => by rw [abs_of_nonneg (by positivity), one_mul])
    (isCompact_Icc.prod isCompact_Icc) fun x (hx : x ∈ Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1) =>
      ha.trans_le (hs.1.trans hx.1.1)
  refine ⟨hE, ?_⟩
  calc _ ≤ ∫ x in Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1, (1 + 2 * C ^ 2) * u x := by
        refine setIntegral_mono_on_ae hE ((h.integrableOn_energy (by linarith)).const_mul _)
          (measurableSet_Icc.prod measurableSet_Icc) ?_
        filter_upwards [h.countable_singular.ae_notMem volume] with x hx hxs
        have hx0 := hs.1.trans hxs.1.1
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := (hC x.2 (y x i) (y' x i) (hy x hx0 i) (h.isComplexSlope x i (ha.trans_le hx0)
          (by_contra fun hi => hx ⟨ha.trans_le hx0, hi⟩))).1
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        linarith [sq_nonneg (C * ‖y' x i (0, 1)‖ - C * ‖y x i‖), sq_nonneg ‖y' x i (0, 1)‖]
    _ ≤ (1 + 2 * C ^ 2) * (B * Real.exp (-κ * s)) := by
        rw [integral_const_mul, (hu (by linarith) (by linarith)).2]
        exact mul_le_mul_of_nonneg_left (hB s hs.2) (by positivity)
    _ = _ := (mul_assoc ..).symm

end EmbeddedContact.Ends
