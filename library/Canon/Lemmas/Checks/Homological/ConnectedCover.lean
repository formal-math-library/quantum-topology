import Canon.BraidRep.Homological.PlatDisc
import Canon.Lemmas.Topology.LogChange

/-!
# Bigelow's covering space is connected, and its lifts are determined by one point

Bigelow lets a homeomorphism of the punctured disc act on the covering space `C̃` by *the* lift that
fixes the point `c̃`.  For this to make sense the covering space has to be connected, that is, the
homomorphism `Φ` from the fundamental group of the configuration space to `ℤ × ℤ` has to be onto.
This file proves it for `n ≥ 2` moving points: a point that runs around a puncture gives the first
generator, two points that change places the second one.  So the action of the braid group on the
homology is the one described by Bigelow, without the condition that the lifts commute with the
covering transformations.

## Main results

* `Checks.ConnectedCover.pathConnectedSpace_cover`: the covering space is path connected.
* `Checks.ConnectedCover.existsUnique_lift`: the lift that fixes `c̃` exists and is unique.
* `Checks.ConnectedCover.braidAction_eq_induced`: it induces the action of the braid.
-/

open Set Metric Function UnorderedConfigurationSpace Complex

namespace Checks.ConnectedCover

open Braid

noncomputable section

/-! ### Loops and covering transformations -/

section LogCover

variable {C ι : Type*} [TopologicalSpace C] {g : ι → C → ℂ}

/-- If the logarithms of the functions change along a loop by the multiples `a i` of `2 π i`, then
every point of the covering space is joined to its translate by `a`. -/
theorem joined_deck [PathConnectedSpace C] (hg : ∀ i, Continuous (g i)) (hg0 : ∀ i c, g i c ≠ 0)
    {γ : C(unitInterval, C)} (hγ : γ 0 = γ 1) {a : ι → ℤ}
    (ha : ∀ i, logChange (fun s => g i (γ s)) = a i * (2 * Real.pi * I)) (x : LogCover.Total g) :
    Joined x (LogCover.deck a x) := by
  obtain ⟨δ⟩ := PathConnectedSpace.joined (LogCover.proj x) (γ 0)
  obtain ⟨Δ, hΔ0, hΔ⟩ := LogCover.exists_path_lift hg hg0 δ x (by simp)
  obtain ⟨Γ, hΓ0, hΓ⟩ := LogCover.exists_path_lift hg hg0 γ (Δ 1) (by rw [hΔ]; simp)
  have hΓ1 : Γ 1 = LogCover.deck a (Γ 0) := by
    refine LogCover.ext (by rw [hΓ, LogCover.proj_deck, hΓ, hγ]) fun i => ?_
    rw [LogCover.log_deck, ← ha i, logChange_eq (ℓ := fun s => LogCover.log (Γ s) i)
      ((LogCover.continuous_log i).comp Γ.continuous)
      (fun s => by rw [LogCover.exp_log, hΓ])]
    ring
  have h1 : Joined x (Γ 0) := ⟨⟨Δ, hΔ0, hΓ0.symm⟩⟩
  have h2 : Joined (Γ 0) (Γ 1) := ⟨⟨Γ, rfl, rfl⟩⟩
  rw [hΓ1] at h2
  exact (h1.trans h2).trans (h1.map (LogCover.continuous_deck a)).symm

end LogCover

/-! ### Two loops of configurations -/

section Config

variable {P : Finset (ball (0 : ℂ) 1)} {n : ℕ}

/-- A continuous family of distinct unmarked points of the disc is a path of tuples. -/
theorem exists_tuplePath {pt : unitInterval → Fin n → ℂ} (hc : ∀ i, Continuous fun s => pt s i)
    (h1 : ∀ s i, ‖pt s i‖ ≤ 1) (hP : ∀ s i, pt s i ∉ punctures P) (hi : ∀ s, Injective (pt s)) :
    ∃ w : C(unitInterval, Config.Tuples P n), ∀ s i, Config.point (w s) i = pt s i :=
  ⟨⟨fun s => ⟨fun i => ⟨⟨pt s i, mem_closedBall_zero_iff.2 (h1 s i)⟩, hP s i⟩, fun _ _ h =>
      hi s (congrArg (fun z : UnmarkedPoint P => (z.1 : ℂ)) h)⟩,
    continuous_tuple fun i => ((hc i).subtype_mk _).subtype_mk _⟩, fun _ _ => rfl⟩

/-- Around a point of the open disc there is a circle inside the disc that goes around no point of
a given finite set. -/
theorem exists_radius {z : ℂ} (hz : ‖z‖ < 1) {S : Set ℂ} (hS : S.Finite) (h0 : z ∉ S) :
    ∃ r : ℝ, 0 < r ∧ ‖z‖ + r ≤ 1 ∧ ∀ c ∈ S, r < ‖z - c‖ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS.isClosed.isOpen_compl z h0
  refine ⟨min (ε / 2) (1 - ‖z‖), lt_min (by linarith) (by linarith), ?_, fun c hc => ?_⟩
  · linarith [min_le_right (ε / 2) (1 - ‖z‖)]
  · have h : ¬ dist c z < ε := fun h => hball h hc
    rw [dist_comm, dist_eq_norm] at h
    linarith [min_le_left (ε / 2) (1 - ‖z‖)]

/-- The change of the first logarithm along a path of tuples is the sum of the changes for the
differences of the points and the punctures. -/
theorem logChange_funs_zero (w : C(unitInterval, Config.Tuples P n)) :
    logChange (fun s => Config.funs 0 (mk (w s))) =
      ∑ i, ∑ p ∈ P, logChange fun s => Config.point (w s) i - (p : ℂ) := by
  have hc : ∀ i, Continuous fun s => Config.point (w s) i := fun i =>
    (Config.continuous_point i).comp w.continuous
  have hne : ∀ s i, ∀ p ∈ P, Config.point (w s) i - (p : ℂ) ≠ 0 := fun s i p hp =>
    sub_ne_zero.2 fun h => ((w s).1 i).2 ⟨p, hp, h.symm⟩
  refine (logChange_prod Finset.univ (fun i s => ∏ p ∈ P, (Config.point (w s) i - (p : ℂ)))
    (fun i _ => continuous_finsetProd _ fun p _ => (hc i).sub continuous_const)
    fun i _ s => Finset.prod_ne_zero_iff.2 (hne s i)).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact logChange_prod P (fun p s => Config.point (w s) i - (p : ℂ))
    (fun p _ => (hc i).sub continuous_const) fun p hp s => hne s i p hp

/-- The change of the second logarithm along a path of tuples is the sum of twice the changes for
the differences of two of the points. -/
theorem logChange_funs_one (w : C(unitInterval, Config.Tuples P n)) :
    logChange (fun s => Config.funs 1 (mk (w s))) =
      ∑ i, ∑ j ∈ Finset.Ioi i,
        2 * logChange fun s => Config.point (w s) i - Config.point (w s) j := by
  have hc : ∀ i, Continuous fun s => Config.point (w s) i := fun i =>
    (Config.continuous_point i).comp w.continuous
  have hne : ∀ s i, ∀ j ∈ Finset.Ioi i, Config.point (w s) i - Config.point (w s) j ≠ 0 :=
    fun s i j hj => sub_ne_zero.2 fun h =>
      (Finset.mem_Ioi.1 hj).ne (Config.point_injective (w s) h)
  refine (logChange_prod Finset.univ
    (fun i s => ∏ j ∈ Finset.Ioi i, (Config.point (w s) i - Config.point (w s) j) ^ 2)
    (fun i _ => continuous_finsetProd _ fun j _ => ((hc i).sub (hc j)).pow 2)
    fun i _ s => Finset.prod_ne_zero_iff.2 fun j hj => pow_ne_zero 2 (hne s i j hj)).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  refine (logChange_prod (Finset.Ioi i)
    (fun j s => (Config.point (w s) i - Config.point (w s) j) ^ 2)
    (fun j _ => ((hc i).sub (hc j)).pow 2) fun j hj s => pow_ne_zero 2 (hne s i j hj)).trans
    (Finset.sum_congr rfl fun j hj => ?_)
  have h := logChange_mul (γ := fun s => Config.point (w s) i - Config.point (w s) j)
    (γ' := fun s => Config.point (w s) i - Config.point (w s) j) ((hc i).sub (hc j))
    (fun s => hne s i j hj) ((hc i).sub (hc j)) fun s => hne s i j hj
  rw [two_mul, ← h]
  simp only [pow_two]

/-- There is a tuple of unmarked points. -/
theorem nonempty_tuples : Nonempty (Config.Tuples P n) :=
  ⟨⟨fun i => Infinite.natEmbedding _ i,
    (Infinite.natEmbedding _).injective.comp Fin.val_injective⟩⟩

/-- A small closed motion of `z` does not turn around a point outside of it. -/
theorem logChange_near {e : unitInterval → ℂ} (hec : Continuous e) (h01 : e 0 = e 1) {z c : ℂ}
    (h : ∀ s, ‖e s‖ < ‖z - c‖) : logChange (fun s => z + e s - c) = 0 :=
  logChange_eq_zero_of_norm_sub_lt (by fun_prop) (A := z - c)
    (fun s => by rw [show z + e s - c - (z - c) = e s by ring]; exact h s) (by rw [h01])

/-- A point that runs once around a puncture, counterclockwise, while the other points rest, changes
the first logarithm by `2 π i` and the second one not at all. -/
theorem exists_loop_puncture (hP : P.Nonempty) (hn : 1 ≤ n) :
    ∃ γ : C(unitInterval, Config.Space P n), γ 0 = γ 1 ∧
      ∀ a, logChange (fun s => Config.funs a (γ s)) = (![1, 0] a : ℤ) * (2 * Real.pi * I) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p₀, hp₀⟩ := hP
  obtain ⟨w₀⟩ := nonempty_tuples (P := P) (n := n + 1)
  let S : Set ℂ := (punctures P \ {(p₀ : ℂ)}) ∪ range (Config.point w₀)
  obtain ⟨r, hr, hr1, hrS⟩ := exists_radius (z := (p₀ : ℂ)) (mem_ball_zero_iff.1 p₀.2)
    (S := S) (((P.finite_toSet.image _).sdiff).union (Set.finite_range _)) (by
      rintro (h | ⟨i, hi⟩)
      · exact h.2 rfl
      · exact (w₀.1 i).2 ⟨p₀, hp₀, hi.symm⟩)
  let e : unitInterval → ℂ := fun s => r * exp (2 * Real.pi * I * s)
  have he : ∀ s, ‖e s‖ = r := fun s => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      show (2 * Real.pi * I * (s : ℝ) : ℂ) = ((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hec : Continuous e := by fun_prop
  have he01 : e 0 = e 1 := by simp [e, Complex.exp_two_pi_mul_I]
  let pt : unitInterval → Fin (n + 1) → ℂ := fun s =>
    Fin.cons ((p₀ : ℂ) + e s) fun j => Config.point w₀ j.succ
  have hp : ∀ p ∈ P, p ≠ p₀ → r < ‖(p₀ : ℂ) - p‖ := fun p hp hne =>
    hrS p (Or.inl ⟨⟨p, hp, rfl⟩, fun h => hne (Subtype.ext h)⟩)
  have hw₀ : ∀ j, r < ‖(p₀ : ℂ) - Config.point w₀ j‖ := fun j => hrS _ (Or.inr ⟨j, rfl⟩)
  have h1 : ∀ i, Continuous fun s => pt s i := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const.add hec
    · exact continuous_const
  have h2 : ∀ s i, ‖pt s i‖ ≤ 1 := fun s i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (norm_add_le _ _).trans (by rw [he]; exact hr1)
    · exact mem_closedBall_zero_iff.1 (w₀.1 j.succ).1.2
  have h3 : ∀ s i, pt s i ∉ punctures P := fun s i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rintro ⟨p, hpP, h⟩
      have h' : (p : ℂ) = p₀ + e s := h
      by_cases hpp : p = p₀
      · have := he s
        rw [hpp, left_eq_add] at h'
        rw [h', norm_zero] at this
        exact hr.ne this
      · have := hp p hpP hpp
        rw [h', show (p₀ : ℂ) - (p₀ + e s) = -e s by ring, norm_neg, he] at this
        exact lt_irrefl _ this
    · exact (w₀.1 j.succ).2
  have h4 : ∀ s, Injective (pt s) := fun s => Fin.cons_injective_iff.2 ⟨by
    rintro ⟨j, h⟩
    have := hw₀ j.succ
    have h' : Config.point w₀ j.succ = p₀ + e s := h
    rw [h', show (p₀ : ℂ) - (p₀ + e s) = -e s by ring, norm_neg, he] at this
    exact lt_irrefl _ this, (Config.point_injective w₀).comp (Fin.succ_injective n)⟩
  obtain ⟨w, hw⟩ := exists_tuplePath h1 h2 h3 h4
  have hw0 : ∀ s, Config.point (w s) 0 = p₀ + e s := fun s => hw s 0
  have hwj : ∀ s (j : Fin n), Config.point (w s) j.succ = Config.point w₀ j.succ :=
    fun s j => hw s j.succ
  refine ⟨⟨fun s => mk (w s), continuous_mk.comp w.continuous⟩, ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · refine congrArg UnorderedConfigurationSpace.mk
      (Subtype.ext (funext fun i => Subtype.ext (Subtype.ext ?_)))
    show Config.point (w 0) i = Config.point (w 1) i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hw0, hw0, he01]
    · rw [hwj, hwj]
  · refine (logChange_funs_zero w).trans ?_
    rw [Fin.sum_univ_succ, Finset.sum_eq_single p₀ (fun p hpP hne => ?_) fun h => absurd hp₀ h,
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p hpP => ?_]
    · simp only [hw0, add_sub_cancel_left, e]
      rw [logChange_const_mul (by exact_mod_cast hr.ne') (by fun_prop) fun s => exp_ne_zero _,
        logChange_exp_two_pi]
      simp
    · simp only [hwj]
      exact logChange_const (sub_ne_zero.2 fun h => (w₀.1 j.succ).2 ⟨p, hpP, h.symm⟩)
    · simp only [hw0]
      exact logChange_near hec he01 fun s => by rw [he]; exact hp p hpP hne
  · refine (logChange_funs_one w).trans ?_
    rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_]
    · simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Finset.mem_Ioi.1 hj).ne_bot
      refine Fin.cases (fun _ => ?_) (fun i hj => ?_) i hj
      · simp only [hw0, hwj]
        rw [logChange_near hec he01 fun s => by rw [he]; exact hw₀ j.succ, mul_zero]
      · simp only [hwj]
        rw [logChange_const (sub_ne_zero.2 fun h => (Finset.mem_Ioi.1 hj).ne
          (Config.point_injective w₀ h)), mul_zero]

/-- Two points that move symmetrically close to `z` do not turn around a point outside. -/
theorem logChange_pair {e : unitInterval → ℂ} (hec : Continuous e) (h01 : e 1 = -e 0) {z c : ℂ}
    (h : ∀ s, ‖e s‖ < ‖z - c‖) :
    logChange (fun s => z + e s - c) + logChange (fun s => z - e s - c) = 0 := by
  have hne : ∀ s, z - c ≠ e s ∧ z - c ≠ -e s := fun s =>
    ⟨fun h' => (h s).ne (by rw [h']), fun h' => (h s).ne (by rw [h', norm_neg])⟩
  rw [← logChange_mul (by fun_prop) (fun s h' => (hne s).2 (by linear_combination h'))
    (by fun_prop) fun s h' => (hne s).1 (by linear_combination h')]
  refine logChange_eq_zero_of_norm_sub_lt (by fun_prop) (A := (z - c) ^ 2) (fun s => ?_) ?_
  · rw [show (z + e s - c) * (z - e s - c) - (z - c) ^ 2 = -e s ^ 2 by ring, norm_neg, norm_pow,
      norm_pow]
    exact pow_lt_pow_left₀ (h s) (norm_nonneg _) two_ne_zero
  · rw [h01]
    ring

/-- Two points that change places by a counterclockwise half turn, far from the other points and the
punctures, change the second logarithm by `2 π i` and the first one not at all. -/
theorem exists_loop_exchange (hn : 2 ≤ n) :
    ∃ γ : C(unitInterval, Config.Space P n), γ 0 = γ 1 ∧
      ∀ a, logChange (fun s => Config.funs a (γ s)) = (![0, 1] a : ℤ) * (2 * Real.pi * I) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨w₀⟩ := nonempty_tuples (P := P) (n := n + 2)
  let S : Set ℂ := punctures P ∪ range (Config.point w₀)
  have hS : S.Finite := (P.finite_toSet.image _).union (Set.finite_range _)
  obtain ⟨z, hz, hzS⟩ : ∃ z : ℂ, ‖z‖ < 1 ∧ z ∉ S := by
    have hinf : (ball (0 : ℂ) 1).Infinite := infinite_of_mem_nhds 0 (ball_mem_nhds 0 one_pos)
    obtain ⟨z, hz, hzS⟩ := (hinf.sdiff hS).nonempty
    exact ⟨z, mem_ball_zero_iff.1 hz, hzS⟩
  obtain ⟨r, hr, hr1, hrS⟩ := exists_radius hz hS hzS
  let e : unitInterval → ℂ := fun s => r * exp (Real.pi * I * s)
  have he : ∀ s, ‖e s‖ = r := fun s => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      show (Real.pi * I * (s : ℝ) : ℂ) = ((Real.pi * (s : ℝ) : ℝ) : ℂ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hec : Continuous e := by fun_prop
  have he01 : e 1 = -e 0 := by simp [e, Complex.exp_pi_mul_I]
  let pt : unitInterval → Fin (n + 2) → ℂ := fun s =>
    Fin.cons (z + e s) (Fin.cons (z - e s) fun j => Config.point w₀ j.succ.succ)
  have hp : ∀ p ∈ P, r < ‖z - (p : ℂ)‖ := fun p hp => hrS p (Or.inl ⟨p, hp, rfl⟩)
  have hw₀ : ∀ j, r < ‖z - Config.point w₀ j‖ := fun j => hrS _ (Or.inr ⟨j, rfl⟩)
  have hout : ∀ {c : ℂ} (s), r < ‖z - c‖ → c ≠ z + e s ∧ c ≠ z - e s := fun s hc =>
    ⟨fun h => hc.ne (by rw [h, show z - (z + e s) = -e s by ring, norm_neg, he]),
      fun h => hc.ne (by rw [h, show z - (z - e s) = e s by ring, he])⟩
  have h1 : ∀ i, Continuous fun s => pt s i := fun i => by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) i
    · exact continuous_const.add hec
    · exact continuous_const.sub hec
    · exact continuous_const
  have h2 : ∀ s i, ‖pt s i‖ ≤ 1 := fun s i => by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) i
    · exact (norm_add_le _ _).trans (by rw [he]; exact hr1)
    · exact (norm_sub_le _ _).trans (by rw [he]; exact hr1)
    · exact mem_closedBall_zero_iff.1 (w₀.1 j.succ.succ).1.2
  have h3 : ∀ s i, pt s i ∉ punctures P := fun s i => by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) i
    · rintro ⟨p, hpP, h⟩
      exact (hout s (hp p hpP)).1 h
    · rintro ⟨p, hpP, h⟩
      exact (hout s (hp p hpP)).2 h
    · exact (w₀.1 j.succ.succ).2
  have h4 : ∀ s, Injective (pt s) := fun s => by
    refine Fin.cons_injective_iff.2 ⟨?_, Fin.cons_injective_iff.2 ⟨?_, ?_⟩⟩
    · rintro ⟨j, h⟩
      refine Fin.cases (fun h => ?_) (fun j h => ?_) j h
      · have h' : z - e s = z + e s := h
        have h0 : e s = 0 := by linear_combination -(1 / 2 : ℂ) * h'
        have := he s
        rw [h0, norm_zero] at this
        exact hr.ne this
      · exact (hout s (hw₀ j.succ.succ)).1 h
    · rintro ⟨j, h⟩
      exact (hout s (hw₀ j.succ.succ)).2 h
    · exact (Config.point_injective w₀).comp
        ((Fin.succ_injective _).comp (Fin.succ_injective _))
  obtain ⟨w, hw⟩ := exists_tuplePath h1 h2 h3 h4
  have hw0 : ∀ s, Config.point (w s) 0 = z + e s := fun s => hw s 0
  have hw1 : ∀ s, Config.point (w s) (Fin.succ 0) = z - e s := fun s => hw s 1
  have hwj : ∀ s (j : Fin n), Config.point (w s) j.succ.succ = Config.point w₀ j.succ.succ :=
    fun s j => hw s j.succ.succ
  refine ⟨⟨fun s => mk (w s), continuous_mk.comp w.continuous⟩, ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · refine mk_eq_mk_iff.2 ⟨Equiv.swap 0 1, funext fun i => Subtype.ext (Subtype.ext ?_)⟩
    show Config.point (w 1) i = Config.point (w 0) (Equiv.swap 0 1 i)
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) i
    · rw [Equiv.swap_apply_left, hw0, he01, ← sub_eq_add_neg]
      exact (hw1 0).symm
    · rw [show (Fin.succ 0 : Fin (n + 2)) = 1 from rfl, Equiv.swap_apply_right, hw0]
      exact (hw1 1).trans (by rw [he01, sub_neg_eq_add])
    · rw [show (1 : Fin (n + 2)) = Fin.succ 0 from rfl, Equiv.swap_apply_of_ne_of_ne
        (Fin.succ_ne_zero _) fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h), hwj, hwj]
  · refine (logChange_funs_zero w).trans ?_
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc, ← Finset.sum_add_distrib]
    simp only [hw0, hw1, hwj]
    rw [Finset.sum_eq_zero fun p hpP => logChange_pair hec he01 fun s => by
      rw [he]; exact hp p hpP, Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p hpP =>
        logChange_const (sub_ne_zero.2 fun h => (w₀.1 j.succ.succ).2 ⟨p, hpP, h.symm⟩)]
    simp
  · refine (logChange_funs_one w).trans ?_
    simp only [Fin.sum_univ_succ, Fin.sum_Ioi_zero, Fin.sum_Ioi_succ, hw0, hw1, hwj]
    have h0 : logChange (fun s => z + e s - (z - e s)) = Real.pi * I := by
      have h : (fun s => z + e s - (z - e s)) =
          fun s : unitInterval => (2 * r : ℂ) * exp (Real.pi * I * s) := by
        funext s
        simp only [e]
        ring
      rw [h, logChange_const_mul (by exact_mod_cast (mul_pos two_pos hr).ne') (by fun_prop)
        fun s => exp_ne_zero _, logChange_exp (f := fun s : unitInterval => Real.pi * I * s)
        (by fun_prop)]
      simp
    have h1 : ∀ j : Fin n, 2 * logChange (fun s => z + e s - Config.point w₀ j.succ.succ) +
        2 * logChange (fun s => z - e s - Config.point w₀ j.succ.succ) = 0 := fun j => by
      rw [← mul_add, logChange_pair hec he01 fun s => by rw [he]; exact hw₀ _, mul_zero]
    rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun x : Fin n => ∑ y ∈ Finset.Ioi x, _)
      fun x _ => Finset.sum_eq_zero fun y hy => by
        rw [logChange_const (sub_ne_zero.2 fun h => (Finset.mem_Ioi.1 hy).ne
          (Fin.succ_injective _ (Fin.succ_injective _ (Config.point_injective w₀ h)))), mul_zero],
      add_zero, add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_zero fun j _ => h1 j, h0]
    simp
    ring

/-- For at least one puncture and at least two moving points, the covering space by the logarithms
of the two functions is path connected. -/
theorem pathConnectedSpace_total (hP : P.Nonempty) (hn : 2 ≤ n) :
    PathConnectedSpace (LogCover.Total (Config.funs (P := P) (n := n))) := by
  obtain ⟨γ, hγ, ha⟩ := exists_loop_puncture (n := n) hP (by omega)
  obtain ⟨δ, hδ, hb⟩ := exists_loop_exchange (P := P) hn
  let J : AddSubgroup (Fin 2 → ℤ) :=
    { carrier := {a | ∀ x : LogCover.Total (Config.funs (P := P) (n := n)),
        Joined x (LogCover.deck a x)}
      zero_mem' := fun x => by rw [LogCover.deck_zero]
      add_mem' := fun {a b} h h' x => by
        rw [LogCover.deck_add]
        exact (h' x).trans (h _)
      neg_mem' := fun {a} h x => by
        have := h (LogCover.deck (-a) x)
        rw [← LogCover.deck_add, add_neg_cancel, LogCover.deck_zero] at this
        exact this.symm }
  have h1 : ![1, 0] ∈ J := joined_deck Config.continuous_funs Config.funs_ne_zero hγ ha
  have h2 : ![0, 1] ∈ J := joined_deck Config.continuous_funs Config.funs_ne_zero hδ hb
  have hJ : ∀ a, a ∈ J := fun a => by
    have h := J.add_mem (J.zsmul_mem h1 (a 0)) (J.zsmul_mem h2 (a 1))
    rwa [show a 0 • ![1, 0] + a 1 • ![0, 1] = a from funext fun i => by
      fin_cases i <;> simp] at h
  obtain ⟨c⟩ := nonempty_tuples (P := P) (n := n)
  obtain ⟨x, -⟩ := LogCover.proj_surjective (g := Config.funs (P := P) (n := n))
    Config.funs_ne_zero (UnorderedConfigurationSpace.mk c)
  refine ⟨⟨x⟩, fun x y => ?_⟩
  obtain ⟨κ⟩ := PathConnectedSpace.joined (LogCover.proj x) (LogCover.proj y)
  obtain ⟨Γ, hΓ0, hΓ⟩ := LogCover.exists_path_lift Config.continuous_funs Config.funs_ne_zero κ x
    (by simp)
  obtain ⟨a, ha⟩ := LogCover.exists_deck_eq (x := Γ 1) (y := y) (by rw [hΓ]; simp)
  have h : Joined x (Γ 1) := ⟨⟨Γ, hΓ0, rfl⟩⟩
  exact ha ▸ h.trans (hJ a _)

end Config

/-! ### The covering space of Bigelow -/

variable {n : ℕ} (D : PlatDisc n)

/-- **The covering space is connected.**  For `n ≥ 2` the homomorphism `Φ` is onto `ℤ × ℤ`, so that
`C̃` is the connected covering space that belongs to its kernel. -/
theorem pathConnectedSpace_cover (hn : 2 ≤ n) : PathConnectedSpace D.Cover :=
  pathConnectedSpace_total (Finset.card_pos.1 (by
    rw [PlatDisc.marked, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega)) hn

variable {D} (c : D.BaseLift)

/-- A continuous map of the covering space over the action of `h` on configurations that fixes the
point `c̃` is the lift of `h`. -/
theorem eq_lift (hn : 2 ≤ n) {h : discHomeoGroup D.marked} {F : C(D.Cover, D.Cover)}
    (hF : ∀ x, LogCover.proj (F x) = Config.mapFun h (LogCover.proj x)) (hc : F c.1 = c.1) :
    F = (D.lift c h : C(D.Cover, D.Cover)) := by
  have := pathConnectedSpace_cover D hn
  have hL := D.isLift_liftFun c h
  refine ContinuousMap.coe_injective
    ((LogCover.isCoveringMap_proj Config.continuous_funs Config.funs_ne_zero).eq_of_comp_eq
      F.continuous hL.1 (funext fun x => (hF x).trans (hL.2.1 x).symm) c.1
      (hc.trans hL.2.2.2.symm))

/-- **The lift of Bigelow.**  For `n ≥ 2` a homeomorphism of the punctured disc has exactly one lift
to the covering space that fixes the point `c̃`. -/
theorem existsUnique_lift (hn : 2 ≤ n) (h : discHomeoGroup D.marked) :
    ∃! F : C(D.Cover, D.Cover),
      (∀ x, LogCover.proj (F x) = Config.mapFun h (LogCover.proj x)) ∧ F c.1 = c.1 :=
  ⟨(D.lift c h : C(D.Cover, D.Cover)), ⟨(D.isLift_liftFun c h).2.1, (D.isLift_liftFun c h).2.2.2⟩,
    fun _ hF => eq_lift c hn hF.1 hF.2⟩

/-- **The action of a braid.**  For `n ≥ 2` the class of a homeomorphism acts on the homology of the
covering space by the map that its lift fixing `c̃` induces. -/
theorem braidAction_eq_induced (hn : 2 ≤ n) {h : discHomeoGroup D.marked} {F : C(D.Cover, D.Cover)}
    (hF : ∀ x, LogCover.proj (F x) = Config.mapFun h (LogCover.proj x)) (hc : F c.1 = c.1) :
    (D.braidAction c (QuotientGroup.mk h)).val = D.induced F := by
  rw [eq_lift c hn hF hc]
  rfl

end

end Checks.ConnectedCover
