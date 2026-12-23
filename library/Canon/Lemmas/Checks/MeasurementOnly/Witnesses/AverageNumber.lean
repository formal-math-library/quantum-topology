import Canon.Anyon.MeasurementOnly.Measurement.Sanity
import Canon.Anyon.MeasurementOnly.Teleportation.Sanity
import Mathlib.Data.Set.Finite.List

/-!
# The average number of measurements

The library counts the measurements of an adaptive protocol by the probabilities that each of them
is made.  Here that number is shown to be the mean in the usual sense: the sum over the complete
runs of their probability times the number of counted measurements made in the run.  When the
protocol halts with probability one, the complete runs have total probability one.

## Main results

* `Checks.MeasurementOnly.tsum_complete_eq_one`: complete runs exhaust the probability.
* `Checks.MeasurementOnly.expectedSteps_eq_mean`: the mean over the complete runs.
* `Checks.MeasurementOnly.forcedMeasurement_mean`: the mean number of attempts of a forced
  measurement.
-/

open Anyon Filter Topology
open scoped ENNReal

namespace Checks.MeasurementOnly

section Tree

variable {O : Type*} [Fintype O] {S : Set (List O)} {w : List O → ℝ≥0∞}

open Classical in
/-- Weights of finite records that are shared out among the next outcomes and stop at the records
in `S`: what has not stopped after `n` steps. -/
noncomputable def running (S : Set (List O)) (w : List O → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑' h : List O, if h.length = n ∧ h ∉ S then w h else 0

open Classical in
/-- The weight of the records of length `n + 1` that go on from `h` is that of the ones of length
`n` that have not stopped. -/
theorem tsum_length_succ (hgo : ∀ h ∉ S, ∑ o, w (h ++ [o]) = w h)
    (hstop : ∀ h ∈ S, ∀ o, w (h ++ [o]) = 0) (h : List O) (n : ℕ) :
    ∑' t : List O, (if t.length = n + 1 then w (h ++ t) else 0) =
      ∑' t : List O, if t.length = n ∧ h ++ t ∉ S then w (h ++ t) else 0 := by
  have hinj : Function.Injective fun q : List O × O => q.1 ++ [q.2] := fun q r e => by
    obtain ⟨h1, h2⟩ := List.append_inj' e rfl
    exact Prod.ext h1 (List.singleton_inj.1 h2)
  rw [← hinj.tsum_eq (f := fun t : List O => if t.length = n + 1 then w (h ++ t) else 0)
    fun t ht => ?_]
  · rw [ENNReal.tsum_prod (f := fun t o => if (t ++ [o]).length = n + 1 then
      w (h ++ (t ++ [o])) else 0)]
    refine tsum_congr fun t => ?_
    rw [tsum_fintype]
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff]
    by_cases hl : t.length = n
    · simp only [hl, if_true, true_and, ← List.append_assoc]
      by_cases hs : h ++ t ∈ S
      · rw [if_neg (not_not.2 hs)]
        exact Finset.sum_eq_zero fun o _ => hstop _ hs o
      · rw [if_pos hs]
        exact hgo _ hs
    · simp [hl]
  · obtain rfl | ⟨t, o, rfl⟩ := List.eq_nil_or_concat' t
    · simp at ht
    · exact ⟨(t, o), rfl⟩

open Classical in
/-- If nothing runs for ever, the weight of a record is that of its continuations that have just
stopped. -/
theorem eq_tsum_stopped (hgo : ∀ h ∉ S, ∑ o, w (h ++ [o]) = w h)
    (hstop : ∀ h ∈ S, ∀ o, w (h ++ [o]) = 0) (h0 : Tendsto (running S w) atTop (𝓝 0))
    (h : List O) : w h = ∑' t : List O, if h ++ t ∈ S then w (h ++ t) else 0 := by
  have hstep : ∀ n, w h =
      ∑ k ∈ Finset.range n, (∑' t : List O, if t.length = k ∧ h ++ t ∈ S then w (h ++ t) else 0) +
        ∑' t : List O, if t.length = n then w (h ++ t) else 0 := by
    intro n
    induction n with
    | zero =>
      rw [Finset.sum_range_zero, zero_add, tsum_eq_single []]
      · simp
      · exact fun t ht => if_neg fun h => ht (List.length_eq_zero_iff.1 h)
    | succ n ih =>
      rw [Finset.sum_range_succ, tsum_length_succ hgo hstop, add_assoc, ← ENNReal.tsum_add]
      refine ih.trans (congrArg _ (tsum_congr fun t => ?_))
      by_cases hl : t.length = n <;> by_cases hs : h ++ t ∈ S <;> simp [hl, hs]
  have hrest : Tendsto (fun n => ∑' t : List O, if t.length = n then w (h ++ t) else 0) atTop
      (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h0.comp (tendsto_add_atTop_nat h.length)) (fun _ => zero_le) fun n => ?_
    rw [tsum_length_succ hgo hstop]
    refine le_trans (le_of_eq (tsum_congr fun t => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective
      (List.append_right_injective h) fun t => if t.length = n + h.length ∧ t ∉ S then w t else 0)
    simp [add_comm n]
  have hsum := ENNReal.tendsto_nat_tsum fun k =>
    ∑' t : List O, if t.length = k ∧ h ++ t ∈ S then w (h ++ t) else 0
  have hlim := hsum.add hrest
  simp only [← hstep] at hlim
  rw [tendsto_nhds_unique tendsto_const_nhds hlim, add_zero, ENNReal.tsum_comm]
  refine tsum_congr fun t => ?_
  rw [tsum_eq_single t.length fun k hk => if_neg fun h => hk h.1.symm]
  simp

open Classical in
/-- The weights of the records in `T`, none of which has stopped, add up to the mean number of
initial segments in `T` of a stopped record. -/
theorem tsum_eq_mean (hgo : ∀ h ∉ S, ∑ o, w (h ++ [o]) = w h)
    (hstop : ∀ h ∈ S, ∀ o, w (h ++ [o]) = 0) (h0 : Tendsto (running S w) atTop (𝓝 0))
    {T : Set (List O)} (hT : Disjoint T S) :
    ∑' h : List O, (if h ∈ T then w h else 0) =
      ∑' h : List O, if h ∈ S then
        w h * ((Finset.range h.length).filter fun k => h.take k ∈ T).card else 0 := by
  have h1 : ∀ h : List O, (if h ∈ T then w h else 0) =
      ∑' g : List O, if h <+: g ∧ h ∈ T ∧ g ∈ S then w g else 0 := fun h => by
    rw [← (List.append_right_injective h).tsum_eq (f := fun g => if h <+: g ∧ h ∈ T ∧ g ∈ S then
      w g else 0) fun g hg => ?_]
    · by_cases hh : h ∈ T
      · simp only [hh, if_true, true_and, List.prefix_append]
        exact eq_tsum_stopped hgo hstop h0 h
      · simp [hh]
    · obtain ⟨t, rfl⟩ : h <+: g := by
        by_contra hn
        exact hg (if_neg fun h' => hn h'.1)
      exact ⟨t, rfl⟩
  simp only [h1]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun g => ?_
  split_ifs with hg
  · have hinj : Set.InjOn (fun k => g.take k) (Finset.range g.length) := fun k hk l hl e => by
      have := congrArg List.length e
      simp only [Finset.coe_range, Set.mem_Iio] at hk hl
      simpa [List.length_take, hk.le, hl.le] using this
    have hfin : ∀ h ∉ ((Finset.range g.length).filter fun k => g.take k ∈ T).image (g.take ·),
        (if h <+: g ∧ h ∈ T ∧ g ∈ S then w g else 0) = 0 := fun h hh => by
      refine if_neg fun ⟨hp, ht, _⟩ => hh ?_
      have he : g.take h.length = h := (List.prefix_iff_eq_take.1 hp).symm
      refine Finset.mem_image.2 ⟨h.length, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩, he⟩
      · refine lt_of_le_of_ne hp.length_le fun e => ?_
        exact Set.disjoint_left.1 hT ht (hp.eq_of_length e ▸ hg)
      · rwa [he]
    rw [tsum_eq_sum hfin, Finset.sum_image fun k hk l hl e =>
      hinj (Finset.mem_filter.1 hk).1 (Finset.mem_filter.1 hl).1 e, Finset.sum_congr rfl
      fun k hk => if_pos ⟨List.take_prefix k g, (Finset.mem_filter.1 hk).2, hg⟩,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  · simp [hg]

open Classical in
/-- What has not stopped can only decrease. -/
theorem running_antitone (hgo : ∀ h ∉ S, ∑ o, w (h ++ [o]) = w h)
    (hstop : ∀ h ∈ S, ∀ o, w (h ++ [o]) = 0) : Antitone (running S w) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have h := tsum_length_succ hgo hstop [] n
  simp only [List.nil_append] at h
  rw [running, running, ← h]
  exact ENNReal.tsum_le_tsum fun t => by split_ifs <;> simp_all

end Tree

section Protocol

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {M O : Type*} [Fintype O]
  {ip : V → V → ℂ} {act : M → O → V → V} {U : V → Prop}

/-- The measurements `act` on the states in `U`: in each of them the outcomes of a measurement have
probabilities that are not negative and add up to one, and a possible outcome leaves a state in
`U`. -/
structure IsComplete (ip : V → V → ℂ) (act : M → O → V → V) (U : V → Prop) : Prop where
  nonneg : ∀ m o v, U v → 0 ≤ outcomeProbability ip (act m o) v
  sum_eq_one : ∀ m v, U v → ∑ o, outcomeProbability ip (act m o) v = 1
  post : ∀ m o v, U v → 0 < outcomeProbability ip (act m o) v →
    U (postMeasurement ip (act m o) v)

/-- The probability of a record is not negative and is shared out among the next outcomes as long
as the protocol goes on. -/
theorem IsComplete.probability (hU : IsComplete ip act U) :
    ∀ (h : List O) (p : AdaptiveProtocol M O) (v : V), U v →
      0 ≤ p.probability ip act h v ∧
        ((p.next h).isSome → ∑ o, p.probability ip act (h ++ [o]) v = p.probability ip act h v)
  | [], p, v, hv => by
    refine ⟨zero_le_one, fun hs => ?_⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hs
    simpa [AdaptiveProtocol.probability, hm] using hU.sum_eq_one m v hv
  | x :: h, p, v, hv => by
    simp only [List.cons_append, AdaptiveProtocol.probability]
    cases p.next [] with
    | none => simp
    | some m =>
      simp only [Option.elim_some, ← Finset.mul_sum]
      rcases (hU.nonneg m x v hv).eq_or_lt with h0 | h0
      · simp [← h0]
      · obtain ⟨h1, h2⟩ := hU.probability h (p.afterFirst x) _ (hU.post m x v hv h0)
        exact ⟨mul_nonneg h0.le h1, fun hs => by rw [h2 hs]⟩

/-- The weights of the records are their probabilities. -/
noncomputable def weight (ip : V → V → ℂ) (act : M → O → V → V) (p : AdaptiveProtocol M O) (v : V)
    (h : List O) : ℝ≥0∞ :=
  ENNReal.ofReal (p.probability ip act h v)

/-- The weight of a record at which the protocol goes on is shared out among the next outcomes. -/
theorem IsComplete.weight_go (hU : IsComplete ip act U) (p : AdaptiveProtocol M O) {v : V}
    (hv : U v) : ∀ h ∉ {h | p.next h = none},
      ∑ o, weight ip act p v (h ++ [o]) = weight ip act p v h := fun h hh => by
  rw [weight, ← (hU.probability h p v hv).2 (Option.isSome_iff_ne_none.2 hh),
    ENNReal.ofReal_sum_of_nonneg fun o _ => (hU.probability _ p v hv).1]
  rfl

omit [Fintype O] in
/-- A record at which the protocol has halted has no continuation. -/
theorem weight_stop (p : AdaptiveProtocol M O) (v : V) : ∀ h ∈ {h | p.next h = none}, ∀ o,
    weight ip act p v (h ++ [o]) = 0 := fun h hh o => by
  rw [weight, AdaptiveProtocol.probability_eq_zero_of_next_eq_none ip act (h ++ [o]) p v h.length
    (by simp) (by simpa using hh), ENNReal.ofReal_zero]

open Classical in
/-- A sum of probabilities over records of one length. -/
theorem IsComplete.ofReal_finsum (hU : IsComplete ip act U) (p : AdaptiveProtocol M O) {v : V}
    (hv : U v) {n : ℕ} {A : Set (List O)} (hA : ∀ h ∈ A, h.length = n) :
    ENNReal.ofReal (∑ᶠ h ∈ A, p.probability ip act h v) =
      ∑' h, if h ∈ A then weight ip act p v h else 0 := by
  have hfin : A.Finite := (List.finite_length_eq O n).subset hA
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin,
    ENNReal.ofReal_sum_of_nonneg fun h _ => (hU.probability h p v hv).1,
    tsum_eq_sum (s := hfin.toFinset) fun h hh => if_neg fun h' => hh (hfin.mem_toFinset.2 h')]
  exact Finset.sum_congr rfl fun h hh => (if_pos (hfin.mem_toFinset.1 hh)).symm

/-- The probability of not having halted is what is running. -/
theorem IsComplete.running_eq (hU : IsComplete ip act U) (p : AdaptiveProtocol M O) {v : V}
    (hv : U v) (n : ℕ) : running {h | p.next h = none} (weight ip act p v) n =
      ENNReal.ofReal (p.notHaltedProbability ip act n v) := by
  classical
  rw [AdaptiveProtocol.notHaltedProbability, hU.ofReal_finsum p hv fun h hh => hh.1, running]
  exact tsum_congr fun h => by simp [Option.isSome_iff_ne_none]

open Classical in
/-- **The expected number is the mean.** When a protocol halts with probability one, the expected
number of its counted measurements is the sum over the complete runs of the probability of the run
times the number of the counted measurements made in it. -/
theorem expectedSteps_eq_mean (hU : IsComplete ip act U) (p : AdaptiveProtocol M O) {v : V}
    (hv : U v) (h0 : Tendsto (fun n => p.notHaltedProbability ip act n v) atTop (𝓝 0))
    (counted : M → Prop) :
    p.expectedSteps ip act v counted =
      ∑' h : {h // p.HaltsWith ip act h v}, ENNReal.ofReal (p.probability ip act h v) *
        ((Finset.range h.1.length).filter fun k => ∃ m ∈ p.next (h.1.take k), counted m).card := by
  have h0' : Tendsto (running {h | p.next h = none} (weight ip act p v)) atTop (𝓝 0) := by
    rw [funext (hU.running_eq p hv), ← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal h0
  have hT : Disjoint {h | ∃ m ∈ p.next h, counted m} {h | p.next h = none} :=
    Set.disjoint_left.2 fun h ⟨m, hm, _⟩ hn => by simp_all
  rw [AdaptiveProtocol.expectedSteps, tsum_congr fun n => hU.ofReal_finsum p hv (n := n)
    (A := {h | h.length = n ∧ ∃ m ∈ p.next h, counted m}) fun h hh => hh.1, ENNReal.tsum_comm]
  refine Eq.trans (tsum_congr fun h => ?_)
    ((tsum_eq_mean (hU.weight_go p hv) (weight_stop p v) h0' hT).trans ?_)
  · refine (tsum_eq_single h.length fun n hn => if_neg ?_).trans (by simp)
    rintro ⟨hl, -⟩
    exact hn hl.symm
  refine Eq.trans (tsum_congr fun h => ?_) (tsum_subtype {h | p.HaltsWith ip act h v} fun h =>
    ENNReal.ofReal (p.probability ip act h v) *
      ((Finset.range h.length).filter fun k => ∃ m ∈ p.next (h.take k), counted m).card).symm
  by_cases hh : 0 < p.probability ip act h v
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, AdaptiveProtocol.HaltsWith, hh, and_true]
    rfl
  · have hz : ENNReal.ofReal (p.probability ip act h v) = 0 :=
      ENNReal.ofReal_eq_zero.2 (not_lt.1 hh)
    simp [AdaptiveProtocol.HaltsWith, hh, weight, hz]

/-- **The complete runs exhaust the probability.** When a protocol halts with probability one, the
probabilities of the records with which it can halt add up to one. -/
theorem tsum_complete_eq_one (hU : IsComplete ip act U) (p : AdaptiveProtocol M O) {v : V}
    (hv : U v) (h0 : Tendsto (fun n => p.notHaltedProbability ip act n v) atTop (𝓝 0)) :
    ∑' h : {h // p.HaltsWith ip act h v}, ENNReal.ofReal (p.probability ip act h v) = 1 := by
  classical
  have h0' : Tendsto (running {h | p.next h = none} (weight ip act p v)) atTop (𝓝 0) := by
    rw [funext (hU.running_eq p hv), ← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal h0
  have h1 := eq_tsum_stopped (hU.weight_go p hv) (weight_stop p v) h0' []
  refine (tsum_subtype {h | p.HaltsWith ip act h v} fun h =>
    ENNReal.ofReal (p.probability ip act h v)).trans
      (Eq.trans (tsum_congr fun h => ?_) (h1.symm.trans ENNReal.ofReal_one))
  by_cases hh : 0 < p.probability ip act h v
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, AdaptiveProtocol.HaltsWith, hh, and_true,
      List.nil_append]
    rfl
  · have hz : ENNReal.ofReal (p.probability ip act h v) = 0 :=
      ENNReal.ofReal_eq_zero.2 (not_lt.1 hh)
    simp [AdaptiveProtocol.HaltsWith, hh, weight, hz]

end Protocol

section Hilbert

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {M O : Type*} [Fintype O]

/-- **Projective measurements.** For orthogonal projections that add up to the identity the
probabilities of the outcomes are not negative and add up to one in every unit vector, and a
possible outcome leaves a unit vector. -/
theorem isComplete_projections {P : M → O → V →ₗ[ℂ] V} (hs : ∀ m o, (P m o).IsSymmetric)
    (hi : ∀ m o v, P m o (P m o v) = P m o v) (h1 : ∀ m v, ∑ o, P m o v = v) :
    IsComplete (inner ℂ) (fun m o => P m o) fun v => ‖v‖ = 1 where
  nonneg m o v _ := by
    rw [(MeasurementSanity.outcome_innerProduct _ (hs m o) (hi m o) v).1]
    exact sq_nonneg _
  sum_eq_one m v hv := by
    simp only [outcomeProbability]
    rw [← Complex.re_sum, ← inner_sum, h1 m v, inner_self_eq_norm_sq_to_K, hv]
    simp
  post m o v _ h := (MeasurementSanity.postMeasurement_repeat _ (hs m o) (hi m o) v h).1

end Hilbert

section Forced

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]

/-- The measurements of the two pairs of the teleportation are complete on the unit states. -/
theorem isComplete_teleportPairProj [Fintype (SimpleClass C)] (p : UnitaryDual a) {t y : C}
    [Simple t] : IsComplete stateInner (teleportPairProj p)
      (IsUnitState : (t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) → Prop) where
  nonneg m o v _ := by
    rw [outcomeProbability, re_stateInner_teleportPairProj]
    exact stateNormSq_nonneg _
  sum_eq_one m v hv := by
    simp only [outcomeProbability, re_stateInner_teleportPairProj]
    rw [sum_stateNormSq_teleportPairProj, hv]
  post m o v _ h := by
    rw [outcomeProbability, re_stateInner_teleportPairProj] at h
    rw [IsUnitState, postMeasurement, outcomeProbability, re_stateInner_teleportPairProj,
      ChargeSanity.stateNormSq_smul, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt h.le,
      inv_mul_cancel₀ h.ne']

/-- Every other measurement from the first is an attempt. -/
theorem card_attempts (n : ℕ) :
    ((Finset.range n).filter fun k => k % 2 = 0).card = (n + 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      omega
    · rw [ih]
      omega

/-- Without multiplicities a forced measurement halts with probability one. -/
theorem tendsto_notHaltedProbability (p : UnitaryDual a)
    (hm : ∀ e : SimpleClass C, Module.finrank ℂ (e.out ⟶ p.dual ⊗ a) ≤ 1) {t y : C} [Simple t]
    {ψ : t ⟶ y ⊗ a} (hψ : IsUnitState ψ) :
    Tendsto (fun n => (forcedMeasurement C).notHaltedProbability stateInner (teleportPairProj p) n
      (teleportState p false ψ)) atTop (𝓝 0) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  have hU := isComplete_teleportPairProj p (t := t) (y := y)
  have hu := isUnitState_teleportState_false p hψ
  set q : ℕ → ℝ := fun n => (forcedMeasurement C).notHaltedProbability stateInner
    (teleportPairProj p) n (teleportState p false ψ) with hq
  have hq0 : ∀ n, 0 ≤ q n := fun n => finsum_nonneg fun h => finsum_nonneg fun _ =>
    (hU.probability h _ _ hu).1
  have hanti : Antitone fun n => ENNReal.ofReal (q n) := by
    rw [← funext (hU.running_eq (forcedMeasurement C) hu)]
    exact running_antitone (hU.weight_go _ hu) (weight_stop _ _)
  have hr : 0 < 1 / p.dim ^ 2 ∧ 1 / p.dim ^ 2 ≤ 1 :=
    ⟨one_div_pos.2 (pow_pos p.dim_pos 2),
      (div_le_one (pow_pos p.dim_pos 2)).2 (one_le_pow₀ p.one_le_dim)⟩
  refine squeeze_zero hq0 (fun n => ?_) ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.2 hr.2) (sub_lt_self 1 hr.1)).comp (Nat.tendsto_div_const_atTop two_ne_zero))
  refine le_trans ?_ (TeleportationSanity.forcedMeasurement_failure_bound p hm hψ (n / 2))
  exact (ENNReal.ofReal_le_ofReal_iff (hq0 _)).1 (hanti (Nat.mul_div_le n 2))

/-- **The mean number of attempts of a forced measurement.** Without multiplicities the records
with which the forced measurement ends have total probability one, and the mean over them of the
number `n` of attempts, for the records `f₁, e₂, f₂, …, eₙ, fₙ` of `2n - 1` outcomes, is at most
`d²`. -/
theorem forcedMeasurement_mean (p : UnitaryDual a)
    (hm : ∀ e : SimpleClass C, Module.finrank ℂ (e.out ⟶ p.dual ⊗ a) ≤ 1) {t y : C} [Simple t]
    {ψ : t ⟶ y ⊗ a} (hψ : IsUnitState ψ) :
    ∑' h : {h // (forcedMeasurement C).HaltsWith stateInner (teleportPairProj p) h
        (teleportState p false ψ)},
      ENNReal.ofReal ((forcedMeasurement C).probability stateInner (teleportPairProj p) h
        (teleportState p false ψ)) = 1 ∧
    ∑' h : {h // (forcedMeasurement C).HaltsWith stateInner (teleportPairProj p) h
        (teleportState p false ψ)},
      ENNReal.ofReal ((forcedMeasurement C).probability stateInner (teleportPairProj p) h
        (teleportState p false ψ)) * ((h.1.length + 1) / 2 : ℕ) ≤ ENNReal.ofReal (p.dim ^ 2) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  have hU := isComplete_teleportPairProj p (t := t) (y := y)
  have hu := TeleportationSanity.input_output_unit p hψ |>.1
  have h0 := tendsto_notHaltedProbability p hm hψ
  refine ⟨tsum_complete_eq_one hU _ hu h0, le_trans (le_of_eq ?_)
    (TeleportationSanity.forcedMeasurement_expected_attempts_le p hm hψ)⟩
  rw [expectedSteps_eq_mean hU _ hu h0]
  refine tsum_congr fun h => ?_
  refine congrArg (fun k : ℕ => _ * (k : ℝ≥0∞)) ?_
  rw [← card_attempts]
  refine congrArg Finset.card (Finset.ext fun k => ?_)
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hk => ?_
  have hl : (h.1.take k).length = k := List.length_take_of_le hk.le
  by_cases he : k % 2 = 0
  · simp [forcedMeasurement, hl, he]
  · simp [forcedMeasurement, hl, he]

end Forced

end Checks.MeasurementOnly
