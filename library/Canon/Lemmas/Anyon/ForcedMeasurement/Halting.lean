/-
Halting of forced measurements: repeated rounds of projective measurements until a wanted result.
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Artinian.Module

/-!
# Forced measurement halts geometrically fast

A forced measurement repeats a round of measurements until the record of a round is one of the
wanted ones. A round is described by its operators `B o`, one for each possible record `o`, whose
squared norms add up to that of the state. If an invariant subspace `W` has no nonzero invariant
subspace on which the wanted records are impossible, then on `W` the probability of missing
decreases geometrically at a rate that does not depend on the state, so the number of rounds has
bounded expectation.

For a round that consists of projective measurements `P j`, one after the other, this applies to
`reachSpace P T`, the smallest subspace invariant under all the projections that contains the
range of the self-adjoint sum `T` of the wanted operators.

## Main results

* `Anyon.ForcedMeasurement.exists_missProb_le_pow`: the geometric bound for a round.
* `Anyon.ForcedMeasurement.exists_sum_missProb_le`: the expected number of rounds is bounded
  uniformly in the state.
* `Anyon.ForcedMeasurement.exists_sum_missProb_round_le`: the same bound on `reachSpace`.
* `Anyon.ForcedMeasurement.sum_round_two`: the round of two measurements, for the alternating
  protocol.
-/

namespace Anyon.ForcedMeasurement

variable {𝕜 V Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- Orthogonal projections that sum to the identity split the square of the norm. -/
theorem sum_norm_sq_apply [Fintype Ω] {P : Ω → V →ₗ[𝕜] V} (hP : ∀ o, (P o).IsSymmetricProjection)
    (hP1 : ∀ v, ∑ o, P o v = v) (v : V) : ∑ o, ‖P o v‖ ^ 2 = ‖v‖ ^ 2 := by
  have key (o : Ω) : ‖P o v‖ ^ 2 = RCLike.re (inner 𝕜 v (P o v)) := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), (hP o).isSymmetric]
    exact congrArg (fun x => RCLike.re (inner 𝕜 v x))
      (LinearMap.congr_fun (hP o).isIdempotentElem.eq v)
  rw [Finset.sum_congr rfl fun o _ => key o, ← map_sum, ← inner_sum, hP1, inner_self_eq_norm_sq]

variable [Fintype Ω] [DecidableEq Ω]

/-- The probability, times the square of the norm of `v`, that none of `n` rounds with operators
`B` has a record in `S`. -/
noncomputable def missProb (B : Ω → V →ₗ[𝕜] V) (S : Finset Ω) : ℕ → V → ℝ
  | 0, v => ‖v‖ ^ 2
  | n + 1, v => ∑ o ∈ Sᶜ, missProb B S n (B o v)

variable {B : Ω → V →ₗ[𝕜] V} {S : Finset Ω}

/-- The probability of missing is nonnegative. -/
theorem missProb_nonneg (n : ℕ) (v : V) : 0 ≤ missProb B S n v := by
  induction n generalizing v with
  | zero => simp [missProb]
  | succ n ih => exact Finset.sum_nonneg fun o _ => ih _

/-- The probability of missing scales as the square of the norm. -/
theorem missProb_smul (n : ℕ) (c : 𝕜) (v : V) :
    missProb B S n (c • v) = ‖c‖ ^ 2 * missProb B S n v := by
  induction n generalizing v with
  | zero => simp [missProb, norm_smul, mul_pow]
  | succ n ih => simp only [missProb, map_smul, ih, Finset.mul_sum]

/-- The probability of missing is continuous in the state. -/
theorem continuous_missProb [FiniteDimensional 𝕜 V] (n : ℕ) :
    Continuous (missProb B S n) := by
  induction n with
  | zero => exact continuous_norm.pow 2
  | succ n ih =>
    exact continuous_finsetSum _ fun o _ => ih.comp (B o).continuous_of_finiteDimensional

section Kraus

variable (hB : ∀ v, ∑ o, ‖B o v‖ ^ 2 = ‖v‖ ^ 2)

include hB

/-- One further round does not increase the probability of missing. -/
theorem missProb_succ_le (n : ℕ) (v : V) : missProb B S (n + 1) v ≤ missProb B S n v := by
  induction n generalizing v with
  | zero =>
    simp only [missProb]
    rw [← hB v]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun o _ _ => sq_nonneg _
  | succ n ih =>
    rw [missProb, missProb]
    exact Finset.sum_le_sum fun o _ => ih _

/-- The probability of missing is antitone in the number of rounds. -/
theorem missProb_antitone (v : V) : Antitone fun n => missProb B S n v :=
  antitone_nat_of_succ_le fun n => missProb_succ_le hB n v

/-- The probability of missing is at most one. -/
theorem missProb_le_norm_sq (n : ℕ) (v : V) : missProb B S n v ≤ ‖v‖ ^ 2 :=
  missProb_antitone hB v (Nat.zero_le n)

/-- If one round and `n` more are sure to miss, then the wanted records are impossible in that
round and every continuation is sure to miss for `n` rounds. -/
theorem apply_eq_zero_of_missProb_succ_eq {n : ℕ} {v : V}
    (hv : missProb B S (n + 1) v = ‖v‖ ^ 2) :
    (∀ o ∈ S, B o v = 0) ∧ ∀ o ∉ S, missProb B S n (B o v) = ‖B o v‖ ^ 2 := by
  have hsplit : ∑ o ∈ S, ‖B o v‖ ^ 2 + ∑ o ∈ Sᶜ, ‖B o v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Finset.sum_add_sum_compl, hB]
  have hle : ∑ o ∈ Sᶜ, missProb B S n (B o v) ≤ ∑ o ∈ Sᶜ, ‖B o v‖ ^ 2 :=
    Finset.sum_le_sum fun o _ => missProb_le_norm_sq hB n _
  have hnonneg : 0 ≤ ∑ o ∈ S, ‖B o v‖ ^ 2 := Finset.sum_nonneg fun o _ => sq_nonneg _
  rw [missProb] at hv
  refine ⟨fun o ho => ?_, fun o ho => ?_⟩
  · have := (Finset.sum_eq_zero_iff_of_nonneg fun o _ => sq_nonneg ‖B o v‖).1
      (show ∑ o ∈ S, ‖B o v‖ ^ 2 = 0 by linarith) o ho
    simpa using this
  · exact (Finset.sum_eq_sum_iff_of_le fun o _ => missProb_le_norm_sq hB n _).1
      (show ∑ o ∈ Sᶜ, missProb B S n (B o v) = ∑ o ∈ Sᶜ, ‖B o v‖ ^ 2 by linarith) o (by simpa)

variable {W : Submodule 𝕜 V} (hW : ∀ o, ∀ x ∈ W, B o x ∈ W)
  (hW₀ : ∀ K ≤ W, (∀ o, ∀ x ∈ K, B o x ∈ K) → (∀ o ∈ S, ∀ x ∈ K, B o x = 0) → K = ⊥)

include hW hW₀

/-- There is a number of rounds that no nonzero vector of `W` is sure to miss. -/
theorem exists_eq_zero_of_missProb_eq [FiniteDimensional 𝕜 V] :
    ∃ N, ∀ v ∈ W, missProb B S N v = ‖v‖ ^ 2 → v = 0 := by
  let step : Submodule 𝕜 V → Submodule 𝕜 V := fun T =>
    W ⊓ ((⨅ o ∈ S, LinearMap.ker (B o)) ⊓ ⨅ o ∈ Sᶜ, T.comap (B o))
  have hstep : Monotone step := fun T T' h =>
    inf_le_inf_left _ <| inf_le_inf_left _ <| iInf₂_mono fun o _ => Submodule.comap_mono h
  let K : ℕ → Submodule 𝕜 V := fun n => step^[n] W
  have hK : ∀ n v, v ∈ W → missProb B S n v = ‖v‖ ^ 2 → v ∈ K n := by
    intro n
    induction n with
    | zero => exact fun v hv _ => hv
    | succ n ih =>
      intro v hv hmiss
      have h := apply_eq_zero_of_missProb_succ_eq hB hmiss
      rw [show K (n + 1) = step (K n) from Function.iterate_succ_apply' step n W]
      simp only [step, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
        Submodule.mem_comap, Finset.mem_compl]
      exact ⟨hv, h.1, fun o ho => ih _ (hW o v hv) (h.2 o ho)⟩
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes (R := 𝕜) (M := V)
    ⟨fun n => OrderDual.toDual (K n), monotone_nat_of_le_succ fun n =>
      hstep.antitone_iterate_of_map_le (show step W ≤ W from inf_le_left) n.le_succ⟩
  have hfix : step (K N) = K N :=
    (Function.iterate_succ_apply' step N W).symm.trans (hN (N + 1) N.le_succ).symm
  have hmem {x : V} (hx : x ∈ K N) :
      x ∈ W ∧ (∀ o ∈ S, B o x = 0) ∧ ∀ o ∉ S, B o x ∈ K N := by
    rw [← hfix] at hx
    simpa [step] using hx
  have hbot := hW₀ (K N) (fun x hx => (hmem hx).1) (fun o x hx => ?_)
    fun o ho x hx => (hmem hx).2.1 o ho
  · exact ⟨N, fun v hv hmiss => by simpa [hbot] using hK N v hv hmiss⟩
  · by_cases ho : o ∈ S
    · simp [(hmem hx).2.1 o ho]
    · exact (hmem hx).2.2 o ho

/-- On `W` the probability of missing decays geometrically, at a rate that
does not depend on the state. -/
theorem exists_missProb_le_pow [FiniteDimensional 𝕜 V] :
    ∃ (N : ℕ) (q : ℝ), 0 < N ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ n, ∀ v ∈ W, missProb B S n v ≤ q ^ (n / N) * ‖v‖ ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := exists_eq_zero_of_missProb_eq hB hW hW₀
  set N := N₀ + 1
  obtain ⟨q, hq0, hq1, hq⟩ : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ v ∈ W, missProb B S N v ≤ q * ‖v‖ ^ 2 := by
    have : ProperSpace V := FiniteDimensional.proper_rclike 𝕜 V
    have hcomp : IsCompact (Metric.sphere (0 : V) 1 ∩ W) :=
      (isCompact_sphere _ _).inter_right W.closed_of_finiteDimensional
    obtain ⟨q, hq0, hq1, hq⟩ : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
        ∀ v ∈ Metric.sphere (0 : V) 1 ∩ W, missProb B S N v ≤ q := by
      obtain he | hne := (Metric.sphere (0 : V) 1 ∩ W).eq_empty_or_nonempty
      · exact ⟨0, le_rfl, one_pos, by simp [he]⟩
      obtain ⟨x, hx, hmax⟩ := hcomp.exists_isMaxOn hne
        (continuous_missProb (B := B) (S := S) (𝕜 := 𝕜) N).continuousOn
      have hnorm : ‖x‖ = 1 := by simpa using hx.1
      refine ⟨_, missProb_nonneg N x, lt_of_le_of_ne ?_ ?_, fun v hv => hmax hv⟩
      · simpa [hnorm] using missProb_le_norm_sq hB N x
      · intro h
        have := hN₀ x hx.2 <| le_antisymm (missProb_le_norm_sq hB N₀ x) <| by
          simpa [N, hnorm, h] using missProb_succ_le (S := S) hB N₀ x
        simp [this] at hnorm
    refine ⟨q, hq0, hq1, fun v hv => ?_⟩
    obtain rfl | hv0 := eq_or_ne v 0
    · simpa using missProb_le_norm_sq hB N (0 : V)
    have hn : ‖v‖ ≠ 0 := by simpa using hv0
    have h := hq ((‖v‖⁻¹ : 𝕜) • v)
      ⟨by simp [norm_smul, hn], W.smul_mem _ hv⟩
    rw [missProb_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_pow,
      inv_mul_le_iff₀ (by positivity)] at h
    linarith
  have hcompose : ∀ n, ∀ v ∈ W, missProb B S (n + N) v ≤ q * missProb B S n v := by
    intro n
    induction n with
    | zero => intro v hv; simpa [missProb] using hq v hv
    | succ n ih =>
      intro v hv
      rw [show n + 1 + N = (n + N) + 1 from Nat.succ_add n N, missProb, missProb, Finset.mul_sum]
      exact Finset.sum_le_sum fun o _ => ih _ (hW o v hv)
  refine ⟨N, q, N₀.succ_pos, hq0, hq1, fun n v hv => ?_⟩
  refine (missProb_antitone hB v (Nat.div_mul_le_self n N)).trans ?_
  induction n / N with
  | zero => simp [missProb]
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ']
    exact ((hcompose _ v hv).trans (mul_le_mul_of_nonneg_left ih hq0)).trans_eq (by ring)

/-- The expected number of rounds is bounded, uniformly over `W`. -/
theorem exists_sum_missProb_le [FiniteDimensional 𝕜 V] :
    ∃ C : ℝ, ∀ n, ∀ v ∈ W,
      ∑ i ∈ Finset.range n, missProb B S i v ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨N, q, hN, hq0, hq1, h⟩ := exists_missProb_le_pow hB hW hW₀
  refine ⟨N * (1 - q)⁻¹, fun n v hv => ?_⟩
  refine (Finset.sum_le_sum fun i _ => h i v hv).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hblock : ∀ k : ℕ, ∑ i ∈ Finset.range (k * N), q ^ (i / N) =
      N * ∑ j ∈ Finset.range k, q ^ j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hconst : ∀ i ∈ Finset.range N, q ^ ((k * N + i) / N) = q ^ k := fun i hi => by
        rw [add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (Finset.mem_range.1 hi),
          zero_add]
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_congr rfl hconst,
        Finset.sum_range_succ, mul_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_mul_of_pos_right n hN)) fun i _ _ => pow_nonneg hq0 _).trans ?_
  rw [hblock]
  gcongr
  rw [← tsum_geometric_of_lt_one hq0 hq1]
  exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun i _ => pow_nonneg hq0 i

end Kraus

section Round

variable {Z : Type*}

/-- The operator of the record `o` of a round that measures `P 0`, `P 1`, …, `P (r - 1)` in this
order. -/
def round : {r : ℕ} → (Fin r → Z → V →ₗ[𝕜] V) → (Fin r → Z) → V →ₗ[𝕜] V
  | 0, _, _ => LinearMap.id
  | _ + 1, P, o => round (Fin.tail P) (Fin.tail o) ∘ₗ P 0 (o 0)

variable {r : ℕ} {P : Fin r → Z → V →ₗ[𝕜] V}

/-- A round of two measurements is their composite. -/
theorem round_two (P : Fin 2 → Z → V →ₗ[𝕜] V) (o : Fin 2 → Z) (v : V) :
    round P o v = P 1 (o 1) (P 0 (o 0) v) :=
  rfl

/-- The smallest subspace that contains the range of `T` and is invariant under all the
projections `P j z`. -/
def reachSpace (P : Fin r → Z → V →ₗ[𝕜] V) (T : V →ₗ[𝕜] V) : Submodule 𝕜 V :=
  sInf {W | LinearMap.range T ≤ W ∧ ∀ j z, W ≤ W.comap (P j z)}

/-- The range of `T` lies in its reachable subspace. -/
theorem range_le_reachSpace (T : V →ₗ[𝕜] V) : LinearMap.range T ≤ reachSpace P T :=
  le_sInf fun _ hW => hW.1

/-- The reachable subspace is invariant under every projection of the round. -/
theorem map_mem_reachSpace {T : V →ₗ[𝕜] V} (j : Fin r) (z : Z) {v : V}
    (hv : v ∈ reachSpace P T) : P j z v ∈ reachSpace P T :=
  Submodule.mem_sInf.2 fun W hW => hW.2 j z (Submodule.mem_sInf.1 hv W hW)

/-- A subspace invariant under the projections of a round is invariant under its operators. -/
theorem round_mem {r : ℕ} {P : Fin r → Z → V →ₗ[𝕜] V} {W : Submodule 𝕜 V}
    (hW : ∀ j z, ∀ x ∈ W, P j z x ∈ W) (o : Fin r → Z) {x : V} (hx : x ∈ W) :
    round P o x ∈ W := by
  induction r generalizing x with
  | zero => exact hx
  | succ r ih => exact ih (fun j => hW j.succ) _ (hW 0 _ _ hx)

variable [Fintype Z]

/-- The operators of a round split the square of the norm. -/
theorem sum_norm_sq_round {r : ℕ} {P : Fin r → Z → V →ₗ[𝕜] V}
    (hP : ∀ j z, (P j z).IsSymmetricProjection) (hP1 : ∀ j v, ∑ z, P j z v = v) (v : V) :
    ∑ o, ‖round P o v‖ ^ 2 = ‖v‖ ^ 2 := by
  induction r generalizing v with
  | zero => simp [round]
  | succ r ih =>
    rw [← (Fin.consEquiv fun _ => Z).sum_comp, Fintype.sum_prod_type,
      ← sum_norm_sq_apply (hP 0) (hP1 0) v]
    refine Finset.sum_congr rfl fun z _ => ?_
    simpa [round, Fin.consEquiv] using ih (P := Fin.tail P) (fun j => hP j.succ) (fun j => hP1 j.succ) (P 0 z v)

/-- The operators of a round add up to the identity. -/
theorem sum_round {r : ℕ} {P : Fin r → Z → V →ₗ[𝕜] V} (hP1 : ∀ j v, ∑ z, P j z v = v) (v : V) :
    ∑ o, round P o v = v := by
  induction r generalizing v with
  | zero => simp [round]
  | succ r ih =>
    rw [← (Fin.consEquiv fun _ => Z).sum_comp, Fintype.sum_prod_type]
    conv_rhs => rw [← hP1 0 v]
    refine Finset.sum_congr rfl fun z _ => ?_
    simpa [round, Fin.consEquiv] using ih (P := Fin.tail P) (fun j => hP1 j.succ) (P 0 z v)

variable [DecidableEq Z]

/-- The operators of the records with outcome `z` in the measurement `j` add up to `P j z`. -/
theorem sum_round_eq {r : ℕ} {P : Fin r → Z → V →ₗ[𝕜] V} (hP1 : ∀ j v, ∑ z, P j z v = v)
    (j : Fin r) (z : Z) (v : V) :
    ∑ o, (if o j = z then round P o v else 0) = P j z v := by
  induction r generalizing v with
  | zero => exact j.elim0
  | succ r ih =>
    rw [← (Fin.consEquiv fun _ => Z).sum_comp, Fintype.sum_prod_type]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, round, Fin.tail_cons, LinearMap.comp_apply]
      rw [Fintype.sum_eq_single z fun y hy => by simp [hy]]
      simpa [Fin.consEquiv] using sum_round (P := Fin.tail P) (fun j => hP1 j.succ) (P 0 z v)
    | succ i =>
      have h (y : Z) := ih (P := Fin.tail P) (fun j => hP1 j.succ) i (P 0 y v)
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, round, Fin.tail_cons,
        LinearMap.comp_apply, h]
      rw [← map_sum, hP1]
      rfl

/-- For a round of two measurements the records with a given last outcome `z` add up to
`P 1 z`. -/
theorem sum_round_two {P : Fin 2 → Z → V →ₗ[𝕜] V} (hP1 : ∀ j v, ∑ z, P j z v = v) (z : Z) :
    ∑ o ∈ Finset.univ.filter (fun o : Fin 2 → Z => o 1 = z), round P o = P 1 z := by
  ext v
  rw [LinearMap.sum_apply, Finset.sum_filter]
  exact sum_round_eq hP1 1 z v

variable (hP : ∀ j z, (P j z).IsSymmetricProjection) (hP1 : ∀ j v, ∑ z, P j z v = v)
  {S : Finset (Fin r → Z)} {T : V →ₗ[𝕜] V} (hT : ∑ o ∈ S, round P o = T) (hTsymm : T.IsSymmetric)

include hP hP1 hT hTsymm

/-- A subspace of `reachSpace P T` invariant under the operators of the round and annihilated by
the wanted ones is trivial. -/
theorem eq_bot_of_le_reachSpace [FiniteDimensional 𝕜 V] (K : Submodule 𝕜 V)
    (hKW : K ≤ reachSpace P T) (hK : ∀ o, ∀ x ∈ K, round P o x ∈ K)
    (hK₀ : ∀ o ∈ S, ∀ x ∈ K, round P o x = 0) : K = ⊥ := by
  have hPK (j : Fin r) (z : Z) {x : V} (hx : x ∈ K) : P j z x ∈ K := by
    rw [← sum_round_eq hP1 j z x]
    refine sum_mem fun o _ => ?_
    split_ifs
    exacts [hK o x hx, K.zero_mem]
  have hle : reachSpace P T ≤ Kᗮ := by
    refine sInf_le ⟨?_, fun j z x hx => ?_⟩
    · rintro _ ⟨w, rfl⟩
      rw [Submodule.mem_orthogonal]
      intro x hx
      rw [← hTsymm, ← hT, LinearMap.sum_apply, Finset.sum_eq_zero fun o ho => hK₀ o ho x hx,
        inner_zero_left]
    · simp only [Submodule.mem_comap, Submodule.mem_orthogonal] at hx ⊢
      intro y hy
      rw [← (hP j z).isSymmetric]
      exact hx _ (hPK j z hy)
  exact (Submodule.eq_bot_iff K).2 fun x hx =>
    inner_self_eq_zero.1 (Submodule.mem_orthogonal _ x |>.1 (hle (hKW hx)) x hx)

/-- On the reachable subspace the expected number of rounds is bounded uniformly in the state. -/
theorem exists_sum_missProb_round_le [FiniteDimensional 𝕜 V] :
    ∃ C : ℝ, ∀ n, ∀ v ∈ reachSpace P T,
      ∑ i ∈ Finset.range n, missProb (round P) S i v ≤ C * ‖v‖ ^ 2 :=
  exists_sum_missProb_le (sum_norm_sq_round hP hP1)
    (fun o _ hx => round_mem (fun j z _ h => map_mem_reachSpace j z h) o hx)
    (eq_bot_of_le_reachSpace hP hP1 hT hTsymm)

end Round

end Anyon.ForcedMeasurement
