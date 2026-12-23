/-
Calculus of adaptive measurement protocols that implement a linear map up to scalars.
-/
import Canon.Lemmas.Anyon.ForcedMeasurement.Halting

/-!
# Adaptive measurement protocols

An adaptive protocol assigns to the outcomes recorded so far, oldest first, either the next
measurement or nothing, in which case it halts. A protocol realises the passage from the states
`E ψ` to the states `F ψ` if every halted history acts on all of them as `F` times one scalar and
the expected number of measurements is bounded relative to the square of the norm of the state.
A forced measurement that alternates two measurements in a subsystem is such a protocol.

## Main results

* `Anyon.Adaptive.realises_alternate`: forced measurement in a subsystem.
-/

namespace Anyon.Adaptive

variable {𝕜 H D Γ Z : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [AddCommGroup D] [Module 𝕜 D]

/-- The protocol that goes on as `next` after the first outcome `z`. -/
def after (next : List Z → Option Γ) (z : Z) : List Z → Option Γ :=
  fun h => next (z :: h)

/-- The operator of the history `h`, if the protocol halts exactly at its end. -/
def historyOp (meas : Γ → Z → H →ₗ[𝕜] H) : (List Z → Option Γ) → List Z → Option (H →ₗ[𝕜] H)
  | next, [] => if (next []).isNone then some LinearMap.id else none
  | next, z :: h => (next []).bind fun g => (historyOp meas (after next z) h).map (· ∘ₗ meas g z)

variable {meas : Γ → Z → H →ₗ[𝕜] H}

/-- The only halted history of a protocol that halts at once is the empty one. -/
theorem eq_nil_of_run {next : List Z → Option Γ} (hnext : next [] = none) {h : List Z}
    {K : H →ₗ[𝕜] H} (hK : historyOp meas next h = some K) : h = [] ∧ K = LinearMap.id := by
  cases h with
  | nil => exact ⟨rfl, by simpa [historyOp, hnext, eq_comm] using hK⟩
  | cons z h => simp [historyOp, hnext] at hK

section NotHalted

variable [Fintype Z]

/-- The probability, times the square of the norm of `v`, that the protocol makes more than `n`
measurements. -/
noncomputable def notHalted (meas : Γ → Z → H →ₗ[𝕜] H) :
    (List Z → Option Γ) → ℕ → H → ℝ
  | next, 0, v => if (next []).isNone then 0 else ‖v‖ ^ 2
  | next, n + 1, v =>
    (next []).elim 0 fun g => ∑ z, notHalted meas (after next z) n (meas g z v)

/-- The probability of not having halted is nonnegative. -/
theorem notHalted_nonneg (next : List Z → Option Γ) (n : ℕ) (v : H) :
    0 ≤ notHalted meas next n v := by
  induction n generalizing next v with
  | zero => rw [notHalted]; split_ifs <;> positivity
  | succ n ih =>
    rw [notHalted]
    cases next [] with
    | none => exact le_rfl
    | some g => exact Finset.sum_nonneg fun z _ => ih _ _

/-- A protocol that halts at once makes no measurement. -/
theorem notHalted_of_next_eq_none {next : List Z → Option Γ} (hnext : next [] = none) (n : ℕ)
    (v : H) : notHalted meas next n v = 0 := by
  cases n <;> simp [notHalted, hnext]

/-- The protocol `next` realises the passage from `E` to `F`: every halted history takes each
`E ψ` to `F ψ` times a scalar that does not depend on `ψ`, and the expected number of
measurements on `E ψ` is at most a constant times the square of its norm. -/
def Realises (meas : Γ → Z → H →ₗ[𝕜] H) (next : List Z → Option Γ) (E F : D →ₗ[𝕜] H) : Prop :=
  (∀ h K, historyOp meas next h = some K → ∃ k : 𝕜, K ∘ₗ E = k • F) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ψ, ∑ i ∈ Finset.range n, notHalted meas next i (E ψ) ≤ C * ‖E ψ‖ ^ 2

end NotHalted

section Alternate

variable [DecidableEq Z]

/-- The protocol that measures `g 0` and `g 1` alternately, until `g 1` gives the outcome `z₀`. -/
def alternate (g : Fin 2 → Γ) (z₀ : Z) : List Z → Option Γ
  | [] => some (g 0)
  | [_] => some (g 1)
  | _ :: w :: h => if w = z₀ then none else alternate g z₀ h

/-- The alternating protocol halts after a pair of outcomes ending in `z₀` and starts again
after every other pair. -/
theorem after_after_alternate (g : Fin 2 → Γ) (z₀ z w : Z) :
    after (after (alternate g z₀) z) w =
      if w = z₀ then (fun _ => none) else alternate g z₀ := by
  funext h
  simp only [after, alternate]
  split_ifs <;> rfl

open ForcedMeasurement

variable [Fintype Z] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {P : Fin 2 → Z → V →ₗ[𝕜] V} {g : Fin 2 → Γ} {z₀ : Z} {J : V →ₗ[𝕜] D →ₗ[𝕜] H} {N : D → ℝ}
  (hP : ∀ i z, (P i z).IsSymmetricProjection) (hP1 : ∀ i v, ∑ z, P i z v = v)
  (hmeas : ∀ i z v, meas (g i) z ∘ₗ J v = J (P i z v)) (hnorm : ∀ v ψ, ‖J v ψ‖ = ‖v‖ * N ψ)

include hmeas in
omit [Fintype Z] in
/-- Every halted history of the alternating protocol ends in the range of the wanted
projection. -/
theorem exists_historyOp_alternate (h : List Z) (K : H →ₗ[𝕜] H)
    (hK : historyOp meas (alternate g z₀) h = some K) (v : V) :
    ∃ x, K ∘ₗ J v = J (P 1 z₀ x) := by
  induction h using List.twoStepInduction generalizing K v with
  | nil => simp [historyOp, alternate] at hK
  | singleton z => simp [historyOp, alternate, after] at hK
  | cons_cons z w h ih _ =>
    obtain ⟨K', hK', rfl⟩ : ∃ K', historyOp meas (after (after (alternate g z₀) z) w) h = some K' ∧
        K = (K' ∘ₗ meas (g 1) w) ∘ₗ meas (g 0) z := by
      obtain ⟨K', hK', rfl⟩ := by simpa [historyOp, alternate, after] using hK
      exact ⟨K', hK', rfl⟩
    rw [after_after_alternate] at hK'
    rw [LinearMap.comp_assoc, hmeas, LinearMap.comp_assoc, hmeas]
    split_ifs at hK' with hw
    · exact ⟨P 0 z v, by rw [(eq_nil_of_run rfl hK').2, LinearMap.id_comp, hw]⟩
    · exact ih K' hK' _

include hP hP1 hmeas hnorm in
/-- After whole rounds, or whole rounds and one measurement, the alternating protocol has not
halted exactly when every round missed the wanted outcome. -/
theorem notHalted_alternate (n : ℕ) (v : V) (ψ : D) :
    notHalted meas (alternate g z₀) (2 * n) (J v ψ) =
        N ψ ^ 2 * missProb (round P) {o | o 1 = z₀} n v ∧
      notHalted meas (alternate g z₀) (2 * n + 1) (J v ψ) =
        N ψ ^ 2 * missProb (round P) {o | o 1 = z₀} n v := by
  have happly (i : Fin 2) (z : Z) (v : V) : meas (g i) z (J v ψ) = J (P i z v) ψ :=
    LinearMap.congr_fun (hmeas i z v) ψ
  induction n generalizing v with
  | zero =>
    refine ⟨by simp [notHalted, alternate, missProb, hnorm]; ring, ?_⟩
    simp only [notHalted, alternate, Option.elim_some, after,
      Option.isNone_some, Bool.false_eq_true, ↓reduceIte, happly, hnorm, missProb, mul_pow]
    rw [← Finset.sum_mul, sum_norm_sq_apply (hP 0) (hP1 0), mul_comm]
  | succ n ih =>
    have hstep (m : ℕ) : notHalted meas (alternate g z₀) (m + 2) (J v ψ) =
        ∑ z, ∑ w ∈ Finset.univ.erase z₀,
          notHalted meas (alternate g z₀) m (J (P 1 w (P 0 z v)) ψ) := by
      simp only [notHalted, alternate, after, Option.elim_some, happly]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
      have h := after_after_alternate g z₀ z
      rw [h z₀, if_pos rfl, notHalted_of_next_eq_none rfl, zero_add]
      exact Finset.sum_congr rfl fun w hw => by rw [h w, if_neg (Finset.ne_of_mem_erase hw)]
    have hmiss : ∑ z, ∑ w ∈ Finset.univ.erase z₀,
        N ψ ^ 2 * missProb (round P) {o | o 1 = z₀} n (P 1 w (P 0 z v)) =
          N ψ ^ 2 * missProb (round P) {o | o 1 = z₀} (n + 1) v := by
      rw [missProb, Finset.mul_sum, ← Finset.sum_product']
      refine Finset.sum_bij' (fun x _ => ![x.1, x.2]) (fun o _ => (o 0, o 1))
        (fun x hx => ?_) (fun o ho => ?_) (fun x _ => rfl) (fun o _ => ?_) (fun x _ => ?_)
      · simpa using hx
      · simpa using ho
      · funext i; fin_cases i <;> rfl
      · simp [round_two]
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, show 2 * n + 2 + 1 = (2 * n + 1) + 2 by ring,
      hstep, hstep]
    constructor <;> rw [← hmiss] <;>
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by
        first
        | exact (ih _).1
        | exact (ih _).2

include hP hP1 hmeas hnorm in
/-- Forced measurement in a subsystem: measuring `g 0` and `g 1` alternately until `g 1` gives
`z₀` carries the states `J u ψ` to multiples of `J v₀ ψ`, when the range of `P 1 z₀` is spanned
by `v₀` and `u` is reachable from it. -/
theorem realises_alternate [FiniteDimensional 𝕜 V] {u v₀ : V}
    (hu : u ∈ reachSpace P (P 1 z₀)) (hv₀ : ∀ x, ∃ c : 𝕜, P 1 z₀ x = c • v₀) :
    Realises meas (alternate g z₀) (J u) (J v₀) := by
  refine ⟨fun h K hK => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_historyOp_alternate hmeas h K hK u
    obtain ⟨c, hc⟩ := hv₀ x
    exact ⟨c, by rw [hx, hc, map_smul]⟩
  obtain ⟨C, hC⟩ := exists_sum_missProb_round_le hP hP1
    (sum_round_two hP1 z₀) (hP 1 z₀).isSymmetric
  refine ⟨2 * max C 0, by positivity, fun n ψ => ?_⟩
  calc ∑ i ∈ Finset.range n, notHalted meas (alternate g z₀) i (J u ψ)
      ≤ ∑ i ∈ Finset.range (2 * n), notHalted meas (alternate g z₀) i (J u ψ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by lia))
          fun i _ _ => notHalted_nonneg _ i _
    _ = 2 * (N ψ ^ 2 *
          ∑ i ∈ Finset.range n, missProb (round P) {o | o 1 = z₀} i u) := by
        have hpair (i : ℕ) := notHalted_alternate hP hP1 hmeas hnorm (z₀ := z₀) i u ψ
        induction n with
        | zero => simp
        | succ n ih =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ,
            Finset.sum_range_succ, ih, (hpair n).1, (hpair n).2, Finset.sum_range_succ]
          ring
    _ ≤ 2 * max C 0 * ‖J u ψ‖ ^ 2 := by
        rw [hnorm, mul_pow, mul_assoc, mul_comm (‖u‖ ^ 2), ← mul_assoc (max C 0),
          mul_comm (max C 0), mul_assoc (N ψ ^ 2)]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) two_pos.le
        exact (hC n u hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

end Alternate

end Anyon.Adaptive
