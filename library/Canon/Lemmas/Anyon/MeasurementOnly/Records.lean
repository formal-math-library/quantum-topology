import Canon.Lemmas.Anyon.MeasurementOnly.Sequences
import Canon.Lemmas.Anyon.ProtocolProbability
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Records of adaptive measurements

A record that goes on after the protocol has halted has probability zero, so the probability that
forced measurement has not halted after `2N` measurements is that of `N` failed attempts. For
orthogonal projections of a Hilbert space a record has the squared norm of the product of its
projections as probability and leaves that product divided by its norm.

## Main results

* `Anyon.AdaptiveProtocol.probability_eq_zero_of_next_eq_none`: nothing follows a halt.
* `Anyon.AdaptiveProtocol.probability_eq_prod`: the probability of a record is the product of those
  of its outcomes.
* `Anyon.AdaptiveProtocol.probability_eq_norm_sq`,
  `Anyon.AdaptiveProtocol.finalState_eq_inv_norm_smul`,
  `Anyon.AdaptiveProtocol.haltsWith_iff_ne_zero`: orthogonal projections of a Hilbert space.
* `Anyon.forcedMeasurement_notHaltedProbability_two_mul`: the failed attempts.
* `Anyon.forcedMeasurement_haltsWith_iff`: the complete runs of a forced measurement.
-/

universe v u u₁ u₂ u₃

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open scoped InnerProductSpace

namespace Anyon

namespace AdaptiveProtocol

section Halt

variable {V : Type u₁} [AddCommGroup V] [Module ℂ V] {M : Type u₂} {O : Type u₃}

/-- A record that goes on after the protocol has halted has probability zero. -/
theorem probability_eq_zero_of_next_eq_none (ip : V → V → ℂ) (act : M → O → V → V) :
    ∀ (h : List O) (p : AdaptiveProtocol M O) (v : V) (j : ℕ), j < h.length →
      p.next (h.take j) = none → p.probability ip act h v = 0
  | [], _, _, j, hj, _ => absurd hj (by simp)
  | o :: h, p, v, j, hj, hn => by
    rw [probability]
    cases hm : p.next [] with
    | none => rfl
    | some m =>
      cases j with
      | zero => simp [hm] at hn
      | succ j =>
        rw [Option.elim_some, probability_eq_zero_of_next_eq_none ip act h (p.afterFirst o) _ j
          (by simpa using hj) hn, mul_zero]

end Halt

section Hilbert

variable {V : Type u₁} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {M : Type u₂}
  {O : Type u₃} {P : M → O → V →ₗ[ℂ] V}

/-- **The probability of a record is the product of those of its outcomes.** Here the protocol
measures `m₁, …, mₙ` on the way, with projections `Pᵢ` for the recorded outcomes `oᵢ`; the `i`-th
outcome has the probability `⟨ψᵢ|Pᵢ|ψᵢ⟩` and leaves the state `ψᵢ₊₁ = Pᵢ ψᵢ / √⟨ψᵢ|Pᵢ|ψᵢ⟩`. -/
theorem probability_eq_prod (p : AdaptiveProtocol M O) {n : ℕ} (m : Fin n → M) (o : Fin n → O)
    (ψ : Fin (n + 1) → V) (hm : ∀ i : Fin n, p.next ((List.ofFn o).take i) = some (m i))
    (hψ : ∀ i : Fin n, ψ i.succ =
      ((√(⟪ψ i.castSucc, P (m i) (o i) (ψ i.castSucc)⟫_ℂ).re)⁻¹ : ℂ) •
        P (m i) (o i) (ψ i.castSucc)) :
    p.probability (inner ℂ) (fun m o => P m o) (List.ofFn o) (ψ 0) =
      ∏ i : Fin n, (⟪ψ i.castSucc, P (m i) (o i) (ψ i.castSucc)⟫_ℂ).re := by
  induction n generalizing p with
  | zero => simp [probability]
  | succ n ih =>
    have h0 : p.next [] = some (m 0) := by simpa using hm 0
    have h1 : postMeasurement (inner ℂ) (P (m 0) (o 0)) (ψ 0) = ψ 1 := by
      have := hψ 0
      simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero] at this
      rw [this, postMeasurement, outcomeProbability, Complex.ofReal_inv]
    rw [List.ofFn_succ, probability, h0, Option.elim_some, Fin.prod_univ_succ, h1]
    exact congrArg _ (ih (p.afterFirst (o 0)) (fun i => m i.succ) (fun i => o i.succ)
      (fun i => ψ i.succ) (fun i => by simpa [afterFirst, List.ofFn_succ] using hm i.succ)
      fun i => hψ i.succ)

/-- For an orthogonal projection `⟨v|P|v⟩` is the squared norm of `P v`. -/
theorem re_inner_projection (hs : ∀ m o, (P m o).IsSymmetric)
    (hi : ∀ m o v, P m o (P m o v) = P m o v) (m : M) (o : O) (v : V) :
    (⟪v, P m o v⟫_ℂ).re = ‖P m o v‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hs m o v (P m o v), hi]
  rfl

/-- The probability of a record of orthogonal projections is the squared norm of their product. -/
theorem probability_eq_norm_sq (hs : ∀ m o, (P m o).IsSymmetric)
    (hi : ∀ m o v, P m o (P m o v) = P m o v) (p : AdaptiveProtocol M O) (h : List O) {v : V}
    (hv : ‖v‖ = 1) :
    p.probability (inner ℂ) (fun m o => P m o) h v =
      ‖p.applyHistory (fun m o => P m o) h v‖ ^ 2 :=
  probability_eq (normSq := fun w : V => ‖w‖ ^ 2) (fun _ => sq_nonneg _) (by simp)
    (fun c w => by rw [norm_smul, mul_pow]) (fun m o c w => map_smul (P m o) c w)
    (re_inner_projection hs hi) h p v (by simp [hv])

/-- The state left by a possible record of orthogonal projections is their product applied to
the state, divided by its norm. -/
theorem finalState_eq_inv_norm_smul (hs : ∀ m o, (P m o).IsSymmetric)
    (hi : ∀ m o v, P m o (P m o v) = P m o v) (p : AdaptiveProtocol M O) (h : List O) {v : V}
    (hv : ‖v‖ = 1) (hpos : 0 < p.probability (inner ℂ) (fun m o => P m o) h v) :
    p.finalState (inner ℂ) (fun m o => P m o) h v =
      ((‖p.applyHistory (fun m o => P m o) h v‖⁻¹ : ℝ) : ℂ) •
        p.applyHistory (fun m o => P m o) h v := by
  rw [probability_eq_norm_sq hs hi p h hv] at hpos
  rw [finalState_eq (normSq := fun w : V => ‖w‖ ^ 2) (fun _ => sq_nonneg _) (by simp)
    (fun c w => by rw [norm_smul, mul_pow]) (fun m o c w => map_smul (P m o) c w)
    (re_inner_projection hs hi) h p v (by simp [hv]) hpos, Real.sqrt_sq (norm_nonneg _)]

/-- With orthogonal projections a run can end with a record exactly when the protocol halts there
and the product of the projections does not kill the state. -/
theorem haltsWith_iff_ne_zero (hs : ∀ m o, (P m o).IsSymmetric)
    (hi : ∀ m o v, P m o (P m o v) = P m o v) (p : AdaptiveProtocol M O) (h : List O) {v : V}
    (hv : ‖v‖ = 1) :
    p.HaltsWith (inner ℂ) (fun m o => P m o) h v ↔
      p.next h = none ∧ p.applyHistory (fun m o => P m o) h v ≠ 0 := by
  rw [HaltsWith, probability_eq_norm_sq hs hi p h hv, sq_pos_iff, norm_ne_zero_iff]

end Hilbert

end AdaptiveProtocol

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] {V : Type u₁} [AddCommGroup V] [Module ℂ V]

/-- Forced measurement has not halted after `2N` measurements with the probability that the `N`
attempts, which are every other measurement from the first, all fail. -/
theorem forcedMeasurement_notHaltedProbability_two_mul (ip : V → V → ℂ)
    (act : Bool → SimpleClass C → V → V) (N : ℕ) (v : V) :
    (forcedMeasurement C).notHaltedProbability ip act (2 * N) v =
      ∑ᶠ h ∈ {h : List (SimpleClass C) | h.length = 2 * N ∧
          ∀ k < N, h[2 * k]? ≠ some (SimpleClass.unit ℂ C)},
        (forcedMeasurement C).probability ip act h v := by
  refine finsum_mem_inter_support_eq _ _ _ ?_
  ext h
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support]
  constructor
  · rintro ⟨⟨hl, -⟩, hne⟩
    refine ⟨⟨hl, fun k hk he => hne ?_⟩, hne⟩
    refine AdaptiveProtocol.probability_eq_zero_of_next_eq_none ip act h _ v (2 * k + 1)
      (by omega) ?_
    have hlt : 2 * k < h.length := by omega
    have hlen : (h.take (2 * k + 1)).length = 2 * k + 1 := by simp; omega
    have hlast : (h.take (2 * k + 1)).getLast? = some (SimpleClass.unit ℂ C) := by
      rw [List.getLast?_take, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, he]
      rfl
    simp [forcedMeasurement, hlen, hlast]
  · rintro ⟨⟨hl, -⟩, hne⟩
    exact ⟨⟨hl, by simp [forcedMeasurement, hl]⟩, hne⟩

/-- **The complete runs of a forced measurement** are the strings `f₁, e₂, f₂, …, eₙ, fₙ` of
positive probability in which `fₙ` is the first vacuum outcome of the wanted pair. -/
theorem forcedMeasurement_haltsWith_iff (ip : V → V → ℂ) (act : Bool → SimpleClass C → V → V)
    (h : List (SimpleClass C)) (v : V) :
    (forcedMeasurement C).HaltsWith ip act h v ↔
      (∃ n, h.length = 2 * n + 1 ∧ ∀ j ≤ n, h[2 * j]? = some (SimpleClass.unit ℂ C) ↔ j = n) ∧
        0 < (forcedMeasurement C).probability ip act h v := by
  rw [← forcedMeasurement_complete_iff, AdaptiveProtocol.HaltsWith]
  refine and_congr_left fun hp => ⟨fun hn => ⟨hn, fun k hk => ?_⟩, And.left⟩
  cases hm : (forcedMeasurement C).next (h.take k) with
  | none =>
    exact absurd (AdaptiveProtocol.probability_eq_zero_of_next_eq_none ip act h _ v k hk hm) hp.ne'
  | some b =>
    have hl : (h.take k).length = k := by simp; omega
    by_cases h2 : k % 2 = 0 <;> simp [forcedMeasurement, hl, h2] at hm ⊢ <;> grind

end Anyon
