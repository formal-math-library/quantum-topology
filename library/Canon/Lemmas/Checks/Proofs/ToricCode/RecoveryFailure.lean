/-
Recovery by guessing the chain of errors of a noisy toric code.
-/
import Canon.Lemmas.Checks.ToricCode.ErrorChains
import Canon.Lemmas.CombinatorialMap.Homology
import Canon.ToricCode.NoisyMemory.Proofs.LogicalError

/-!
# Recovery by guessing a chain of errors

The record of a noisy toric code shows the boundary of the chain of errors in the cubic lattice.
The source recovers by guessing a chain with this boundary, and fails when the guess and the true
chain differ by a cycle that does not bound a surface.  The probability of this event is the failure
probability of the library for the decoder that applies the product of the guessed errors.

## Main results

* `Checks.RecoveryFailure.mem_surfaceBoundaries_iff`
* `Checks.RecoveryFailure.memoryFailureProbability_eq`
-/

open CombinatorialMapB Finset ToricCode

namespace Checks.RecoveryFailure

variable {L : ℕ} [NeZero L] {T : ℕ}

/-- The chains of errors and wrongly read checks that bound a surface in the cubic lattice, the sums
of boundaries of its faces.  The faces in a slice are bounded by errors of one round, whose product
is a check.  The face above an error `P` is bounded by `P` in two successive rounds and by the
vertical links between them at the checks that `P` violates. -/
noncomputable def surfaceBoundaries (L T : ℕ) [NeZero L] :
    Submodule (ZMod 2) (NoiseHistory L T) :=
  Submodule.span (ZMod 2)
    ({ω | ∃ t, ∃ P : PauliError L, P.1 ∈ (squareTorus L).dual.boundaries ∧
        P.2 ∈ (squareTorus L).boundaries ∧ ω = (Pi.single t P, 0)} ∪
      {ω | ∃ t t' : Fin T, (t' : ℕ) = t + 1 ∧ ∃ P : PauliError L,
        ω = (Pi.single t P + Pi.single t' P, Pi.single t (syndrome L P))})

/-- A chain that bounds has no boundary. -/
theorem boundary_eq_zero {D V E F : Type*} [Fintype D] [Fintype E] [DecidableEq V] [DecidableEq E]
    [DecidableEq F] (M : CombinatorialMapB D V E F) {z : E → ZMod 2} (hz : z ∈ M.boundaries) :
    M.boundary z = 0 := by
  have : M.boundaries ≤ LinearMap.ker M.boundary := by
    rw [boundaries, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    exact funext fun v => M.star_dotProduct_dual_star v f
  exact this hz

/-- A product of checks violates no check. -/
theorem syndrome_eq_zero {P : PauliError L} (h₁ : P.1 ∈ (squareTorus L).dual.boundaries)
    (h₂ : P.2 ∈ (squareTorus L).boundaries) : syndrome L P = 0 := by
  funext c
  rcases c with v | f
  · exact congrFun (boundary_eq_zero _ h₂) v
  · exact congrFun (boundary_eq_zero _ h₁) f

/-- The record of a product of two histories is the sum of their records. -/
theorem syndromeHistory_add (ω η : NoiseHistory L T) :
    syndromeHistory L (ω + η) = syndromeHistory L ω + syndromeHistory L η := by
  have h : ∀ P Q, syndrome L (P + Q) = syndrome L P + syndrome L Q :=
    map_add (ErrorChains.syndromeHom L)
  refine Prod.ext (funext fun t => ?_) ?_
  · simp only [syndromeHistory, Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_add_distrib, h]
    exact add_add_add_comm _ _ _ _
  · simp only [syndromeHistory, Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_add_distrib, h]

/-- A chain that bounds a surface leaves no record, and the product of its errors is a product of
checks. -/
theorem syndromeHistory_eq_zero {ω : NoiseHistory L T} (h : ω ∈ surfaceBoundaries L T) :
    syndromeHistory L ω = 0 ∧ (∑ t, ω.1 t).1 ∈ (squareTorus L).dual.boundaries ∧
      (∑ t, ω.1 t).2 ∈ (squareTorus L).boundaries := by
  have h0 : syndrome L 0 = 0 := map_zero (ErrorChains.syndromeHom L)
  have hz : syndromeHistory L (0 : NoiseHistory L T) = 0 := by
    simpa using syndromeHistory_add (0 : NoiseHistory L T) 0
  induction h using Submodule.span_induction with
  | mem ω h =>
    rcases h with ⟨t, P, h₁, h₂, rfl⟩ | ⟨t, t', ht, P, rfl⟩
    · have hP : syndrome L P = 0 := syndrome_eq_zero h₁ h₂
      refine ⟨Prod.ext (funext fun k => ?_) ?_, by simpa using ⟨h₁, h₂⟩⟩
      · by_cases hk : t ≤ k <;> simp [syndromeHistory, sum_pi_single', hk, hP, h0]
      · simp [syndromeHistory, sum_pi_single', hP]
    · have hk : ∀ k, t' ≤ k ↔ t < k := fun k => by
        rw [Fin.le_def, Fin.lt_def, ht, Nat.succ_le_iff]
      refine ⟨Prod.ext (funext fun k => ?_) ?_, ?_⟩
      · rcases lt_trichotomy t k with h | rfl | h
        · simp [syndromeHistory, sum_add_distrib, sum_pi_single', hk, h, h.le, h.ne', h0,
            ZModModule.add_self]
        · simp [syndromeHistory, sum_add_distrib, sum_pi_single', hk, ZModModule.add_self]
        · simp [syndromeHistory, sum_add_distrib, sum_pi_single', hk, h.not_ge, h.not_gt, h.ne, h0]
      · simp [syndromeHistory, sum_add_distrib, h0, ZModModule.add_self]
      · simp [sum_add_distrib, ZModModule.add_self]
  | zero => exact ⟨hz, by simp⟩
  | add ω η _ _ h h' =>
    refine ⟨by rw [syndromeHistory_add, h.1, h'.1, add_zero], ?_⟩
    simp only [Prod.fst_add, Pi.add_apply, sum_add_distrib, Prod.snd_add]
    exact ⟨add_mem h.2.1 h'.2.1, add_mem h.2.2 h'.2.2⟩
  | smul c ω _ h =>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c with rfl | rfl
    · rw [zero_smul]
      exact ⟨hz, by simp⟩
    · rwa [one_smul]

/-- A chain bounds a surface exactly when it leaves no record and the product of its errors is a
product of checks. -/
theorem mem_surfaceBoundaries_iff (ω : NoiseHistory L T) :
    ω ∈ surfaceBoundaries L T ↔ syndromeHistory L ω = 0 ∧
      (∑ t, ω.1 t).1 ∈ (squareTorus L).dual.boundaries ∧
      (∑ t, ω.1 t).2 ∈ (squareTorus L).boundaries := by
  refine ⟨syndromeHistory_eq_zero, ?_⟩
  obtain ⟨h, m⟩ := ω
  rintro ⟨hω, h₁, h₂⟩
  cases T with
  | zero =>
    rw [Subsingleton.elim (h, m) 0]
    exact zero_mem _
  | succ n =>
    let A : Fin (n + 1) → PauliError L := fun t => ∑ s ∈ Iic t, h s
    have hA : A (Fin.last n) = ∑ s, h s := by
      rw [← Fin.top_eq_last, ← Iic_top]
    have hm : ∀ t, m t = syndrome L (A t) := fun t =>
      (sub_eq_zero.1 ((ZModModule.sub_eq_add _ _).trans
        (congrFun (congrArg Prod.fst hω) t))).symm
    have hsum : (h, m) = (∑ t : Fin n, (Pi.single t.castSucc (A t.castSucc) +
        Pi.single t.succ (A t.castSucc), Pi.single t.castSucc (syndrome L (A t.castSucc)))) +
        (Pi.single (Fin.last n) (A (Fin.last n)), 0) := by
      refine Prod.ext (funext fun s => ?_) (funext fun s => ?_)
      · simp only [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, sum_add_distrib]
        rw [add_right_comm, ← Fin.sum_univ_castSucc fun t =>
          Pi.single (M := fun _ => PauliError L) t (A t) s, Finset.sum_pi_single,
          if_pos (mem_univ s)]
        cases s using Fin.cases with
        | zero => simp [A, show Iic (0 : Fin (n + 1)) = {0} by ext; simp]
        | succ u =>
          have hu : u.succ ∉ Iic u.castSucc := by simp [Fin.le_def]
          simp [A, ErrorChains.Iic_succ, sum_insert hu, Pi.single_apply, add_assoc,
            ZModModule.add_self]
      · simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, Pi.zero_apply,
          add_zero]
        cases s using Fin.lastCases with
        | last => simp [hm, hA, syndrome_eq_zero h₁ h₂, Fin.castSucc_ne_last]
        | cast u => simp [hm, Pi.single_apply]
    rw [hsum]
    refine add_mem (sum_mem fun t _ => Submodule.subset_span
      (Or.inr ⟨t.castSucc, t.succ, by simp, _, rfl⟩))
      (Submodule.subset_span (Or.inl ⟨_, _, ?_, ?_, rfl⟩)) <;> rwa [hA]

open scoped Classical in
/-- When the chain `H r` is guessed from the record `r`, with the boundary that the record shows,
recovery fails with the probability that the true chain and the guess differ by a cycle that bounds
no surface. -/
theorem memoryFailureProbability_eq (p q : ℝ) {H : SyndromeRecord L T → NoiseHistory L T}
    (hH : ∀ ω, ErrorChains.errorBoundary (H (syndromeHistory L ω)) = ErrorChains.errorBoundary ω) :
    memoryFailureProbability L p q (fun r => ∑ t, (H r).1 t) =
      ∑ e : Fin T → PauliError L, ∑ f : Fin T → Check L → ZMod 2
        with (e, f) + H (syndromeHistory L (e, f)) ∉ surfaceBoundaries L T,
        noiseWeight L p q (e, f) := by
  refine sum_congr rfl fun e _ => sum_congr (filter_congr fun f _ => ?_) fun _ _ => rfl
  have h0 : syndromeHistory L ((e, f) + H (syndromeHistory L (e, f))) = 0 := by
    rw [syndromeHistory_add, (ErrorChains.syndromeHistory_eq_syndromeHistory_iff _ _).2 (hH _),
      ZModModule.add_self]
  have h1 : syndrome L ((∑ s, e s) + ∑ t, (H (syndromeHistory L (e, f))).1 t) = 0 := by
    rw [← sum_add_distrib]
    exact congrArg Prod.snd h0
  rw [mem_surfaceBoundaries_iff, isLogicalError_iff]
  simp only [h0, h1, true_and, ne_eq, not_true_eq_false, false_or]
  rw [← sum_add_distrib]
  rfl

end Checks.RecoveryFailure
