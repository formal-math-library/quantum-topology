/-
The weights of the centred states of an adequate alternating code are at least their loads.
-/
import Canon.Lemmas.ColoredJones.Tail.NahmPotential
import Canon.Lemmas.ColoredJones.Tail.VertexGround

/-!
# The weights of centred states are at least their loads

Let `τ` be a centred turning of an `A`-adequate alternating code.  A centred state with
values `0` and `1` is a spin state, whose drop is eight times the weight; the drop is at least
eight times the load at every crossing, because a crossing with load `2` follows no smoothing
exactly.  An arbitrary centred state is the sum of the jumps of the level sets of its potential,
the pairing is superadditive and the linear form additive, so its weight is at least its load as
well (`Diagram.PD.weight_dvd_and_load_le`).  Hence the centred state sums are `k`-stable for every
`k` (`Diagram.PD.isKStable_vertexCentredSum`).
-/

open Finset
open ColoredJones.Tail

namespace Diagram

namespace VertexLocal

/-- Balanced values without a leaving under dart follow no smoothing exactly. -/
theorem fine_smoothing_of_underCount_eq_zero (b : Bool) (v : ZMod 4 → Bool) (hv : Balanced v)
    (hu : underCount b v = 0) : fine b (smoothing b v) v = coarse b v + 8 := by
  have key : ∀ b p q r s, let v := values p q r s;
      Balanced v → underCount b v = 0 → fine b (smoothing b v) v = coarse b v + 8 := by decide
  rw [eq_values v] at hv hu ⊢
  exact key b _ _ _ _ hv hu

end VertexLocal

namespace PD

variable {D : PD} {τ : D.Dart → ℤ} (h : D.IsAlternating) (hτ : D.IsCentredTurning τ)
include h hτ

/-- The ground state of a centred turning leaves at the under darts. -/
theorem groundOut_eq_not_isOver (d : D.Dart) : groundOut τ d = !D.isOver d := by
  classical
  have key : ∀ e, groundOut τ (D.underEnd e) = true := by
    intro e
    have hstep : ∀ a, (D.smoothPerm (fun _ => false) * D.edgePerm) (D.underEnd a) =
        D.underEnd ((centredSucc h).symm a) := by
      intro a
      obtain ⟨b, rfl⟩ := (centredSucc h).surjective a
      rw [Equiv.symm_apply_apply]
      show D.smooth (fun _ => false) (D.edge (D.underEnd (centredSucc h b))) = _
      rw [edge_underEnd_centredSucc, smooth_not_isOver D _
        (by rw [isOver_rot_eq_not, isOver_underEnd])]
      exact Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 1 - 1 = i) _)
    have h1 := CombinatorialMapB.cycleSum_map underEnd_injective hstep
      (D.turnWeight τ fun _ => false) e
    rw [groundOut, decide_eq_true_eq, ← cycleSum_centred h hτ e]
    refine h1.trans (sum_congr ?_ fun a _ => ?_)
    · ext a
      simp only [mem_filter, mem_univ, true_and]
      exact Equiv.Perm.sameCycle_inv
    · simp [turnWeight, cornerTurn, h (D.underEnd a), isOver_underEnd, add_comm]
  have hst := hτ.isStateTurning
  cases hd : D.isOver d
  · rw [← underEnd_endAt hd, key]; rfl
  · rw [← edge_underEnd_endAt h hd, groundOut_edge hst, key, Bool.not_true]

variable (hA : D.IsAAdequate) {u : D.Crossing × Fin 2 → ℕ}
include hA

omit h hτ hA in
/-- The spin state of a centred state with values `0` and `1`. -/
theorem spinVec_centred (hle : ∀ e, u e ≤ 1) :
    spinVec (fun d => decide (D.centredDarts 1 u d = 1)) =
      fun d => (D.centredDarts 1 u d : ℤ) := by
  funext d
  have hd : D.centredDarts 1 u d = 0 ∨ D.centredDarts 1 u d = 1 := by
    unfold centredDarts
    have h1 := hle (D.endAt d)
    have h2 := hle (D.endAt (D.edge d))
    split <;> omega
  rcases hd with hd | hd <;> simp [spinVec, hd]

omit hτ hA in
/-- A centred state with values `0` and `1` is a spin state. -/
theorem isSpinState_centred (hu : Centred.IsState (centredSucc h) u) (hle : ∀ e, u e ≤ 1) :
    D.IsSpinState fun d => decide (D.centredDarts 1 u d = 1) := by
  refine ⟨fun d => ?_, fun c => ?_⟩
  · show decide (D.centredDarts 1 u (D.edge d) = 1) = !decide (D.centredDarts 1 u d = 1)
    cases hd : D.isOver d
    · rw [← underEnd_endAt hd, centredDarts_underEnd, centredDarts_edge_underEnd h]
      have := hle (D.endAt d)
      obtain hv | hv : u (D.endAt d) = 0 ∨ u (D.endAt d) = 1 := by omega
      all_goals simp [hv]
    · rw [← edge_underEnd_endAt h hd, D.edge_edge, centredDarts_underEnd,
        centredDarts_edge_underEnd h]
      have := hle (D.endAt (D.edge d))
      obtain hv | hv : u (D.endAt (D.edge d)) = 0 ∨ u (D.endAt (D.edge d)) = 1 := by omega
      all_goals simp [hv]
  · have hcast := fun d : D.Dart => congrFun (spinVec_centred (D := D) hle) d
    simp only [spinVec] at hcast
    unfold VertexLocal.Balanced
    simp only [hcast]
    rw [sum_crossing_under (fun d => (D.centredDarts 1 u d : ℤ)), Fin.sum_univ_two]
    simp only [centredDarts_underEnd, centredDarts_rot_underEnd h, Nat.cast_sub (hle _)]
    have h3 := hu (c, 0)
    rw [show Centred.other ((c, 0) : D.Crossing × Fin 2) = (c, 1) from rfl] at h3
    omega

omit hA in
/-- The drop of a centred state of colour `N`. -/
theorem vertexDrop_centredDarts {N : ℕ} (hle : ∀ e, u e ≤ N) :
    vertexDrop τ N (fun d => (D.centredDarts N u d : ℤ)) =
      N * (4 * (D.groundCircles : ℤ) - 2 * D.numCrossings - ∑ e, τ (D.underEnd e)) +
        (4 * (Centred.pairing (centredSucc h) u : ℤ) + 2 * D.centredLinear τ u) := by
  rw [vertexDrop, weightAExponent, cornerForm_centredDarts h hle,
    weightTurnExponent_centredDarts h (hτ.odd) hle]
  ring

/-- Four times the circles of the all-`A` state, in terms of a centred turning. -/
theorem four_mul_groundCircles :
    4 * (D.groundCircles : ℤ) = 2 * D.numCrossings + ∑ e, τ (D.underEnd e) := by
  have h0 := vertexDrop_centredDarts h hτ (u := 0) (N := 1) fun _ => Nat.zero_le _
  rw [Nat.cast_one, ← spinVec_centred (u := 0) (fun _ => Nat.zero_le _),
    show (fun d => decide (D.centredDarts 1 0 d = 1)) = groundOut τ from funext fun d => by
      rw [groundOut_eq_not_isOver h hτ]
      cases hd : D.isOver d <;> simp [centredDarts, hd],
    vertexDrop_one_groundOut (hτ.isStateTurning) hA] at h0
  simp [Centred.pairing] at h0
  omega

/-- The drop of a spin state is eight times the weight. -/
theorem vertexDrop_centred (hle : ∀ e, u e ≤ 1) :
    vertexDrop τ 1 (spinVec fun d => decide (D.centredDarts 1 u d = 1)) =
      4 * (Centred.pairing (centredSucc h) u : ℤ) + 2 * D.centredLinear τ u := by
  have h1 := vertexDrop_centredDarts h hτ (N := 1) hle
  rw [Nat.cast_one] at h1
  rw [spinVec_centred hle, h1, four_mul_groundCircles h hτ hA]
  ring

/-- The drop of a spin state is at least eight times each of its loads. -/
theorem eight_mul_load_le (hu : Centred.IsState (centredSucc h) u) (hle : ∀ e, u e ≤ 1)
    (v : D.Crossing) :
    8 * (Centred.load u v : ℤ) ≤
      4 * (Centred.pairing (centredSucc h) u : ℤ) + 2 * D.centredLinear τ u := by
  classical
  have hst := hτ.isStateTurning
  have hground := groundOut_eq_not_isOver h hτ
  have hx := isSpinState_centred h hu hle
  rw [← vertexDrop_centred h hτ hA hle]
  set x : D.Dart → Bool := fun d => decide (D.centredDarts 1 u d = 1) with hx_def
  have hne : x = groundOut τ → ∀ e, u e = 0 := fun he e => by
    have := congrFun he (D.underEnd e)
    simp [x, hground, isOver_underEnd, centredDarts_underEnd] at this
    have := hle e
    omega
  by_cases hg : x = groundOut τ
  · rw [hg, vertexDrop_one_groundOut hst hA]
    simp [Centred.load, hne hg]
  have h8 := eight_le_vertexDrop_one hst hA hx hg
  by_cases hv : Centred.load u v ≤ 1
  · omega
  have hv0 : u (v, 0) = 1 ∧ u (v, 1) = 1 := by
    have h1 := hle (v, 0)
    have h2 := hle (v, 1)
    have h3 : ¬ u (v, 0) + u (v, 1) ≤ 1 := hv
    omega
  have hload : Centred.load u v = 2 := by simp [Centred.load, hv0]
  have hcount : VertexLocal.underCount (D.oddOver v) (fun i => x (v, i)) = 0 := by
    rw [← underSum_spinVec, hx_def, spinVec_centred hle, underSum_eq, centredDarts_underEnd,
      centredDarts_underEnd, hv0.1, hv0.2]
    simp
  have hfine : 8 ≤ ∑ c, (VertexLocal.fine (D.oddOver c) (spinSmoothing x c) (fun i => x (c, i)) -
      VertexLocal.coarse (D.oddOver c) fun i => x (c, i)) := by
    have hv8 := VertexLocal.fine_smoothing_of_underCount_eq_zero (D.oddOver v) _ (hx.2 v) hcount
    refine le_trans ?_ (single_le_sum (f := fun c =>
      VertexLocal.fine (D.oddOver c) (spinSmoothing x c) (fun i => x (c, i)) -
        VertexLocal.coarse (D.oddOver c) fun i => x (c, i)) (fun c _ => ?_) (mem_univ v))
    · show (8 : ℤ) ≤ VertexLocal.fine _ (VertexLocal.smoothing _ _) _ - _
      rw [hv8]
      omega
    · have hs := (VertexLocal.smoothing_spec (D.oddOver c) (fun i => x (c, i)) (hx.2 c)).2
      show (0 : ℤ) ≤ VertexLocal.fine _ (VertexLocal.smoothing _ _) _ - _
      omega
  obtain ⟨j, hj, hj0⟩ := exists_sum_turnWeight hst (spinSmoothing x) hx.1 hx.smooth_spinSmoothing
  rw [vertexDrop_one_eq hx.1 (spinSmoothing x), hj, hload]
  by_cases hB : ∃ c, spinSmoothing x c = true
  · obtain ⟨c, hc⟩ := hB
    have := numCircles_add_two_le hA hc
    omega
  · have hs : spinSmoothing x = fun _ => false := funext fun c => by simpa using not_exists.1 hB c
    have hj1 : j ≠ 0 := fun hj1 => by
      have hd : x (D.edge (D.underEnd (v, 0))) = true := by
        simp [x, centredDarts_edge_underEnd h, hv0.1]
      have hturn := hj0.1 hj1 _ hd
      rw [hs] at hturn
      have hfalse := hground (D.edge (D.underEnd (v, 0)))
      simp [groundOut, hturn, h (D.underEnd (v, 0)), isOver_underEnd] at hfalse
    rw [hs] at hfine hj ⊢
    simp only [Bool.false_eq_true, filter_false, card_empty, groundCircles] at hfine hj ⊢
    omega

/-- **The weight of a centred state is an integer at least its load.** -/
theorem weight_dvd_and_load_le (hu : Centred.IsState (centredSucc h) u) :
    (4 : ℤ) ∣ 2 * (Centred.pairing (centredSucc h) u : ℤ) + D.centredLinear τ u ∧
      ∀ v, (Centred.load u v : ℤ) ≤ D.centredWeight h τ u := by
  classical
  obtain ⟨g, hg, hgu⟩ := exists_potential h hu
  have h4 := four_dvd_weight hg h hgu hτ.1
  refine ⟨h4, fun v => ?_⟩
  set b := fun e => g (D.underEnd e)
  set a := fun e => g (D.edge (D.underEnd e))
  set T : Finset ℤ := (univ : Finset (D.Crossing × Fin 2)).biUnion fun e => Ioc (a e) (b e)
  set lvl : ℤ → D.Crossing × Fin 2 → ℕ := fun t e => if a e < t ∧ t ≤ b e then 1 else 0
  have hab : ∀ e, a e ≤ b e := fun e => by
    have := hgu e
    simp only [a, b]
    omega
  have hstate : ∀ t, Centred.IsState (centredSucc h) (lvl t) := fun t =>
    isState_of_potential (g := fun d => if t ≤ g d then 1 else 0) (fun d => by simp only [hg]) h
      fun e => by
        have := hab e
        simp only [lvl, a, b] at this ⊢
        split_ifs <;> simp <;> omega
  have hsum : ∀ e, u e = ∑ t ∈ T, lvl t e := fun e => by
    have hfil : T.filter (fun t => a e < t ∧ t ≤ b e) = Ioc (a e) (b e) := by
      ext t
      simp only [mem_filter, mem_Ioc, T, mem_biUnion, mem_univ, true_and]
      exact ⟨fun ht => ht.2, fun ht => ⟨⟨e, ht⟩, ht⟩⟩
    simp only [lvl, ← sum_filter, hfil, sum_const, Int.card_Ioc, smul_eq_mul, mul_one]
    have := hgu e
    simp only [a, b]
    omega
  have hL : D.centredLinear τ u = ∑ t ∈ T, D.centredLinear τ (lvl t) := by
    rw [← map_sum]
    exact congrArg _ (funext fun e => by rw [hsum e, Finset.sum_apply])
  have hP2 : ∑ t ∈ T, Centred.pairing (centredSucc h) (lvl t) ≤
      Centred.pairing (centredSucc h) u := by
    simp only [Centred.pairing]
    rw [sum_comm]
    refine sum_le_sum fun e _ => ?_
    rw [hsum e, hsum (centredSucc h (Centred.other e)), sum_mul]
    exact sum_le_sum fun t ht => Nat.mul_le_mul_left _
      (single_le_sum (f := fun t => lvl t (centredSucc h (Centred.other e)))
        (fun _ _ => Nat.zero_le _) ht)
  have hlvl : ∀ t ∈ T, 8 * (Centred.load (lvl t) v : ℤ) ≤
      4 * (Centred.pairing (centredSucc h) (lvl t) : ℤ) + 2 * D.centredLinear τ (lvl t) :=
    fun t _ => eight_mul_load_le h hτ hA (hstate t)
      (fun e => by simp only [lvl]; split <;> omega) v
  have h1 := sum_le_sum hlvl
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← hL] at h1
  have hload : (Centred.load u v : ℤ) = ∑ t ∈ T, (Centred.load (lvl t) v : ℤ) := by
    simp only [Centred.load, hsum, Nat.cast_add, Nat.cast_sum, sum_add_distrib]
  rw [← hload] at h1
  have h2 : (∑ t ∈ T, (Centred.pairing (centredSucc h) (lvl t) : ℤ)) ≤
      (Centred.pairing (centredSucc h) u : ℤ) := by exact_mod_cast hP2
  obtain ⟨w, hw⟩ := h4
  rw [centredWeight, hw]
  omega

/-- The weight of a centred state is not negative. -/
theorem centredWeight_nonneg (hu : Centred.IsState (centredSucc h) u) :
    0 ≤ D.centredWeight h τ u := by
  rcases isEmpty_or_nonempty D.Crossing with hV | ⟨⟨v⟩⟩
  · rw [centredWeight, show u = 0 from funext fun e => hV.elim e.1, map_zero]
    simp [Centred.pairing]
  · have := (weight_dvd_and_load_le h hτ hA hu).2 v
    omega

/-- **The centred state sums of the vertex sums are `k`-stable** for every `k`. -/
theorem isKStable_vertexCentredSum (k : ℕ) :
    IsKStable k fun n => ∑ u ∈ Centred.box (centredSucc h) n,
      (D.centredSign τ u : LaurentSeries ℤ) * qPow (D.centredWeight h τ u) *
        Centred.weightSeries n u := by
  refine Centred.isKStable_centredSum (L := D.centredLinear τ) (isAdequate_centredSucc h hA)
    (fun u hu => ?_) (centredLinear_circleState h hτ)
    (fun z m => ?_) (fun u => ?_) k
  · obtain ⟨w, hw⟩ := (weight_dvd_and_load_le h hτ hA hu).1
    rw [centredWeight, hw]
    omega
  · rw [centredSign, centredSign,
      Centred.map_addCycles _ (centredLinear_circleState h hτ),
      show ∀ a b : ℤ, (a + 4 * b) / 2 = a / 2 + 2 * b from fun a b => by omega, zpow_add,
      zpow_mul]
    simp
  · rw [centredSign]
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (D.centredLinear τ u / 2)) with hs | hs <;> rw [hs]
    · simpa using vanishBelow_one le_rfl
    · simpa using (vanishBelow_one (d := 0) le_rfl).neg

end PD

end Diagram
