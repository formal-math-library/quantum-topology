/-
The six-vertex model of the Kauffman bracket on a diagram code.
-/
import Canon.LinkPoly.KauffmanBracket
import Canon.Lemmas.ColoredJones.Tail.StateTurning
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.StateCircles.DirectedSum
import Mathlib.Tactic.LinearCombination

/-!
# The six-vertex model

For a state turning `τ` every directed circle of every state turns once, so the factor
`-A ^ 2 - A ^ (-2) = η ^ 4 + η ^ (-4)` of a circle is the sum over its two directions of `η` to
its turning.  Exchanging the sum over the states with the sum over the directions of the arcs
leaves a product over the crossings: the coloured vertex sum of colour `1`.

* `Diagram.PD.bracketAt_eq_vertexSum_one`: the bracket is the vertex sum of colour `1`.
-/

open Finset PowerSeries

namespace Diagram

namespace PD

variable (D : PD) {R : Type*} [CommRing R]

/-- The two smoothings of a crossing that fit the directions `m` of the arcs at it, with their
turnings: the factor of one crossing in the exchanged sum. -/
def crossingFactor (η A : Rˣ) (m : D.Dart → Bool) (c : D.Crossing) : R :=
  ∑ b : Bool, if ∀ i : ZMod 4, m (D.smooth (fun _ => b) (c, i)) = !m (c, i) then
    (((cond b A⁻¹ A) * η ^ (∑ i : ZMod 4,
      if m (c, i) = false then D.cornerTurn (fun _ => b) (c, i) else 0) : Rˣ) : R) else 0

/-- The smoothing of a crossing only depends on the state there. -/
theorem smooth_congr_const (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    D.smooth s (c, i) = D.smooth (fun _ => s c) (c, i) := by
  simp only [smooth]

/-- The turning of a corner only depends on the state at its crossing. -/
theorem cornerTurn_congr_const (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    D.cornerTurn s (c, i) = D.cornerTurn (fun _ => s c) (c, i) := by
  simp only [cornerTurn]

/-- The exponent of a direction of the arcs in a state, split over the crossings. -/
theorem sum_turnWeight_marked (τ : D.Dart → ℤ) (s : D.State) (m : D.Dart → Bool)
    (hm : ∀ d, m (D.edge d) = !m d) :
    ∑ d with m d = true, D.turnWeight τ s d = (∑ d with m d = true, τ d) +
      ∑ c, ∑ i : ZMod 4,
        if m (c, i) = false then D.cornerTurn (fun _ => s c) (c, i) else 0 := by
  simp only [turnWeight, sum_add_distrib, add_right_inj]
  have h : ∑ d with m d = true, D.cornerTurn s (D.edge d) =
      ∑ e with m e = false, D.cornerTurn s e := by
    refine sum_equiv D.edgePerm (fun d => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_univ, true_and]
    change m d = true ↔ m (D.edge d) = false
    rw [hm]
    cases m d <;> simp
  rw [h, sum_filter, Fintype.sum_prod_type]
  simp only [D.cornerTurn_congr_const s]

/-- **The bracket as a sum over the directions of the arcs** of products over the crossings. -/
theorem bracketAt_eq_sum_directions (η A : Rˣ) (hη : η ^ 4 = -A ^ 2) {τ : D.Dart → ℤ}
    (hτ : D.IsStateTurning τ) :
    LinkPoly.bracketAt A D =
      (∑ m : D.Dart → Bool, if ∀ d, m (D.edge d) = !m d then
        ((η ^ ∑ d with m d = true, τ d : Rˣ) : R) * ∏ c, D.crossingFactor η A m c else 0) *
      (((η ^ (4 : ℤ) : Rˣ) : R) + ((η ^ (-4 : ℤ) : Rˣ) : R)) ^ D.loops := by
  classical
  have hpow4 : η ^ (4 : ℤ) = -A ^ 2 := by rw [← hη]; exact zpow_natCast η 4
  have hδ : -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 =
      ((η ^ (4 : ℤ) : Rˣ) : R) + ((η ^ (-4 : ℤ) : Rˣ) : R) := by
    have h : η ^ (-4 : ℤ) = -(A⁻¹) ^ 2 := by
      rw [zpow_neg, hpow4, inv_neg, inv_pow]
    rw [hpow4, h, Units.val_neg, Units.val_neg, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    ring
  unfold LinkPoly.bracketAt
  rw [hδ]
  have hs : ∀ s : D.State, (A : R) ^ (univ.filter fun c => s c = false).card *
      ((A⁻¹ : Rˣ) : R) ^ (univ.filter fun c => s c = true).card =
        ∏ c, ((cond (s c) A⁻¹ A : Rˣ) : R) := by
    intro s
    rw [← prod_filter_mul_prod_filter_not univ (fun c => s c = false)
        (fun c => ((cond (s c) A⁻¹ A : Rˣ) : R)),
      filter_congr (p := fun c => ¬ s c = false) (q := fun c => s c = true) (fun c _ => by simp),
      prod_congr (s₁ := univ.filter fun c => s c = false) (g := fun _ => (A : R)) rfl
        (fun c hc => by rw [(mem_filter.1 hc).2]; rfl),
      prod_congr (s₁ := univ.filter fun c => s c = true) (g := fun _ => ((A⁻¹ : Rˣ) : R)) rfl
        (fun c hc => by rw [(mem_filter.1 hc).2]; rfl),
      prod_const, prod_const]
  have hterm : ∀ s : D.State, (A : R) ^ (univ.filter fun c => s c = false).card *
      ((A⁻¹ : Rˣ) : R) ^ (univ.filter fun c => s c = true).card *
      (((η ^ (4 : ℤ) : Rˣ) : R) + ((η ^ (-4 : ℤ) : Rˣ) : R)) ^ D.numCircles s =
      (∑ m : D.Dart → Bool, if (∀ d, m (D.edge d) = !m d) ∧ ∀ d, m (D.smooth s d) = !m d then
        (∏ c, ((cond (s c) A⁻¹ A : Rˣ) : R)) *
          ((η ^ ∑ d with m d = true, D.turnWeight τ s d : Rˣ) : R) else 0) *
      (((η ^ (4 : ℤ) : Rˣ) : R) + ((η ^ (-4 : ℤ) : Rˣ) : R)) ^ D.loops := by
    intro s
    rw [hs, D.numCircles_eq s, pow_add, ← mul_assoc]
    congr 1
    change _ * _ ^ StateCircles.numCircles ⇑D.edgePerm ⇑(D.smoothPerm s) = _
    rw [← StateCircles.sum_directed_pow (α := D.edgePerm) (τ := D.smoothPerm s) η
      (D.turnWeight τ s) D.edge_edge D.edge_ne (D.smooth_involutive s) (D.smooth_ne s)
      (hτ.2 s) (D.circleTurn_edge hτ.1 s), mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_ite, mul_zero]
    rfl
  rw [sum_congr rfl fun s _ => hterm s, ← sum_mul, sum_comm]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : ∀ d, m (D.edge d) = !m d
  · rw [if_pos hm]
    simp only [crossingFactor]
    rw [Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    by_cases hall : ∀ d, m (D.smooth s d) = !m d
    · rw [if_pos ⟨hm, hall⟩, prod_congr rfl fun c _ => if_pos fun i => by
        rw [← D.smooth_congr_const s c i]; exact hall (c, i)]
      have hz : (η ^ ∑ d with m d = true, D.turnWeight τ s d) =
          (η ^ ∑ d with m d = true, τ d) * ∏ c, η ^ ∑ i : ZMod 4,
            if m (c, i) = false then D.cornerTurn (fun _ => s c) (c, i) else 0 := by
        rw [D.sum_turnWeight_marked τ s m hm, zpow_add]
        congr 1
        induction (univ : Finset D.Crossing) using Finset.induction with
        | empty => simp
        | insert a s' ha ih => rw [sum_insert ha, prod_insert ha, zpow_add, ih]
      simp only [Units.val_mul, prod_mul_distrib, hz, Units.coe_prod]
      ring
    · rw [if_neg fun h => hall h.2]
      obtain ⟨⟨c, i⟩, hd⟩ := not_forall.1 hall
      rw [prod_eq_zero (mem_univ c) (if_neg fun h => hd (by
        rw [D.smooth_congr_const s c i]; exact h i)), mul_zero]
  · rw [if_neg hm]
    exact sum_eq_zero fun s _ => if_neg fun h => hm h.1

/-- **The crossing of colour `1`.**  The two smoothings that fit the directions at a crossing
add up to the weight of the six-vertex model, which vanishes unless two strands leave, one of
them at least on an under dart. -/
theorem crossingFactor_eq (η A : Rˣ) (hη : η ^ 4 = -A ^ 2) (φ : PowerSeries ℤ →+* R)
    (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (m : D.Dart → Bool) (c : D.Crossing) :
    D.crossingFactor η A m c =
      if ∑ i : ZMod 4, (m (c, i)).toNat = 2 ∧ 1 ≤ D.underSum (fun d => (m d).toNat) c then
        ((A ^ (1 - 2 * D.underSum (fun d => (1 - ((m d).toNat : ℤ)) *
              ((m (D.bPartner d)).toNat : ℤ)) c) *
            η ^ (2 * (D.underSum (fun d => ((m d).toNat : ℤ)) c - 1)) : Rˣ) : R) *
          φ ((∏ i : ZMod 4, if D.isOver (c, i) = false then
              qPochhammerSelf X (m (c, i)).toNat *
                invOfUnit (qPochhammerSelf X (1 - (m (c, i)).toNat)) 1 else 1) *
            invOfUnit (qPochhammerSelf X (D.underSum (fun d => (m d).toNat) c - 1)) 1)
      else 0 := by
  have en : ∀ g : ZMod 4 → ℕ, ∑ i, g i = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
  have ez : ∀ g : ZMod 4 → ℤ, ∑ i, g i = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
  have z : (0 : ZMod 4) + 1 = 1 ∧ (1 : ZMod 4) + 1 = 2 ∧ (2 : ZMod 4) + 1 = 3 ∧
      (3 : ZMod 4) + 1 = 0 ∧ (0 : ZMod 4) - 1 = 3 ∧ (1 : ZMod 4) - 1 = 0 ∧ (2 : ZMod 4) - 1 = 1 ∧
      (3 : ZMod 4) - 1 = 2 := by decide
  have e' : ∀ g : ZMod 4 → PowerSeries ℤ, ∏ i, g i = g 0 * g 1 * g 2 * g 3 :=
    fun g => Fin.prod_univ_four g
  have f4 : ∀ P : ZMod 4 → Prop, (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := fun P =>
    ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun h i => by
      obtain ⟨h0, h1, h2, h3⟩ := h
      fin_cases i <;> assumption⟩
  simp only [crossingFactor, smooth, cornerTurn, underSum, bPartner, en, ez, e', f4, D.isOver_eq,
    Fintype.sum_bool, z]
  have p0 : φ (qPochhammerSelf X 0) = 1 := by simp [qPochhammerSelf]
  have i0 : φ (invOfUnit (qPochhammerSelf X 0) 1) = 1 := by
    have h := congrArg φ (qPochhammerSelf_X_mul_invOfUnit 0)
    rwa [map_mul, map_one, p0, one_mul] at h
  have hp : φ (qPochhammerSelf X 1) = 1 - ((A⁻¹ : Rˣ) : R) ^ 4 := by
    simp [qPochhammerSelf, hφ, zpow_neg]
  have hpi : φ (qPochhammerSelf X 1) * φ (invOfUnit (qPochhammerSelf X 1) 1) = 1 := by
    rw [← map_mul, qPochhammerSelf_X_mul_invOfUnit, map_one]
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  have hη2 : ((η⁻¹ : Rˣ) : R) ^ 2 = -((η : R) ^ 2 * ((A⁻¹ : Rˣ) : R) ^ 2) := by
    have h : (η⁻¹) ^ 2 = -(η ^ 2 * (A⁻¹) ^ 2) := by
      refine mul_left_cancel (a := η ^ 2) ?_
      rw [inv_pow η 2, mul_inv_cancel, mul_neg, ← mul_assoc, ← pow_add, hη, neg_mul, neg_neg,
        inv_pow, mul_inv_cancel]
    rw [← Units.val_pow_eq_pow_val, h]
    simp
  generalize D.oddOver c = o
  rcases o with _ | _ <;> rcases h0 : m (c, 0) with _ | _ <;> rcases h1 : m (c, 1) with _ | _ <;>
    rcases h2 : m (c, 2) with _ | _ <;> rcases h3 : m (c, 3) with _ | _ <;>
    simp +decide [h0, h1, h2, h3, p0, i0]
  all_goals
    first
    | linear_combination (A : R) * hη2 -
        ((A⁻¹ : Rˣ) : R) * (η : R) ^ 2 * hA
    | linear_combination ((A⁻¹ : Rˣ) : R) * hη2 +
        (η : R) ^ 2 * ((A⁻¹ : Rˣ) : R) ^ 3 * hA - (A : R) * (η : R) ^ 2 * hp -
        (A : R) * (η : R) ^ 2 * φ (qPochhammerSelf X 1) * hpi
    | linear_combination -(A : R) * hpi
    | linear_combination -((A⁻¹ : Rˣ) : R) * hpi

/-- **The bracket is the vertex sum of colour `1`.** -/
theorem bracketAt_eq_vertexSum_one (η A : Rˣ) (hη : η ^ 4 = -A ^ 2) (φ : PowerSeries ℤ →+* R)
    (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) {τ : D.Dart → ℤ} (hτ : D.IsStateTurning τ) :
    LinkPoly.bracketAt A D = D.vertexSum η A φ τ 1 := by
  classical
  have hL : loopWeight η 1 = ((η ^ (4 : ℤ) : Rˣ) : R) + ((η ^ (-4 : ℤ) : Rˣ) : R) := by
    simp [loopWeight, sum_range_succ, add_comm]
  rw [D.bracketAt_eq_sum_directions η A hη hτ, vertexSum, hL]
  congr 1
  simp only [D.crossingFactor_eq η A hη φ hφ, Fintype.prod_ite_zero, mul_ite, mul_zero, ← ite_and]
  rw [← sum_filter]
  refine sum_nbij' (fun m d => (m d).toNat) (fun n d => decide (n d = 1)) (fun m hm => ?_)
    (fun n hn => ?_) (fun m _ => ?_) (fun n hn => ?_) (fun m hm => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hm
    refine D.mem_vertexStates.2 ⟨fun d => ?_, fun c => (hm.2 c).1, fun c => (hm.2 c).2⟩
    rw [hm.1 d]
    cases m d <;> rfl
  · rw [mem_vertexStates] at hn
    have hb : ∀ d, (decide (n d = 1)).toNat = n d := fun d => by
      have h := hn.1 d
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by omega : n d ≤ 1) with h' | h' <;> simp [h']
    simp only [mem_filter, mem_univ, true_and, hb]
    refine ⟨fun d => ?_, fun c => ⟨hn.2.1 c, hn.2.2 c⟩⟩
    have h := hn.1 d
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by omega : n d ≤ 1) with h' | h' <;>
      simp_all
  · funext d
    change decide ((m d).toNat = 1) = m d
    cases m d <;> rfl
  · funext d
    have h := (D.mem_vertexStates.1 hn).1 d
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by omega : n d ≤ 1) with h' | h' <;> simp [h']
  · simp only [mem_filter, mem_univ, true_and] at hm
    have hpow : ∀ (g : D.Crossing → ℤ) (u : Rˣ), ∏ c, u ^ g c = u ^ ∑ c, g c := fun g u => by
      induction (univ : Finset D.Crossing) using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [sum_insert ha, prod_insert ha, zpow_add, ih]
    have hsum : ∑ d, τ d * ((m d).toNat : ℤ) = ∑ d with m d = true, τ d := by
      rw [sum_filter]
      refine sum_congr rfl fun d _ => ?_
      cases m d <;> simp
    have hser : φ (D.vertexSeries 1 fun d => (m d).toNat) = ∏ c : D.Crossing,
        φ ((∏ i : ZMod 4, if D.isOver (c, i) = false then
            qPochhammerSelf X (m (c, i)).toNat *
              invOfUnit (qPochhammerSelf X (1 - (m (c, i)).toNat)) 1 else 1) *
          invOfUnit (qPochhammerSelf X (D.underSum (fun d => (m d).toNat) c - 1)) 1) := by
      rw [← map_prod, prod_mul_distrib, ← Fintype.prod_prod_type (f := fun d : D.Dart =>
        if D.isOver d = false then qPochhammerSelf X (m d).toNat *
          invOfUnit (qPochhammerSelf X (1 - (m d).toNat)) 1 else 1), ← prod_filter]
      rfl
    have hR : D.cornerForm 1 (fun d => ((m d).toNat : ℤ)) = ∑ c : D.Crossing,
        D.underSum (fun d => (1 - ((m d).toNat : ℤ)) * ((m (D.bPartner d)).toNat : ℤ)) c := by
      rw [cornerForm, sum_underDarts]
    simp only [vertexWeight, weightAExponent, weightTurnExponent, transferSum, hser, hR,
      Nat.cast_one, prod_mul_distrib, ← Units.coe_prod, hpow, hsum, sum_sub_distrib, ← mul_sum,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Units.val_mul, zpow_add]
    ring_nf

end PD

end Diagram
