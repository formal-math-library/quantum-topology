/-
Potentials and centred turnings of alternating codes.
-/
import Canon.Lemmas.ColoredJones.Tail.NahmStates
import Canon.Lemmas.ColoredJones.Tail.StateTurning
import Canon.Lemmas.Diagram.CircleFlux
import Canon.Lemmas.Diagram.PlanarityCriterion

/-!
# Potentials of centred states

A turning of an alternating code is centred when the walks around the regions of the circles of
the all-`A` state all turn to the left, so that the outer face of every piece is a face of the Tait
graph.  Centred turnings exist for every alternating code, and in a connected code with any such
face outside.  A centred state is the jump of an integer potential on the regions, which is unique
up to a constant in a connected code.  In terms of the potential both the pairing and the linear
form have simple values, and twice the pairing plus the linear form is a multiple of `4`.

## Main definitions

* `Diagram.PD.IsCentredTurning`: centred turnings.

## Main results

* `Diagram.PD.exists_centredTurning`, `Diagram.PD.exists_centredTurning_outer`: centred turnings
  exist.
* `Diagram.PD.centredLinear_circleState`: the linear form has the value `4` on every circle.
* `Diagram.PD.exists_potential`, `Diagram.PD.potential_unique`, `Diagram.PD.isState_of_potential`:
  centred states and potentials.
* `Diagram.PD.pairing_eq_potential`, `Diagram.PD.centredLinear_eq_potential`,
  `Diagram.PD.four_dvd_weight`: the two forms in terms of a potential.
-/

open Finset Equiv
open ColoredJones.Tail

namespace Diagram

namespace PD

variable {D : PD} {τ : D.Dart → ℤ}

/-! ### Centred turnings -/

/-- A turning of the code is centred when the walks through the corners named by over darts all
turn to the left. -/
def IsCentredTurning (D : PD) (τ : D.Dart → ℤ) : Prop :=
  CombinatorialMapB.IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ ∧
    ∀ d, D.isOver d = true →
      CombinatorialMapB.cycleSum D.nextCorner (fun e => τ e - 1) d = -4

/-- A centred turning is odd on the arcs. -/
theorem IsCentredTurning.odd (hτ : D.IsCentredTurning τ) (d : D.Dart) :
    τ (D.edge d) = -τ d :=
  hτ.1.odd d

/-- A centred turning is a state turning. -/
theorem IsCentredTurning.isStateTurning (hτ : D.IsCentredTurning τ) : D.IsStateTurning τ :=
  IsStateTurning.of_isTurning D hτ.1

/-- A region of another kind than the outer face of its piece turns to the left. -/
theorem cycleSum_eq_neg_four {σ : D.Dart → ℤ}
    (hσ : CombinatorialMapB.IsTurning D.rotPerm D.edgePerm (fun _ => -1) σ) {O d : D.Dart}
    (hr : (Perm.SameCycle.setoid D.rotPerm ⊔ Perm.SameCycle.setoid D.edgePerm) O d)
    (hO : CombinatorialMapB.cycleSum D.nextCorner (fun e => σ e - 1) O = 4)
    (hd : ¬ D.nextCorner.SameCycle O d) :
    CombinatorialMapB.cycleSum D.nextCorner (fun e => σ e - 1) d = -4 :=
  (hσ.face d).resolve_left fun h4 => hd (hσ.sameCycle_of_eq_four hr hO h4)

/-- **Every alternating code has a centred turning.** -/
theorem exists_centredTurning (h : D.IsAlternating) : ∃ τ, D.IsCentredTurning τ := by
  classical
  obtain ⟨τ₀, h₀⟩ := D.exists_isTurning
  let O : Quotient (Perm.SameCycle.setoid D.rotPerm ⊔ Perm.SameCycle.setoid D.edgePerm) → D.Dart :=
    fun q => if D.isOver q.out = true then D.edge q.out else q.out
  have hO : ∀ q, Quotient.mk _ (O q) = q := fun q => by
    simp only [O]
    split
    · refine (Quotient.sound ?_).trans q.out_eq
      exact (le_sup_right : Perm.SameCycle.setoid D.edgePerm ≤ _)
        (Perm.SameCycle.refl _ _).apply_left
    · exact q.out_eq
  have hunder : ∀ q, D.isOver (O q) = false := fun q => by
    simp only [O]
    split_ifs with hq
    · rw [h, hq]; rfl
    · simpa using hq
  obtain ⟨τ, hτ, hτO⟩ := CombinatorialMapB.exists_isTurning_outer (γ := fun _ => -1)
    ⟨h₀.involutive, h₀.ne, h₀.genusZero, h₀.vertex, fun _ => neg_zero.symm⟩ O hO
  refine ⟨τ, hτ, fun d hd => cycleSum_eq_neg_four hτ (Quotient.exact (hO (Quotient.mk _ d)))
    (hτO _) fun hs => ?_⟩
  have := h.isOver_eq_of_sameCycle hs
  rw [hunder, hd] at this
  simp at this

/-- A relation on the darts of a connected code that is kept along arcs and around regions holds
everywhere. -/
theorem forall_dart_of_closed (hP : D.numPieces = 1) {p : D.Dart → Prop}
    (he : ∀ d, p d → p (D.edge d)) (hn : ∀ d, p d → p (D.nextCorner d)) {O : D.Dart} (hO : p O)
    (d : D.Dart) : p d := by
  have hrot : ∀ d, p d → p (D.rot d) := fun d hd => by
    rw [← nextCorner_edge]; exact hn _ (he d hd)
  have hall : ∀ (c : D.Crossing) (i j : ZMod 4), p (c, i) → p (c, j) := by
    intro c i j hi
    have key : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 ∨ j = i + 1 + 1 + 1 := by decide
    rcases key i j with rfl | rfl | rfl | rfl
    exacts [hi, hrot _ hi, hrot _ (hrot _ hi), hrot _ (hrot _ (hrot _ hi))]
  exact hall d.1 0 d.2 (forall_crossing_of_closed hP (p := fun c => p (c, 0))
    (fun x hx => hall _ _ 0 (he x (hall x.1 0 x.2 hx))) (c := O.1) (hall O.1 O.2 0 hO) d.1)

/-- **In a connected code any face of the Tait graph is the outer face of a centred turning.** -/
theorem exists_centredTurning_outer (h : D.IsAlternating) (hP : D.numPieces = 1) {O : D.Dart}
    (hO : D.isOver O = false) : ∃ τ, D.IsCentredTurning τ ∧ ∀ d, ¬ D.nextCorner.SameCycle O d →
      CombinatorialMapB.cycleSum D.nextCorner (fun e => τ e - 1) d = -4 := by
  obtain ⟨τ, hτ, h4⟩ := D.exists_isTurning_outer O
  set r := Perm.SameCycle.setoid D.rotPerm ⊔ Perm.SameCycle.setoid D.edgePerm
  have hall : ∀ d, r O d := forall_dart_of_closed hP (p := fun d => r O d)
    (fun d hd => Setoid.trans' _ hd ((le_sup_right : Perm.SameCycle.setoid D.edgePerm ≤ r)
      (Perm.SameCycle.refl _ _).apply_right))
    (fun d hd => Setoid.trans' _ hd (Perm.sameCycle_setoid_mul_le D.rotPerm D.edgePerm
      (Perm.SameCycle.refl (D.rotPerm * D.edgePerm) d).apply_right))
    (O := O) (Setoid.refl' _ _)
  have hin : ∀ d, ¬ D.nextCorner.SameCycle O d →
      CombinatorialMapB.cycleSum D.nextCorner (fun e => τ e - 1) d = -4 := fun d hd =>
    cycleSum_eq_neg_four hτ (hall d) h4 hd
  refine ⟨τ, ⟨hτ, fun d hd => hin d fun hs => ?_⟩, hin⟩
  have := h.isOver_eq_of_sameCycle hs
  rw [hd, hO] at this
  simp at this

/-- A centred turning around the cycle of the far ends of under darts. -/
theorem cycleSum_centred (h : D.IsAlternating) (hτ : D.IsCentredTurning τ)
    (e : D.Crossing × Fin 2) :
    CombinatorialMapB.cycleSum (centredSucc h) (fun a => 1 + τ (D.underEnd a)) e = 4 := by
  classical
  have h1 := CombinatorialMapB.cycleSum_map edge_underEnd_injective
    (fun a => nextCorner_edge_underEnd h a) (fun d => τ d - 1) e
  rw [hτ.2 _ (by simp [h (D.underEnd e), isOver_underEnd])] at h1
  simp only [CombinatorialMapB.cycleSum, hτ.odd] at h1 ⊢
  rw [show ∑ a with (centredSucc h).SameCycle e a, (1 + τ (D.underEnd a)) =
    -∑ a with (centredSucc h).SameCycle e a, (-τ (D.underEnd a) - 1) by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun a _ => by ring, ← h1]
  norm_num

/-- The linear form has the value `4` on every circle. -/
theorem centredLinear_circleState (h : D.IsAlternating) (hτ : D.IsCentredTurning τ)
    (p : Centred.Cyc (centredSucc h)) : D.centredLinear τ (Centred.circleState p) = 4 := by
  classical
  obtain ⟨e, rfl⟩ := Quotient.mk_surjective p
  rw [← cycleSum_centred h hτ e, CombinatorialMapB.cycleSum, sum_filter]
  show ∑ a, (1 + τ (D.underEnd a)) * ((Centred.circleState (Centred.cyc (centredSucc h) e) a :
    ℕ) : ℤ) = _
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : (centredSucc h).SameCycle e a
  · rw [if_pos ha, Centred.circleState,
      if_pos (show Centred.cyc (centredSucc h) a = Centred.cyc (centredSucc h) e from
        Quotient.sound ha.symm)]
    simp
  · rw [if_neg ha, Centred.circleState, if_neg fun hq : Centred.cyc (centredSucc h) a =
      Centred.cyc (centredSucc h) e => ha (Quotient.exact hq).symm]
    simp

/-! ### Potentials -/

section Potential

variable {g : D.Dart → ℤ} (hg : ∀ d, g (D.rot (D.edge d)) = g d)
include hg

/-- A potential at the next under dart on a circle. -/
theorem potential_underEnd_succ (h : D.IsAlternating) (e : D.Crossing × Fin 2) :
    g (D.underEnd (centredSucc h e)) = g (D.underEnd (Centred.other e)) := by
  rw [underEnd_centredSucc, apply_edge_eq_rot hg, underEnd_other]
  exact congrArg g (Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 1 + 1 = i + 2) _))

/-- A potential at the far end of the arc of the next under dart on a circle. -/
theorem potential_edge_underEnd_succ (h : D.IsAlternating) (e : D.Crossing × Fin 2) :
    g (D.edge (D.underEnd (centredSucc h e))) = g (D.edge (D.underEnd e)) := by
  rw [edge_underEnd_centredSucc, apply_edge_eq_rot hg]

/-- A jump of a potential that is not negative is a centred state. -/
theorem isState_of_potential (h : D.IsAlternating) {u : D.Crossing × Fin 2 → ℕ}
    (hu : ∀ e, (u e : ℤ) = g (D.underEnd e) - g (D.edge (D.underEnd e))) :
    Centred.IsState (centredSucc h) u := by
  intro e
  have h1 := hu e
  have h2 := hu (Centred.other e)
  have h3 := hu (centredSucc h e)
  have h4 := hu (centredSucc h (Centred.other e))
  rw [potential_underEnd_succ hg, potential_edge_underEnd_succ hg] at h3 h4
  rw [Centred.other_other] at h4
  omega

variable (h : D.IsAlternating) {u : D.Crossing × Fin 2 → ℕ}
  (hu : ∀ e, (u e : ℤ) = g (D.underEnd e) - g (D.edge (D.underEnd e)))
include hu

/-- The pairing in terms of the potential: squares at the under darts, less twice the products
along the arcs, plus twice the products at the crossings of the values on the far ends. -/
theorem pairing_eq_potential :
    (Centred.pairing (centredSucc h) u : ℤ) = ∑ e, g (D.underEnd e) ^ 2 -
      2 * ∑ e, g (D.underEnd e) * g (D.edge (D.underEnd e)) +
      2 * ∑ c, g (D.edge (D.underEnd (c, 0))) * g (D.edge (D.underEnd (c, 1))) := by
  have hs : ∀ e, (u (centredSucc h (Centred.other e)) : ℤ) =
      g (D.underEnd e) - g (D.edge (D.underEnd (Centred.other e))) := fun e => by
    rw [hu, potential_underEnd_succ hg, Centred.other_other, potential_edge_underEnd_succ hg]
  have hbc : ∑ e, g (D.underEnd e) * g (D.edge (D.underEnd (Centred.other e))) =
      ∑ e, g (D.underEnd e) * g (D.edge (D.underEnd e)) := by
    refine Fintype.sum_equiv ((Centred.otherEquiv (V := D.Crossing)).trans (centredSucc h)) _ _
      fun e => ?_
    show _ = g (D.underEnd (centredSucc h (Centred.other e))) *
      g (D.edge (D.underEnd (centredSucc h (Centred.other e))))
    rw [potential_underEnd_succ hg, Centred.other_other, potential_edge_underEnd_succ hg]
  have hcc : ∑ e, g (D.edge (D.underEnd e)) * g (D.edge (D.underEnd (Centred.other e))) =
      2 * ∑ c, g (D.edge (D.underEnd (c, 0))) * g (D.edge (D.underEnd (c, 1))) := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [Fin.sum_univ_two, show Centred.other ((c, 0) : D.Crossing × Fin 2) = (c, 1) from rfl,
      show Centred.other ((c, 1) : D.Crossing × Fin 2) = (c, 0) from rfl]
    ring
  rw [← hcc, Centred.pairing, Nat.cast_sum]
  rw [show ∑ e, ((u e * u (centredSucc h (Centred.other e)) : ℕ) : ℤ) =
      ∑ e, g (D.underEnd e) ^ 2 -
        ∑ e, g (D.underEnd e) * g (D.edge (D.underEnd (Centred.other e))) -
        ∑ e, g (D.underEnd e) * g (D.edge (D.underEnd e)) +
        ∑ e, g (D.edge (D.underEnd e)) * g (D.edge (D.underEnd (Centred.other e))) by
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [Nat.cast_mul, hs, hu]
    ring, hbc]
  ring

omit hg in
include h in
/-- The linear form of an odd function in terms of the potential. -/
theorem centredLinear_eq_potential (hodd : ∀ d, τ (D.edge d) = -τ d) :
    D.centredLinear τ u = ∑ d, (τ d - 1) * g d + 2 * ∑ e, g (D.underEnd e) := by
  have h1 : ∑ e, (τ (D.rot (D.underEnd e)) - 1) * g (D.rot (D.underEnd e)) =
      ∑ e, (-τ (D.underEnd e) - 1) * g (D.edge (D.underEnd e)) := by
    rw [← Equiv.sum_comp (centredSucc h) fun e =>
      (-τ (D.underEnd e) - 1) * g (D.edge (D.underEnd e))]
    refine sum_congr rfl fun e _ => ?_
    rw [← hodd (D.underEnd (centredSucc h e)), edge_underEnd_centredSucc]
  rw [sum_darts, sum_add_distrib, h1, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  show ∑ e, (1 + τ (D.underEnd e)) * (u e : ℤ) = _
  exact sum_congr rfl fun e _ => by rw [hu e]; ring

/-- Twice the pairing plus the linear form is a multiple of four. -/
theorem four_dvd_weight (hτ : CombinatorialMapB.IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) :
    (4 : ℤ) ∣ 2 * (Centred.pairing (centredSucc h) u : ℤ) + D.centredLinear τ u := by
  classical
  have h2 : (2 : ℤ) ∣ ∑ e, g (D.underEnd e) ^ 2 + ∑ e, g (D.underEnd e) := by
    rw [← sum_add_distrib]
    refine dvd_sum fun e _ => ?_
    rw [sq, ← mul_add_one]
    exact (Int.even_mul_succ_self _).two_dvd
  have h4 : (4 : ℤ) ∣ ∑ d, (τ d - 1) * g d := by
    rw [CombinatorialMapB.sum_eq_sum_cycleSum D.nextCorner (P := univ) (fun _ _ _ _ => mem_univ _)]
    refine dvd_sum fun q _ => ?_
    have hq : CombinatorialMapB.cycleSum D.nextCorner (fun d => (τ d - 1) * g d) q.out =
        g q.out * CombinatorialMapB.cycleSum D.nextCorner (fun d => τ d - 1) q.out := by
      simp only [CombinatorialMapB.cycleSum, mul_sum]
      refine sum_congr rfl fun d hd => ?_
      rw [apply_eq_of_sameCycle hg (mem_filter.1 hd).2]
      ring
    have h44 : CombinatorialMapB.cycleSum D.nextCorner (fun d => τ d - 1) q.out = 4 ∨
        CombinatorialMapB.cycleSum D.nextCorner (fun d => τ d - 1) q.out = -4 := hτ.face q.out
    rw [hq]
    rcases h44 with h44 | h44 <;> rw [h44]
    · exact dvd_mul_left _ _
    · exact (dvd_neg.2 dvd_rfl).mul_left _
  obtain ⟨a, ha⟩ := h2
  obtain ⟨b, hb⟩ := h4
  refine ⟨a - ∑ e, g (D.underEnd e) * g (D.edge (D.underEnd e)) +
    ∑ c, g (D.edge (D.underEnd (c, 0))) * g (D.edge (D.underEnd (c, 1))) + b, ?_⟩
  rw [pairing_eq_potential hg h hu, centredLinear_eq_potential h hu hτ.odd, hb]
  linear_combination (2 : ℤ) * ha

end Potential

/-- Potentials with the same jumps and one common value agree. -/
theorem potential_unique (h : D.IsAlternating) (hP : D.numPieces = 1) {O : D.Dart} {g g' : D.Dart → ℤ}
    (hg : ∀ d, g (D.rot (D.edge d)) = g d) (hg' : ∀ d, g' (D.rot (D.edge d)) = g' d)
    (hO : g O = g' O)
    (hj : ∀ e, g (D.underEnd e) - g (D.edge (D.underEnd e)) =
      g' (D.underEnd e) - g' (D.edge (D.underEnd e))) : g = g' := by
  refine funext fun d => forall_dart_of_closed hP (p := fun d => g d = g' d) (fun d hd => ?_)
    (fun d hd => by rw [nextCorner_apply, hg, hg', hd]) hO d
  cases hov : D.isOver d
  · have := hj (D.endAt d)
    rw [underEnd_endAt hov] at this
    omega
  · have := hj (D.endAt (D.edge d))
    rw [underEnd_endAt (by rw [h, hov]; rfl), D.edge_edge] at this
    omega

/-- **Every centred state has a potential**: the integer part of a rational one. -/
theorem exists_potential (h : D.IsAlternating) {u : D.Crossing × Fin 2 → ℕ}
    (hu : Centred.IsState (centredSucc h) u) :
    ∃ g : D.Dart → ℤ, (∀ d, g (D.rot (D.edge d)) = g d) ∧
      ∀ e, (u e : ℤ) = g (D.underEnd e) - g (D.edge (D.underEnd e)) := by
  set z : D.Dart → ℤ := fun d =>
    if D.isOver d then -(u (D.endAt (D.edge d)) : ℤ) else u (D.endAt d) with hz_def
  have hzu : ∀ e, z (D.underEnd e) = u e := fun e => by
    simp [z, isOver_underEnd, endAt_underEnd]
  have hz : ∀ d, z (D.edge d) = -z d := fun d => by
    cases hov : D.isOver d <;> simp [z, h d, hov, D.edge_edge]
  have hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0 := fun c => by
    rw [sum_crossing_under, Fin.sum_univ_two]
    simp only [← edge_underEnd_centredSucc h, hz, hzu]
    have h3 := hu (c, 0)
    rw [show Centred.other ((c, 0) : D.Crossing × Fin 2) = (c, 1) from rfl] at h3
    omega
  obtain ⟨q, hq, hqz⟩ := D.isPlanar.exists_flow_potential z hz hc
  refine ⟨fun d => ⌊q d⌋, fun d => congrArg _ (hq d), fun e => ?_⟩
  have h1 := hqz (D.underEnd e)
  rw [hzu] at h1
  show (u e : ℤ) = ⌊q (D.underEnd e)⌋ - ⌊q (D.edge (D.underEnd e))⌋
  rw [show q (D.underEnd e) = q (D.edge (D.underEnd e)) + ((u e : ℤ) : ℚ) by linarith,
    Int.floor_add_intCast]
  ring

end PD

end Diagram
