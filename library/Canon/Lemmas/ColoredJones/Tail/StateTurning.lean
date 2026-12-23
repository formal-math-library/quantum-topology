/-
Turnings of the arcs of a diagram code, for which every circle of every state turns once.
-/
import Canon.Lemmas.CombinatorialMap.Turning
import Canon.Lemmas.ColoredJones.Tail.VertexSum
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Graph.TruncationPlanar

/-!
# State turnings of diagram codes

The map of a diagram code with the angle `-1` at every corner has a turning.  Cutting the
crossings in two one by one turns its faces into the directed circles of a state, so a turning of
the code is a state turning (`Diagram.PD.IsStateTurning`).

## Main results

* `Diagram.PD.exists_isTurning`: every code has a turning, with all corners of angle `-1`.
* `Diagram.PD.exists_isTurning_outer`: any face can be its outer face.
* `Diagram.PD.IsStateTurning.of_isTurning`: every circle of every state then turns once.
* `Diagram.PD.circleTurn_edge`: the two directions of a circle turn oppositely.
-/

open Equiv Finset CombinatorialMapB

namespace Diagram

namespace PD

variable (D : PD)

/-- Where a permutation is the rotation at a crossing, its cycle there is the crossing. -/
theorem cycleSum_crossing {σ : Perm D.Dart} {c : D.Crossing}
    (h : ∀ i, σ (c, i) = D.rot (c, i)) (g : D.Dart → ℤ) (i : ZMod 4) :
    cycleSum σ g (c, i) = ∑ j, g (c, j) := by
  have hall : ∀ i k : ZMod 4, (Equiv.addRight (1 : ZMod 4)).SameCycle i k := by decide
  rw [cycleSum_of_semiconj (ι := Prod.mk c) (g := Equiv.addRight 1)
    (fun _ _ hab => congrArg Prod.snd hab) h, cycleSum, filter_true_of_mem fun k _ => hall i k]

/-- A turning of a code is a turning of its map with every crossing rotated and the angle `-1`
at every corner. -/
theorem exists_isTurning :
    ∃ τ, IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ := by
  refine CombinatorialMapB.exists_isTurning
    ⟨D.edge_edge, D.edge_ne, D.isGenusZero, fun z => ?_, fun _ => neg_zero.symm⟩
  obtain ⟨c, i⟩ := z
  rw [D.cycleSum_crossing (σ := D.rotPerm) fun _ => rfl]
  rfl

open Classical in
/-- Any face of a code is the outer face of one of its turnings. -/
theorem exists_isTurning_outer (p : D.Dart) :
    ∃ τ, IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ ∧
      cycleSum (D.rotPerm * D.edgePerm) (stepTurn D.edgePerm (fun _ => -1) τ) p = 4 := by
  obtain ⟨τ₀, h₀⟩ := D.exists_isTurning
  let P := Quotient.mk (Perm.SameCycle.setoid D.rotPerm ⊔ Perm.SameCycle.setoid D.edgePerm)
  obtain ⟨τ, h, hτ⟩ := CombinatorialMapB.exists_isTurning_outer
    (γ := fun _ => -1) ⟨h₀.involutive, h₀.ne, h₀.genusZero, h₀.vertex, fun _ => neg_zero.symm⟩
    (fun q => if q = P p then p else q.out) fun q => by
      by_cases hq : q = P p
      · rw [if_pos hq]
        exact hq.symm
      · rw [if_neg hq]
        exact q.out_eq
  refine ⟨τ, h, ?_⟩
  have h4 := hτ (P p)
  rwa [if_pos rfl] at h4

/-- The corner values at the two ends of a smoothing arc are opposite. -/
theorem cornerTurn_smooth (s : D.State) (d : D.Dart) :
    D.cornerTurn s (D.smooth s d) = -D.cornerTurn s d := by
  obtain ⟨c, i⟩ := d
  have key : ∀ a b : Bool, (if (!a) = b then (-1 : ℤ) else 1) = -(if a = b then -1 else 1) := by
    decide
  by_cases hc : D.isOver (c, i) = s c
  · rw [smooth, if_pos hc, cornerTurn, cornerTurn, D.isOver_rot]
    exact key _ _
  · rw [smooth, if_neg hc, cornerTurn, cornerTurn, D.isOver_sub_one]
    exact key _ _

/-- Where a permutation is the smoothing at a crossing, the angles there add up to those of two
vertices of degree two. -/
theorem cycleSum_smooth {σ : Perm D.Dart} (s : D.State) {c : D.Crossing}
    (h : ∀ i, σ (c, i) = D.smooth s (c, i)) (γ : D.Dart → ℤ)
    (hγ : ∀ i, γ (c, i) = D.cornerTurn s (c, i)) (i : ZMod 4) :
    cycleSum σ (fun w => γ w + 2) (c, i) = 4 := by
  set w := D.smooth s (c, i) with hw
  have hw1 : w.1 = c := D.smooth_fst s (c, i)
  have hσw : σ w = (c, i) := by
    rw [show w = (c, w.2) from Prod.ext hw1 rfl, h, ← show w = (c, w.2) from Prod.ext hw1 rfl, hw,
      D.smooth_involutive s (c, i)]
  have hne : (c, i) ≠ w := fun he => D.smooth_ne s (c, i) he.symm
  have hset : (univ.filter fun z => σ.SameCycle (c, i) z) = {(c, i), w} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hz
      refine (iff_of_sameCycle (f := σ) (P := fun v => v = (c, i) ∨ v = w) (fun v => ?_) hz).1
        (Or.inl rfl)
      constructor
      · rintro (h' | h')
        · exact Or.inr (σ.injective (h'.trans hσw.symm))
        · exact Or.inl (σ.injective (h'.trans ((h i).trans hw.symm).symm))
      · rintro (rfl | rfl)
        · exact Or.inr (h i)
        · exact Or.inl hσw
    · rintro (rfl | rfl)
      · exact Perm.SameCycle.refl _ _
      · rw [hw, ← h i]
        exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have hγw : γ w = D.cornerTurn s w := by
    have h' := hγ w.2
    rwa [← hw1, Prod.mk.eta] at h'
  rw [cycleSum, hset, sum_pair hne, hγ, hγw, hw, cornerTurn_smooth]
  ring

/-- The map in which the crossings of `S` are smoothed has a turning, that of the code. -/
theorem exists_isTurning_smoothed {τ : D.Dart → ℤ}
    (h : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) (s : D.State) (S : Finset D.Crossing) :
    ∃ σ : Perm D.Dart, (∀ d, σ d = if d.1 ∈ S then D.smooth s d else D.rot d) ∧
      IsTurning σ D.edgePerm (fun d => if d.1 ∈ S then D.cornerTurn s d else -1) τ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨D.rotPerm, fun d => by simp [rotPerm], by simpa using h⟩
  | @insert c S hc ih =>
    obtain ⟨σ, hσ, hT⟩ := ih
    obtain ⟨a, ha⟩ : ∃ a : ZMod 4, D.isOver (c, a) ≠ s c := by
      by_cases h0 : D.isOver (c, 0) = s c
      · refine ⟨0 + 1, ?_⟩
        rw [D.isOver_rot, h0]
        cases s c <;> decide
      · exact ⟨0, h0⟩
    have ha2 : D.isOver (c, a + 2) = D.isOver (c, a) := by
      rw [show a + 2 = a + 1 + 1 by ring, D.isOver_rot, D.isOver_rot, Bool.not_not]
    have ha1 : D.isOver (c, a + 1) = s c := by
      have key : ∀ x y : Bool, x ≠ y → (!x) = y := by decide
      rw [D.isOver_rot]
      exact key _ _ ha
    have ha3 : D.isOver (c, a + 3) = s c := by
      rw [show a + 3 = a + 2 + 1 by ring, D.isOver_rot, ha2, ← D.isOver_rot, ha1]
    have hrot : ∀ i, σ (c, i) = D.rot (c, i) := fun i => by rw [hσ, if_neg hc]
    have hval : ∀ d, (σ * swap (c, a) (c, a + 2)) d =
        if d.1 ∈ insert c S then D.smooth s d else D.rot d := by
      rintro ⟨c', i⟩
      by_cases hc' : c' = c
      · subst hc'
        rw [if_pos (mem_insert_self c' S)]
        obtain rfl | rfl | rfl | rfl : i = a ∨ i = a + 1 ∨ i = a + 2 ∨ i = a + 3 :=
          (by decide : ∀ a i : ZMod 4, i = a ∨ i = a + 1 ∨ i = a + 2 ∨ i = a + 3) a i
        · rw [Perm.mul_swap_apply_left, hrot, smooth, if_neg ha]
          exact Prod.ext rfl (by dsimp only [rot]; grind)
        · rw [Perm.mul_swap_apply_of_ne_of_ne, hrot, smooth, if_pos ha1]
          · rfl
          all_goals simp; decide
        · rw [Perm.mul_swap_apply_right, hrot, smooth, if_neg (by rw [ha2]; exact ha)]
          exact Prod.ext rfl (by dsimp only [rot]; ring)
        · rw [Perm.mul_swap_apply_of_ne_of_ne, hrot, smooth, if_pos ha3]
          · rfl
          all_goals simp; decide
      · rw [Perm.mul_swap_apply_of_ne_of_ne _ (by simp [hc']) (by simp [hc']), hσ]
        simp [hc']
    refine ⟨σ * swap (c, a) (c, a + 2), hval, hT.split ?_ ?_ (fun z hzx hzy => ?_) fun z => ?_⟩
    · simp only [ne_eq, Prod.mk.injEq, true_and]
      exact (by decide : ∀ a : ZMod 4, ¬ a = a + 2) a
    · have h1 : ∀ j, σ.SameCycle (c, j) (c, j + 1) := fun j =>
        ⟨1, by rw [zpow_one, hrot]; rfl⟩
      have h2 := (h1 a).trans (h1 (a + 1))
      rwa [show a + 1 + 1 = a + 2 by ring] at h2
    · obtain ⟨c', i⟩ := z
      by_cases hc' : c' = c
      · subst hc'
        obtain rfl | rfl : i = a + 1 ∨ i = a + 3 := by
          simp only [ne_eq, Prod.mk.injEq, true_and] at hzx hzy
          exact (by decide : ∀ a i : ZMod 4, ¬ i = a → ¬ i = a + 2 → i = a + 1 ∨ i = a + 3)
            a i hzx hzy
        · simp [hc, cornerTurn, ha1]
        · simp [hc, cornerTurn, ha3]
      · simp [hc']
    · obtain ⟨c', i⟩ := z
      by_cases hc' : c' ∈ insert c S
      · exact D.cycleSum_smooth s (fun j => by rw [hval, if_pos hc'])
          (fun w => if w.1 ∈ insert c S then D.cornerTurn s w else -1) (fun j => if_pos hc') i
      · rw [D.cycleSum_crossing fun j => by rw [hval, if_neg hc']]
        simp [hc']

/-- **Turning tangents for diagram codes**: for a turning of a code every directed circle of
every state turns once. -/
theorem IsStateTurning.of_isTurning {τ : D.Dart → ℤ}
    (h : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) : D.IsStateTurning τ := by
  refine ⟨h.odd, fun s d => ?_⟩
  obtain ⟨σ, hσ, hT⟩ := D.exists_isTurning_smoothed h s univ
  obtain rfl : σ = D.smoothPerm s := Perm.ext fun e => by simpa [smoothPerm] using hσ e
  have h4 := hT.face d
  simp only [cycleSum, stepTurn, mem_univ, if_true] at h4
  exact h4

/-- The two directions of a circle turn oppositely. -/
theorem circleTurn_edge {τ : D.Dart → ℤ} (hτ : ∀ d, τ (D.edge d) = -τ d) (s : D.State)
    (d : D.Dart) : D.circleTurn τ s (D.edge d) = -D.circleTurn τ s d :=
  cycleSum_stepTurn_apply (σ := D.smoothPerm s) (α := D.edgePerm) (D.smooth_involutive s)
    D.edge_edge (D.cornerTurn_smooth s) hτ d

end PD

end Diagram
