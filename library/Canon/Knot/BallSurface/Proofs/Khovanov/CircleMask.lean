/-
The circles of a state computed as bit masks.
-/
import Canon.Knot.BallSurface.Proofs.Khovanov.BitMove
import Canon.Other.Proofs.Lemmas.LinkHomology.StateSaddle
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Circles as bit masks

The slot `(c, i)` is the bit `4 c + i`, the free circles follow.  With the edges packed eight bits
a slot into one number, the circle of a state through a slot is found by walking alternately
along smoothing and edge until the walk is back at its start.

## Main results

* `FarFloer.HaydenSundberg.isCircleMask_circleMask`.
-/

noncomputable section

open Canon Function

namespace FarFloer.HaydenSundberg

/-- The slot across the edge, read in a packed table. -/
def edgeAt (E s : ℕ) : ℕ := Nat.mod (Nat.shiftRight E (Nat.mul 8 s)) 256

/-- The slot across the smoothing of its crossing, for the mask `B` of `1`-smoothed crossings. -/
def partnerAt (B s : ℕ) : ℕ :=
  Nat.xor s (Nat.add 1 (Nat.mul 2 (Nat.land (Nat.shiftRight B (Nat.div s 4)) 1)))

/-- The slots met by the walk from `s` until it is back at `x`, joined to those in `acc`.

The operations on numbers are written out, as the kernel evaluates this form several times faster
than the operators. -/
def circleWalk (E B x fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ acc => acc)
    (fun _ next s acc =>
      bif Nat.beq (edgeAt E (partnerAt B s)) x then
        Nat.lor (Nat.lor acc (Nat.pow 2 s)) (Nat.pow 2 (partnerAt B s))
      else next (edgeAt E (partnerAt B s))
        (Nat.lor (Nat.lor acc (Nat.pow 2 s)) (Nat.pow 2 (partnerAt B s)))) fuel

theorem circleWalk_succ (E B x k s acc : ℕ) :
    circleWalk E B x (k + 1) s acc =
      if edgeAt E (partnerAt B s) = x then acc ||| 2 ^ s ||| 2 ^ partnerAt B s
      else circleWalk E B x k (edgeAt E (partnerAt B s)) (acc ||| 2 ^ s ||| 2 ^ partnerAt B s) := by
  show (bif _ then _ else _) = _
  by_cases h : edgeAt E (partnerAt B s) = x
  · rw [if_pos h, show Nat.beq (edgeAt E (partnerAt B s)) x = true by rw [h]; exact Nat.beq_refl x]
    rfl
  · rw [if_neg h, show Nat.beq (edgeAt E (partnerAt B s)) x = false from
      Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e)]
    rfl

/-- The circle through a point of a diagram with `n` crossings, as a mask. -/
def circleMask (E n B x : ℕ) : ℕ := if x < 4 * n then circleWalk E B x (4 * n) x 0 else 2 ^ x

/-- The number of a slot. -/
def slotIndex {n : ℕ} (x : Fin n × Fin 4) : ℕ := 4 * x.1 + x.2

/-- The number of a point: slots first, then free circles. -/
def pointIndex {D : UnorientedDiagram}
    (z : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) : ℕ :=
  Sum.elim slotIndex (fun i : Fin D.numFreeCircles => 4 * D.numCrossings + (i : ℕ)) z

theorem slotIndex_lt {n : ℕ} (x : Fin n × Fin 4) : slotIndex x < 4 * n := by
  obtain ⟨⟨c, hc⟩, ⟨i, hi⟩⟩ := x
  show 4 * c + i < 4 * n
  omega

theorem slotIndex_injective {n : ℕ} : Injective (slotIndex (n := n)) := by
  rintro ⟨⟨c, hc⟩, ⟨i, hi⟩⟩ ⟨⟨c', hc'⟩, ⟨i', hi'⟩⟩ (h : 4 * c + i = 4 * c' + i')
  obtain rfl : c = c' := by omega
  obtain rfl : i = i' := by omega
  rfl

theorem pointIndex_injective {D : UnorientedDiagram} : Injective (pointIndex (D := D)) := by
  rintro (x | i) (y | j) h
  · exact congrArg _ (slotIndex_injective h)
  · have := slotIndex_lt x
    simp only [pointIndex, Sum.elim_inl, Sum.elim_inr] at h
    omega
  · have := slotIndex_lt y
    simp only [pointIndex, Sum.elim_inl, Sum.elim_inr] at h
    omega
  · exact congrArg _ (Fin.ext (Nat.add_left_cancel h))

theorem exists_pointIndex_eq (D : UnorientedDiagram) :
    ∀ p < 4 * D.numCrossings + D.numFreeCircles,
      ∃ z : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles, pointIndex z = p := by
  intro p hp
  by_cases h : p < 4 * D.numCrossings
  · exact ⟨.inl (⟨p / 4, by omega⟩, ⟨p % 4, by omega⟩), Nat.div_add_mod p 4⟩
  · exact ⟨.inr ⟨p - 4 * D.numCrossings, by omega⟩, Nat.add_sub_cancel' (not_lt.1 h)⟩

theorem pointIndex_lt {D : UnorientedDiagram}
    (z : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    pointIndex z < 4 * D.numCrossings + D.numFreeCircles := by
  rcases z with x | i
  · exact (slotIndex_lt x).trans_le (Nat.le_add_right _ _)
  · exact Nat.add_lt_add_left i.isLt _

/-- The packed table has the edges of the diagram. -/
def ReadsEdges (D : UnorientedDiagram) (E : ℕ) : Prop :=
  ∀ x, edgeAt E (slotIndex x) = slotIndex (D.edge x)

/-- The mask has exactly the crossings of the state. -/
structure IsStateMask {n : ℕ} (B : Finset (Fin n)) (m : ℕ) : Prop where
  lt : m < 2 ^ n
  testBit_eq : ∀ i : Fin n, m.testBit i = decide (i ∈ B)

theorem partnerAt_slotIndex {D : UnorientedDiagram} {B : Finset (Fin D.numCrossings)} {m : ℕ}
    (hB : IsStateMask B m) (x : Fin D.numCrossings × Fin 4) :
    partnerAt m (slotIndex x) = slotIndex (D.smoothPartner B x) := by
  obtain ⟨c, ⟨i, hi⟩⟩ := x
  have e1 : (4 * (c : ℕ) + i) / 4 = c := by omega
  have hxor : ∀ k < 4, (4 * (c : ℕ) + i) ^^^ k = 4 * c + (i ^^^ k) := fun k hk => by
    have h1 : ((4 * (c : ℕ) + i) ^^^ k) % 2 ^ 2 = i ^^^ k := by
      rw [Nat.xor_mod_two_pow, show (4 * (c : ℕ) + i) % 2 ^ 2 = i by omega,
        Nat.mod_eq_of_lt (show k < 2 ^ 2 from hk)]
    have h2 : ((4 * (c : ℕ) + i) ^^^ k) / 2 ^ 2 = c := by
      rw [Nat.xor_div_two_pow, show (4 * (c : ℕ) + i) / 2 ^ 2 = c by omega,
        show k / 2 ^ 2 = 0 by omega, Nat.xor_zero]
    omega
  have hbit : Nat.land (Nat.shiftRight m c) 1 = if c ∈ B then 1 else 0 := by
    show m >>> (c : ℕ) &&& 1 = _
    have := hB.testBit_eq c
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide] at this
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    split_ifs with h
    · exact this.2 h
    · have := mt this.1 h
      omega
  show (4 * (c : ℕ) + i) ^^^
    (1 + 2 * Nat.land (Nat.shiftRight m ((4 * (c : ℕ) + i) / 4)) 1) = _
  rw [e1, hbit]
  simp only [slotIndex, UnorientedDiagram.smoothPartner]
  by_cases h : c ∈ B <;> simp only [h, if_true, if_false] <;> rw [hxor _ (by norm_num)] <;>
    interval_cases i <;> rfl

section Orbit

variable {α : Type*} [Finite α] {f g : α → α}

/-- The class of a point under two involutions is the orbit of their composite and its image. -/
theorem generatedSetoid_iff_orbit (hf : Involutive f) (hg : Involutive g) (x z : α) :
    Canon.generatedSetoid f g x z ↔
      ∃ i < minimalPeriod (f ∘ g) x, z = (f ∘ g)^[i] x ∨ z = g ((f ∘ g)^[i] x) := by
  have hper : x ∈ periodicPts (f ∘ g) := (hf.injective.comp hg.injective).mem_periodicPts x
  have hpos := minimalPeriod_pos_of_mem_periodicPts hper
  let S : α → Prop := fun w => ∃ i, w = (f ∘ g)^[i] x ∨ w = g ((f ∘ g)^[i] x)
  have hSg : ∀ w, S w → S (g w) := by
    rintro w ⟨i, rfl | rfl⟩
    · exact ⟨i, .inr rfl⟩
    · exact ⟨i, .inl (hg _)⟩
  have hSf : ∀ w, S w → S (f w) := by
    rintro w ⟨i, rfl | rfl⟩
    · refine ⟨minimalPeriod (f ∘ g) x - 1 + i, .inr ?_⟩
      refine hf.injective ?_
      rw [hf]
      have := iterate_succ_apply' (f ∘ g) (minimalPeriod (f ∘ g) x - 1 + i) x
      rw [Function.comp_apply] at this
      rw [← this,
        show (minimalPeriod (f ∘ g) x - 1 + i).succ = i + minimalPeriod (f ∘ g) x by omega,
        iterate_add_apply, iterate_minimalPeriod]
    · exact ⟨i + 1, .inl (iterate_succ_apply' (f ∘ g) i x).symm⟩
  constructor
  · intro h
    have key : ∀ u w, Canon.generatedSetoid f g u w → (S u ↔ S w) := by
      intro u w huw
      induction huw with
      | rel u w h =>
        rcases h with rfl | rfl
        · exact ⟨hSf u, fun h => hf u ▸ hSf _ h⟩
        · exact ⟨hSg u, fun h => hg u ▸ hSg _ h⟩
      | refl u => exact Iff.rfl
      | symm u w _ ih => exact ih.symm
      | trans u v w _ _ i₁ i₂ => exact i₁.trans i₂
    obtain ⟨i, hi⟩ := (key x z h).1 ⟨0, .inl rfl⟩
    exact ⟨i % _, Nat.mod_lt _ hpos, by rwa [iterate_mod_minimalPeriod_eq]⟩
  · rintro ⟨i, -, hz⟩
    have hi : Canon.generatedSetoid f g x ((f ∘ g)^[i] x) := by
      clear hz
      induction i with
      | zero => exact .refl _
      | succ i ih =>
        rw [iterate_succ_apply']
        exact .trans _ _ _ ih (.trans _ _ _ (.rel _ _ (Or.inr rfl)) (.rel _ _ (Or.inl rfl)))
    rcases hz with rfl | rfl
    · exact hi
    · exact .trans _ _ _ hi (.rel _ _ (Or.inr rfl))

end Orbit

variable {D : UnorientedDiagram} {E : ℕ} {B : Finset (Fin D.numCrossings)} {m : ℕ}

theorem testBit_circleWalk (hE : ReadsEdges D E) (hB : IsStateMask B m)
    (x : Fin D.numCrossings × Fin 4) :
    ∀ k j, j < minimalPeriod (D.edge ∘ D.smoothPartner B) x →
      minimalPeriod (D.edge ∘ D.smoothPartner B) x ≤ j + k → ∀ acc z,
        ((circleWalk E m (slotIndex x) k
            (slotIndex ((D.edge ∘ D.smoothPartner B)^[j] x)) acc).testBit z = true ↔
          acc.testBit z = true ∨ ∃ i, j ≤ i ∧ i < minimalPeriod (D.edge ∘ D.smoothPartner B) x ∧
            (z = slotIndex ((D.edge ∘ D.smoothPartner B)^[i] x) ∨
              z = slotIndex (D.smoothPartner B ((D.edge ∘ D.smoothPartner B)^[i] x))))
  | 0, j, hj, hk => by omega
  | k + 1, j, hj, hk => fun acc z => by
    have hu : edgeAt E (slotIndex (D.smoothPartner B ((D.edge ∘ D.smoothPartner B)^[j] x))) =
        slotIndex ((D.edge ∘ D.smoothPartner B)^[j + 1] x) := by
      rw [hE, iterate_succ_apply', Function.comp_apply]
    simp only [circleWalk_succ, partnerAt_slotIndex hB, hu]
    by_cases hs : j + 1 = minimalPeriod (D.edge ∘ D.smoothPartner B) x
    · rw [hs, iterate_minimalPeriod, if_pos rfl]
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro ((h | h) | h)
        · exact .inl h
        · exact .inr ⟨j, le_rfl, hj, .inl h.symm⟩
        · exact .inr ⟨j, le_rfl, hj, .inr h.symm⟩
      · rintro (h | ⟨i, h1, h2, h3⟩)
        · exact .inl (.inl h)
        · obtain rfl : i = j := by omega
          exact h3.elim (fun e => .inl (.inr e.symm)) fun e => .inr e.symm
    · rw [if_neg (fun e => not_isPeriodicPt_of_pos_of_lt_minimalPeriod
        (Nat.succ_ne_zero j) (by omega) (slotIndex_injective e)),
        testBit_circleWalk hE hB x k (j + 1) (by omega) (by omega) _ z]
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro (((h | h) | h) | ⟨i, h1, h2, h3⟩)
        · exact .inl h
        · exact .inr ⟨j, le_rfl, hj, .inl h.symm⟩
        · exact .inr ⟨j, le_rfl, hj, .inr h.symm⟩
        · exact .inr ⟨i, by omega, h2, h3⟩
      · rintro (h | ⟨i, h1, h2, h3⟩)
        · exact .inl (.inl (.inl h))
        · rcases h1.eq_or_lt with rfl | h1
          · exact .inl (h3.elim (fun e => .inl (.inr e.symm)) fun e => .inr e.symm)
          · exact .inr ⟨i, h1, h2, h3⟩

/-- **The walk finds the circle.** -/
theorem isCircleMask_circleMask (hE : ReadsEdges D E) (hB : IsStateMask B m)
    (z : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    IsCircleMask pointIndex (D.circleOf B) z
      (circleMask E D.numCrossings m (pointIndex z)) := by
  intro w
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  rcases z with x | i
  · have hper : minimalPeriod (D.edge ∘ D.smoothPartner B) x ≤ 4 * D.numCrossings := by
      have := Finset.card_le_card_of_injOn (fun i => (D.edge ∘ D.smoothPartner B)^[i] x)
        (s := Finset.range (minimalPeriod (D.edge ∘ D.smoothPartner B) x))
        (t := (Finset.univ : Finset (Fin D.numCrossings × Fin 4))) (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => iterate_injOn_Iio_minimalPeriod
          (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) h)
      simpa [Finset.card_univ, Fintype.card_prod, mul_comm] using this
    have hinv : Involutive (D.edge : _ → _) := D.edge_edge
    have hpos : 0 < minimalPeriod (D.edge ∘ D.smoothPartner B) x :=
      minimalPeriod_pos_of_mem_periodicPts
        ((hinv.injective.comp (D.smoothPartner_involutive B).injective).mem_periodicPts x)
    have hwalk := testBit_circleWalk hE hB x (4 * D.numCrossings) 0 hpos (by omega) 0 (pointIndex w)
    simp only [circleMask, pointIndex, Sum.elim_inl, slotIndex_lt, if_true]
    simp only [iterate_zero, id_eq, Nat.zero_testBit, Bool.false_eq_true, false_or] at hwalk
    rw [show Sum.elim slotIndex (fun i : Fin D.numFreeCircles => 4 * D.numCrossings + (i : ℕ)) w =
      pointIndex w from rfl, hwalk]
    rcases w with y | i
    · change _ ↔ D.circleThrough B y = D.circleThrough B x
      rw [D.circleThrough_eq_iff, show (D.stateSetoid B y x ↔ D.stateSetoid B x y) from
        ⟨Setoid.symm' _, Setoid.symm' _⟩]
      refine Iff.trans ?_ (generatedSetoid_iff_orbit hinv (D.smoothPartner_involutive B) x y).symm
      refine exists_congr fun i => ?_
      simp [pointIndex, slotIndex_injective.eq_iff]
    · refine iff_of_false ?_ (by simp [UnorientedDiagram.circleOf, UnorientedDiagram.circleThrough])
      rintro ⟨j, -, -, h | h⟩
      all_goals
        have h' : 4 * D.numCrossings + (i : ℕ) = _ := h
        have := slotIndex_lt ((D.edge ∘ D.smoothPartner B)^[j] x)
        have := slotIndex_lt (D.smoothPartner B ((D.edge ∘ D.smoothPartner B)^[j] x))
        omega
  · simp only [circleMask, pointIndex, Sum.elim_inr, show ¬ (4 * D.numCrossings + (i : ℕ) <
      4 * D.numCrossings) by omega, if_false, Nat.testBit_two_pow, decide_eq_true_eq]
    rcases w with y | j
    · refine iff_of_false ?_ (by simp [UnorientedDiagram.circleOf, UnorientedDiagram.circleThrough])
      have := slotIndex_lt y
      simp only [Sum.elim_inl]
      omega
    · simp [UnorientedDiagram.circleOf, Fin.ext_iff, eq_comm]

end FarFloer.HaydenSundberg

end
