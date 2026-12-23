import Canon.Lemmas.Braid.ClosureDiagram.Edge
import Canon.Lemmas.Diagram.Raw.Relabel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Face potentials of the flows on a closed braid diagram

An integer flow on the arcs of the closure diagram of a braid word `w` is an integer function `z`
on the darts that changes sign along every arc and whose four values at each crossing add up to
zero.  A face potential of the flow is a function `g` on the darts that is constant around every
face, with `z d = g d - g (closureEdge w d)`.

Every such flow has a face potential: the total flow down the strands to the left of a region of
the picture of the closed braid.  By the criterion that a code on which every integer flow has a
face potential can be drawn on the sphere, this is the planarity of the closure diagram.  The
statement and its proof speak of the arcs only, not of the diagram `Braid.closureDiagram w` made
from them, which needs the planarity to be defined: the arcs are taken in the model
`Braid.ClosureModel.closureEdge w` of their rule, stated in `Canon/Braid/ClosureArcs.lean`.

## Main statements

* `Braid.ClosureModel.exists_facePotential_closureEdge`: every integer flow on the arcs of the
  closure diagram of a braid word has a face potential.
* `Braid.ClosureModel.faceCount_closureEdge`: the arcs of the closure diagram of a braid word
  satisfy Euler's formula for the sphere.
-/

namespace Braid

variable {n : ℕ}

open Equiv

/-! ### Cyclic shift of the indices of the letters -/

/-- The cyclic shift of the indices `0, …, N - 1` sends `t` to `t + 1` modulo `N`. -/
theorem val_finRotate {N : ℕ} (t : Fin N) : (finRotate N t).val = (t.val + 1) % N := by
  cases N with
  | zero => exact t.elim0
  | succ m =>
    rw [coe_finRotate]
    split_ifs with h
    · rw [h, Fin.val_last, Nat.mod_self]
    · have : t.val < m := by
        have := t.isLt
        have h' : t.val ≠ m := fun hm => h (Fin.ext hm)
        omega
      rw [Nat.mod_eq_of_lt (by omega)]

/-- The `i`-th power of the cyclic shift sends `t` to `t + i` modulo `N`. -/
theorem val_finRotate_pow {N : ℕ} (i : ℕ) (t : Fin N) :
    ((finRotate N ^ i) t).val = (t.val + i) % N := by
  induction i with
  | zero => simp [Nat.mod_eq_of_lt t.isLt]
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply, val_finRotate, ih, Nat.mod_add_mod, Nat.add_assoc]


/-- The cyclic successor of an index among the indices satisfying `P` is reached from it by
shifting, and no index met on the way satisfies `P`. -/
theorem IsCyclicNext.exists_pow {N : ℕ} {P : Fin N → Prop} {j k : Fin N}
    (h : IsCyclicNext P j k) :
    ∃ i, (finRotate N ^ (i + 1)) j = k ∧ ∀ i', i' < i → ¬ P ((finRotate N ^ (i' + 1)) j) := by
  have hj := j.isLt
  have hk := k.isLt
  obtain ⟨-, ⟨hjk, hbetween⟩ | ⟨hkj, hafter, hbefore⟩⟩ := h
  · have hjk' : j.val < k.val := hjk
    refine ⟨k.val - j.val - 1, Fin.ext ?_, fun i' hi' => ?_⟩
    · rw [val_finRotate_pow]
      have : j.val + (k.val - j.val - 1 + 1) = k.val := by omega
      rw [this, Nat.mod_eq_of_lt hk]
    · have hval : ((finRotate N ^ (i' + 1)) j).val = j.val + (i' + 1) := by
        rw [val_finRotate_pow, Nat.mod_eq_of_lt (by omega)]
      exact hbetween _ (Fin.lt_def.2 (by omega)) (Fin.lt_def.2 (by omega))
  · have hkj' : k.val ≤ j.val := hkj
    refine ⟨N - 1 - j.val + k.val, Fin.ext ?_, fun i' hi' => ?_⟩
    · rw [val_finRotate_pow]
      have : j.val + (N - 1 - j.val + k.val + 1) = N + k.val := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hk]
    · by_cases hlt : j.val + (i' + 1) < N
      · have hval : ((finRotate N ^ (i' + 1)) j).val = j.val + (i' + 1) := by
          rw [val_finRotate_pow, Nat.mod_eq_of_lt hlt]
        exact hafter _ (Fin.lt_def.2 (by omega))
      · have hval : ((finRotate N ^ (i' + 1)) j).val = j.val + (i' + 1) - N := by
          rw [val_finRotate_pow, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        exact hbefore _ (Fin.lt_def.2 (by omega))

/-- The shifted index is the cyclic successor when it satisfies `P`. -/
theorem isCyclicNext_finRotate {N : ℕ} {P : Fin N → Prop} {j : Fin N} (h : P (finRotate N j)) :
    IsCyclicNext P j (finRotate N j) := by
  have hj := j.isLt
  refine ⟨h, ?_⟩
  by_cases hlt : j.val + 1 < N
  · have hval : (finRotate N j).val = j.val + 1 := by
      rw [val_finRotate, Nat.mod_eq_of_lt hlt]
    exact Or.inl ⟨Fin.lt_def.2 (by omega), fun m hm1 hm2 _ => by
      have h1 : j.val < m.val := hm1
      have h2 : m.val < (finRotate N j).val := hm2
      omega⟩
  · have hval : (finRotate N j).val = 0 := by
      have : j.val + 1 = N := by omega
      rw [val_finRotate, this, Nat.mod_self]
    exact Or.inr ⟨Fin.le_def.2 (by omega), fun m hm1 _ => by
      have h1 : j.val < m.val := hm1
      have := m.isLt
      omega, fun m hm2 _ => by
      have h2 : m.val < (finRotate N j).val := hm2
      omega⟩

/-- Shifting an index and then shifting it `i` times is shifting it `i + 1` times. -/
theorem finRotate_pow_apply_finRotate {N : ℕ} (i : ℕ) (t : Fin N) :
    (finRotate N ^ i) (finRotate N t) = (finRotate N ^ (i + 1)) t := by
  rw [pow_succ, Perm.mul_apply]

/-- Shifting an index cyclically reaches every index. -/
theorem exists_finRotate_pow_eq {N : ℕ} (t j : Fin N) : ∃ i, (finRotate N ^ i) t = j := by
  have ht := t.isLt
  have hj := j.isLt
  refine ⟨j.val + N - t.val, Fin.ext ?_⟩
  rw [val_finRotate_pow]
  have : t.val + (j.val + N - t.val) = N + j.val := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hj]

namespace ClosureModel

/-! ### The flow through the levels of the braid

An integer flow on the closure diagram is followed through the levels of the braid: the flow down
the strand at each position of each level, and its partial sums over the positions to the left of
a given one.  The partial sum is the winding number of the flow around the points of the region
to the left of that position, up to a sign, so that it gives a potential of the flow on the faces
of the diagram. -/

/-- Going down the braid from the level of the letter `t`, and from the bottom back to the top,
the letter `k` is the first one that crosses at the strand position `p`. -/
def IsFirstTouch (w : List (Fin (n - 1) × Bool)) (p : ℕ) (t k : Fin w.length) : Prop :=
  ∃ i, (finRotate w.length ^ i) t = k ∧ Touches w p k ∧
    ∀ i', i' < i → ¬ Touches w p ((finRotate w.length ^ i') t)

/-- The first letter crossing at a position, from a given level on, is unique. -/
theorem IsFirstTouch.unique {w : List (Fin (n - 1) × Bool)} {p : ℕ} {t k k' : Fin w.length}
    (h : IsFirstTouch w p t k) (h' : IsFirstTouch w p t k') : k = k' := by
  obtain ⟨i, rfl, hi, hmin⟩ := h
  obtain ⟨i', rfl, hi', hmin'⟩ := h'
  rcases lt_trichotomy i i' with hlt | rfl | hgt
  · exact absurd hi (hmin' i hlt)
  · rfl
  · exact absurd hi' (hmin i' hgt)

/-- From every level there is a first letter crossing at a position at which some letter
crosses. -/
theorem exists_isFirstTouch {w : List (Fin (n - 1) × Bool)} {p : ℕ} {j : Fin w.length}
    (h : Touches w p j) (t : Fin w.length) : ∃ k, IsFirstTouch w p t k := by
  classical
  have hex : ∃ i, Touches w p ((finRotate w.length ^ i) t) := by
    obtain ⟨i, hi⟩ := exists_finRotate_pow_eq t j
    exact ⟨i, by rw [hi]; exact h⟩
  exact ⟨_, Nat.find hex, rfl, Nat.find_spec hex, fun i' hi' => Nat.find_min hex hi'⟩

/-- At the level of a letter crossing at a position, that letter is the first one crossing
there. -/
theorem isFirstTouch_self {w : List (Fin (n - 1) × Bool)} {p : ℕ} {t : Fin w.length}
    (h : Touches w p t) : IsFirstTouch w p t t :=
  ⟨0, rfl, h, fun _ hi' => absurd hi' (Nat.not_lt_zero _)⟩

/-- At the level of a letter that does not cross at a position, the first letter crossing
there is the same as from the next level on. -/
theorem IsFirstTouch.of_finRotate {w : List (Fin (n - 1) × Bool)} {p : ℕ} {t k : Fin w.length}
    (h : IsFirstTouch w p (finRotate w.length t) k) (ht : ¬ Touches w p t) :
    IsFirstTouch w p t k := by
  obtain ⟨i, hik, hk, hmin⟩ := h
  refine ⟨i + 1, by rw [← finRotate_pow_apply_finRotate]; exact hik, hk, fun i' hi' => ?_⟩
  cases i' with
  | zero => exact ht
  | succ i' =>
    rw [← finRotate_pow_apply_finRotate]
    exact hmin i' (by omega)

/-- Below a letter crossing at a position, the first letter crossing there is the next one. -/
theorem isFirstTouch_nextLetterAt {w : List (Fin (n - 1) × Bool)} {p : ℕ} {j : Fin w.length}
    (hj : Touches w p j) : IsFirstTouch w p (finRotate w.length j) (nextLetterAt w p j) := by
  obtain ⟨i, hi, hfree⟩ := (isCyclicNext_nextLetterAt w hj).exists_pow
  refine ⟨i, by rw [finRotate_pow_apply_finRotate]; exact hi,
    (isCyclicNext_nextLetterAt w hj).1, fun i' hi' => ?_⟩
  rw [finRotate_pow_apply_finRotate]
  exact hfree i' hi'

open Classical in
/-- The flow of `z` down the strand at the position `p`, at the level of the letter `t`: minus
the flow that leaves upwards the first crossing met at this position.  It is zero at a position
at which no letter crosses. -/
noncomputable def levelFlow (w : List (Fin (n - 1) × Bool)) (z : Fin w.length × ZMod 4 → ℤ)
    (t : Fin w.length) (p : ℕ) : ℤ :=
  if h : ∃ k, IsFirstTouch w p t k then -z (h.choose, dartAt w h.choose p false) else 0

/-- The flow down the strand at a position is minus the flow that leaves upwards the first
crossing met at this position. -/
theorem levelFlow_eq {w : List (Fin (n - 1) × Bool)} {z : Fin w.length × ZMod 4 → ℤ} {p : ℕ}
    {t k : Fin w.length} (h : IsFirstTouch w p t k) :
    levelFlow w z t p = -z (k, dartAt w k p false) := by
  have hex : ∃ k, IsFirstTouch w p t k := ⟨k, h⟩
  unfold levelFlow
  rw [dif_pos hex, hex.choose_spec.unique h]

/-- The flow down a strand that meets no crossing is zero. -/
theorem levelFlow_of_not_touches {w : List (Fin (n - 1) × Bool)}
    (z : Fin w.length × ZMod 4 → ℤ) {p : ℕ} (h : ∀ j, ¬ Touches w p j) (t : Fin w.length) :
    levelFlow w z t p = 0 := by
  unfold levelFlow
  rw [dif_neg]
  rintro ⟨k, i, -, hk, -⟩
  exact h k hk

/-- The flow down a strand does not change at a letter that does not cross at its position. -/
theorem levelFlow_finRotate {w : List (Fin (n - 1) × Bool)} (z : Fin w.length × ZMod 4 → ℤ)
    {p : ℕ} {t : Fin w.length} (ht : ¬ Touches w p t) :
    levelFlow w z (finRotate w.length t) p = levelFlow w z t p := by
  by_cases hex : ∃ j, Touches w p j
  · obtain ⟨j, hj⟩ := hex
    obtain ⟨k, hk⟩ := exists_isFirstTouch hj (finRotate w.length t)
    rw [levelFlow_eq hk, levelFlow_eq (hk.of_finRotate ht)]
  · have h' : ∀ j, ¬ Touches w p j := fun j hj => hex ⟨j, hj⟩
    rw [levelFlow_of_not_touches z h', levelFlow_of_not_touches z h']

/-- At the level of a letter crossing at a position, the flow down the strand at this position
is minus the flow that leaves the crossing of the letter upwards there. -/
theorem levelFlow_above {w : List (Fin (n - 1) × Bool)} (z : Fin w.length × ZMod 4 → ℤ) {p : ℕ}
    {t : Fin w.length} (ht : Touches w p t) :
    levelFlow w z t p = -z (t, dartAt w t p false) :=
  levelFlow_eq (isFirstTouch_self ht)

/-- Below a letter crossing at a position, the flow down the strand at this position is the
flow that leaves the crossing of the letter downwards there. -/
theorem levelFlow_below {w : List (Fin (n - 1) × Bool)} {z : Fin w.length × ZMod 4 → ℤ}
    (hz : ∀ d, z (closureEdge w d) = -z d) {p : ℕ} {j : Fin w.length} (hj : Touches w p j) :
    levelFlow w z (finRotate w.length j) p = z (j, dartAt w j p true) := by
  rw [levelFlow_eq (isFirstTouch_nextLetterAt hj),
    ← closureEdge_below hj (isCyclicNext_nextLetterAt w hj), hz, neg_neg]

/-- The flow that enters a crossing from above leaves it below. -/
theorem levelFlow_conserved {w : List (Fin (n - 1) × Bool)} {z : Fin w.length × ZMod 4 → ℤ}
    (hz : ∀ d, z (closureEdge w d) = -z d)
    (hc : ∀ c, z (c, 0) + z (c, 1) + z (c, 2) + z (c, 3) = 0) (t : Fin w.length) :
    levelFlow w z (finRotate w.length t) (w.get t).1.val +
        levelFlow w z (finRotate w.length t) ((w.get t).1.val + 1) =
      levelFlow w z t (w.get t).1.val + levelFlow w z t ((w.get t).1.val + 1) := by
  have h1 : dartAt w t (w.get t).1.val true = 3 := by simp [dartAt]
  have h2 : dartAt w t ((w.get t).1.val + 1) true = 0 := by simp [dartAt]
  have h3 : dartAt w t (w.get t).1.val false = 2 := by simp [dartAt]
  have h4 : dartAt w t ((w.get t).1.val + 1) false = 1 := by simp [dartAt]
  rw [levelFlow_below hz (Or.inl rfl), levelFlow_below hz (Or.inr rfl),
    levelFlow_above z (Or.inl rfl), levelFlow_above z (Or.inr rfl), h1, h2, h3, h4]
  linarith [hc t]

/-- The total flow down the strands at the positions to the left of the position `p`, at the
level of the letter `t`. -/
noncomputable def flowLeft (w : List (Fin (n - 1) × Bool)) (z : Fin w.length × ZMod 4 → ℤ)
    (t : Fin w.length) (p : ℕ) : ℤ :=
  ∑ q ∈ Finset.range p, levelFlow w z t q

/-- The total flow to the left of the position `p + 1` is the total flow to the left of `p`
plus the flow down the strand at `p`. -/
theorem flowLeft_succ (w : List (Fin (n - 1) × Bool)) (z : Fin w.length × ZMod 4 → ℤ)
    (t : Fin w.length) (p : ℕ) :
    flowLeft w z t (p + 1) = flowLeft w z t p + levelFlow w z t p :=
  Finset.sum_range_succ _ _

/-- The total flow to the left of a position does not change at a letter, unless the letter
crosses just to the left of the position. -/
theorem flowLeft_finRotate {w : List (Fin (n - 1) × Bool)} {z : Fin w.length × ZMod 4 → ℤ}
    (hz : ∀ d, z (closureEdge w d) = -z d)
    (hc : ∀ c, z (c, 0) + z (c, 1) + z (c, 2) + z (c, 3) = 0) (t : Fin w.length) {p : ℕ}
    (hp : p ≠ (w.get t).1.val + 1) :
    flowLeft w z (finRotate w.length t) p = flowLeft w z t p := by
  have key : ∀ p, flowLeft w z (finRotate w.length t) p - flowLeft w z t p =
      if p = (w.get t).1.val + 1 then
        levelFlow w z (finRotate w.length t) (w.get t).1.val - levelFlow w z t (w.get t).1.val
      else 0 := by
    intro p
    induction p with
    | zero =>
      rw [if_neg (by omega)]
      simp [flowLeft]
    | succ p ih =>
      rw [flowLeft_succ, flowLeft_succ]
      by_cases h1 : p = (w.get t).1.val
      · rw [if_neg (by omega)] at ih
        rw [if_pos (by omega), ← h1]
        linarith
      · by_cases h2 : p = (w.get t).1.val + 1
        · rw [if_pos h2] at ih
          rw [if_neg (by omega)]
          have hcons := levelFlow_conserved hz hc t
          rw [h2]
          rw [h2] at ih
          linarith
        · rw [if_neg h2] at ih
          rw [if_neg (by omega)]
          have h3 : levelFlow w z (finRotate w.length t) p = levelFlow w z t p :=
            levelFlow_finRotate z fun h => by rcases h with h | h <;> omega
          linarith
  have h := key p
  rw [if_neg hp] at h
  linarith

/-- The total flow to the left of a position, or to the left of the next position, is the same
below a letter crossing at the position and above the next such letter. -/
theorem flowLeft_next {w : List (Fin (n - 1) × Bool)} {z : Fin w.length × ZMod 4 → ℤ}
    (hz : ∀ d, z (closureEdge w d) = -z d)
    (hc : ∀ c, z (c, 0) + z (c, 1) + z (c, 2) + z (c, 3) = 0) {p : ℕ} {j k : Fin w.length}
    (h : IsCyclicNext (Touches w p) j k) :
    flowLeft w z k p = flowLeft w z (finRotate w.length j) p ∧
      flowLeft w z k (p + 1) = flowLeft w z (finRotate w.length j) (p + 1) := by
  obtain ⟨i, hi, hfree⟩ := h.exists_pow
  have key : ∀ i', i' ≤ i →
      flowLeft w z ((finRotate w.length ^ (i' + 1)) j) p =
          flowLeft w z (finRotate w.length j) p ∧
        flowLeft w z ((finRotate w.length ^ (i' + 1)) j) (p + 1) =
          flowLeft w z (finRotate w.length j) (p + 1) := by
    intro i'
    induction i' with
    | zero => intro _; rw [zero_add, pow_one]; exact ⟨rfl, rfl⟩
    | succ i' ih =>
      intro hi'
      have hnot := hfree i' (by omega)
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [pow_succ', Perm.mul_apply]
      refine ⟨?_, ?_⟩
      · rw [flowLeft_finRotate hz hc _ (fun h => hnot (Or.inr h)), ih1]
      · rw [flowLeft_finRotate hz hc _ (fun h => hnot (Or.inl (by omega))), ih2]
  rw [← hi]
  exact key i le_rfl

/-- The potential of the flow `z` at a dart: minus the total flow to the left of the region that
the dart has on its right when one looks along it away from its crossing. -/
noncomputable def facePotential (w : List (Fin (n - 1) × Bool))
    (z : Fin w.length × ZMod 4 → ℤ) (d : Fin w.length × ZMod 4) : ℤ :=
  if d.2 = 0 ∨ d.2 = 3 then -flowLeft w z (finRotate w.length d.1) (dartPosition w d)
  else -flowLeft w z d.1 (dartPosition w d + 1)

/-- The potential at the dart below a crossing, at a strand position `p`: minus the total flow
to the left of `p` below the crossing. -/
theorem facePotential_below {w : List (Fin (n - 1) × Bool)} (z : Fin w.length × ZMod 4 → ℤ)
    {p : ℕ} {j : Fin w.length} (hj : Touches w p j) :
    facePotential w z (j, dartAt w j p true) = -flowLeft w z (finRotate w.length j) p := by
  have hlow : dartAt w j p true = 0 ∨ dartAt w j p true = 3 :=
    (dartAt_below_iff w j p true).2 rfl
  have hpos : dartPosition w (j, dartAt w j p true) = p :=
    dartPosition_dartAt w ((mem_lettersAt w p j).2 hj) true
  unfold facePotential
  rw [if_pos hlow, hpos]

/-- The potential at the dart above a crossing, at a strand position `p`: minus the total flow
to the left of `p + 1` at the level of the crossing. -/
theorem facePotential_above {w : List (Fin (n - 1) × Bool)} (z : Fin w.length × ZMod 4 → ℤ)
    {p : ℕ} {j : Fin w.length} (hj : Touches w p j) :
    facePotential w z (j, dartAt w j p false) = -flowLeft w z j (p + 1) := by
  have hlow : ¬ (dartAt w j p false = 0 ∨ dartAt w j p false = 3) := by
    rw [dartAt_below_iff]; simp
  have hpos : dartPosition w (j, dartAt w j p false) = p :=
    dartPosition_dartAt w ((mem_lettersAt w p j).2 hj) false
  unfold facePotential
  rw [if_neg hlow, hpos]

/-- The flow along a dart is the difference of the potentials on the two sides of its arc. -/
theorem eq_facePotential_sub {w : List (Fin (n - 1) × Bool)} {z : Fin w.length × ZMod 4 → ℤ}
    (hz : ∀ d, z (closureEdge w d) = -z d)
    (hc : ∀ c, z (c, 0) + z (c, 1) + z (c, 2) + z (c, 3) = 0) (d : Fin w.length × ZMod 4) :
    z d = facePotential w z d - facePotential w z (closureEdge w d) := by
  obtain ⟨p, j, k, hj, hjk, rfl | rfl⟩ := exists_below_or_above w d
  · rw [closureEdge_below hj hjk, facePotential_below z hj, facePotential_above z hjk.1,
      (flowLeft_next hz hc hjk).2, flowLeft_succ, levelFlow_below hz hj]
    ring
  · rw [closureEdge_above hj hjk, facePotential_below z hj, facePotential_above z hjk.1,
      (flowLeft_next hz hc hjk).2, flowLeft_succ, levelFlow_below hz hj,
      ← closureEdge_below hj hjk, hz]
    ring

/-- The potential is constant around every face: it takes the same value at a dart and at the
dart that follows, counterclockwise, the other end of its arc. -/
theorem facePotential_rot_closureEdge {w : List (Fin (n - 1) × Bool)}
    {z : Fin w.length × ZMod 4 → ℤ} (hz : ∀ d, z (closureEdge w d) = -z d)
    (hc : ∀ c, z (c, 0) + z (c, 1) + z (c, 2) + z (c, 3) = 0) (d : Fin w.length × ZMod 4) :
    facePotential w z ((closureEdge w d).1, (closureEdge w d).2 + 1) = facePotential w z d := by
  have h31 : (3 : ZMod 4) + 1 = 0 := by decide
  have h11 : (1 : ZMod 4) + 1 = 2 := by decide
  have h21 : (2 : ZMod 4) + 1 = 3 := by decide
  obtain ⟨p, j, k, hj, hjk, rfl | rfl⟩ := exists_below_or_above w d
  · rw [closureEdge_below hj hjk, facePotential_below z hj, ← (flowLeft_next hz hc hjk).1]
    rcases hjk.1 with hp | hp
    · have h1 : dartAt w k p false + 1 = dartAt w k p true := by
        simp [dartAt, hp, h21]
      change facePotential w z (k, dartAt w k p false + 1) = _
      rw [h1, facePotential_below z hjk.1, flowLeft_finRotate hz hc k (by omega)]
    · have h1 : dartAt w k p false + 1 = dartAt w k (w.get k).1.val false := by
        simp [dartAt, hp, h11]
      change facePotential w z (k, dartAt w k p false + 1) = _
      rw [h1, facePotential_above z (Or.inl rfl), hp]
  · rw [closureEdge_above hj hjk, facePotential_above z hjk.1, (flowLeft_next hz hc hjk).2]
    rcases hj with hp | hp
    · have h1 : dartAt w j p true + 1 = dartAt w j ((w.get j).1.val + 1) true := by
        simp [dartAt, hp, h31]
      change facePotential w z (j, dartAt w j p true + 1) = _
      rw [h1, facePotential_below z (Or.inr rfl), hp]
    · have h1 : dartAt w j p true + 1 = dartAt w j p false := by
        simp [dartAt, hp]
      change facePotential w z (j, dartAt w j p true + 1) = _
      rw [h1, facePotential_above z (Or.inr hp), flowLeft_finRotate hz hc j (by omega)]

/-- Every integer flow on the arcs of the closure diagram of a braid word has a face potential:
a function on the darts that is constant around every face and whose difference along every arc
is the flow. -/
theorem exists_facePotential_closureEdge (w : List (Fin (n - 1) × Bool))
    (z : Fin w.length × ZMod 4 → ℤ) (hz : ∀ d, z (closureEdge w d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ g : Fin w.length × ZMod 4 → ℚ,
      (∀ d, g ((closureEdge w d).1, (closureEdge w d).2 + 1) = g d) ∧
        ∀ d, (z d : ℚ) = g d - g (closureEdge w d) := by
  have hc' : ∀ c : Fin w.length, z (c, 0) + z (c, 1) + z (c, 2) + z (c, 3) = 0 := fun c => by
    rw [← hc c]
    exact (Fin.sum_univ_four fun i => z (c, i)).symm
  refine ⟨fun d => (facePotential w z d : ℚ), fun d => ?_, fun d => ?_⟩
  · exact congrArg Int.cast (facePotential_rot_closureEdge hz hc' d)
  · rw [← Int.cast_sub]
    exact congrArg Int.cast (eq_facePotential_sub hz hc' d)

/-- The arcs of the closure diagram of a braid word satisfy Euler's formula for the sphere: the
picture of the closed braid is drawn in the plane. -/
theorem faceCount_closureEdge (w : List (Fin (n - 1) × Bool)) :
    Diagram.faceCount (closureEdge w) (closureEdge_closureEdge w) =
      w.length + 2 * Diagram.pieceCount (closureEdge w) :=
  Diagram.faceCount_eq_of_flows _ _ (closureEdge_ne w) (exists_facePotential_closureEdge w)

end ClosureModel

end Braid
