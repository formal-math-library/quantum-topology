import Canon.Braid.ClosureDiagram
import Canon.Lemmas.Braid.ClosureDiagram.Arcs
import Canon.Lemmas.Braid.ClosureDiagram.Planar
import Canon.Lemmas.Perm.SwapCycles
import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.Perm.CycleTransfer
import Canon.Lemmas.Perm.FirstReturn
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.PlanarityCriterion
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Setoid.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Components, planarity and writhe of the closure diagram of a braid word

The closure diagram `Braid.closureDiagram w` of a word `w` in the generators of the braid group on
`n` strands and their inverses has as many components as the permutation of the braid of `w` has
cycles, and it is a planar code.

The count of the components follows a point that flows down the braid: `Braid.closureFlow w` is
the permutation of the pairs of a level and a strand position that carries a point through the
crossing of its level to the next level, and from below the last letter back to the top.  The
darts of the diagram sit at points of this flow (`Braid.dartPoint`), and two darts lie on one
component exactly when their points lie on one orbit of the flow; the orbits that meet no dart are
the positions at which no letter crosses, which the diagram records as its components without
crossings.  Finally the orbits of the flow correspond to the cycles of the permutation of the
braid, by following an orbit from the top level once around.

Planarity is obtained from the criterion `Diagram.PD.isPlanar_of_flows_coboundaries`: every
integer flow on the arcs of the diagram has a potential on the faces
(`Braid.exists_facePotential_closureEdge`, in `Canon/Lemmas/Braid/ClosureDiagram/Planar.lean`).

## Main statements

* `Equiv.Perm.rel_iff_sameCycle_of_returns`: an equivalence relation is the pull-back of the
  relation of lying on one cycle of a permutation, along a map whose values are met in order.
* `Braid.numComponents_closureDiagram`: the number of components of the closure diagram.
* `Braid.isPlanar_closureDiagram`: the closure diagram is planar.
* `Braid.writhe_closureOrientation`: with the strands directed down the braid, the writhe of the
  closure diagram is the exponent sum of the braid.
-/

namespace Equiv.Perm

variable {X Y : Type*}

/-- Let `Φ : Y → X` send `s`-related points into one cycle of `φ` and identify only `s`-related
points, and suppose that every `y` is related to a point `y'` such that `Φ y'` is `φ ^ k` applied
to `Φ y` for some `k ≥ 1`, no point `φ ^ i` applied to `Φ y` with `0 < i < k` being a value of
`Φ`.  Then two points of `Y` are related exactly when their images lie on one cycle of `φ`. -/
theorem rel_iff_sameCycle_of_returns [Finite X] (φ : Perm X) (s : Setoid Y) (Φ : Y → X)
    (hstep : ∀ y y', s y y' → φ.SameCycle (Φ y) (Φ y'))
    (hinj : ∀ y y', Φ y = Φ y' → s y y')
    (hret : ∀ y, ∃ y' k, s y y' ∧ 0 < k ∧ Φ y' = (φ ^ k) (Φ y) ∧
      ∀ i, 0 < i → i < k → (φ ^ i) (Φ y) ∉ Set.range Φ)
    (y y' : Y) : s y y' ↔ φ.SameCycle (Φ y) (Φ y') := by
  refine ⟨hstep y y', fun h => ?_⟩
  obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
  induction m using Nat.strong_induction_on generalizing y with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact hinj y y' (by simpa using hm)
    · obtain ⟨y₁, k, hy₁, hk0, hk, hkT⟩ := hret y
      by_cases hkm : k ≤ m
      · have h1 : (φ ^ (m - k)) (Φ y₁) = Φ y' := by
          rw [hk, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkm]
          exact hm
        exact s.trans hy₁ (ih (m - k) (by omega) y₁ ⟨((m - k : ℕ) : ℤ), by simpa using h1⟩ h1)
      · exact absurd ⟨y', hm.symm⟩ (hkT m hpos (by omega))

end Equiv.Perm

namespace Braid

variable {n : ℕ}

open Equiv

/-! ### The transposition of a letter -/

/-- The transposition of a letter fixes the positions at which the letter does not cross. -/
theorem adjSwap_of_not_touches (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) (q : Fin n)
    (h : ¬ Touches w q.val j) : BraidGroup.adjSwap n (w.get j).1 q = q := by
  unfold Touches at h
  unfold BraidGroup.adjSwap
  apply Equiv.swap_apply_of_ne_of_ne
  · intro hq
    exact h (Or.inl (congrArg Fin.val hq))
  · intro hq
    exact h (Or.inr (congrArg Fin.val hq))

/-- The transposition of a letter moves a position at which the letter crosses to the other such
position. -/
theorem touches_adjSwap (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) (q : Fin n)
    (h : Touches w q.val j) : Touches w (BraidGroup.adjSwap n (w.get j).1 q).val j := by
  unfold Touches at h ⊢
  unfold BraidGroup.adjSwap
  rcases h with h | h
  · have hq : q = ⟨(w.get j).1.val, by have := (w.get j).1.isLt; omega⟩ := Fin.ext h
    rw [hq, Equiv.swap_apply_left]
    exact Or.inr rfl
  · have hq : q = ⟨(w.get j).1.val + 1, by have := (w.get j).1.isLt; omega⟩ := Fin.ext h
    rw [hq, Equiv.swap_apply_right]
    exact Or.inl rfl

/-- The transposition of a letter is an involution. -/
private theorem adjSwap_apply_self (i : Fin (n - 1)) (q : Fin n) :
    BraidGroup.adjSwap n i (BraidGroup.adjSwap n i q) = q :=
  Equiv.swap_apply_self _ _ q

/-! ### The flow through the braid -/

/-- The flow through the closed braid of a word, on the pairs of a level, numbered by the letter
below it, and a strand position: a point passes through the crossing of the letter of its level,
which exchanges the two positions of the letter, and arrives at the next level; after the last
letter it returns to the first level. -/
def closureFlow (w : List (Fin (n - 1) × Bool)) : Perm (Fin w.length × Fin n) where
  toFun x := (finRotate w.length x.1, BraidGroup.adjSwap n (w.get x.1).1 x.2)
  invFun x := ((finRotate w.length).symm x.1,
    BraidGroup.adjSwap n (w.get ((finRotate w.length).symm x.1)).1 x.2)
  left_inv x := by
    refine Prod.ext ((finRotate w.length).symm_apply_apply x.1) ?_
    change BraidGroup.adjSwap n (w.get ((finRotate w.length).symm (finRotate w.length x.1))).1
      (BraidGroup.adjSwap n (w.get x.1).1 x.2) = x.2
    rw [Equiv.symm_apply_apply]
    exact adjSwap_apply_self _ _
  right_inv x := Prod.ext ((finRotate w.length).apply_symm_apply x.1) (adjSwap_apply_self _ _)

theorem closureFlow_apply (w : List (Fin (n - 1) × Bool)) (x : Fin w.length × Fin n) :
    closureFlow w x = (finRotate w.length x.1, BraidGroup.adjSwap n (w.get x.1).1 x.2) :=
  rfl

/-- As long as no letter crosses at its position, a point of the flow moves down the braid
without changing its position. -/
theorem closureFlow_pow_of_not_touches (w : List (Fin (n - 1) × Bool)) (t : Fin w.length)
    (q : Fin n) (i : ℕ) (h : ∀ i', i' < i → ¬ Touches w q.val ((finRotate w.length ^ i') t)) :
    (closureFlow w ^ i) (t, q) = ((finRotate w.length ^ i) t, q) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply, ih fun i' hi' => h i' (by omega), closureFlow_apply,
      adjSwap_of_not_touches w _ q (h i (by omega)), pow_succ', Perm.mul_apply]


/-! ### The darts of the closure diagram as points of the flow -/

/-- A position at which a letter crosses is one of the `n` strand positions. -/
theorem lt_of_touches {w : List (Fin (n - 1) × Bool)} {p : ℕ} {j : Fin w.length}
    (h : Touches w p j) : p < n := by
  have := (w.get j).1.isLt
  unfold Touches at h
  omega

theorem dartPosition_lt (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    dartPosition w d < n :=
  lt_of_touches ((mem_lettersAt w _ _).1 (mem_lettersAt_dartPosition w d))

/-- The point of the flow at which a dart of the closure diagram sits: a dart above the crossing
of a letter sits at the level of the letter, a dart below it at the next level, both at the
strand position of the dart. -/
def dartPoint (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    Fin w.length × Fin n :=
  (if d.2 = 0 ∨ d.2 = 3 then finRotate w.length d.1 else d.1,
    ⟨dartPosition w d, dartPosition_lt w d⟩)

theorem dartPoint_below {w : List (Fin (n - 1) × Bool)} {q : Fin n} {j : Fin w.length}
    (h : Touches w q.val j) :
    dartPoint w (j, dartAt w j q.val true) = (finRotate w.length j, q) := by
  have hlow : dartAt w j q.val true = 0 ∨ dartAt w j q.val true = 3 :=
    (dartAt_below_iff w j q.val true).2 rfl
  have hpos : dartPosition w (j, dartAt w j q.val true) = q.val :=
    dartPosition_dartAt w ((mem_lettersAt w q.val j).2 h) true
  exact Prod.ext (if_pos hlow) (Fin.ext hpos)

theorem dartPoint_above {w : List (Fin (n - 1) × Bool)} {q : Fin n} {j : Fin w.length}
    (h : Touches w q.val j) :
    dartPoint w (j, dartAt w j q.val false) = (j, q) := by
  have hlow : ¬ (dartAt w j q.val false = 0 ∨ dartAt w j q.val false = 3) := by
    rw [dartAt_below_iff]; simp
  have hpos : dartPosition w (j, dartAt w j q.val false) = q.val :=
    dartPosition_dartAt w ((mem_lettersAt w q.val j).2 h) false
  exact Prod.ext (if_neg hlow) (Fin.ext hpos)

/-- Every dart lies below or above the crossing of its letter at a position where the letter
crosses. -/
theorem exists_eq_dartAt (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    ∃ (j : Fin w.length) (q : Fin n) (b : Bool), Touches w q.val j ∧ d = (j, dartAt w j q.val b) :=
  ⟨d.1, ⟨dartPosition w d, dartPosition_lt w d⟩, decide (d.2 = 0 ∨ d.2 = 3),
    (mem_lettersAt w _ _).1 (mem_lettersAt_dartPosition w d),
    Prod.ext rfl (dartAt_dartPosition w d).symm⟩

/-- Across a crossing, the strand that arrives above at a position leaves below at the other
position of the letter, and conversely: the label of the opposite dart. -/
theorem dartAt_add_two {w : List (Fin (n - 1) × Bool)} {q : Fin n} {j : Fin w.length}
    (h : Touches w q.val j) (b : Bool) :
    dartAt w j q.val b + 2 = dartAt w j (BraidGroup.adjSwap n (w.get j).1 q).val !b := by
  have hi := (w.get j).1.isLt
  have key : (2 : ZMod 4) + 2 = 0 ∧ (1 : ZMod 4) + 2 = 3 ∧ (3 : ZMod 4) + 2 = 1 ∧
      (0 : ZMod 4) + 2 = 2 := by decide
  unfold Touches at h
  unfold BraidGroup.adjSwap dartAt
  rcases h with h | h
  · have hq : q = ⟨(w.get j).1.val, by omega⟩ := Fin.ext h
    rw [hq, Equiv.swap_apply_left]
    cases b <;> simp [key]
  · have hq : q = ⟨(w.get j).1.val + 1, by omega⟩ := Fin.ext h
    rw [hq, Equiv.swap_apply_right]
    cases b <;> simp [key]

/-- From below a letter, at a position where it crosses, the flow reaches the level of the
cyclically next letter crossing at that position, and meets no letter crossing there before. -/
theorem exists_closureFlow_pow {w : List (Fin (n - 1) × Bool)} {q : Fin n} {j k : Fin w.length}
    (h : IsCyclicNext (Touches w q.val) j k) :
    ∃ i, (finRotate w.length ^ (i + 1)) j = k ∧
      (∀ i', i' < i → ¬ Touches w q.val ((finRotate w.length ^ (i' + 1)) j)) ∧
      ∀ i', i' ≤ i → (closureFlow w ^ i') (finRotate w.length j, q) =
        ((finRotate w.length ^ (i' + 1)) j, q) := by
  obtain ⟨i, hi, hfree⟩ := h.exists_pow
  refine ⟨i, hi, hfree, fun i' hi' => ?_⟩
  rw [closureFlow_pow_of_not_touches w _ q i' fun i'' hi'' => by
    rw [finRotate_pow_apply_finRotate]
    exact hfree i'' (by omega), finRotate_pow_apply_finRotate]

theorem sameCycle_of_pow_eq {α : Type*} {f : Perm α} {x y : α} {i : ℕ} (h : (f ^ i) x = y) :
    f.SameCycle x y :=
  ⟨(i : ℤ), by rw [zpow_natCast]; exact h⟩

/-- The two ends of an arc of the closure diagram sit on one orbit of the flow. -/
theorem sameCycle_dartPoint_edge (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    (closureFlow w).SameCycle (dartPoint w d) (dartPoint w (closureEdge w d)) := by
  obtain ⟨p, j, k, hj, hjk, hd | hd⟩ := exists_below_or_above w d
  · have hjk' : IsCyclicNext (Touches w (⟨p, lt_of_touches hj⟩ : Fin n).val) j k := hjk
    obtain ⟨i, hi, -, hflow⟩ := exists_closureFlow_pow hjk'
    have h1 : dartPoint w d = (finRotate w.length j, ⟨p, lt_of_touches hj⟩) := by
      rw [hd]; exact dartPoint_below (q := ⟨p, lt_of_touches hj⟩) hj
    have h2 : dartPoint w (closureEdge w d) = (k, ⟨p, lt_of_touches hj⟩) := by
      rw [hd, closureEdge_below hj hjk]; exact dartPoint_above (q := ⟨p, lt_of_touches hj⟩) hjk.1
    rw [h1, h2]
    exact sameCycle_of_pow_eq ((hflow i le_rfl).trans (by rw [hi]))
  · have hjk' : IsCyclicNext (Touches w (⟨p, lt_of_touches hj⟩ : Fin n).val) j k := hjk
    obtain ⟨i, hi, -, hflow⟩ := exists_closureFlow_pow hjk'
    have h1 : dartPoint w d = (k, ⟨p, lt_of_touches hj⟩) := by
      rw [hd]; exact dartPoint_above (q := ⟨p, lt_of_touches hj⟩) hjk.1
    have h2 : dartPoint w (closureEdge w d) = (finRotate w.length j, ⟨p, lt_of_touches hj⟩) := by
      rw [hd, closureEdge_above hj hjk]; exact dartPoint_below (q := ⟨p, lt_of_touches hj⟩) hj
    rw [h1, h2]
    exact (sameCycle_of_pow_eq ((hflow i le_rfl).trans (by rw [hi]))).symm

/-- The flow carries the point of a dart above a crossing to the point of the opposite dart. -/
theorem closureFlow_dartPoint_above {w : List (Fin (n - 1) × Bool)} {q : Fin n}
    {j : Fin w.length} (h : Touches w q.val j) :
    closureFlow w (dartPoint w (j, dartAt w j q.val false)) =
      dartPoint w (j, dartAt w j q.val false + 2) := by
  rw [dartAt_add_two h, dartPoint_above h, closureFlow_apply]
  exact (dartPoint_below (touches_adjSwap w j q h)).symm

/-- The two darts of a strand through a crossing sit on one orbit of the flow. -/
theorem sameCycle_dartPoint_opp (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    (closureFlow w).SameCycle (dartPoint w d) (dartPoint w (d.1, d.2 + 2)) := by
  obtain ⟨j, q, b, hj, rfl⟩ := exists_eq_dartAt w d
  cases b
  · exact sameCycle_of_pow_eq (i := 1) (by rw [pow_one]; exact closureFlow_dartPoint_above hj)
  · have h1 : dartAt w j q.val true + 2 =
        dartAt w j (BraidGroup.adjSwap n (w.get j).1 q).val false := dartAt_add_two hj true
    have h2 := closureFlow_dartPoint_above (touches_adjSwap w j q hj)
    have h3 : dartAt w j (BraidGroup.adjSwap n (w.get j).1 q).val false + 2 =
        dartAt w j q.val true := by
      rw [dartAt_add_two (touches_adjSwap w j q hj), adjSwap_apply_self]
      rfl
    rw [h3] at h2
    change (closureFlow w).SameCycle (dartPoint w (j, dartAt w j q.val true))
      (dartPoint w (j, dartAt w j q.val true + 2))
    rw [h1]
    exact (sameCycle_of_pow_eq (i := 1) (by rw [pow_one]; exact h2)).symm

/-- A point of the flow at which a dart sits lies at the level of a letter crossing at its
position, or just below such a letter. -/
theorem touches_of_dartPoint_eq {w : List (Fin (n - 1) × Bool)} {d : Fin w.length × ZMod 4}
    {t : Fin w.length} {q : Fin n} (h : dartPoint w d = (t, q)) :
    Touches w q.val t ∨ Touches w q.val ((finRotate w.length).symm t) := by
  obtain ⟨j, q', b, hj, rfl⟩ := exists_eq_dartAt w d
  cases b
  · rw [dartPoint_above hj] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact Or.inl hj
  · rw [dartPoint_below hj] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [Equiv.symm_apply_apply]
    exact Or.inr hj

/-! ### Components of the diagram and orbits of the flow -/

/-- The relation, on the darts of the closure diagram of a word, of lying on one component: it is
generated by passing to the other end of an arc and by passing straight through a crossing. -/
abbrev strandSetoid (w : List (Fin (n - 1) × Bool)) : Setoid (Fin w.length × ZMod 4) :=
  StateCircles.circleSetoid (closureEdge w) fun d => (d.1, d.2 + 2)

/-- Two darts that sit at the same point of the flow are equal or are the two ends of an arc. -/
theorem strandSetoid_of_dartPoint_eq (w : List (Fin (n - 1) × Bool))
    (d d' : Fin w.length × ZMod 4) (h : dartPoint w d = dartPoint w d') :
    strandSetoid w d d' := by
  obtain ⟨j, q, b, hj, rfl⟩ := exists_eq_dartAt w d
  obtain ⟨j', q', b', hj', rfl⟩ := exists_eq_dartAt w d'
  cases b <;> cases b'
  · rw [dartPoint_above hj, dartPoint_above hj'] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact Relation.EqvGen.refl _
  · rw [dartPoint_above hj, dartPoint_below hj'] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hedge := closureEdge_below hj' (isCyclicNext_finRotate (P := Touches w q.val) hj)
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl hedge.symm))
  · rw [dartPoint_below hj, dartPoint_above hj'] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hedge := closureEdge_below hj (isCyclicNext_finRotate (P := Touches w q.val) hj')
    exact Relation.EqvGen.rel _ _ (Or.inl hedge.symm)
  · rw [dartPoint_below hj, dartPoint_below hj'] at h
    obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    obtain rfl := (finRotate w.length).injective h1
    exact Relation.EqvGen.refl _

/-- From every dart one reaches, along its strand, a dart that sits at the first return of the
flow to a point at which a dart sits. -/
theorem exists_return_dartPoint (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    ∃ (d' : Fin w.length × ZMod 4) (k : ℕ),
      strandSetoid w d d' ∧ 0 < k ∧
      dartPoint w d' = (closureFlow w ^ k) (dartPoint w d) ∧
      ∀ i, 0 < i → i < k → (closureFlow w ^ i) (dartPoint w d) ∉ Set.range (dartPoint w) := by
  obtain ⟨j, q, b, hj, rfl⟩ := exists_eq_dartAt w d
  cases b
  · refine ⟨(j, dartAt w j q.val false + 2), 1, Relation.EqvGen.rel _ _ (Or.inr rfl), one_pos, ?_,
      fun i h1 h2 => by omega⟩
    rw [pow_one]
    exact (closureFlow_dartPoint_above hj).symm
  · have hnext := isCyclicNext_nextLetterAt w hj
    obtain ⟨i, hi, hfree, hflow⟩ := exists_closureFlow_pow hnext
    have hedge := closureEdge_below hj hnext
    have hΦ : dartPoint w (j, dartAt w j q.val true) = (finRotate w.length j, q) :=
      dartPoint_below hj
    have hΦe : dartPoint w (nextLetterAt w q.val j, dartAt w (nextLetterAt w q.val j) q.val false) =
        (nextLetterAt w q.val j, q) := dartPoint_above hnext.1
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · refine ⟨(nextLetterAt w q.val j, dartAt w (nextLetterAt w q.val j) q.val false + 2), 1,
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hedge.symm))
          (Relation.EqvGen.rel _ _ (Or.inr rfl)), one_pos, ?_, fun i h1 h2 => by omega⟩
      rw [pow_one, hΦ, ← closureFlow_dartPoint_above hnext.1, hΦe]
      rw [pow_one] at hi
      rw [hi]
    · refine ⟨(nextLetterAt w q.val j, dartAt w (nextLetterAt w q.val j) q.val false), i,
        Relation.EqvGen.rel _ _ (Or.inl hedge.symm), hipos, ?_, ?_⟩
      · rw [hΦe, hΦ, hflow i le_rfl, hi]
      · rintro i₁ h1 h2 ⟨e, he⟩
        rw [hΦ, hflow i₁ h2.le] at he
        rcases touches_of_dartPoint_eq he with ht | ht
        · exact hfree i₁ h2 ht
        · have hsymm : (finRotate w.length).symm ((finRotate w.length ^ (i₁ + 1)) j) =
              (finRotate w.length ^ (i₁ - 1 + 1)) j := by
            rw [Nat.sub_add_cancel h1, pow_succ', Perm.mul_apply, Equiv.symm_apply_apply]
          rw [hsymm] at ht
          exact hfree (i₁ - 1) (by omega) ht

/-- Two darts of the closure diagram lie on one component exactly when they sit on one orbit of
the flow. -/
theorem strandSetoid_iff_sameCycle (w : List (Fin (n - 1) × Bool))
    (d d' : Fin w.length × ZMod 4) :
    strandSetoid w d d' ↔ (closureFlow w).SameCycle (dartPoint w d) (dartPoint w d') := by
  refine Equiv.Perm.rel_iff_sameCycle_of_returns (closureFlow w) _ (dartPoint w) ?_
    (strandSetoid_of_dartPoint_eq w) (exists_return_dartPoint w) d d'
  intro y y' h
  change Relation.EqvGen _ y y' at h
  induction h with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · exact sameCycle_dartPoint_edge w a
    · exact sameCycle_dartPoint_opp w a
  | refl a => exact Perm.SameCycle.refl _ _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-! ### The orbits of the flow that meet no crossing -/

/-- No letter of the word crosses at a position exactly when the position differs from the two
positions of every letter. -/
theorem forall_not_touches_iff (w : List (Fin (n - 1) × Bool)) (p : ℕ) :
    (∀ j, ¬ Touches w p j) ↔ ∀ a ∈ w, p ≠ a.1.val ∧ p ≠ a.1.val + 1 := by
  constructor
  · intro h a ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ha
    exact not_or.1 (h j)
  · intro h j
    exact not_or.2 (h _ (List.get_mem w j))

/-- The components without crossings of the closure diagram are the positions at which no letter
crosses. -/
theorem loops_closureDiagram_eq_natCard (w : List (Fin (n - 1) × Bool)) :
    (closureDiagram w).loops = Nat.card {p : Fin n // ∀ j, ¬ Touches w p.val j} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (Finset.univ.filter fun p : Fin n => ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1).card
    = _
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (forall_not_touches_iff w p.val).symm

/-- The orbit of the flow through a point at a position where some letter crosses meets a
dart. -/
theorem exists_sameCycle_dartPoint {w : List (Fin (n - 1) × Bool)} (t : Fin w.length) {q : Fin n}
    {j : Fin w.length} (h : Touches w q.val j) :
    ∃ d, (closureFlow w).SameCycle (t, q) (dartPoint w d) := by
  classical
  have hex : ∃ i, Touches w q.val ((finRotate w.length ^ i) t) := by
    obtain ⟨i, hi⟩ := exists_finRotate_pow_eq t j
    exact ⟨i, by rw [hi]; exact h⟩
  refine ⟨((finRotate w.length ^ Nat.find hex) t,
    dartAt w ((finRotate w.length ^ Nat.find hex) t) q.val false), ?_⟩
  rw [dartPoint_above (Nat.find_spec hex)]
  exact sameCycle_of_pow_eq
    (closureFlow_pow_of_not_touches w t q (Nat.find hex) fun i' hi' => Nat.find_min hex hi')

/-- The orbit of the flow through a point at a position where no letter crosses meets no dart. -/
theorem not_sameCycle_dartPoint {w : List (Fin (n - 1) × Bool)} (t : Fin w.length) {q : Fin n}
    (h : ∀ j, ¬ Touches w q.val j) (d : Fin w.length × ZMod 4) :
    ¬ (closureFlow w).SameCycle (t, q) (dartPoint w d) := by
  intro hs
  obtain ⟨i, hi⟩ := hs.exists_nat_pow_eq
  rw [closureFlow_pow_of_not_touches w t q i fun _ _ => h _] at hi
  rcases touches_of_dartPoint_eq hi.symm with ht | ht <;> exact h _ ht

/-- At a position where no letter crosses, all levels lie on one orbit of the flow. -/
theorem sameCycle_of_not_touches {w : List (Fin (n - 1) × Bool)} (t t' : Fin w.length) {q : Fin n}
    (h : ∀ j, ¬ Touches w q.val j) : (closureFlow w).SameCycle (t, q) (t', q) := by
  obtain ⟨i, hi⟩ := exists_finRotate_pow_eq t t'
  exact sameCycle_of_pow_eq
    ((closureFlow_pow_of_not_touches w t q i fun _ _ => h _).trans (by rw [hi]))

/-- The orbit of the flow through a point at a position where no letter crosses stays at that
position. -/
theorem eq_of_sameCycle_of_not_touches {w : List (Fin (n - 1) × Bool)} {t t' : Fin w.length}
    {q q' : Fin n} (h : ∀ j, ¬ Touches w q.val j)
    (hs : (closureFlow w).SameCycle (t, q) (t', q')) : q = q' := by
  obtain ⟨i, hi⟩ := hs.exists_nat_pow_eq
  rw [closureFlow_pow_of_not_touches w t q i fun _ _ => h _] at hi
  exact (Prod.mk.inj hi).2

/-- The orbits of the flow that meet no dart correspond to the positions at which no letter
crosses. -/
theorem card_orbits_not_dartPoint (w : List (Fin (n - 1) × Bool)) (hw : 0 < w.length) :
    Nat.card {q : Quotient (Perm.SameCycle.setoid (closureFlow w)) //
        ∀ d, q ≠ Quotient.mk _ (dartPoint w d)} =
      Nat.card {p : Fin n // ∀ j, ¬ Touches w p.val j} := by
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun p => ⟨Quotient.mk _ (⟨0, hw⟩, p.1), fun d hd =>
      not_sameCycle_dartPoint _ p.2 d (Quotient.exact hd)⟩) ⟨?_, ?_⟩)
  · intro p p' h
    exact Subtype.ext (eq_of_sameCycle_of_not_touches p.2
      (Quotient.exact (congrArg Subtype.val h)))
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with
    | _ x =>
      obtain ⟨t, p⟩ := x
      have hp : ∀ j, ¬ Touches w p.val j := fun j hj => by
        obtain ⟨d, hd⟩ := exists_sameCycle_dartPoint t hj
        exact hq d (Quotient.sound hd)
      exact ⟨⟨p, hp⟩, Subtype.ext (Quotient.sound (sameCycle_of_not_touches _ _ hp))⟩

/-- The closure diagram of a nonempty word has as many components as the flow through the braid
has orbits. -/
theorem numComponents_closureDiagram_eq_card_orbits (w : List (Fin (n - 1) × Bool))
    (hw : 0 < w.length) :
    (closureDiagram w).numComponentsB =
      Nat.card (Quotient (Perm.SameCycle.setoid (closureFlow w))) := by
  rw [Diagram.PD.numComponents_eq,
    Setoid.card_quotient_eq_add_card_not_range (Perm.SameCycle.setoid (closureFlow w))
      (strandSetoid w) (dartPoint w) (strandSetoid_iff_sameCycle w),
    card_orbits_not_dartPoint w hw, loops_closureDiagram_eq_natCard]
  rfl

/-! ### The orbits of the flow and the cycles of the permutation of the braid -/

/-- The permutation of the braid of a one-letter word is the transposition of the letter. -/
theorem toPerm_mk_singleton (a : Fin (n - 1) × Bool) :
    BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk [a])) = BraidGroup.adjSwap n a.1 := by
  obtain ⟨i, b⟩ := a
  cases b
  · have h : (FreeGroup.mk [(i, false)] : FreeGroup (Fin (n - 1))) = (FreeGroup.of i)⁻¹ := rfl
    rw [h, map_inv, BraidGroup.mk_of, BraidGroup.toPerm_σ_inv]
  · have h : (FreeGroup.mk [(i, true)] : FreeGroup (Fin (n - 1))) = FreeGroup.of i := rfl
    rw [h, BraidGroup.mk_of, BraidGroup.toPerm_σ]

/-- The permutation of the braid of an initial part of a word, one letter longer. -/
theorem toPerm_mk_take_succ (w : List (Fin (n - 1) × Bool)) (k : ℕ) (hk : k < w.length) :
    BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk (w.take (k + 1)))) =
      BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk (w.take k))) *
        BraidGroup.adjSwap n (w.get ⟨k, hk⟩).1 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, ← FreeGroup.mul_mk,
    map_mul, map_mul, toPerm_mk_singleton]
  rfl

/-- Shifting the first index `k` times gives the index `k`. -/
theorem finRotate_pow_zero {N : ℕ} (k : ℕ) (hk : k < N) :
    (finRotate N ^ k) ⟨0, by omega⟩ = ⟨k, hk⟩ := by
  apply Fin.ext
  rw [val_finRotate_pow]
  simp [Nat.mod_eq_of_lt hk]

/-- Shifting an index as many times as there are indices gives it back. -/
theorem finRotate_pow_self {N : ℕ} (t : Fin N) : (finRotate N ^ N) t = t := by
  apply Fin.ext
  rw [val_finRotate_pow, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]

/-- The flow carries the point of the top level at the position `π p`, where `π` is the
permutation of the braid of the first `k` letters, to the position `p` below these letters. -/
theorem closureFlow_pow_take (w : List (Fin (n - 1) × Bool)) (hw : 0 < w.length) (k : ℕ)
    (hk : k ≤ w.length) (p : Fin n) :
    (closureFlow w ^ k)
        (⟨0, hw⟩, BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk (w.take k))) p) =
      ((finRotate w.length ^ k) ⟨0, hw⟩, p) := by
  induction k generalizing p with
  | zero =>
    have h : (FreeGroup.mk (w.take 0) : FreeGroup (Fin (n - 1))) = 1 := rfl
    rw [h, map_one, map_one]
    rfl
  | succ k ih =>
    have hk' : k < w.length := hk
    rw [toPerm_mk_take_succ w k hk', Perm.mul_apply, pow_succ', Perm.mul_apply, ih (by omega),
      closureFlow_apply, finRotate_pow_zero k hk', adjSwap_apply_self, pow_succ', Perm.mul_apply,
      finRotate_pow_zero k hk']

/-- The flow through a nonempty braid word has as many orbits as the permutation of the braid has
cycles. -/
theorem card_orbits_closureFlow (w : List (Fin (n - 1) × Bool)) (hw : 0 < w.length) :
    Nat.card (Quotient (Perm.SameCycle.setoid (closureFlow w))) =
      Nat.card (Quotient (Perm.SameCycle.setoid
        (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))))) := by
  refine Equiv.Perm.card_cycles_eq_of_semiconj (closureFlow w) _
    (fun x => BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk (w.take x.1.val))) x.2)
    (fun p => (⟨0, hw⟩, p)) ?_ ?_ ?_ ?_
  · rintro ⟨t, p⟩
    have ht := t.isLt
    by_cases hlast : t.val + 1 < w.length
    · have hrot : finRotate w.length t = ⟨t.val + 1, hlast⟩ := by
        apply Fin.ext
        rw [val_finRotate, Nat.mod_eq_of_lt hlast]
      have : BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk (w.take (t.val + 1))))
          (BraidGroup.adjSwap n (w.get t).1 p) =
          BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk (w.take t.val))) p := by
        rw [toPerm_mk_take_succ w t.val ht, Perm.mul_apply, adjSwap_apply_self]
      rw [closureFlow_apply, hrot]
      change Perm.SameCycle _ _ (BraidGroup.toPerm n (BraidGroup.mk n
        (FreeGroup.mk (w.take (t.val + 1)))) (BraidGroup.adjSwap n (w.get t).1 p))
      rw [this]
    · have hrot : finRotate w.length t = ⟨0, hw⟩ := by
        apply Fin.ext
        have : t.val + 1 = w.length := by omega
        rw [val_finRotate, this, Nat.mod_self]
      have hfull : BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))
          (BraidGroup.adjSwap n (w.get t).1 p) =
          BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk (w.take t.val))) p := by
        have h1 : w.take (t.val + 1) = w := List.take_of_length_le (by omega)
        have h2 := toPerm_mk_take_succ w t.val ht
        rw [h1] at h2
        rw [h2, Perm.mul_apply, adjSwap_apply_self]
      rw [closureFlow_apply, hrot]
      change Perm.SameCycle _ _ (BraidGroup.toPerm n (BraidGroup.mk n
        (FreeGroup.mk (w.take 0))) (BraidGroup.adjSwap n (w.get t).1 p))
      have h0 : (FreeGroup.mk (w.take 0) : FreeGroup (Fin (n - 1))) = 1 := rfl
      rw [h0, map_one, map_one, Perm.one_apply]
      change Perm.SameCycle _ (BraidGroup.toPerm n (BraidGroup.mk n
        (FreeGroup.mk (w.take t.val))) p) _
      rw [← hfull]
      exact (sameCycle_of_pow_eq (i := 1) (by rw [pow_one])).symm
  · intro p
    have h := closureFlow_pow_take w hw w.length le_rfl p
    rw [List.take_length, finRotate_pow_self] at h
    exact (sameCycle_of_pow_eq h).symm
  · intro p
    change Perm.SameCycle _ (BraidGroup.toPerm n (BraidGroup.mk n
      (FreeGroup.mk (w.take 0))) p) p
    have h0 : (FreeGroup.mk (w.take 0) : FreeGroup (Fin (n - 1))) = 1 := rfl
    rw [h0, map_one, map_one, Perm.one_apply]
  · rintro ⟨t, p⟩
    have h := closureFlow_pow_take w hw t.val t.isLt.le p
    rw [finRotate_pow_zero t.val t.isLt] at h
    exact (sameCycle_of_pow_eq h).symm

/-- The closure diagram of a braid word has as many components as the permutation of the braid of
the word has cycles. -/
theorem numComponents_closureDiagram (w : List (Fin (n - 1) × Bool)) :
    (closureDiagram w).numComponentsB =
      Diagram.numCycles (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))) := by
  rw [Diagram.numCycles_eq_natCard]
  rcases Nat.eq_zero_or_pos w.length with h0 | hpos
  · obtain rfl := List.eq_nil_of_length_eq_zero h0
    have h1 : (FreeGroup.mk ([] : List (Fin (n - 1) × Bool)) : FreeGroup (Fin (n - 1))) = 1 := rfl
    have hempty : IsEmpty (closureDiagram ([] : List (Fin (n - 1) × Bool))).Dart :=
      inferInstanceAs (IsEmpty (Fin 0 × ZMod 4))
    have hloops : (closureDiagram ([] : List (Fin (n - 1) × Bool))).loops = n := by
      simp [closureDiagram]
    rw [h1, map_one, map_one, Equiv.Perm.card_cycles_one, Diagram.PD.numComponentsB,
      Diagram.numCycles_eq_natCard, hloops, Nat.card_of_isEmpty]
    simp
  · rw [numComponents_closureDiagram_eq_card_orbits w hpos, card_orbits_closureFlow w hpos]

/-! ### Planarity of the closure diagram -/

/-- The closure diagram of a braid word is planar. -/
theorem isPlanar_closureDiagram (w : List (Fin (n - 1) × Bool)) : (closureDiagram w).IsPlanar :=
  Diagram.PD.isPlanar_of_flows_coboundaries _ fun z hz hc =>
    exists_facePotential_closureEdge w z hz hc

/-! ### Signs of crossings and the writhe -/

/-- With the strands directed down the braid, the crossing of a generator is positive and the
crossing of the inverse of a generator is negative. -/
theorem sign_closureOrientation (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) :
    (closureDiagram w).sign (closureOrientation w) j = if (w.get j).2 then 1 else -1 := by
  have h3 : (closureDiagram w).oddOver j = (w.get j).2 := by
    change (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == (w.get j).2) = (w.get j).2
    cases (w.get j).2 <;> decide
  change (if ((true == false) != (closureDiagram w).oddOver j) = true then (1 : ℤ) else -1) = _
  rw [h3]
  cases (w.get j).2 <;> rfl

/-- The writhe of the closure diagram of a braid word, with the strands directed down the braid,
is the exponent sum of the braid of the word. -/
theorem writhe_closureOrientation (w : List (Fin (n - 1) × Bool)) :
    (closureDiagram w).writhe (closureOrientation w) =
      Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))) := by
  rw [BraidGroup.toAdd_exponentSum_mk, Diagram.PD.writhe]
  have h : ∀ l : List (Fin (n - 1) × Bool),
      (l.map fun x => if x.2 then (1 : ℤ) else -1).sum =
        (l.countP fun x => x.2 = true) - (l.countP fun x => x.2 = false) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih]
      obtain ⟨i, b⟩ := a
      cases b <;> simp <;> ring
  rw [← h w, ← Fin.sum_univ_fun_getElem]
  exact Finset.sum_congr rfl fun j _ => sign_closureOrientation w j

end Braid
