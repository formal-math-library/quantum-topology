/-
Changing one smoothing of a state: the exact change of the number of circles.
-/
import Canon.Diagram.Circle
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Perm.CycleCount

/-!
# The circle count after one switch

Let `s` be a state of a diagram code and `c` a crossing.  The two arcs of the smoothing of `s` at
`c` pass through the darts `(c, 0)` and `(c, 2)`.  Changing the smoothing at `c` merges two circles
when these arcs lie on different circles of `s`; otherwise it splits their common circle in two
or, which can only happen on a code that is not planar, it leaves the number of circles unchanged.
In particular the number of circles drops by one exactly when the two arcs lie on different
circles.

* `InvolutionPair.card_cycles_repair_mul`: the three cases for a pair of involutions without
  fixed points, counted through the cycles of their product.
* `Diagram.PD.smoothPerm_update_not`: the smoothing of the switched state.
* `Diagram.PD.dartCircle_ne_iff_numCircles`: the two arcs at `c` lie on different circles exactly
  when the switch at `c` lowers the number of circles by one.
* `Diagram.PD.dartCircle_eq_iff_numCircles_le`: they lie on one circle exactly when the switch
  does not lower the number of circles.
-/

namespace InvolutionPair

open Equiv

variable {X : Type*} [DecidableEq X] [Finite X] {e a : Perm X}

/-- In the merge case, the cycles of `swap p q * f` are those of `f` with the cycles of `p` and
of `q` put together. -/
theorem sameCycle_swap_mul_iff_of_not_sameCycle (f : Perm X) {p q : X} (h : ¬ f.SameCycle p q)
    (x y : X) :
    (swap p q * f).SameCycle x y ↔
      f.SameCycle x y ∨ (f.SameCycle x p ∧ f.SameCycle y q) ∨ (f.SameCycle x q ∧ f.SameCycle y p) := by
  have hg := Perm.sameCycle_swap_mul_of_not_sameCycle f h
  have hle := Perm.sameCycle_setoid_le_swap_mul f hg
  constructor
  · intro hxy
    exact Perm.merge_of_sameCycle_swap_mul f p q (Perm.SameCycle.setoid f) le_rfl hxy
  · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hle h1
    · exact ((hle h1).trans hg).trans (hle h2).symm
    · exact ((hle h1).trans hg.symm).trans (hle h2).symm

/-- In the split case, a point off the cycle of `p` keeps its cycle. -/
theorem sameCycle_swap_mul_of_sameCycle_of_not (f : Perm X) {p q : X} (h : f.SameCycle p q)
    (hpq : p ≠ q) {x y : X} (hx : ¬ f.SameCycle x p) (hxy : f.SameCycle x y) :
    (swap p q * f).SameCycle x y := by
  have hg := Perm.not_sameCycle_swap_mul_of_sameCycle f h hpq
  have key := sameCycle_swap_mul_iff_of_not_sameCycle (swap p q * f) hg
  have e1 : swap p q * (swap p q * f) = f := by rw [← mul_assoc, swap_mul_self, one_mul]
  rw [e1] at key
  rcases (key x y).1 hxy with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact h1
  · exact absurd ((key x p).2 (Or.inl h1)) hx
  · exact absurd (((key x q).2 (Or.inl h1)).trans h.symm) hx

omit [DecidableEq X] [Finite X] in
/-- The points `a x` and `e x` lie on one cycle of `a * e`. -/
theorem sameCycle_apply_right_apply_left (he : ∀ d, e (e d) = d) (ha : ∀ d, a (a d) = d) (x : X) :
    (a * e).SameCycle (a x) (e x) := by
  have h1 : (a * e).SameCycle (e (a x)) x := ⟨1, by rw [zpow_one, Perm.mul_apply, he, ha]⟩
  have h2 := sameCycle_apply_apply he ha h1
  rwa [he] at h2

/-- **One switch, counted through cycles.**  Let `e` and `a` be involutions without fixed points
and `u ≠ w`.  Pairing the four points `u`, `w`, `a u`, `a w` the other way changes the number of
cycles of `a * e` as follows: it drops by two when `u` and `w` lie on different circles, it grows
by two when they lie on one cycle, and it is unchanged when `u` and `e w` lie on one cycle. -/
theorem card_cycles_repair_mul (he : ∀ d, e (e d) = d) (hef : ∀ d, e d ≠ d)
    (ha : ∀ d, a (a d) = d) (haf : ∀ d, a d ≠ d) {u w : X} (huw : u ≠ w) :
    (¬ CircleRel e a u w →
        Nat.card (Quotient (Perm.SameCycle.setoid (repair a u w * e))) + 2 =
          Nat.card (Quotient (Perm.SameCycle.setoid (a * e)))) ∧
      ((a * e).SameCycle u w →
        Nat.card (Quotient (Perm.SameCycle.setoid (repair a u w * e))) =
          Nat.card (Quotient (Perm.SameCycle.setoid (a * e))) + 2) ∧
      ((a * e).SameCycle u (e w) →
        Nat.card (Quotient (Perm.SameCycle.setoid (repair a u w * e))) =
          Nat.card (Quotient (Perm.SameCycle.setoid (a * e)))) := by
  have hrep : repair a u w * e = swap u w * (swap (a u) (a w) * (a * e)) := by
    rw [repair, mul_assoc, mul_assoc]
  have hpq : a u ≠ a w := fun h => huw (a.injective h)
  have F2 : ∀ x, ¬ (a * e).SameCycle x (e x) :=
    StateCircles.not_sameCycle_alpha he hef ha haf
  have F4 := sameCycle_apply_right_apply_left he ha
  rw [hrep]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · -- different circles: two merges
    have h1 : ¬ (a * e).SameCycle u w := fun h' => h (Or.inl h')
    have h2 : ¬ (a * e).SameCycle u (e w) := fun h' => h (Or.inr h')
    have hp : ¬ (a * e).SameCycle (a u) (a w) := by
      intro h'
      have h3 : (a * e).SameCycle (e u) (e w) := ((F4 u).symm.trans h').trans (F4 w)
      exact h1 ((sameCycle_apply_apply_iff he ha).1 h3)
    have c1 := Perm.card_cycles_swap_mul_of_not_sameCycle (a * e) hp
    have hu : ¬ (swap (a u) (a w) * (a * e)).SameCycle u w := by
      rw [sameCycle_swap_mul_iff_of_not_sameCycle (a * e) hp]
      rintro (h' | ⟨h', -⟩ | ⟨h', -⟩)
      · exact h1 h'
      · exact F2 u (h'.trans (F4 u))
      · exact h2 (h'.trans (F4 w))
    have c2 := Perm.card_cycles_swap_mul_of_not_sameCycle (swap (a u) (a w) * (a * e)) hu
    omega
  · -- one cycle: two splits
    have hp : (a * e).SameCycle (a u) (a w) :=
      ((F4 u).trans (sameCycle_apply_apply he ha h)).trans (F4 w).symm
    have c1 := Perm.card_cycles_swap_mul_of_sameCycle (a * e) hp hpq
    have hx : ¬ (a * e).SameCycle u (a u) := fun h' => F2 u (h'.trans (F4 u))
    have hu := sameCycle_swap_mul_of_sameCycle_of_not (a * e) hp hpq hx h
    have c2 := Perm.card_cycles_swap_mul_of_sameCycle (swap (a u) (a w) * (a * e)) hu huw
    omega
  · -- one circle, opposite directions: a merge, then a split
    have hp : ¬ (a * e).SameCycle (a u) (a w) := by
      intro h'
      have h3 : (a * e).SameCycle (e u) (e w) := ((F4 u).symm.trans h').trans (F4 w)
      exact F2 u (h.trans h3.symm)
    have c1 := Perm.card_cycles_swap_mul_of_not_sameCycle (a * e) hp
    have hw : (a * e).SameCycle w (a u) := by
      have h3 := sameCycle_apply_apply he ha h.symm
      rw [he] at h3
      exact h3.trans (F4 u).symm
    have hu : (swap (a u) (a w) * (a * e)).SameCycle u w := by
      rw [sameCycle_swap_mul_iff_of_not_sameCycle (a * e) hp]
      exact Or.inr (Or.inr ⟨h.trans (F4 w).symm, hw⟩)
    have c2 := Perm.card_cycles_swap_mul_of_sameCycle (swap (a u) (a w) * (a * e)) hu huw
    omega

end InvolutionPair

namespace Diagram

namespace PD

variable (D : PD)

/-- The two smoothings of a crossing, read on the labels of its four darts: either one is the
other with the darts `0`, `2` exchanged and the darts `1`, `3` exchanged. -/
theorem smooth_label_not (b t : Bool) (i : ZMod 4) :
    (if (decide (i = 1 ∨ i = 3) == b) = !t then i + 1 else i - 1) =
      Equiv.swap (0 : ZMod 4) 2
        (Equiv.swap
          (if (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == b) = t then 0 + 1 else 0 - 1)
          (if (decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) == b) = t then 2 + 1 else 2 - 1)
          (if (decide (i = 1 ∨ i = 3) == b) = t then i + 1 else i - 1)) := by
  revert b t i
  decide

/-- Changing the smoothing of a state at a crossing `c` pairs the four darts at `c` the other way
and leaves the smoothing of the other crossings unchanged. -/
theorem smoothPerm_update_not (s : D.State) (c : D.Crossing) :
    D.smoothPerm (Function.update s c (!s c)) =
      InvolutionPair.repair (D.smoothPerm s) (c, 0) (c, 2) := by
  ext1 d
  obtain ⟨c', i⟩ := d
  show D.smooth (Function.update s c (!s c)) (c', i) =
    Equiv.swap ((c, 0) : D.Dart) (c, 2)
      (Equiv.swap (D.smooth s (c, 0)) (D.smooth s (c, 2)) (D.smooth s (c', i)))
  by_cases hc : c' = c
  · subst hc
    have key := smooth_label_not (D.oddOver c') (s c') i
    have e1 : ∀ j : ZMod 4, D.smooth (Function.update s c' (!s c')) (c', j) =
        (c', if (decide (j = 1 ∨ j = 3) == D.oddOver c') = !s c' then j + 1 else j - 1) := by
      intro j
      have h : D.smooth (Function.update s c' (!s c')) (c', j) =
          (c', if D.isOver (c', j) = Function.update s c' (!s c') c' then j + 1 else j - 1) :=
        (apply_ite (Prod.mk c') _ (j + 1) (j - 1)).symm
      rwa [Function.update_self, D.isOver_eq] at h
    have e2 : ∀ j : ZMod 4, D.smooth s (c', j) =
        (c', if (decide (j = 1 ∨ j = 3) == D.oddOver c') = s c' then j + 1 else j - 1) := by
      intro j
      have h : D.smooth s (c', j) = (c', if D.isOver (c', j) = s c' then j + 1 else j - 1) :=
        (apply_ite (Prod.mk c') _ (j + 1) (j - 1)).symm
      rwa [D.isOver_eq] at h
    rw [e1, e2, e2, e2, key, (Prod.mk_right_injective c').map_swap,
      (Prod.mk_right_injective c').map_swap]
  · have e1 : D.smooth (Function.update s c (!s c)) (c', i) = D.smooth s (c', i) := by
      simp only [smooth, Function.update_of_ne hc]
    have hne : ∀ d : D.Dart, d.1 = c → D.smooth s (c', i) ≠ d := by
      intro d hd h
      have := D.smooth_fst s (c', i)
      rw [h, hd] at this
      exact hc this.symm
    rw [e1, Equiv.swap_apply_of_ne_of_ne (hne _ (D.smooth_fst s (c, 0)))
      (hne _ (D.smooth_fst s (c, 2))), Equiv.swap_apply_of_ne_of_ne (hne _ rfl) (hne _ rfl)]

/-- The darts `(c, 0)` and `(c, 2)` are different. -/
theorem dart_zero_ne_two (c : D.Crossing) : ((c, 0) : D.Dart) ≠ (c, 2) := by
  intro h
  have h2 : (0 : ZMod 4) = 2 := congrArg Prod.snd h
  exact absurd h2 (by decide)

/-- The number of cycles of `smoothPerm s * edgePerm` is twice the number of circles of `s` that
pass through a crossing. -/
theorem numCycles_smoothPerm_mul (s : D.State) :
    numCycles (D.smoothPerm s * D.edgePerm) + 2 * D.loops = 2 * D.numCircles s := by
  have h := numCycles_mul_eq (α := D.edgePerm) (τ := D.smoothPerm s) D.edge_edge D.edge_ne
    (D.smooth_involutive s) (D.smooth_ne s)
  unfold numCircles
  omega

/-- **One switch.**  Changing the smoothing of a state `s` at the crossing `c` lowers the number
of circles by one when the darts `(c, 0)` and `(c, 2)` lie on different circles of `s`; when they
lie on one circle, it raises the number of circles by one or leaves it unchanged. -/
theorem numCircles_update_not (s : D.State) (c : D.Crossing) :
    (D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2) ∧
        D.numCircles (Function.update s c (!s c)) + 1 = D.numCircles s) ∨
      (D.dartCircle s (c, 0) = D.dartCircle s (c, 2) ∧
        (D.numCircles (Function.update s c (!s c)) = D.numCircles s + 1 ∨
          D.numCircles (Function.update s c (!s c)) = D.numCircles s)) := by
  obtain ⟨h1, h2, h3⟩ := InvolutionPair.card_cycles_repair_mul (e := D.edgePerm)
    (a := D.smoothPerm s) D.edge_edge D.edge_ne (D.smooth_involutive s) (D.smooth_ne s)
    (D.dart_zero_ne_two c)
  rw [← D.smoothPerm_update_not s c, ← numCycles_eq_natCard, ← numCycles_eq_natCard] at h1 h2 h3
  have n1 := D.numCycles_smoothPerm_mul s
  have n2 := D.numCycles_smoothPerm_mul (Function.update s c (!s c))
  have hiff : D.dartCircle s (c, 0) = D.dartCircle s (c, 2) ↔
      InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) (c, 0) (c, 2) :=
    D.dartCircle_eq_iff s (c, 0) (c, 2)
  by_cases hc : InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) (c, 0) (c, 2)
  · refine Or.inr ⟨hiff.2 hc, ?_⟩
    rcases hc with hc | hc
    · have := h2 hc
      left
      omega
    · have := h3 hc
      right
      omega
  · refine Or.inl ⟨fun h => hc (hiff.1 h), ?_⟩
    have := h1 hc
    omega

/-- The two arcs of the smoothing of `s` at the crossing `c` lie on different circles exactly
when changing the smoothing at `c` lowers the number of circles by one. -/
theorem dartCircle_ne_iff_numCircles (s : D.State) (c : D.Crossing) :
    D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2) ↔
      D.numCircles (Function.update s c (!s c)) + 1 = D.numCircles s := by
  rcases D.numCircles_update_not s c with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · refine ⟨fun h => absurd h1 h, fun h _ => ?_⟩
    omega

/-- The two arcs of the smoothing of `s` at the crossing `c` lie on one circle exactly when
changing the smoothing at `c` does not lower the number of circles. -/
theorem dartCircle_eq_iff_numCircles_le (s : D.State) (c : D.Crossing) :
    D.dartCircle s (c, 0) = D.dartCircle s (c, 2) ↔
      D.numCircles s ≤ D.numCircles (Function.update s c (!s c)) := by
  rcases D.numCircles_update_not s c with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨fun h => absurd h h1, fun h => ?_⟩
    omega
  · refine ⟨fun _ => ?_, fun _ => h1⟩
    omega

end PD

end Diagram
