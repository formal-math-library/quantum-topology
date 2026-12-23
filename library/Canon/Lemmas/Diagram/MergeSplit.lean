/-
Changing one smoothing of a planar link diagram merges two circles or splits one circle.
-/
import Canon.Diagram.Circle
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Perm.InvolutionPair

/-!
# Merge or split

Let `D` be a planar code of a link diagram and `s` a state with the `A`-smoothing at the crossing
`c`.  Changing the smoothing at `c` either merges the two circles of `s` through `c` into one, or
cuts the only circle of `s` through `c` in two; it never turns one circle into one circle.  This
is the fact behind the square of the differential of Khovanov's cube being zero, and it is false
for codes that are not planar.

The circles of a state `s` are the classes of the relation
`InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s)` on darts: two darts lie on one circle when
one is reached from the other by passing alternately along arcs and smoothings.

* `Diagram.PD.smoothPerm_update`: the smoothing of the changed state pairs the four darts at `c`
  the other way, and is unchanged elsewhere.
* `Diagram.PD.circleRel_merge_or_split_of_checkerboard`,
  `Diagram.PD.IsPlanar.circleRel_merge_or_split`: the dichotomy, with the new circles described
  through the old ones (merge) or the old ones through the new ones (split), for a code with a
  checkerboard colouring and so for a planar code.
* `Diagram.PD.circleOf_merge_or_split_of_checkerboard`,
  `Diagram.PD.IsPlanar.circleOf_merge_or_split`: the same dichotomy for the circles
  `Diagram.PD.circleOf` through the arcs of `D`, components without crossings included.
* `Diagram.PD.circleOf_surjective`: every circle of a state passes through an arc.
-/

namespace Diagram

namespace PD

variable (D : PD)

/-- The smoothing permutation acts as `smooth`. -/
theorem smoothPerm_apply (s : D.State) (d : D.Dart) : D.smoothPerm s d = D.smooth s d :=
  rfl

/-- A smoothing joins each dart to one of its two neighbours at the crossing. -/
theorem smooth_eq_rot_or (s : D.State) (d : D.Dart) :
    D.smooth s d = D.rot d ∨ D.rot (D.smooth s d) = d := by
  unfold smooth
  split_ifs
  · exact Or.inl rfl
  · refine Or.inr ?_
    obtain ⟨c, i⟩ := d
    simp [rot]

/-- A checkerboard colouring takes different values at the two darts joined by a smoothing. -/
theorem checkerboard_smooth {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (s : D.State) (d : D.Dart) : χ (D.smooth s d) = !χ d := by
  rcases D.smooth_eq_rot_or s d with h | h
  · rw [h, D.checkerboard_rot h1 h2]
  · have := D.checkerboard_rot h1 h2 (D.smooth s d)
    rw [h] at this
    rw [this, Bool.not_not]

/-- The two smoothings of a crossing, read on the labels of its four darts: the `B`-smoothing is
the `A`-smoothing with the darts `0`, `2` exchanged and the darts `1`, `3` exchanged. -/
theorem smooth_label (b : Bool) (i : ZMod 4) :
    (if (decide (i = 1 ∨ i = 3) == b) = true then i + 1 else i - 1) =
      Equiv.swap (0 : ZMod 4) 2
        (Equiv.swap (if (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == b) = false then 0 + 1 else 0 - 1)
          (if (decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) == b) = false then 2 + 1 else 2 - 1)
          (if (decide (i = 1 ∨ i = 3) == b) = false then i + 1 else i - 1)) := by
  revert b i
  decide

/-- Changing the smoothing of a state at a crossing `c` from `A` to `B` pairs the four darts at
`c` the other way and leaves the smoothing of the other crossings unchanged. -/
theorem smoothPerm_update (s : D.State) (c : D.Crossing) (hs : s c = false) :
    D.smoothPerm (Function.update s c true) =
      InvolutionPair.repair (D.smoothPerm s) (c, 0) (c, 2) := by
  ext1 d
  obtain ⟨c', i⟩ := d
  rw [InvolutionPair.repair, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, smoothPerm_apply,
    smoothPerm_apply, smoothPerm_apply, smoothPerm_apply]
  by_cases hc : c' = c
  · subst hc
    obtain ⟨b, hb⟩ : ∃ b : Bool, ∀ j : ZMod 4,
        D.isOver (c', j) = (decide (j = 1 ∨ j = 3) == b) :=
      ⟨D.oddOver c', fun j => D.isOver_eq c' j⟩
    have key := smooth_label b i
    have e1 : ∀ j : ZMod 4, D.smooth (Function.update s c' true) (c', j) =
        (c', if (decide (j = 1 ∨ j = 3) == b) = true then j + 1 else j - 1) := by
      intro j
      simp only [smooth, hb, Function.update_self]
      split_ifs <;> rfl
    have e2 : ∀ j : ZMod 4, D.smooth s (c', j) =
        (c', if (decide (j = 1 ∨ j = 3) == b) = false then j + 1 else j - 1) := by
      intro j
      simp only [smooth, hb, hs]
      split_ifs <;> rfl
    rw [e1, e2, e2, e2, key, (Prod.mk_right_injective c').map_swap,
      (Prod.mk_right_injective c').map_swap]
  · have e1 : D.smooth (Function.update s c true) (c', i) = D.smooth s (c', i) := by
      simp only [smooth, Function.update_of_ne hc]
    have hne : ∀ d : D.Dart, d.1 = c → D.smooth s (c', i) ≠ d := by
      intro d hd h
      have := D.smooth_fst s (c', i)
      rw [h, hd] at this
      exact hc this.symm
    rw [e1, Equiv.swap_apply_of_ne_of_ne (hne _ (D.smooth_fst s (c, 0)))
      (hne _ (D.smooth_fst s (c, 2))), Equiv.swap_apply_of_ne_of_ne (hne _ rfl) (hne _ rfl)]

/-- **Merge or split, for a checkerboard coloured code.**  Let `D` be a code with a checkerboard
colouring and `s` a state with the `A`-smoothing at the crossing `c`; let `s'` be `s` with the
`B`-smoothing at `c`.  The darts `(c, 0)` and `(c, 2)` lie on the two arcs of either smoothing at
`c`.  Either they lie on different circles of `s`, on one circle of `s'`, and the circles of `s'`
are those of `s` with these two merged; or they lie on one circle of `s`, on different circles of
`s'`, and the circles of `s` are those of `s'` with the two circles through `c` merged. -/
theorem circleRel_merge_or_split_of_checkerboard {D : PD} {χ : D.Dart → Bool}
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d) (s : D.State)
    (c : D.Crossing) (hs : s c = false) :
    (¬ InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) (c, 0) (c, 2) ∧
        InvolutionPair.CircleRel D.edgePerm (D.smoothPerm (Function.update s c true))
          (c, 0) (c, 2) ∧
        ∀ x y, InvolutionPair.CircleRel D.edgePerm (D.smoothPerm (Function.update s c true)) x y ↔
          InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) x y ∨
            ((InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) x (c, 0) ∨
                InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) x (c, 2)) ∧
              (InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) y (c, 0) ∨
                InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) y (c, 2)))) ∨
      (InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) (c, 0) (c, 2) ∧
        ¬ InvolutionPair.CircleRel D.edgePerm (D.smoothPerm (Function.update s c true))
          (c, 0) (c, 2) ∧
        ∀ x y, InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) x y ↔
          InvolutionPair.CircleRel D.edgePerm (D.smoothPerm (Function.update s c true)) x y ∨
            ((InvolutionPair.CircleRel D.edgePerm (D.smoothPerm (Function.update s c true))
                  x (c, 0) ∨
                InvolutionPair.CircleRel D.edgePerm (D.smoothPerm (Function.update s c true))
                  x (c, 2)) ∧
              (InvolutionPair.CircleRel D.edgePerm (D.smoothPerm (Function.update s c true))
                  y (c, 0) ∨
                InvolutionPair.CircleRel D.edgePerm (D.smoothPerm (Function.update s c true))
                  y (c, 2)))) := by
  rw [D.smoothPerm_update s c hs]
  have huw : ((c, 0) : D.Dart) ≠ (c, 2) := by
    intro h
    have h' : (0 : ZMod 4) = 2 := congrArg Prod.snd h
    exact absurd h' (by decide)
  have hχ : χ (c, 0) = χ (c, 2) := by
    have := D.checkerboard_opp h1 h2 (c, 0)
    rw [← this]
    rfl
  exact InvolutionPair.circleRel_merge_or_split (e := D.edgePerm) (a := D.smoothPerm s) (χ := χ)
    D.edge_edge (D.smooth_involutive s) h2 (D.checkerboard_smooth h1 h2 s) huw hχ

/-- **Merge or split.**  Let `D` be a planar code and `s` a state with the `A`-smoothing at the
crossing `c`; let `s'` be `s` with the `B`-smoothing at `c`.  The darts `(c, 0)` and `(c, 2)` lie
on the two arcs of either smoothing at `c`.  Either they lie on different circles of `s`, on one
circle of `s'`, and the circles of `s'` are those of `s` with these two merged; or they lie on one
circle of `s`, on different circles of `s'`, and the circles of `s` are those of `s'` with the two
circles through `c` merged. -/
theorem IsPlanar.circleRel_merge_or_split {D : PD} (h : D.IsPlanar) (s : D.State)
    (c : D.Crossing) (hs : s c = false) :
    (¬ InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) (c, 0) (c, 2) ∧
        InvolutionPair.CircleRel D.edgePerm (D.smoothPerm (Function.update s c true))
          (c, 0) (c, 2) ∧
        ∀ x y, InvolutionPair.CircleRel D.edgePerm (D.smoothPerm (Function.update s c true)) x y ↔
          InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) x y ∨
            ((InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) x (c, 0) ∨
                InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) x (c, 2)) ∧
              (InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) y (c, 0) ∨
                InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) y (c, 2)))) ∨
      (InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) (c, 0) (c, 2) ∧
        ¬ InvolutionPair.CircleRel D.edgePerm (D.smoothPerm (Function.update s c true))
          (c, 0) (c, 2) ∧
        ∀ x y, InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) x y ↔
          InvolutionPair.CircleRel D.edgePerm (D.smoothPerm (Function.update s c true)) x y ∨
            ((InvolutionPair.CircleRel D.edgePerm (D.smoothPerm (Function.update s c true))
                  x (c, 0) ∨
                InvolutionPair.CircleRel D.edgePerm (D.smoothPerm (Function.update s c true))
                  x (c, 2)) ∧
              (InvolutionPair.CircleRel D.edgePerm (D.smoothPerm (Function.update s c true))
                  y (c, 0) ∨
                InvolutionPair.CircleRel D.edgePerm (D.smoothPerm (Function.update s c true))
                  y (c, 2)))) := by
  obtain ⟨χ, h1, h2⟩ := h.exists_checkerboard
  exact circleRel_merge_or_split_of_checkerboard h1 h2 s c hs

/-- A component without crossings is a circle of every state. -/
theorem circleOf_inr (s : D.State) (i : Fin D.loops) :
    D.circleOf s (Sum.inr i) = Sum.inr i :=
  rfl

/-- A property of arcs holds for all arcs once it holds for the arcs ending at darts and for the
components without crossings. -/
theorem edge_cases {motive : D.Edge → Prop} (dart : ∀ d : D.Dart, motive (D.edgeOf d))
    (loop : ∀ i : Fin D.loops, motive (Sum.inr i)) (u : D.Edge) : motive u := by
  rcases u with q | i
  · induction q using Quotient.inductionOn with
    | _ d => exact dart d
  · exact loop i

/-- A property of the circles of a state holds for all of them once it holds for the circles
through darts and for the components without crossings. -/
theorem circle_cases {s : D.State} {motive : D.Circle s → Prop}
    (dart : ∀ d : D.Dart, motive (D.dartCircle s d))
    (loop : ∀ i : Fin D.loops, motive (Sum.inr i)) (C : D.Circle s) : motive C := by
  rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · exact dart d
  · exact loop i

/-- **Merge or split, for the circles of a state of a checkerboard coloured code.**  Let `D` be a
code with a checkerboard colouring and `s` a state with the `A`-smoothing at the crossing `c`;
let `s'` be `s` with the `B`-smoothing at `c`, and let `p`, `q` be the arcs ending at the darts
`(c, 0)` and `(c, 2)`.  Either `p` and `q` lie on different circles of `s` and on one circle of
`s'`, and two arcs lie on one circle of `s'` exactly when they lie on one circle of `s` or both
lie on the circles of `s` through `p` and `q`; or the same holds with `s` and `s'` exchanged. -/
theorem circleOf_merge_or_split_of_checkerboard {D : PD} {χ : D.Dart → Bool}
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d) (s : D.State)
    (c : D.Crossing) (hs : s c = false) :
    (D.circleOf s (D.edgeOf (c, 0)) ≠ D.circleOf s (D.edgeOf (c, 2)) ∧
        D.circleOf (Function.update s c true) (D.edgeOf (c, 0)) =
          D.circleOf (Function.update s c true) (D.edgeOf (c, 2)) ∧
        ∀ u v : D.Edge,
          D.circleOf (Function.update s c true) u = D.circleOf (Function.update s c true) v ↔
            D.circleOf s u = D.circleOf s v ∨
              ((D.circleOf s u = D.circleOf s (D.edgeOf (c, 0)) ∨
                  D.circleOf s u = D.circleOf s (D.edgeOf (c, 2))) ∧
                (D.circleOf s v = D.circleOf s (D.edgeOf (c, 0)) ∨
                  D.circleOf s v = D.circleOf s (D.edgeOf (c, 2))))) ∨
      (D.circleOf s (D.edgeOf (c, 0)) = D.circleOf s (D.edgeOf (c, 2)) ∧
        D.circleOf (Function.update s c true) (D.edgeOf (c, 0)) ≠
          D.circleOf (Function.update s c true) (D.edgeOf (c, 2)) ∧
        ∀ u v : D.Edge,
          D.circleOf s u = D.circleOf s v ↔
            D.circleOf (Function.update s c true) u = D.circleOf (Function.update s c true) v ∨
              ((D.circleOf (Function.update s c true) u =
                    D.circleOf (Function.update s c true) (D.edgeOf (c, 0)) ∨
                  D.circleOf (Function.update s c true) u =
                    D.circleOf (Function.update s c true) (D.edgeOf (c, 2))) ∧
                (D.circleOf (Function.update s c true) v =
                    D.circleOf (Function.update s c true) (D.edgeOf (c, 0)) ∨
                  D.circleOf (Function.update s c true) v =
                    D.circleOf (Function.update s c true) (D.edgeOf (c, 2))))) := by
  have hd : ∀ (t : D.State) (d d' : D.Dart),
      D.circleOf t (D.edgeOf d) = D.circleOf t (D.edgeOf d') ↔
        InvolutionPair.CircleRel D.edgePerm (D.smoothPerm t) d d' :=
    fun t d d' => D.dartCircle_eq_iff t d d'
  have hl : ∀ (t : D.State) (d : D.Dart) (i : Fin D.loops),
      D.circleOf t (D.edgeOf d) ≠ D.circleOf t (Sum.inr i) := fun _ _ _ => Sum.inl_ne_inr
  have hl' : ∀ (t : D.State) (d : D.Dart) (i : Fin D.loops),
      D.circleOf t (Sum.inr i) ≠ D.circleOf t (D.edgeOf d) := fun _ _ _ => Sum.inr_ne_inl
  have hi : ∀ (t : D.State) (i j : Fin D.loops),
      D.circleOf t (Sum.inr i) = D.circleOf t (Sum.inr j) ↔ i = j :=
    fun _ _ _ => Sum.inr_injective.eq_iff
  rcases circleRel_merge_or_split_of_checkerboard h1 h2 s c hs with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
  · refine Or.inl ⟨fun h => k1 ((hd _ _ _).1 h), (hd _ _ _).2 k2, fun u v => ?_⟩
    induction u using D.edge_cases with
    | dart d =>
      induction v using D.edge_cases with
      | dart d' =>
        simp only [hd]
        exact k3 d d'
      | loop j => simp only [hl, hl', or_self, and_false]
    | loop i =>
      induction v using D.edge_cases with
      | dart d' => simp only [hl', or_self, false_and]
      | loop j => simp only [hi, hl', or_self, and_self, or_false]
  · refine Or.inr ⟨(hd _ _ _).2 k1, fun h => k2 ((hd _ _ _).1 h), fun u v => ?_⟩
    induction u using D.edge_cases with
    | dart d =>
      induction v using D.edge_cases with
      | dart d' =>
        simp only [hd]
        exact k3 d d'
      | loop j => simp only [hl, hl', or_self, and_false]
    | loop i =>
      induction v using D.edge_cases with
      | dart d' => simp only [hl', or_self, false_and]
      | loop j => simp only [hi, hl', or_self, and_self, or_false]

/-- **Merge or split, for the circles of a state.**  Let `D` be a planar code and `s` a state with
the `A`-smoothing at the crossing `c`; let `s'` be `s` with the `B`-smoothing at `c`, and let `p`,
`q` be the arcs ending at the darts `(c, 0)` and `(c, 2)`.  Either `p` and `q` lie on different
circles of `s` and on one circle of `s'`, and two arcs lie on one circle of `s'` exactly when they
lie on one circle of `s` or both lie on the circles of `s` through `p` and `q`; or the same holds
with `s` and `s'` exchanged. -/
theorem IsPlanar.circleOf_merge_or_split {D : PD} (h : D.IsPlanar) (s : D.State)
    (c : D.Crossing) (hs : s c = false) :
    (D.circleOf s (D.edgeOf (c, 0)) ≠ D.circleOf s (D.edgeOf (c, 2)) ∧
        D.circleOf (Function.update s c true) (D.edgeOf (c, 0)) =
          D.circleOf (Function.update s c true) (D.edgeOf (c, 2)) ∧
        ∀ u v : D.Edge,
          D.circleOf (Function.update s c true) u = D.circleOf (Function.update s c true) v ↔
            D.circleOf s u = D.circleOf s v ∨
              ((D.circleOf s u = D.circleOf s (D.edgeOf (c, 0)) ∨
                  D.circleOf s u = D.circleOf s (D.edgeOf (c, 2))) ∧
                (D.circleOf s v = D.circleOf s (D.edgeOf (c, 0)) ∨
                  D.circleOf s v = D.circleOf s (D.edgeOf (c, 2))))) ∨
      (D.circleOf s (D.edgeOf (c, 0)) = D.circleOf s (D.edgeOf (c, 2)) ∧
        D.circleOf (Function.update s c true) (D.edgeOf (c, 0)) ≠
          D.circleOf (Function.update s c true) (D.edgeOf (c, 2)) ∧
        ∀ u v : D.Edge,
          D.circleOf s u = D.circleOf s v ↔
            D.circleOf (Function.update s c true) u = D.circleOf (Function.update s c true) v ∨
              ((D.circleOf (Function.update s c true) u =
                    D.circleOf (Function.update s c true) (D.edgeOf (c, 0)) ∨
                  D.circleOf (Function.update s c true) u =
                    D.circleOf (Function.update s c true) (D.edgeOf (c, 2))) ∧
                (D.circleOf (Function.update s c true) v =
                    D.circleOf (Function.update s c true) (D.edgeOf (c, 0)) ∨
                  D.circleOf (Function.update s c true) v =
                    D.circleOf (Function.update s c true) (D.edgeOf (c, 2))))) := by
  obtain ⟨χ, h1, h2⟩ := h.exists_checkerboard
  exact circleOf_merge_or_split_of_checkerboard h1 h2 s c hs

end PD

end Diagram
