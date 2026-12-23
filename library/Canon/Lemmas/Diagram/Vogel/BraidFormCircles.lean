/-
The circles beside the crossings of an oriented code without defects.
-/
import Canon.Lemmas.Diagram.Vogel.Basic
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.PlanarityCriterion

/-!
# The circles beside the crossings of a code without defects

At a crossing of an oriented code the two darts at which strands leave follow each other: seen
with the strands running down the page, the first of them is below on the left and the next one
counterclockwise is below on the right.  So every crossing has a left and a right Seifert circle.
The Alexander numbering, a potential of the flow of the orientation, is one higher on the right
circle than on the left one.  When no face is a defect, the crossings with a given left circle all
have the same right circle, and the crossings with a given right circle the same left circle.

## Main definitions

* `Diagram.PD.outLeft`: the dart below on the left.
* `Diagram.PD.leftCircle`, `Diagram.PD.rightCircle`: the circles beside a crossing.

## Main results

* `Diagram.PD.exists_circle_numbering`: the Alexander numbering of the Seifert circles.
* `Diagram.PD.rightCircle_eq_of_leftCircle_eq`, `Diagram.PD.leftCircle_eq_of_rightCircle_eq`:
  without defects a circle has at most one neighbour on each side.
-/

namespace Diagram

namespace PD

variable (D : PD) (o : D.Orientation)

/-- The dart of a crossing at which a strand leaves and after which, counterclockwise, the other
strand leaves: below on the left when the strands run down. -/
def outLeft (c : D.Crossing) : ZMod 4 :=
  if o.out (c, 0) then (if o.out (c, 1) then 0 else 3) else (if o.out (c, 1) then 1 else 2)

/-- The strands leave a crossing exactly at the dart below on the left and at the next one. -/
theorem out_eq_decide_outLeft (c : D.Crossing) (i : ZMod 4) :
    o.out (c, i) = decide (i = D.outLeft o c ∨ i = D.outLeft o c + 1) := by
  have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 2) = !f j) → ∀ j, f j =
      decide (j = (if f 0 then (if f 1 then 0 else 3) else (if f 1 then 1 else 2)) ∨
        j = (if f 0 then (if f 1 then (0 : ZMod 4) else 3) else (if f 1 then 1 else 2)) + 1) := by
    decide
  exact key (fun j => o.out (c, j)) (fun j => o.out_opp (c, j)) i

/-- A strand leaves below on the left. -/
theorem out_outLeft (c : D.Crossing) : o.out (c, D.outLeft o c) = true := by
  simp [out_eq_decide_outLeft]

/-- A strand leaves below on the right. -/
theorem out_outLeft_add_one (c : D.Crossing) : o.out (c, D.outLeft o c + 1) = true := by
  simp [out_eq_decide_outLeft]

/-- A strand arrives above on the right. -/
theorem out_outLeft_add_two (c : D.Crossing) : o.out (c, D.outLeft o c + 2) = false := by
  rw [out_eq_decide_outLeft]
  have key : ∀ k : ZMod 4, decide (k + 2 = k ∨ k + 2 = k + 1) = false := by decide
  exact key _

/-- A strand arrives above on the left. -/
theorem out_outLeft_add_three (c : D.Crossing) : o.out (c, D.outLeft o c + 3) = false := by
  rw [out_eq_decide_outLeft]
  have key : ∀ k : ZMod 4, decide (k + 3 = k ∨ k + 3 = k + 1) = false := by decide
  exact key _

/-- A dart at which a strand leaves is one of the two below its crossing. -/
theorem eq_of_out {d : D.Dart} (h : o.out d = true) :
    d = (d.1, D.outLeft o d.1) ∨ d = (d.1, D.outLeft o d.1 + 1) := by
  obtain ⟨c, i⟩ := d
  rw [out_eq_decide_outLeft, decide_eq_true_iff] at h
  exact h.imp (congrArg (Prod.mk c)) (congrArg (Prod.mk c))

/-- A dart at which a strand arrives is one of the two above its crossing. -/
theorem eq_of_not_out {d : D.Dart} (h : o.out d = false) :
    d = (d.1, D.outLeft o d.1 + 2) ∨ d = (d.1, D.outLeft o d.1 + 3) := by
  obtain ⟨c, i⟩ := d
  rw [out_eq_decide_outLeft] at h
  have key : ∀ k j : ZMod 4, decide (j = k ∨ j = k + 1) = false → j = k + 2 ∨ j = k + 3 := by
    decide
  exact (key _ _ h).imp (congrArg (Prod.mk c)) (congrArg (Prod.mk c))

/-- The oriented smoothing joins the two darts on the left and the two darts on the right. -/
theorem smooth_outLeft (c : D.Crossing) :
    D.smooth (D.seifertResolution o) (c, D.outLeft o c) = (c, D.outLeft o c + 3) ∧
      D.smooth (D.seifertResolution o) (c, D.outLeft o c + 1) = (c, D.outLeft o c + 2) ∧
      D.smooth (D.seifertResolution o) (c, D.outLeft o c + 2) = (c, D.outLeft o c + 1) ∧
      D.smooth (D.seifertResolution o) (c, D.outLeft o c + 3) = (c, D.outLeft o c) := by
  have hstep : ∀ i, ∃ j, D.smooth (D.seifertResolution o) (c, i) = (c, j) ∧
      (j = i + 1 ∨ j = i - 1) ∧ o.out (c, j) = !o.out (c, i) := by
    intro i
    have h := D.out_smooth_seifert o (c, i)
    unfold smooth at h ⊢
    split_ifs with hi <;> simp only [hi, if_true, if_false] at h
    · exact ⟨_, rfl, Or.inl rfl, h⟩
    · exact ⟨_, rfl, Or.inr rfl, h⟩
  have key : ∀ (k i j : ZMod 4), (j = i + 1 ∨ j = i - 1) →
      decide (j = k ∨ j = k + 1) = !decide (i = k ∨ i = k + 1) →
      (i = k → j = k + 3) ∧ (i = k + 1 → j = k + 2) ∧ (i = k + 2 → j = k + 1) ∧
        (i = k + 3 → j = k) := by
    decide
  have main : ∀ i, ∃ j, D.smooth (D.seifertResolution o) (c, i) = (c, j) ∧
      ((i = D.outLeft o c → j = D.outLeft o c + 3) ∧
        (i = D.outLeft o c + 1 → j = D.outLeft o c + 2) ∧
        (i = D.outLeft o c + 2 → j = D.outLeft o c + 1) ∧
        (i = D.outLeft o c + 3 → j = D.outLeft o c)) := by
    intro i
    obtain ⟨j, hj, h1, h2⟩ := hstep i
    rw [out_eq_decide_outLeft, out_eq_decide_outLeft] at h2
    exact ⟨j, hj, key _ i j h1 h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨j, hj, h, -, -, -⟩ := main (D.outLeft o c)
    rw [hj, h rfl]
  · obtain ⟨j, hj, -, h, -, -⟩ := main (D.outLeft o c + 1)
    rw [hj, h rfl]
  · obtain ⟨j, hj, -, -, h, -⟩ := main (D.outLeft o c + 2)
    rw [hj, h rfl]
  · obtain ⟨j, hj, -, -, -, h⟩ := main (D.outLeft o c + 3)
    rw [hj, h rfl]

/-- An arc that ends above on the left continues below on the left, along the face and along the
Seifert circle alike. -/
theorem steps_of_edge_eq_left {d : D.Dart} {c : D.Crossing}
    (h : D.edge d = (c, D.outLeft o c + 3)) :
    D.seifertPerm o d = (c, D.outLeft o c) ∧ D.facePerm d = (c, D.outLeft o c) := by
  refine ⟨?_, ?_⟩
  · rw [seifertPerm_apply, h, (D.smooth_outLeft o c).2.2.2]
  · rw [facePerm_apply, h]
    have key : ∀ k : ZMod 4, k + 3 + 1 = k := by decide
    exact congrArg (Prod.mk c) (key _)

/-- An arc that ends above on the right continues below on the right along the Seifert circle and
turns back above on the left along the face. -/
theorem steps_of_edge_eq_right {d : D.Dart} {c : D.Crossing}
    (h : D.edge d = (c, D.outLeft o c + 2)) :
    D.seifertPerm o d = (c, D.outLeft o c + 1) ∧ D.facePerm d = (c, D.outLeft o c + 3) := by
  refine ⟨?_, ?_⟩
  · rw [seifertPerm_apply, h, (D.smooth_outLeft o c).2.2.1]
  · rw [facePerm_apply, h]
    have key : ∀ k : ZMod 4, k + 2 + 1 = k + 3 := by decide
    exact congrArg (Prod.mk c) (key _)

/-- An arc run backwards to its start below on the left continues above on the left along the
Seifert circle and turns below on the right along the face. -/
theorem steps_of_edge_eq_outLeft {d : D.Dart} {c : D.Crossing}
    (h : D.edge d = (c, D.outLeft o c)) :
    D.seifertPerm o d = (c, D.outLeft o c + 3) ∧ D.facePerm d = (c, D.outLeft o c + 1) := by
  refine ⟨?_, ?_⟩
  · rw [seifertPerm_apply, h, (D.smooth_outLeft o c).1]
  · rw [facePerm_apply, h]
    rfl

/-- An arc run backwards to its start below on the right continues above on the right, along the
face and along the Seifert circle alike. -/
theorem steps_of_edge_eq_outRight {d : D.Dart} {c : D.Crossing}
    (h : D.edge d = (c, D.outLeft o c + 1)) :
    D.seifertPerm o d = (c, D.outLeft o c + 2) ∧ D.facePerm d = (c, D.outLeft o c + 2) := by
  refine ⟨?_, ?_⟩
  · rw [seifertPerm_apply, h, (D.smooth_outLeft o c).2.1]
  · rw [facePerm_apply, h]
    have key : ∀ k : ZMod 4, k + 1 + 1 = k + 2 := by decide
    exact congrArg (Prod.mk c) (key _)

/-- The smoothing turns a Seifert circle round. -/
theorem seifertPerm_smooth_seifertPerm (d : D.Dart) :
    D.seifertPerm o (D.smooth (D.seifertResolution o) (D.seifertPerm o d)) =
      D.smooth (D.seifertResolution o) d := by
  rw [seifertPerm_apply, seifertPerm_apply, D.smooth_involutive, D.edge_edge]

/-- The Seifert circle on the left of a crossing. -/
def leftCircle (c : D.Crossing) : D.Circle (D.seifertResolution o) :=
  D.dartCircle (D.seifertResolution o) (c, D.outLeft o c)

/-- The Seifert circle on the right of a crossing. -/
def rightCircle (c : D.Crossing) : D.Circle (D.seifertResolution o) :=
  D.dartCircle (D.seifertResolution o) (c, D.outLeft o c + 1)

/-- A step along a Seifert circle keeps the circle. -/
theorem dartCircle_seifertPerm (d : D.Dart) :
    D.dartCircle (D.seifertResolution o) (D.seifertPerm o d) =
      D.dartCircle (D.seifertResolution o) d := by
  rw [seifertPerm_apply, dartCircle_smooth, dartCircle_edge]

/-- Darts with one direction on one circle lie on one cycle of the step along the circles. -/
theorem sameCycle_of_dartCircle_eq {a b : D.Dart} (hab : o.out a = o.out b)
    (h : D.dartCircle (D.seifertResolution o) a = D.dartCircle (D.seifertResolution o) b) :
    (D.seifertPerm o).SameCycle a b := by
  refine ((D.dartCircle_eq_iff _ a b).1 h).resolve_right fun hs => ?_
  have h' : o.out a = o.out (D.edge b) := D.out_eq_of_sameCycle o hs
  rw [o.out_edge, hab] at h'
  cases o.out b <;> simp at h'

/-- Every circle through a crossing has a dart at which a strand leaves. -/
theorem exists_out_dartCircle_eq (d : D.Dart) :
    ∃ e, o.out e = true ∧
      D.dartCircle (D.seifertResolution o) e = D.dartCircle (D.seifertResolution o) d := by
  cases hd : o.out d with
  | true => exact ⟨d, hd, rfl⟩
  | false => exact ⟨D.edge d, by rw [o.out_edge, hd]; rfl, D.dartCircle_edge _ d⟩

/-- The dart above on the right lies on the right circle and the one above on the left on the
left circle. -/
theorem dartCircle_above (c : D.Crossing) :
    D.dartCircle (D.seifertResolution o) (c, D.outLeft o c + 2) = D.rightCircle o c ∧
      D.dartCircle (D.seifertResolution o) (c, D.outLeft o c + 3) = D.leftCircle o c :=
  ⟨by rw [← (D.smooth_outLeft o c).2.1, dartCircle_smooth]; rfl,
    by rw [← (D.smooth_outLeft o c).1, dartCircle_smooth]; rfl⟩

/-- The circle of a dart is one of the two circles beside its crossing. -/
theorem dartCircle_eq_left_or_right (d : D.Dart) :
    D.dartCircle (D.seifertResolution o) d = D.leftCircle o d.1 ∨ D.dartCircle (D.seifertResolution
        o) d = D.rightCircle o d.1 := by
  obtain ⟨c, i⟩ := d
  have key : ∀ k j : ZMod 4, j = k ∨ j = k + 1 ∨ j = k + 2 ∨ j = k + 3 := by decide
  rcases key (D.outLeft o c) i with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr (D.dartCircle_above o c).1
  · exact Or.inl (D.dartCircle_above o c).2

/-- **The Alexander numbering.**  The Seifert circles can be numbered so that at every crossing
the circle on the right has one more than the circle on the left. -/
theorem exists_circle_numbering :
    ∃ h : D.Circle (D.seifertResolution o) → ℚ,
      ∀ c, h (D.rightCircle o c) = h (D.leftCircle o c) + 1 := by
  obtain ⟨g, hface, hz⟩ := D.isPlanar.exists_flow_potential
    (fun d => if o.out d then 1 else -1)
    (fun d => by cases hd : o.out d <;> simp [o.out_edge, hd])
    (fun c => by
      have key : ∀ k : ZMod 4, ∑ i : ZMod 4,
          (if decide (i = k ∨ i = k + 1) then (1 : ℤ) else -1) = 0 := by decide
      simpa [D.out_eq_decide_outLeft o] using key (D.outLeft o c))
  -- one quarter turn changes the potential by the flow
  have hrot : ∀ (c : D.Crossing) (i : ZMod 4),
      g (c, i + 1) = g (c, i) - (if o.out (c, i) then (1 : ℚ) else -1) := by
    intro c i
    have h1 : g (c, i + 1) = g (D.edge (c, i)) := by
      rw [← hface (D.edge (c, i)), D.edge_edge]
      rfl
    have h2 := hz (c, i)
    rw [h1]
    split_ifs with h <;> simp [h] at h2 <;> linarith
  have hmid : ∀ c, g (c, D.outLeft o c + 3) = g (c, D.outLeft o c + 1) := by
    intro c
    have h1 := hrot c (D.outLeft o c + 1)
    have h2 := hrot c (D.outLeft o c + 2)
    have key : ∀ k : ZMod 4, k + 1 + 1 = k + 2 ∧ k + 2 + 1 = k + 3 := by decide
    rw [(key _).1, out_outLeft_add_one] at h1
    rw [(key _).2, out_outLeft_add_two] at h2
    simp at h1 h2
    linarith
  have hstep : ∀ d, o.out d = true → g (D.seifertPerm o d) = g d := by
    intro d hd
    have h1 : g (D.facePerm d) = g d := by rw [facePerm_apply]; exact hface d
    rcases D.eq_of_not_out o (d := D.edge d) (by rw [o.out_edge, hd]; rfl) with h | h
    · obtain ⟨hs, hf⟩ := D.steps_of_edge_eq_right o h
      rw [hs, ← hmid, ← hf, h1]
    · obtain ⟨hs, hf⟩ := D.steps_of_edge_eq_left o h
      rw [hs, ← hf, h1]
  have hconst : ∀ d, o.out d = true → ∀ i : ℕ,
      g ((D.seifertPerm o ^ i) d) = g d ∧ o.out ((D.seifertPerm o ^ i) d) = true := by
    intro d hd i
    induction i with
    | zero => exact ⟨rfl, hd⟩
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ⟨(hstep _ ih.2).trans ih.1, (D.out_seifertPerm o _).trans ih.2⟩
  let h : D.Circle (D.seifertResolution o) → ℚ :=
    Sum.elim (fun w => -g (if o.out w.1 then w.1 else D.edge w.1)) fun _ => 0
  have hval : ∀ d, o.out d = true → h (D.dartCircle (D.seifertResolution o) d) = -g d := by
    intro d hd
    set r := D.circleRoot (D.seifertResolution o) d with hr
    change -g (if o.out r then r else D.edge r) = -g d
    have hcirc : D.dartCircle (D.seifertResolution o) d = D.dartCircle (D.seifertResolution o) r :=
      (D.dartCircle_eq_iff_circleSetoid _ d r).2 (D.circleSetoid_circleRoot _ d)
    obtain ⟨i, hi⟩ := (D.sameCycle_of_dartCircle_eq o (a := d) (b := if o.out r then r else D.edge
        r)
      (by cases hor : o.out r <;> simp [hor, hd, o.out_edge])
      (by split_ifs <;> simp [hcirc, dartCircle_edge])).exists_nat_pow_eq
    rw [← hi, (hconst d hd i).1]
  refine ⟨h, fun c => ?_⟩
  rw [leftCircle, rightCircle, hval _ (D.out_outLeft o c), hval _ (D.out_outLeft_add_one o c)]
  have h1 := hrot c (D.outLeft o c)
  rw [out_outLeft] at h1
  simp at h1
  linarith

/-- Without defects, darts of one face at which strands leave lie on one circle, and so do those
at which strands arrive. -/
theorem dartCircle_eq_of_face (hD : ¬ D.HasDefect o) {x e : D.Dart}
    (h : D.facePerm.SameCycle x e) (hout : o.out x = o.out e) :
    D.dartCircle (D.seifertResolution o) x = D.dartCircle (D.seifertResolution o) e := by
  by_contra hne
  exact hD ⟨x, e, h, hout, fun hs => hne ((D.dartCircle_eq_iff _ x e).2 (Or.inl hs))⟩

variable {D o}

/-- Without defects, the crossings with one left circle have one right circle. -/
theorem rightCircle_eq_of_leftCircle_eq (hD : ¬ D.HasDefect o) {c c' : D.Crossing}
    (h : D.leftCircle o c = D.leftCircle o c') : D.rightCircle o c = D.rightCircle o c' := by
  set Q : D.Dart → D.Circle (D.seifertResolution o) → Prop :=
    fun d Y => ∃ e, D.facePerm.SameCycle d e ∧ o.out e = true ∧ D.dartCircle (D.seifertResolution
        o) e = Y with hQ
  have huniq : ∀ d Y Y', Q d Y → Q d Y' → Y = Y' := by
    rintro d Y Y' ⟨e, he, ho, rfl⟩ ⟨e', he', ho', rfl⟩
    exact D.dartCircle_eq_of_face o hD (he.symm.trans he') (ho.trans ho'.symm)
  have htop : ∀ c, Q (c, D.outLeft o c + 3) (D.rightCircle o c) := by
    intro c
    refine ⟨D.edge (c, D.outLeft o c + 2), Equiv.Perm.SameCycle.symm ⟨1, ?_⟩, ?_, ?_⟩
    · rw [zpow_one]
      exact (D.steps_of_edge_eq_right o (D.edge_edge _)).2
    · rw [o.out_edge, out_outLeft_add_two, Bool.not_false]
    · rw [dartCircle_edge, (D.dartCircle_above o c).1]
  have hstep : ∀ d Y, o.out d = false → Q d Y → Q (D.seifertPerm o d) Y := by
    intro d Y hd hY
    rcases D.eq_of_out o (d := D.edge d) (by rw [o.out_edge, hd]; rfl) with he | he
    · obtain ⟨hs, hf⟩ := D.steps_of_edge_eq_outLeft o he
      have hY' : Q d (D.rightCircle o (D.edge d).1) :=
        ⟨_, ⟨1, by rw [zpow_one, hf]⟩, D.out_outLeft_add_one o _, rfl⟩
      rw [huniq _ _ _ hY hY', hs]
      exact htop _
    · obtain ⟨hs, hf⟩ := D.steps_of_edge_eq_outRight o he
      obtain ⟨e, h1, h2, h3⟩ := hY
      refine ⟨e, ?_, h2, h3⟩
      rw [hs, ← hf]
      exact Equiv.Perm.sameCycle_apply_left.2 h1
  have hsame : (D.seifertPerm o).SameCycle (c, D.outLeft o c + 3) (c', D.outLeft o c' + 3) := by
    refine D.sameCycle_of_dartCircle_eq o (by simp [out_outLeft_add_three]) ?_
    rw [(D.dartCircle_above o c).2, (D.dartCircle_above o c').2, h]
  obtain ⟨i, hi⟩ := hsame.exists_nat_pow_eq
  have hall : ∀ i : ℕ, Q ((D.seifertPerm o ^ i) (c, D.outLeft o c + 3)) (D.rightCircle o c) ∧
      o.out ((D.seifertPerm o ^ i) (c, D.outLeft o c + 3)) = false := by
    intro i
    induction i with
    | zero => exact ⟨htop c, D.out_outLeft_add_three o c⟩
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ⟨hstep _ _ ih.2 ih.1, (D.out_seifertPerm o _).trans ih.2⟩
  have := (hall i).1
  rw [hi] at this
  exact huniq _ _ _ this (htop c')

/-- Without defects, the crossings with one right circle have one left circle. -/
theorem leftCircle_eq_of_rightCircle_eq (hD : ¬ D.HasDefect o) {c c' : D.Crossing}
    (h : D.rightCircle o c = D.rightCircle o c') : D.leftCircle o c = D.leftCircle o c' := by
  set Q : D.Dart → D.Circle (D.seifertResolution o) → Prop :=
    fun d X => ∃ e, D.facePerm.SameCycle d e ∧ o.out e = false ∧ D.dartCircle (D.seifertResolution
        o) e = X with hQ
  have huniq : ∀ d X X', Q d X → Q d X' → X = X' := by
    rintro d X X' ⟨e, he, ho, rfl⟩ ⟨e', he', ho', rfl⟩
    exact D.dartCircle_eq_of_face o hD (he.symm.trans he') (ho.trans ho'.symm)
  have hbot : ∀ c, Q (c, D.outLeft o c + 1) (D.leftCircle o c) := by
    intro c
    refine ⟨D.edge (c, D.outLeft o c), Equiv.Perm.SameCycle.symm ⟨1, ?_⟩, ?_, ?_⟩
    · rw [zpow_one]
      exact (D.steps_of_edge_eq_outLeft o (D.edge_edge _)).2
    · rw [o.out_edge, out_outLeft, Bool.not_true]
    · rw [dartCircle_edge]
      rfl
  have hstep : ∀ d X, o.out d = true → Q d X → Q (D.seifertPerm o d) X := by
    intro d X hd hX
    rcases D.eq_of_not_out o (d := D.edge d) (by rw [o.out_edge, hd]; rfl) with he | he
    · obtain ⟨hs, hf⟩ := D.steps_of_edge_eq_right o he
      have hX' : Q d (D.leftCircle o (D.edge d).1) :=
        ⟨_, ⟨1, by rw [zpow_one, hf]⟩, D.out_outLeft_add_three o _, (D.dartCircle_above o _).2⟩
      rw [huniq _ _ _ hX hX', hs]
      exact hbot _
    · obtain ⟨hs, hf⟩ := D.steps_of_edge_eq_left o he
      obtain ⟨e, h1, h2, h3⟩ := hX
      refine ⟨e, ?_, h2, h3⟩
      rw [hs, ← hf]
      exact Equiv.Perm.sameCycle_apply_left.2 h1
  have hsame : (D.seifertPerm o).SameCycle (c, D.outLeft o c + 1) (c', D.outLeft o c' + 1) :=
    D.sameCycle_of_dartCircle_eq o (by simp [out_outLeft_add_one]) h
  obtain ⟨i, hi⟩ := hsame.exists_nat_pow_eq
  have hall : ∀ i : ℕ, Q ((D.seifertPerm o ^ i) (c, D.outLeft o c + 1)) (D.leftCircle o c) ∧
      o.out ((D.seifertPerm o ^ i) (c, D.outLeft o c + 1)) = true := by
    intro i
    induction i with
    | zero => exact ⟨hbot c, D.out_outLeft_add_one o c⟩
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ⟨hstep _ _ ih.2 ih.1, (D.out_seifertPerm o _).trans ih.2⟩
  have := (hall i).1
  rw [hi] at this
  exact huniq _ _ _ this (hbot c')

end PD

end Diagram
