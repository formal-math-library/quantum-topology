/-
The darts at the sides of the marks, named without reference to a state.
-/
import Canon.Lemmas.ClarkMorrisonWalker.LiesOn

/-!
# Darts at the sides of marks

The dart at a side of a mark depends only on the crossing, the kind of the mark and the side, not
on the state.  The arc of the oriented resolution at a crossing joins the darts at one side of
its source and of its sink.

## Main results

* `Diagram.PD.sideDart`, `Diagram.PD.markDart_eq_sideDart`.
* `Diagram.PD.smooth_sideDart`, `Diagram.PD.exists_sideDart`.
-/

namespace Diagram.PD

variable (D : PD) (o : D.Orientation)

/-- The dart on the given side of the mark of the given kind, `true` for a sink, at a crossing. -/
def sideDart (c : D.Crossing) (k b : Bool) : D.Dart :=
  (c, Fintype.bijInv (D.dirs_bijective o c) (!k, b))

@[simp] theorem sideDart_fst (c : D.Crossing) (k b : Bool) : (D.sideDart o c k b).1 = c := rfl

/-- The directions at a dart on a side of a mark. -/
theorem out_sideDart (c : D.Crossing) (k b : Bool) :
    o.out (D.sideDart o c k b) = !k ∧ o.out (D.rot (D.sideDart o c k b)) = b :=
  Prod.ext_iff.1 (Fintype.rightInverse_bijInv (D.dirs_bijective o c) (!k, b))

/-- A dart is told by its crossing and the two directions. -/
theorem eq_sideDart {d : D.Dart} {k b : Bool} (hk : o.out d = !k) (hb : o.out (D.rot d) = b) :
    d = D.sideDart o d.1 k b := by
  refine Prod.ext rfl ((D.dirs_bijective o d.1).1 ?_)
  exact (Prod.ext hk hb).trans (Fintype.rightInverse_bijInv (D.dirs_bijective o d.1) (!k, b)).symm

/-- Every dart is on a side of a mark of its crossing. -/
theorem exists_sideDart (d : D.Dart) : ∃ k b, d = D.sideDart o d.1 k b :=
  ⟨!o.out d, o.out (D.rot d), D.eq_sideDart o (Bool.not_not _).symm rfl⟩

variable (s : D.State)

/-- The dart at a side of a mark of a state. -/
theorem markDart_eq_sideDart (m : D.StateMark o s × Bool) :
    (D.markDart o s m).1 = D.sideDart o m.1.1.1 m.1.2 m.2 := by
  obtain ⟨d, rfl⟩ := (D.markSide_bijective o s).2 m
  rw [markDart_markSide]
  exact D.eq_sideDart o (Bool.not_not _).symm rfl

/-- The arc of the oriented resolution at a crossing keeps the side and changes the kind of the
mark. -/
theorem smooth_sideDart (c : D.Crossing) (k b : Bool) :
    D.smooth (D.orientedState o) (D.sideDart o c k b) = D.sideDart o c (!k) b := by
  obtain ⟨hk, hb⟩ := D.out_sideDart o c k b
  generalize D.sideDart o c k b = d, D.sideDart_fst o c k b = hd at hk hb
  obtain ⟨c', i⟩ := d
  obtain rfl : c' = c := hd
  have key : ∀ (f : ZMod 4 → Bool) (v : Bool), (∀ j, f (j + 2) = !f j) → ∀ j : ZMod 4,
      f (if (decide (j = 1 ∨ j = 3) == v) = ((f 0 == f 1) == v) then j + 1 else j - 1) = !f j ∧
      f ((if (decide (j = 1 ∨ j = 3) == v) = ((f 0 == f 1) == v) then j + 1 else j - 1) + 1) =
        f (j + 1) := by
    decide
  have h := key (fun j => o.out (c', j)) (D.oddOver c') (fun j => o.out_opp (c', j)) i
  have hd : D.smooth (D.orientedState o) (c', i) =
      (c', if (decide (i = 1 ∨ i = 3) == D.oddOver c') =
        ((o.out (c', 0) == o.out (c', 1)) == D.oddOver c') then i + 1 else i - 1) := by
    unfold smooth
    rw [D.isOver_eq c' i, D.orientedState_apply o c']
    split <;> rfl
  rw [hd]
  refine D.eq_sideDart o (h.1.trans ?_) (h.2.trans hb)
  exact congrArg (!·) hk

/-- Away from the disoriented crossings a state smooths as the oriented one does. -/
theorem smooth_eq_of_not_isDisorientedAt {d : D.Dart} (h : ¬ D.IsDisorientedAt o s d.1) :
    D.smooth s d = D.smooth (D.orientedState o) d := by
  unfold smooth
  rw [show s d.1 = D.orientedState o d.1 from not_not.1 h]

end Diagram.PD
