/-
Seifert circles, faces and defects of an oriented code.
-/
import Canon.Lemmas.Diagram.InsertBigon
import Canon.Diagram.SeifertResolution

/-!
# Seifert circles and defect faces of an oriented code

Following an arc and then the oriented smoothing of the crossing at its end takes a dart at which
a strand leaves to another such dart, so a Seifert circle is a cycle of this permutation among
the outgoing darts, and its mirror cycle among the incoming ones.  A face is a cycle of the face
walk `rotPerm * edgePerm`.  A defect is a face with two arcs in its boundary that run the same
way along the face and lie on different Seifert circles.  Vogel's algorithm pushes one such arc
across the other.

## Main definitions

* `Diagram.PD.seifertPerm`: the step along the Seifert circles.
* `Diagram.PD.facePerm`: the step around the faces.
* `Diagram.PD.HasDefect`: some face is a defect.
* `Diagram.PD.IsVogelStep`: one arc pushed across another at a defect.
-/

namespace Diagram

namespace PD

variable (D : PD) (o : D.Orientation)

/-- One step along a Seifert circle: along the arc and then along the oriented smoothing. -/
def seifertPerm : Equiv.Perm D.Dart :=
  D.smoothPerm (D.seifertResolution o) * D.edgePerm

/-- One step around a face: along the arc and then to the next dart counterclockwise. -/
def facePerm : Equiv.Perm D.Dart :=
  D.rotPerm * D.edgePerm

/-- The Seifert step crosses the edge and turns as the Seifert smoothing does. -/
theorem seifertPerm_apply (d : D.Dart) :
    D.seifertPerm o d = D.smooth (D.seifertResolution o) (D.edge d) :=
  rfl

/-- The face step crosses the edge and rotates to the next dart. -/
theorem facePerm_apply (d : D.Dart) : D.facePerm d = D.rot (D.edge d) :=
  rfl

/-- The oriented smoothing of a crossing joins an arriving end to a leaving end. -/
theorem out_smooth_seifert (d : D.Dart) :
    o.out (D.smooth (D.seifertResolution o) d) = !o.out d := by
  obtain ⟨c, i⟩ := d
  have key : ∀ (f : ZMod 4 → Bool) (v : Bool), (∀ j, f (j + 2) = !f j) →
      ∀ j, f (if (decide (j = 1 ∨ j = 3) == v) = !((f 0 == f 1) != v) then j + 1 else j - 1) =
        !f j := by decide
  have hs : D.seifertResolution o c = !((o.out (c, 0) == o.out (c, 1)) != D.oddOver c) := by
    unfold seifertResolution sign
    cases (o.out (c, 0) == o.out (c, 1)) != D.oddOver c <;> simp
  have h := key (fun j => o.out (c, j)) (D.oddOver c) (fun j => o.out_opp (c, j)) i
  rw [← hs, ← D.isOver_eq c i] at h
  rw [← h]
  unfold smooth
  split_ifs <;> rfl

/-- A step along a Seifert circle keeps the direction of the dart. -/
theorem out_seifertPerm (d : D.Dart) : o.out (D.seifertPerm o d) = o.out d := by
  rw [seifertPerm_apply, out_smooth_seifert, o.out_edge, Bool.not_not]

/-- The two darts of one Seifert circle have the same direction. -/
theorem out_eq_of_sameCycle {d d' : D.Dart} (h : (D.seifertPerm o).SameCycle d d') :
    o.out d = o.out d' := by
  obtain ⟨i, hi⟩ := h.exists_pow_eq'
  rw [← hi.2]
  clear hi
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, out_seifertPerm, ih]

/-- A face is a defect if two arcs of its boundary run the same way along it and lie on different
Seifert circles: `x` and `e` are their darts on the walk around the face. -/
def IsDefectPair (x e : D.Dart) : Prop :=
  D.facePerm.SameCycle x e ∧ o.out x = o.out e ∧ ¬ (D.seifertPerm o).SameCycle x e

/-- Some face of the oriented code is a defect. -/
def HasDefect : Prop :=
  ∃ x e, D.IsDefectPair o x e

variable {D o}

/-- The two arcs at a defect leave different darts. -/
theorem IsDefectPair.ne_edge {x e : D.Dart} (h : D.IsDefectPair o x e) : x ≠ D.edge e := by
  intro hx
  have := h.2.1
  rw [hx, o.out_edge] at this
  simp at this

/-- A function that is constant around the faces agrees at the two darts of a defect. -/
theorem IsDefectPair.face_eq {x e : D.Dart} (h : D.IsDefectPair o x e) (g : D.Dart → ℚ)
    (hg : ∀ d, g (D.rot (D.edge d)) = g d) : g x = g (D.edge (D.edge e)) := by
  rw [D.edge_edge]
  obtain ⟨i, hi⟩ := h.1.exists_pow_eq'
  rw [← hi.2]
  clear hi
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, facePerm_apply, hg, ih]

/-- One Vogel move: at a defect the strand of one arc is pushed across the strand of the other,
over it or under it. -/
def IsVogelStep (X Y : Σ D : PD, D.Orientation) : Prop :=
  ∃ (x e : X.1.Dart) (ov : Bool) (h : X.1.IsDefectPair X.2 x e),
    Y = ⟨X.1.insertBigon x (X.1.edge e) ov h.ne_edge h.face_eq,
      X.1.insertBigonOrientation x (X.1.edge e) ov h.ne_edge h.face_eq X.2⟩

end PD

end Diagram
