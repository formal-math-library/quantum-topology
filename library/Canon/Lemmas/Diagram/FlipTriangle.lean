/-
The diagram with a strand moved across a triangle, and the third Reidemeister move through it.
-/
import Canon.Lemmas.Diagram.ConjPlanar
import Canon.Lemmas.Diagram.Iso

/-!
# The diagram with a strand moved across a triangle

`Diagram.PD.flipTriangle D a b c` is the diagram `D` with a strand moved across the triangular
face with corners at the darts `a`, `b`, `c`: its arcs are the arcs of `D` carried along by the
exchange of passages `D.trianglePerm a b c` (`Diagram.PD.flipTriangle_edge`), the crossings, their
over strands and the components without crossings are kept.  For three darts that are not the
corners of a triangular face at three different crossings it is only known that the diagram has
the arcs of `D` carried along or the arcs of `D` (`Diagram.PD.flipTriangle_edge_cases`).

The third Reidemeister move of `Canon.Diagram.Reidemeister` is stated on the arcs
(`Diagram.PD.FlipsAt`); here it is read as a relabelling of the flipped diagram:
`Diagram.PD.flipsTriangle_iff` and `Diagram.PD.flipsOrientedTriangle_iff`.
-/

open Equiv

namespace Diagram

namespace PD

variable {D D' : PD} {a b c : D.Dart}

/-- The diagram `D` with a strand moved across the triangular face with corners at the darts `a`,
`b`, `c`: the arcs are carried along by the exchange of passages at the triangle
(`Diagram.PD.flipTriangle_edge`); the crossings, their over strands and the components without
crossings are kept. -/
abbrev flipTriangle (D : PD) (a b c : D.Dart) : PD :=
  D.conjEdge (D.trianglePerm a b c)

/-- The diagram with a strand moved across a triangle is the diagram with its arcs carried along
by the exchange of passages at the triangle. -/
theorem flipTriangle_eq_conjEdge (D : PD) (a b c : D.Dart) :
    D.flipTriangle a b c = D.conjEdge (D.trianglePerm a b c) :=
  rfl

/-- The arcs of the diagram with a strand moved across a triangular face with its corners `a`,
`b`, `c` at three different crossings. -/
theorem flipTriangle_edge (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (d : D.Dart) :
    (D.flipTriangle a b c).edge d =
      D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)) :=
  conjEdge_trianglePerm_edge hab hbc hac h₁ h₂ h₃ d

/-- The arcs of the diagram with a strand moved across a triangle are the arcs of `D` carried
along by the exchange of passages at the triangle, or they are the arcs of `D`. -/
theorem flipTriangle_edge_cases (D : PD) (a b c : D.Dart) :
    (∀ d : D.Dart, (D.flipTriangle a b c).edge d =
        D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d))) ∨
      ∀ d : D.Dart, (D.flipTriangle a b c).edge d = D.edge d :=
  D.conjEdge_edge_or _

/-- Moving a strand across a triangle with corners at three different crossings does not change
the number of components. -/
theorem numComponents_flipTriangle (D : PD) {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) : (D.flipTriangle a b c).numComponentsB = D.numComponentsB :=
  D.numComponents_conjEdge_triangle hab hbc hac

/-- A relabelling of a diagram with a strand moved across a triangular face with its corners at
three different crossings, written out on the darts of the given diagram. -/
theorem iso_flipTriangle_iff (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a) :
    (D.flipTriangle a b c).Iso D' ↔
      D.loops = D'.loops ∧ ∃ (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4),
        (∀ x i, D'.edge (e x, i + r x) =
          (e (D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm (x, i)))).1,
            (D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm (x, i)))).2 +
              r (D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm (x, i)))).1)) ∧
        ∀ x i, D'.isOver (e x, i + r x) = D.isOver (x, i) := by
  have he := flipTriangle_edge hab hbc hac h₁ h₂ h₃
  constructor
  · rintro ⟨hl, e, r, h, ho⟩
    refine ⟨hl, e, r, fun x i => ?_, ho⟩
    rw [← he]
    exact h x i
  · rintro ⟨hl, e, r, h, ho⟩
    refine ⟨hl, e, r, fun x i => ?_, ho⟩
    have h' := h x i
    rw [← he] at h'
    exact h'

/-- A relabelling, carrying directions to directions, of a diagram with a strand moved across a
triangular face with its corners at three different crossings, written out on the darts of the
given diagram. -/
theorem isoCarrying_flipTriangle_iff (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (dir : D.Dart → Bool) (dir' : D'.Dart → Bool) :
    IsoCarrying (D.flipTriangle a b c) D' dir dir' ↔
      D.loops = D'.loops ∧ ∃ (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4),
        (∀ x i, D'.edge (e x, i + r x) =
          (e (D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm (x, i)))).1,
            (D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm (x, i)))).2 +
              r (D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm (x, i)))).1)) ∧
        (∀ x i, D'.isOver (e x, i + r x) = D.isOver (x, i)) ∧
        ∀ x i, dir' (e x, i + r x) = dir (x, i) := by
  have he := flipTriangle_edge hab hbc hac h₁ h₂ h₃
  constructor
  · rintro ⟨hl, e, r, h, ho, hd⟩
    refine ⟨hl, e, r, fun x i => ?_, ho, hd⟩
    rw [← he]
    exact h x i
  · rintro ⟨hl, e, r, h, ho, hd⟩
    refine ⟨hl, e, r, fun x i => ?_, ho, hd⟩
    have h' := h x i
    rw [← he] at h'
    exact h'

/-- A strand is moved across the triangular face with corners `a`, `b`, `c` at three different
crossings exactly if the second diagram is a relabelling of the diagram with the triangle
flipped. -/
theorem flipsAt_iff_iso (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a) :
    D.FlipsAt a b c D' ↔ (D.flipTriangle a b c).Iso D' :=
  (iso_flipTriangle_iff hab hbc hac h₁ h₂ h₃).symm

/-- A strand is moved across the triangular face with corners `a`, `b`, `c` at three different
crossings, directions being carried along, exactly if the second diagram is a relabelling, carrying
directions to directions, of the diagram with the triangle flipped. -/
theorem flipsAtCarrying_iff_isoCarrying (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (dir : D.Dart → Bool) (dir' : D'.Dart → Bool) :
    D.FlipsAtCarrying a b c D' dir dir' ↔ IsoCarrying (D.flipTriangle a b c) D' dir dir' :=
  (isoCarrying_flipTriangle_iff hab hbc hac h₁ h₂ h₃ dir dir').symm

/-- The diagram `D'` is the diagram `D` with a strand moved across a crossing exactly if it is a
relabelling of `D` with a triangular face flipped, the three strands of the face lying in three
layers. -/
theorem flipsTriangle_iff :
    D.FlipsTriangle D' ↔ ∃ a b c : D.Dart, a.1 ≠ b.1 ∧ b.1 ≠ c.1 ∧ a.1 ≠ c.1 ∧
      D.edge (D.rot a) = b ∧ D.edge (D.rot b) = c ∧ D.edge (D.rot c) = a ∧
      ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c) ∧ (D.flipTriangle a b c).Iso D' := by
  constructor
  · rintro ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ho, h⟩
    exact ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ho, (flipsAt_iff_iso hab hbc hac h₁ h₂ h₃).1 h⟩
  · rintro ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ho, h⟩
    exact ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ho, (flipsAt_iff_iso hab hbc hac h₁ h₂ h₃).2 h⟩

/-- The oriented diagram `Y` is the oriented diagram `X` with a strand moved across a crossing,
in the oriented form `(tm, tb, mb)`, exactly if it is a relabelling, carrying directions to
directions, of `X` with a triangular face flipped, the face and its signs being as the form
says. -/
theorem flipsOrientedTriangle_iff {tm tb mb : Bool} {X Y : Σ D : PD, D.Orientation} :
    FlipsOrientedTriangle tm tb mb X Y ↔
      ∃ a b c : X.1.Dart, a.1 ≠ b.1 ∧ b.1 ≠ c.1 ∧ a.1 ≠ c.1 ∧
        X.1.edge (X.1.rot a) = b ∧ X.1.edge (X.1.rot b) = c ∧ X.1.edge (X.1.rot c) = a ∧
        X.1.isOver a = true ∧ X.1.isOver c = false ∧
        (tm = true ↔ X.1.sign X.2 (if X.1.isOver b then a.1 else c.1) = 1) ∧
        (tb = true ↔ X.1.sign X.2 (if X.1.isOver b then c.1 else a.1) = 1) ∧
        (mb = true ↔ X.1.sign X.2 b.1 = 1) ∧
        IsoCarrying (X.1.flipTriangle a b c) Y.1 X.2.out Y.2.out := by
  constructor
  · rintro ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hc, htm, htb, hmb, h⟩
    exact ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hc, htm, htb, hmb,
      (flipsAtCarrying_iff_isoCarrying hab hbc hac h₁ h₂ h₃ _ _).1 h⟩
  · rintro ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hc, htm, htb, hmb, h⟩
    exact ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, ha, hc, htm, htb, hmb,
      (flipsAtCarrying_iff_isoCarrying hab hbc hac h₁ h₂ h₃ _ _).2 h⟩

end PD

end Diagram
