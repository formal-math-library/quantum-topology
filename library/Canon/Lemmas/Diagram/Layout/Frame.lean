/-
Frames and layouts: the data of an oriented code that all its diagrams share.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Diagram.Layout.Curves

/-!
# Frames and layouts

A frame divides `k` parameter circles into arcs whose ends are nodes: the two parameters of a
crossing, of which one is over, or a base point on a circle without crossings.  Some of the arcs
form its forest; the other arcs are free.  A layout of a frame is a projection with heights that
shows the crossings with their signs, has no other double point on the prohibited parameters
(those near the nodes and those on the forest), and lets free arcs meet only so that the arc of
higher rank passes above.  All diagrams of an oriented code are layouts of one frame.

## Main definitions

* `Diagram.Layout.Frame`: arcs, crossings and forest.
* `Diagram.Layout.Frame.Prohibited`, `Core`: the parameters near the nodes or on the forest, and
  those at the nodes or on the forest.
* `Diagram.Layout.Frame.IsForest`, `IsSpanning`: the forest has no cycle, and joins the ends of
  every arc.
* `Diagram.Layout.IsProjection`, `Diagram.Layout.IsLayout`: the two conditions.
-/

open scoped ContDiff

noncomputable section

namespace Diagram.Layout

/-- A division of `k` circles into finitely many arcs, with the crossings among their ends and a
set of arcs that forms the forest. -/
structure Frame (k : ℕ) where
  /-- The arcs. -/
  Arc : Type
  /-- There are finitely many arcs. -/
  [arcFintype : Fintype Arc]
  /-- The circle of an arc. -/
  comp : Arc → Fin k
  /-- The parameter at which an arc begins. -/
  start : Arc → ℝ
  /-- The parameter at which an arc ends. -/
  stop : Arc → ℝ
  /-- An arc runs forwards. -/
  start_lt_stop : ∀ e, start e < stop e
  /-- An arc runs at most once around its circle. -/
  stop_le : ∀ e, stop e ≤ start e + 2 * Real.pi
  /-- Every point of the circles is in exactly one arc, its beginning included. -/
  cover : ∀ x : CirclePoint k, ∃! e, ∃ n : ℤ, x.1 = comp e ∧
    start e ≤ x.2 + n * (2 * Real.pi) ∧ x.2 + n * (2 * Real.pi) < stop e
  /-- The crossings. -/
  Crossing : Type
  /-- There are finitely many crossings. -/
  [crossingFintype : Fintype Crossing]
  /-- The parameter of the branch passing over. -/
  over : Crossing → CirclePoint k
  /-- The parameter of the branch passing under. -/
  under : Crossing → CirclePoint k
  /-- The two branches of a crossing are different points. -/
  over_ne_under : ∀ c, ¬ SamePoint (over c) (under c)
  /-- The branches passing over begin arcs. -/
  over_eq_start : ∀ c, ∃ e, SamePoint (over c) (comp e, start e)
  /-- The branches passing under begin arcs. -/
  under_eq_start : ∀ c, ∃ e, SamePoint (under c) (comp e, start e)
  /-- A parameter belongs to one crossing, as one branch. -/
  branch_inj : ∀ c c', (SamePoint (over c) (over c') → c = c') ∧
    (SamePoint (under c) (under c') → c = c') ∧ ¬ SamePoint (over c) (under c')
  /-- Whether the over branch turns counterclockwise onto the under branch. -/
  positive : Crossing → Bool
  /-- The forest. -/
  tree : Finset Arc

/-- A frame has finitely many arcs. -/
instance {k : ℕ} (F : Frame k) : Fintype F.Arc := F.arcFintype

/-- A frame has finitely many crossings. -/
instance {k : ℕ} (F : Frame k) : Fintype F.Crossing := F.crossingFintype

variable {k : ℕ}

namespace Frame

variable (F : Frame k)

/-- The two parameters of one crossing. -/
def IsPair (x y : CirclePoint k) : Prop :=
  ∃ c, SamePoint x (F.over c) ∧ SamePoint y (F.under c) ∨
    SamePoint x (F.under c) ∧ SamePoint y (F.over c)

/-- The point lies on the closed stretch `[a, b]` of the arc's circle. -/
def OnStretch (e : F.Arc) (a b : ℝ) (x : CirclePoint k) : Prop :=
  x.1 = F.comp e ∧ ∃ n : ℤ, x.2 + n * (2 * Real.pi) ∈ Set.Icc a b

/-- The point lies within `η` of one of the two ends of the arc, on the arc. -/
def InGerm (η : ℝ) (e : F.Arc) (x : CirclePoint k) : Prop :=
  F.OnStretch e (F.start e) (F.start e + η) x ∨ F.OnStretch e (F.stop e - η) (F.stop e) x

/-- The parameters at the nodes or on the forest. -/
def Core (x : CirclePoint k) : Prop :=
  (∃ e, SamePoint x (F.comp e, F.start e)) ∨
    ∃ e ∈ F.tree, F.OnStretch e (F.start e) (F.stop e) x

/-- The parameters within `η` of a node, or on the forest. -/
def Prohibited (η : ℝ) (x : CirclePoint k) : Prop :=
  (∃ e, F.InGerm η e x) ∨ ∃ e ∈ F.tree, F.OnStretch e (F.start e) (F.stop e) x

/-- The point lies strictly between the two ends of the arc. -/
def InArc (e : F.Arc) (x : CirclePoint k) : Prop :=
  x.1 = F.comp e ∧ ∃ n : ℤ, x.2 + n * (2 * Real.pi) ∈ Set.Ioo (F.start e) (F.stop e)

/-- The two parameters are one node: one point, or the two branches of one crossing. -/
def SameNode (x y : CirclePoint k) : Prop :=
  SamePoint x y ∨ F.IsPair x y

/-- The node at the end of the arc chosen by `last`: its last point or its first. -/
def endPoint (e : F.Arc) (last : Bool) : CirclePoint k :=
  (F.comp e, if last then F.stop e else F.start e)

/-- The forest is one: its arcs can be listed so that each has an end, its leaf, at a node which is
neither its other end nor an end of an arc listed before it. -/
def IsForest : Prop :=
  ∃ (m : ℕ) (l : Fin m ↪ F.Arc) (leaf : Fin m → Bool),
    (∀ e, e ∈ F.tree ↔ ∃ a, l a = e) ∧
      (∀ a, ¬ F.SameNode (F.endPoint (l a) (leaf a)) (F.endPoint (l a) (!leaf a))) ∧
      ∀ a b, b < a → ∀ v, ¬ F.SameNode (F.endPoint (l a) (leaf a)) (F.endPoint (l b) v)

/-- A chain of nodes and arcs of the forest leads from one point to the other. -/
def TreeJoined : CirclePoint k → CirclePoint k → Prop :=
  Relation.EqvGen fun x y => F.SameNode x y ∨
    ∃ e ∈ F.tree, SamePoint x (F.endPoint e false) ∧ SamePoint y (F.endPoint e true)

/-- The forest spans: it joins the two ends of every arc. -/
def IsSpanning : Prop :=
  ∀ e, F.TreeJoined (F.endPoint e false) (F.endPoint e true)

/-- The margin is positive and less than half of every arc. -/
def IsMargin (η : ℝ) : Prop :=
  0 < η ∧ ∀ e, 2 * η < F.stop e - F.start e

end Frame

/-- The projection `p` shows the crossings of the frame with their signs and is immersed, without
other double points, at the prohibited parameters. -/
structure IsProjection (F : Frame k) (η : ℝ) (p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) :
    Prop where
  /-- The margin fits the frame. -/
  margin : F.IsMargin η
  /-- The projection is smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (p i)
  /-- The projection is periodic. -/
  periodic : ∀ i, Function.Periodic (p i) (2 * Real.pi)
  /-- The two branches of a crossing meet. -/
  meet : ∀ c, p (F.over c).1 (F.over c).2 = p (F.under c).1 (F.under c).2
  /-- They are transversal and turn as the crossing says. -/
  sign : ∀ c, planeDet (deriv (p (F.over c).1) (F.over c).2)
      (deriv (p (F.under c).1) (F.under c).2) ≠ 0 ∧
    (F.positive c = true ↔ 0 < planeDet (deriv (p (F.over c).1) (F.over c).2)
      (deriv (p (F.under c).1) (F.under c).2))
  /-- The projection is immersed at the prohibited parameters. -/
  immersed : ∀ x, F.Prohibited η x → deriv (p x.1) x.2 ≠ 0
  /-- A prohibited parameter shares its point only with its partner. -/
  unique : ∀ x y, F.Prohibited η x → p x.1 x.2 = p y.1 y.2 → SamePoint x y ∨ F.IsPair x y

/-- A layout: a projection with heights in which the over branch is higher at every crossing and
free arcs are embedded and stacked in the order of their ranks. -/
structure IsLayout (F : Frame k) (η : ℝ) (rank : F.Arc → ℕ)
    (p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (z : Fin k → ℝ → ℝ) : Prop
    extends IsProjection F η p where
  /-- The height is smooth. -/
  contDiff_height : ∀ i, ContDiff ℝ ∞ (z i)
  /-- The height is periodic. -/
  periodic_height : ∀ i, Function.Periodic (z i) (2 * Real.pi)
  /-- The over branch is higher. -/
  over_higher : ∀ c, z (F.under c).1 (F.under c).2 < z (F.over c).1 (F.over c).2
  /-- The projection is immersed everywhere. -/
  immersed_all : ∀ i t, deriv (p i) t ≠ 0
  /-- An arc has no double point with itself. -/
  embedded : ∀ e x y, F.InArc e x → F.InArc e y → p x.1 x.2 = p y.1 y.2 → SamePoint x y
  /-- Where two free arcs meet the one of higher rank is higher. -/
  stacked : ∀ e e' x y, e ∉ F.tree → e' ∉ F.tree → F.InArc e x → F.InArc e' y →
    p x.1 x.2 = p y.1 y.2 → e ≠ e' →
      rank e < rank e' ∧ z x.1 x.2 < z y.1 y.2 ∨ rank e' < rank e ∧ z y.1 y.2 < z x.1 x.2

variable {F : Frame k} {η η' : ℝ} {p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- A larger margin prohibits more parameters. -/
theorem Frame.Prohibited.mono {x : CirclePoint k} (h : η' ≤ η) (hx : F.Prohibited η' x) :
    F.Prohibited η x := by
  refine hx.imp (fun ⟨e, he⟩ => ⟨e, he.imp ?_ ?_⟩) id
  · rintro ⟨hc, n, h1, h2⟩
    exact ⟨hc, n, h1, by linarith⟩
  · rintro ⟨hc, n, h1, h2⟩
    exact ⟨hc, n, by linarith, h2⟩

/-- The margin of a projection may be made smaller. -/
theorem IsProjection.mono (h : IsProjection F η p) (h0 : 0 < η') (hle : η' ≤ η) :
    IsProjection F η' p where
  margin := ⟨h0, fun e => lt_of_le_of_lt (by linarith) (h.margin.2 e)⟩
  contDiff := h.contDiff
  periodic := h.periodic
  meet := h.meet
  sign := h.sign
  immersed x hx := h.immersed x (hx.mono hle)
  unique x y hx := h.unique x y (hx.mono hle)

end Diagram.Layout
