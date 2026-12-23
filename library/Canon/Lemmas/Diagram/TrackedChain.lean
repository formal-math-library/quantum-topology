/-
Chains of Reidemeister moves between oriented codes whose components carry labels.
-/
import Canon.Diagram.Component
import Canon.Lemmas.Diagram.FlipTriangle
import Canon.Lemmas.Diagram.PlanarChain

/-!
# Chains of Reidemeister moves that keep track of the components

A chain of relabellings and Reidemeister moves between two codes (`Diagram.PD.PlanarChain`) does
not say which component of the first code becomes which component of the second.  Here every
component of a code carries a label, different components carrying different labels, and a step
of a chain is asked to carry the labels along: the relabelling of the crossings that witnesses a
move carries the label of every dart, as it carries its direction.  Components without crossings
have no darts; for them a step only asks that the two codes use the same set of labels, which
determines how they correspond.

* `Diagram.PD.LabelledCode`: an oriented code with an injective labelling of its components.
* `Diagram.PD.IsoTracking`, `Diagram.PD.IsTrackedMove`: a relabelling, or an oriented
  Reidemeister move, whose witness carries directions and labels.
* `Diagram.PD.IsTrackedStep`, `Diagram.PD.TrackedChain`: steps between planar labelled codes, and
  the relation that they generate; a tracked move is an oriented move of the same form
  (`Diagram.PD.IsTrackedMove.isOrientedMove`).
-/

namespace Diagram

namespace PD

/-- An oriented code together with a label on each of its components, different components
carrying different labels. -/
structure LabelledCode (ι : Type*) where
  /-- The code. -/
  code : PD
  /-- The directions of its strands. -/
  orient : code.Orientation
  /-- The label of each component. -/
  label : code.Component → ι
  /-- Different components carry different labels. -/
  label_injective : Function.Injective label

namespace LabelledCode

variable {ι : Type*}

/-- The label of the component through a dart. -/
def dartLabel (X : LabelledCode ι) (d : X.code.Dart) : ι :=
  X.label (X.code.componentOf d)

/-- The direction and the label at a dart. -/
def track (X : LabelledCode ι) (d : X.code.Dart) : Bool × ι :=
  (X.orient.out d, X.dartLabel d)

/-- The oriented code of a labelled code. -/
def toOriented (X : LabelledCode ι) : Σ D : PD, D.Orientation :=
  ⟨X.code, X.orient⟩

end LabelledCode

variable {ι α : Type*}

/-- The diagram `D`, with the values `t` on its darts, is the diagram `D'`, with the values `t'`,
with the crossings of the list `cs` erased: the relabelling which matches the crossings of `D`
with the remaining crossings of `D'` carries values to values.  For directions this is
`Diagram.PD.ErasesCarrying`. -/
def ErasesCarryingTo (D' : PD) (cs : List D'.Crossing) (D : PD) (t' : D'.Dart → α)
    (t : D.Dart → α) : Prop :=
  ∃ (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4),
    D'.ErasesVia cs D f r ∧ ∀ x i, t' (f x, i + r x) = t (x, i)

/-- The diagrams `D` and `D'`, with values `t` and `t'` on their darts, differ by a relabelling
which carries arcs to arcs, over strands to over strands and values to values.  For directions
this is `Diagram.PD.IsoCarrying`. -/
def IsoCarryingTo (D D' : PD) (t : D.Dart → α) (t' : D'.Dart → α) : Prop :=
  D.loops = D'.loops ∧ ∃ (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4),
    (∀ c i, D'.edge (e c, i + r c) =
      (e (D.edge (c, i)).1, (D.edge (c, i)).2 + r (D.edge (c, i)).1)) ∧
    (∀ c i, D'.isOver (e c, i + r c) = D.isOver (c, i)) ∧
    ∀ c i, t' (e c, i + r c) = t (c, i)

/-- The labelled codes `X` and `Y` differ by a relabelling of the crossings and of their darts
that carries the directions and the labels of the darts. -/
def IsoTracking (X Y : LabelledCode ι) : Prop :=
  IsoCarryingTo X.code Y.code X.track Y.track

/-- The labelled code `Y` is obtained from the labelled code `X` by a Reidemeister move of a
given oriented form, as in `Diagram.PD.IsOrientedMove`, and the relabelling that witnesses the
move carries the labels of the darts as well as their directions. -/
def IsTrackedMove : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool →
    LabelledCode ι → LabelledCode ι → Prop
  | .inl (ccw, firstOver), X, Y =>
    ∃ d : Y.code.Dart, Y.code.edge d = Y.code.rot d ∧ Y.orient.out d = ccw ∧
      Y.code.isOver (if Y.orient.out d then d else Y.code.rot d) = firstOver ∧
      ErasesCarryingTo Y.code [d.1] X.code Y.track X.track
  | .inr (.inl (parallel, firstPositive)), X, Y =>
    ∃ a b : Y.code.Dart, a.1 ≠ b.1 ∧ Y.code.edge (Y.code.rot a) = b ∧
      Y.code.edge (Y.code.rot b) = a ∧ Y.code.isOver a = true ∧ Y.code.isOver b = false ∧
      (parallel = true ↔ Y.orient.out a ≠ Y.orient.out b) ∧
      (firstPositive = true ↔
        Y.code.sign Y.orient (if Y.orient.out a then a.1 else b.1) = 1) ∧
      ErasesCarryingTo Y.code [a.1, b.1] X.code Y.track X.track
  | .inr (.inr (tm, tb, mb)), X, Y =>
    ∃ a b c : X.code.Dart, a.1 ≠ b.1 ∧ b.1 ≠ c.1 ∧ a.1 ≠ c.1 ∧
      X.code.edge (X.code.rot a) = b ∧ X.code.edge (X.code.rot b) = c ∧
      X.code.edge (X.code.rot c) = a ∧ X.code.isOver a = true ∧ X.code.isOver c = false ∧
      (tm = true ↔ X.code.sign X.orient (if X.code.isOver b then a.1 else c.1) = 1) ∧
      (tb = true ↔ X.code.sign X.orient (if X.code.isOver b then c.1 else a.1) = 1) ∧
      (mb = true ↔ X.code.sign X.orient b.1 = 1) ∧
      IsoCarryingTo (X.code.flipTriangle a b c) Y.code X.track Y.track

/-- The labelled codes `X` and `Y` are both planar, use the same labels, and differ by a
relabelling or by an oriented Reidemeister move, in either direction, whose witness carries the
directions and the labels of the darts. -/
def IsTrackedStep (X Y : LabelledCode ι) : Prop :=
  X.code.IsPlanar ∧ Y.code.IsPlanar ∧ Set.range X.label = Set.range Y.label ∧
    (IsoTracking X Y ∨ ∃ τ, IsTrackedMove τ X Y ∨ IsTrackedMove τ Y X)

/-- The labelled code `X` can be transformed into the labelled code `Y` by a finite sequence of
relabellings and oriented Reidemeister moves through planar codes, all of which carry the
directions and the labels of the components. -/
def TrackedChain (X Y : LabelledCode ι) : Prop :=
  Relation.ReflTransGen IsTrackedStep X Y

variable {X Y Z : LabelledCode ι}

/-- A relabelling that carries directions and labels carries directions. -/
theorem IsoCarryingTo.isoCarrying {D D' : PD} {t : D.Dart → Bool × ι} {t' : D'.Dart → Bool × ι}
    (h : IsoCarryingTo D D' t t') :
    IsoCarrying D D' (fun d => (t d).1) (fun d => (t' d).1) := by
  obtain ⟨hl, e, r, h1, h2, h3⟩ := h
  exact ⟨hl, e, r, h1, h2, fun c i => congrArg Prod.fst (h3 c i)⟩

/-- An erasure that carries directions and labels carries directions. -/
theorem ErasesCarryingTo.erasesCarrying {D D' : PD} {cs : List D'.Crossing}
    {t : D.Dart → Bool × ι} {t' : D'.Dart → Bool × ι} (h : ErasesCarryingTo D' cs D t' t) :
    ErasesCarrying D' cs D (fun d => (t' d).1) (fun d => (t d).1) := by
  obtain ⟨f, r, h1, h2⟩ := h
  exact ⟨f, r, h1, fun x i => congrArg Prod.fst (h2 x i)⟩

/-- A tracked move is an oriented Reidemeister move of the same form. -/
theorem IsTrackedMove.isOrientedMove {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    (h : IsTrackedMove τ X Y) : IsOrientedMove τ X.toOriented Y.toOriented := by
  rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
  · obtain ⟨d, h1, h2, h3, h4⟩ := h
    exact ⟨d, h1, h2, h3, h4.erasesCarrying⟩
  · obtain ⟨a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact ⟨⟨a, b, h1, h2, h3, h4, h5, h6, h7, h8.erasesCarrying⟩, sameGenus _ _⟩
  · obtain ⟨a, b, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
    exact flipsOrientedTriangle_iff.2
      ⟨a, b, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12.isoCarrying⟩

/-- Every labelled code is joined to itself by the empty chain. -/
theorem TrackedChain.refl (X : LabelledCode ι) : TrackedChain X X :=
  Relation.ReflTransGen.refl

/-- Tracked chains can be composed. -/
theorem TrackedChain.trans (h : TrackedChain X Y) (h' : TrackedChain Y Z) : TrackedChain X Z :=
  Relation.ReflTransGen.trans h h'

/-- A relabelling that carries values can be undone. -/
theorem IsoCarryingTo.symm {D D' : PD} {t : D.Dart → α} {t' : D'.Dart → α}
    (h : IsoCarryingTo D D' t t') : IsoCarryingTo D' D t' t := by
  obtain ⟨hl, e, r, h1, h2, h3⟩ := h
  have hvia : D.IsIsoVia D' e r := ⟨hl, h1, h2⟩
  obtain ⟨hl', h1', h2'⟩ := hvia.symm
  refine ⟨hl', e.symm, fun c' => -r (e.symm c'), h1', h2', fun c' i => ?_⟩
  have h4 := h3 (e.symm c') (i + -r (e.symm c'))
  rw [Equiv.apply_symm_apply, neg_add_cancel_right] at h4
  exact h4.symm

/-- A relabelling of labelled codes can be undone. -/
theorem IsoTracking.symm (h : IsoTracking X Y) : IsoTracking Y X :=
  IsoCarryingTo.symm h

/-- A tracked step can be undone. -/
theorem IsTrackedStep.symm (h : IsTrackedStep X Y) : IsTrackedStep Y X := by
  obtain ⟨hX, hY, hr, hiso | ⟨τ, hm | hm⟩⟩ := h
  · exact ⟨hY, hX, hr.symm, Or.inl hiso.symm⟩
  · exact ⟨hY, hX, hr.symm, Or.inr ⟨τ, Or.inr hm⟩⟩
  · exact ⟨hY, hX, hr.symm, Or.inr ⟨τ, Or.inl hm⟩⟩

/-- A tracked chain can be read backwards. -/
theorem TrackedChain.symm (h : TrackedChain X Y) : TrackedChain Y X := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

/-- A tracked step is a tracked chain. -/
theorem IsTrackedStep.trackedChain (h : IsTrackedStep X Y) : TrackedChain X Y :=
  Relation.ReflTransGen.single h

/-- A tracked chain that starts at a planar code ends at a planar code. -/
theorem TrackedChain.isPlanar (h : TrackedChain X Y) (hX : X.code.IsPlanar) :
    Y.code.IsPlanar := by
  induction h with
  | refl => exact hX
  | tail _ hstep _ => exact hstep.2.1

/-- A tracked chain that ends at a planar code starts at a planar code. -/
theorem TrackedChain.isPlanar_left (h : TrackedChain X Y) (hY : Y.code.IsPlanar) :
    X.code.IsPlanar := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hY
  | head hstep _ _ => exact hstep.1

end PD

end Diagram
