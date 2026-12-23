import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Knot.Movie
import Canon.Other.Proofs.LinkHomology.BarNatan.Functoriality

/-!
# Steps of movies read on translated codes

A frame of a movie shows no regions, so a step between codes does not always fix which loop or
bigon a Reidemeister move removes: for a figure eight either lobe may go.  The two readings give
maps that differ by a flip on the affected piece of the diagram, and what decides between them is
the colour, in a checkerboard colouring, of the side on the left of each strand.

This file sets up the vocabulary for that comparison on the translated codes of
`Diagram.PD.toLinkDiagram`: left colourings, their transport along the steps of a movie, the
relations between crossings and free circles that a step induces, and steps with relabellings
before and after.

## Main definitions

* `Canon.LinkDiagram.IsLeftColouring`, `Canon.LinkDiagram.IsPieceLabelling`;
* `Canon.LinkHomology.DressedStep`, with `Compat`, `IsKobMap` and `Underlies`.
-/

noncomputable section

open CategoryTheory

namespace Canon

open LinkHomology

namespace LinkDiagram

variable (D : LinkDiagram)

/-- A colouring of the marked points that can be the colour on the left of the strands in a
checkerboard colouring: constant along edges, and the corners round a crossing alternate. -/
structure IsLeftColouring (c : MarkedPoint D.toUnorientedDiagram → Bool) : Prop where
  /-- The two ends of an edge have one colour on their left. -/
  edge : ∀ x, c (.inl (D.edge x)) = c (.inl x)
  /-- Neighbouring slots at a crossing see neighbouring corners. -/
  turn : ∀ x, c (.inl (D.turn x)) =
    !((c (.inl x) ^^ D.isOutgoing x) ^^ D.isOutgoing (D.turn x))

/-- A labelling of the marked points that is constant on every piece of the picture. -/
structure IsPieceLabelling (δ : MarkedPoint D.toUnorientedDiagram → Bool) : Prop where
  /-- The two ends of an edge have one label. -/
  edge : ∀ x, δ (.inl (D.edge x)) = δ (.inl x)
  /-- All slots at a crossing have one label. -/
  turn : ∀ x, δ (.inl (D.turn x)) = δ (.inl x)

variable {D}

/-- Opposite slots of a crossing see opposite colours on their left. -/
theorem IsLeftColouring.opposite {c : MarkedPoint D.toUnorientedDiagram → Bool}
    (h : D.IsLeftColouring c) (x : Fin D.numCrossings × Fin 4) :
    c (.inl (D.opposite x)) = !c (.inl x) := by
  have e : D.opposite x = D.turn (D.turn x) := Prod.ext rfl (add_assoc x.2 1 1).symm
  have ho : D.isOutgoing (D.turn (D.turn x)) = !D.isOutgoing x := by
    obtain ⟨y, u⟩ := x
    fin_cases u <;> cases hp : D.isPositive y <;>
      simp [isOutgoing, UnorientedDiagram.turn, hp]
  rw [e, h.turn, h.turn, ho]
  cases c (.inl x) <;> cases D.isOutgoing x <;> cases D.isOutgoing (D.turn x) <;> rfl

/-- Two left colourings differ by a labelling of the pieces. -/
theorem IsLeftColouring.isPieceLabelling {c c' : MarkedPoint D.toUnorientedDiagram → Bool}
    (h : D.IsLeftColouring c) (h' : D.IsLeftColouring c') :
    D.IsPieceLabelling fun p => c p ^^ c' p where
  edge x := by simp [h.edge, h'.edge]
  turn x := by
    simp only [h.turn, h'.turn]
    cases c (.inl x) <;> cases c' (.inl x) <;> cases D.isOutgoing x <;>
      cases D.isOutgoing (D.turn x) <;> rfl

variable (D)

/-- The slot lies on the component of the diagram through the marked point. -/
def OnComponent (p : MarkedPoint D.toUnorientedDiagram) (y : Fin D.numCrossings × Fin 4) : Prop :=
  ∃ z, p = .inl z ∧ y ∈ closureUnder D.edge D.opposite z

/-- The slot is an end of the edge through the marked point. -/
def OnEdge (p : MarkedPoint D.toUnorientedDiagram) (y : Fin D.numCrossings × Fin 4) : Prop :=
  ∃ z, p = .inl z ∧ (y = z ∨ y = D.edge z)

end LinkDiagram

namespace LinkHomology

variable {D D' : LinkDiagram}

/-- What a step induces between the crossings and free circles of two translated codes; a slot
always keeps its number at its crossing. -/
structure StepRel (D D' : LinkDiagram) where
  /-- A crossing and the crossing of the same two strands after the step. -/
  crossing : Fin D.numCrossings → Fin D'.numCrossings → Prop
  /-- A free circle and the same circle after the step. -/
  circle : Fin D.numFreeCircles → Fin D'.numFreeCircles → Prop
  /-- A free circle and the slots on whose strand it has come to lie. -/
  circleSlot : Fin D.numFreeCircles → Fin D'.numCrossings × Fin 4 → Prop
  /-- A slot and the free circles that have come off its strand. -/
  slotCircle : Fin D.numCrossings × Fin 4 → Fin D'.numFreeCircles → Prop

/-- The relations of the step read backwards. -/
def StepRel.swap (R : StepRel D D') : StepRel D' D :=
  ⟨Function.swap R.crossing, Function.swap R.circle, Function.swap R.slotCircle,
    Function.swap R.circleSlot⟩

/-- The relations of two steps, one after the other. -/
def StepRel.comp {E : LinkDiagram} (R : StepRel D D') (S : StepRel D' E) : StepRel D E where
  crossing c e := ∃ d, R.crossing c d ∧ S.crossing d e
  circle k l := ∃ j, R.circle k j ∧ S.circle j l
  circleSlot k y := (∃ j, R.circle k j ∧ S.circleSlot j y) ∨
    ∃ d, R.circleSlot k (d, y.2) ∧ S.crossing d y.1
  slotCircle x l := (∃ j, R.slotCircle x j ∧ S.circle j l) ∨
    ∃ d, R.crossing x.1 d ∧ S.slotCircle (d, x.2) l

/-- The relations of a relabelling. -/
def relabelRel (M : D.Relabelling D') : StepRel D D' :=
  ⟨fun c d => d = M.crossing c, fun k l => l = M.circle k, fun _ _ => False, fun _ _ => False⟩

namespace ReidemeisterMove

/-- The relations of a Reidemeister move in the direction in which it is read. -/
def stepRel : ReidemeisterMove D D' → StepRel D D'
  | .one M =>
    { crossing := fun c d => d = M.old c
      circle := fun k l => kinkPoint (D' := D'.toUnorientedDiagram) M.crossing M.s k = .inr l
      circleSlot := fun k y => D'.OnComponent (kinkPoint M.crossing M.s k) y
      slotCircle := fun _ _ => False }
  | .two M =>
    { crossing := fun c d => d = M.old c
      circle := fun k l => M.freeCircle k = .inr l
      circleSlot := fun k y => D'.OnComponent (M.freeCircle k) y
      slotCircle := fun _ _ => False }
  | .three M =>
    { crossing := fun c d => d = M.samePlace (Equiv.swap M.crossingA M.crossingB c)
      circle := fun k l => l = Fin.cast M.numFreeCircles_eq k
      circleSlot := fun _ _ => False
      slotCircle := fun _ _ => False }
  | .mirrorThree M =>
    { crossing := fun c d => d = M.samePlace (Equiv.swap M.crossingA M.crossingB c)
      circle := fun k l => l = Fin.cast M.numFreeCircles_eq k
      circleSlot := fun _ _ => False
      slotCircle := fun _ _ => False }

/-- Colourings on the two sides of a third move agree off the sides of the triangle. -/
def CompatThree (M : ReidemeisterThreeData D D') (c : MarkedPoint D.toUnorientedDiagram → Bool)
    (c' : MarkedPoint D'.toUnorientedDiagram → Bool) : Prop :=
  (∀ x, x ∉ (ReidemeisterMove.three M).oldSides → D.edge x ∉ (ReidemeisterMove.three M).oldSides →
    c' (M.slidPoint (.inl x)) = c (.inl x)) ∧
  ∀ k, c' (M.slidPoint (.inr k)) = c (.inr k)

/-- Colourings on the two sides of a move agree away from it. -/
def Compat : ReidemeisterMove D D' → (MarkedPoint D.toUnorientedDiagram → Bool) →
    (MarkedPoint D'.toUnorientedDiagram → Bool) → Prop
  | .one M, c, c' => ∀ p, c' (mapPoint M.old (kinkPoint M.crossing M.s) p) = c p
  | .two M, c, c' =>
    (∀ x, c' (.inl (M.old x.1, x.2)) = c (.inl x)) ∧
    ∀ k q, markedCircle q {M.crossingB} = markedCircle (M.freeCircle k) {M.crossingB} →
      (∀ y ∈ (ReidemeisterMove.two M).newSides, q ≠ .inl y ∧ q ≠ .inl (D'.edge y)) →
      c' q = c (.inr k)
  | .three M, c, c' => CompatThree M c c'
  | .mirrorThree M, c, c' => CompatThree M (c ∘ mirrorPoint D) (c' ∘ mirrorPoint D')

end ReidemeisterMove

namespace MovieStep

/-- The kind of a step as a step between codes. -/
def codeKind : MovieStep D D' → Knot.MoveKind
  | .relabel _ => .isotopy
  | .move _ | .unmove _ => .reidemeister
  | .birth _ => .birth
  | .death _ => .death
  | .saddle _ _ => .saddle

/-- The relations of a step. -/
def stepRel : MovieStep D D' → StepRel D D'
  | .relabel M => relabelRel M
  | .move m => m.stepRel
  | .unmove m => m.stepRel.swap
  | .birth _ =>
    { crossing := fun c d => d = c
      circle := fun k l => l = Fin.castSucc k
      circleSlot := fun _ _ => False
      slotCircle := fun _ _ => False }
  | .death _ =>
    { crossing := fun c d => d = c
      circle := fun k l => k = Fin.castSucc l
      circleSlot := fun _ _ => False
      slotCircle := fun _ _ => False }
  | .saddle _ b =>
    { crossing := fun c d => d = c
      circle := fun k l => b.ends.1 ≠ .inr k ∧ b.ends.2 ≠ .inr k ∧ b.point (.inr k) = .inr l
      circleSlot := fun k y => (b.ends.1 = .inr k ∨ b.ends.2 = .inr k) ∧
        ((D.saddle b).OnEdge b.newEnds.1 y ∨ (D.saddle b).OnEdge b.newEnds.2 y)
      slotCircle := fun x l => (b.newEnds.1 = .inr l ∨ b.newEnds.2 = .inr l) ∧
        (D.OnEdge b.ends.1 x ∨ D.OnEdge b.ends.2 x) }

/-- Colourings on the two sides of a step agree away from the change. -/
def Compat : MovieStep D D' → (MarkedPoint D.toUnorientedDiagram → Bool) →
    (MarkedPoint D'.toUnorientedDiagram → Bool) → Prop
  | .relabel M, c, c' => ∀ p, c' (M.point p) = c p
  | .move m, c, c' => m.Compat c c'
  | .unmove m, c, c' => m.Compat c' c
  | .birth D, c, c' => ∀ p, c' (keptPoint D p) = c p
  | .death D, c, c' => ∀ p, c (keptPoint D p) = c' p
  | .saddle _ b, c, c' =>
    (∀ p, c' (b.point p) = c p) ∧ c b.ends.1 = c b.ends.2 ∧ c' b.newEnds.1 = c' b.newEnds.2

end MovieStep

/-- A step of a movie between two codes, with a relabelling before and one after it. -/
structure DressedStep (D D' : LinkDiagram) where
  /-- The code on which the step acts. -/
  source : LinkDiagram
  /-- The code that the step produces. -/
  target : LinkDiagram
  /-- The relabelling before the step. -/
  pre : D.Relabelling source
  /-- The step. -/
  step : MovieStep source target
  /-- The relabelling after the step. -/
  post : target.Relabelling D'

namespace DressedStep

variable (μ : DressedStep D D')

/-- The relations of a dressed step. -/
def stepRel : StepRel D D' :=
  ((relabelRel μ.pre).comp μ.step.stepRel).comp (relabelRel μ.post)

/-- Colourings of the two ends agree away from the change. -/
def Compat (c : MarkedPoint D.toUnorientedDiagram → Bool)
    (c' : MarkedPoint D'.toUnorientedDiagram → Bool) : Prop :=
  ∃ c₁ c₂, (∀ p, c₁ (μ.pre.point p) = c p) ∧ μ.step.Compat c₁ c₂ ∧
    ∀ p, c' (μ.post.point p) = c₂ p

open BarNatan in
/-- A morphism of `Kob/±h(∅)` induced by the formal maps of the three steps. -/
def IsKobMap (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
    (g : (toKobUpToSign ℤ).obj ((VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD) ⟶
      (toKobUpToSign ℤ).obj ((VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD')) : Prop :=
  ∃ (h₁ : (VirtualTangleDiagram.ofLinkDiagram μ.source).IsPlanar)
    (h₂ : (VirtualTangleDiagram.ofLinkDiagram μ.target).IsPlanar) (φ : _) (χ : _) (ψ : _),
    (MovieStep.relabel μ.pre).IsFormalStepMap ℤ hD h₁ φ ∧
    μ.step.IsFormalStepMap ℤ h₁ h₂ χ ∧
    (MovieStep.relabel μ.post).IsFormalStepMap ℤ h₂ hD' ψ ∧
    g = (toKobUpToSign ℤ).map (φ ≫ χ ≫ ψ)

/-- A dressed step between translated codes has the kind and the relations of a step between
the codes. -/
def Underlies {P Q : Σ P : Diagram.PD, P.Orientation}
    (μ : DressedStep (P.1.toLinkDiagram P.2) (Q.1.toLinkDiagram Q.2))
    (s : Knot.MovieStep P Q) : Prop :=
  μ.step.codeKind = s.kind ∧
  (∀ x y, s.dart (P.1.slotDart P.2 x) (Q.1.slotDart Q.2 y) ↔
    μ.stepRel.crossing x.1 y.1 ∧ y.2 = x.2) ∧
  (∀ k l, s.loop k l ↔ μ.stepRel.circle k l) ∧
  (∀ k y, s.loopDart k (Q.1.slotDart Q.2 y) ↔ μ.stepRel.circleSlot k y) ∧
  ∀ x l, s.dartLoop (P.1.slotDart P.2 x) l ↔ μ.stepRel.slotCircle x l

end DressedStep

/-- The relabelling of a code by the identities. -/
def identityRelabelling (D : LinkDiagram) : D.Relabelling D :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩

/-- Between identity relabellings a step keeps its relations. -/
theorem DressedStep.stepRel_of_refl (step : MovieStep D D') :
    (DressedStep.mk D D' (identityRelabelling D) step (identityRelabelling D')).stepRel =
      step.stepRel := by
  simp [DressedStep.stepRel, StepRel.comp, relabelRel, identityRelabelling]

end LinkHomology

end Canon

end
