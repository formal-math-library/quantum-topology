/-
Diagrams with their places in a three-manifold and the moves between them that keep the places.
-/
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendOvals
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedPair
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotBends
import Canon.Lemmas.FloerAnalysis.Stab.StabilisationAt
import Canon.Lemmas.Manifold.SmoothIsotopyRefl

/-!
# Stages

A stage is a diagram with one basepoint together with the side of the manifold it is placed at.
The moves of stages are those of diagrams which respect the places: isotopies and handleslides
on the placed surface, relabellings followed by an ambient isotopy of the manifold, and
stabilisations in the chart of a bend.  Unlike moves of bare diagrams they carry a `Spin^c`
structure of the manifold along, so Proposition 7.2 of Ozsváth and Szabó on diagrams admissible
for one structure is a statement about them.  When the isotopies are required to move a set
along itself the moves keep that set; for a point these are the moves of based diagrams.

This is bookkeeping of the invariance of Floer homology; the notion of a move is that of
`Canon.FloerAnalysis.Moves`.

## Main definitions

* `FloerAnalysis.MOV.Stage`: a diagram with its place.
* `FloerAnalysis.MOV.Stage.IsElementaryStep`, `FloerAnalysis.MOV.Stage.IsStep`: the moves.
* `FloerAnalysis.MOV.Stage.IsCarriedKeeping L`, `FloerAnalysis.MOV.Stage.IsStepKeeping L`: the
  moves which keep the set `L`.
* `FloerAnalysis.MOV.Stage.AreJoinedBy r P A B`: moves of the kind `r` lead from `A` to `B`
  through stages with `P`; `FloerAnalysis.MOV.Stage.AreJoined P A B` is this for all the moves.

## Main results

* `FloerAnalysis.MOV.Stage.IsStep.isMove`: a step is a move of the diagrams.
* `FloerAnalysis.MOV.Stage.AreJoined.symm`, `FloerAnalysis.MOV.Stage.AreJoined.trans`.
-/

noncomputable section

open Set Function Topology Canon
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

/-- A diagram with one basepoint placed at a side of the manifold. -/
structure Stage (M : ClosedOrientedManifold 3) where
  /-- The diagram. -/
  diagram : PointedDiagram
  /-- It has one basepoint. -/
  k_eq_one : diagram.k = 1
  /-- The side of the lower circles. -/
  side : Set M.carrier
  /-- The side is open. -/
  isOpen_side : IsOpen side
  /-- The embedding of the surface. -/
  map : diagram.Surface → M.carrier
  /-- The diagram is placed at the side. -/
  placed : IsPlaced diagram ∅ side map

variable {M : ClosedOrientedManifold 3}

namespace Stage

variable (A B : Stage M)

/-- The diagram is relabelled and carried along by a diffeomorphism of the manifold which is
smoothly isotopic to the identity. -/
def IsCarried : Prop :=
  ∃ (F : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)
    (φ : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ B.diagram.Surface),
    Manifold.IsSmoothlyIsotopicRefl F ∧ A.diagram.IsPointedDiffeomorphism B.diagram φ ∧ F '' A.side = B.side ∧
      B.map ∘ φ = F ∘ A.map

/-- One family of circles slides or both move by isotopies on the placed surface, avoiding the
basepoint. -/
def IsCircleStep : Prop :=
  B.side = A.side ∧ ∃ e : A.diagram.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ B.diagram.Surface,
    B.map ∘ e = A.map ∧ e '' range A.diagram.w = range B.diagram.w ∧
      ((IsSmoothCircleIsotopy (range B.diagram.w) (fun i => e ∘ A.diagram.lower i)
          B.diagram.lower ∧
        IsSmoothCircleIsotopy (range B.diagram.w) (fun i => e ∘ A.diagram.upper i)
          B.diagram.upper) ∨
      (range (fun i => range (e ∘ A.diagram.lower i)) = range (range ∘ B.diagram.lower) ∧
        IsSmoothHandleslide (range B.diagram.w) (fun i => e ∘ A.diagram.upper i) B.diagram.upper) ∨
      (range (fun i => range (e ∘ A.diagram.upper i)) = range (range ∘ B.diagram.upper) ∧
        IsSmoothHandleslide (range B.diagram.w) (fun i => e ∘ A.diagram.lower i) B.diagram.lower))

/-- The diagram is stabilised inside the chart of a bend, which misses its circles and basepoint,
at the centre of the chart, which lies in the region of the basepoint, and off the core of the
chart, the ball of radius `71`, the surface stays in place; the new circles are the two ovals of
the bend. -/
def IsBendStep : Prop :=
  ∃ (ψ : OpenPartialHomeomorph M.carrier BirthModel.Space) (q : A.diagram.Surface)
    (f : OpenPartialHomeomorph A.diagram.Surface B.diagram.Surface),
    IsBendChart ∅ A.side B.side ψ ∧ A.map q = ψ.symm 0 ∧
    (∀ i, Disjoint ψ.source (range (A.map ∘ A.diagram.lower i))) ∧
    (∀ j, Disjoint ψ.source (range (A.map ∘ A.diagram.upper j))) ∧
    Disjoint ψ.source (range (A.map ∘ A.diagram.w)) ∧
    (∃ m, q ∈ connectedComponentIn
      (⋃ j, range (A.diagram.lower j) ∪ range (A.diagram.upper j))ᶜ (A.diagram.w m)) ∧
    A.diagram.IsStabilisationAt ∅ B.diagram ∅ q ∧
    A.diagram.IsStabilisationMap B.diagram q f ∧
    range B.diagram.w = f '' range A.diagram.w ∧
    (∀ x, (A.map x ∈ ψ.source → 71 ≤ ‖ψ (A.map x)‖) → x ∈ f.source ∧ B.map (f x) = A.map x) ∧
    ∃ a b, range (B.map ∘ B.diagram.lower a) = ψ.symm '' range (BendLevel.ovalLoop 1 1) ∧
      range (B.map ∘ B.diagram.upper b) = ψ.symm '' range (BendLevel.ovalLoop (-1) 2)

/-- One move of stages forwards. -/
def IsElementaryStep : Prop :=
  IsCarried A B ∨ IsCircleStep A B ∨ IsBendStep A B

/-- One move of stages in either direction. -/
def IsStep : Prop :=
  IsElementaryStep A B ∨ IsElementaryStep B A

/-- The diagram is relabelled and carried along by the end of a smooth family of diffeomorphisms
of the manifold from the identity, each of which carries the set `L` to itself. -/
def IsCarriedKeeping (L : Set M.carrier) (A B : Stage M) : Prop :=
  ∃ (Ψ : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)
    (φ : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ B.diagram.Surface),
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M.carrier => Ψ p.1 p.2) ∧
      (∀ x, Ψ 0 x = x) ∧ (∀ t, Ψ t '' L = L) ∧ A.diagram.IsPointedDiffeomorphism B.diagram φ ∧
      Ψ 1 '' A.side = B.side ∧ B.map ∘ φ = Ψ 1 ∘ A.map

/-- One move of stages in either direction, the carrying ones keeping the set `L`. -/
def IsStepKeeping (L : Set M.carrier) (A B : Stage M) : Prop :=
  (IsCarriedKeeping L A B ∨ IsCircleStep A B ∨ IsBendStep A B) ∨
    (IsCarriedKeeping L B A ∨ IsCircleStep B A ∨ IsBendStep B A)

/-- Moves of the kind `r` lead from `A` to `B`, every stage on the way, both ends included, having
the property `P`. -/
def AreJoinedBy (r : Stage M → Stage M → Prop) (P : Stage M → Prop) (A B : Stage M) : Prop :=
  P A ∧ Relation.ReflTransGen (fun X Y => r X Y ∧ P Y) A B

/-- Moves of stages lead from `A` to `B`, every stage on the way, both ends included, having the
property `P`. -/
def AreJoined (P : Stage M → Prop) (A B : Stage M) : Prop :=
  AreJoinedBy IsStep P A B

variable {A B} {C : Stage M} {P : Stage M → Prop} {L : Set M.carrier}
  {r : Stage M → Stage M → Prop}

/-- Forward moves are moves of the diagrams. -/
theorem IsElementaryStep.isMove (h : IsElementaryStep A B) :
    A.diagram.IsMove ∅ B.diagram ∅ := by
  rcases h with ⟨F, φ, -, hφ, -, -⟩ | ⟨-, e, -, hw, hc⟩ | ⟨ψ, q, f, -, -, -, -, -, -, hs, -⟩
  · exact .inl ⟨φ, hφ, image_empty _⟩
  · rcases hc with ⟨hl, hu⟩ | hc | hc
    · exact .inr (.inl ⟨e, hw, image_empty _, by simpa using hl, by simpa using hu⟩)
    · exact .inr (.inr (.inl ⟨e, hw, image_empty _, .inl (by simpa using hc)⟩))
    · exact .inr (.inr (.inl ⟨e, hw, image_empty _, .inr (by simpa using hc)⟩))
  · exact .inr (.inr (.inr (.inl ((PointedDiagram.isStabilisation_iff _ _ _ _).2 ⟨q, hs⟩))))

/-- A step is a move of the diagrams. -/
theorem IsStep.isMove (h : IsStep A B) : A.diagram.IsMove ∅ B.diagram ∅ :=
  h.elim IsElementaryStep.isMove fun h => isMove_symm h.isMove

/-- A step can be run backwards. -/
theorem IsStep.symm (h : IsStep A B) : IsStep B A :=
  Or.symm h

/-- Carrying along keeping a set is carrying along. -/
theorem IsCarriedKeeping.isCarried (h : IsCarriedKeeping L A B) : IsCarried A B :=
  let ⟨Ψ, φ, hΨ, h0, _, hφ, hs, he⟩ := h
  ⟨Ψ 1, φ, .of_family hΨ h0 fun _ => rfl, hφ, hs, he⟩

/-- A step keeping a set is a step. -/
theorem IsStepKeeping.isStep (h : IsStepKeeping L A B) : IsStep A B :=
  h.imp (fun h => h.imp_left IsCarriedKeeping.isCarried)
    fun h => h.imp_left IsCarriedKeeping.isCarried

/-- A step keeping a set can be run backwards. -/
theorem IsStepKeeping.symm (h : IsStepKeeping L A B) : IsStepKeeping L B A :=
  Or.symm h

/-- One move between stages with the property joins them. -/
theorem AreJoinedBy.of_step (h : r A B) (hA : P A) (hB : P B) : AreJoinedBy r P A B :=
  ⟨hA, .single ⟨h, hB⟩⟩

/-- A stage with the property is joined to itself. -/
theorem AreJoinedBy.refl (hA : P A) : AreJoinedBy r P A A :=
  ⟨hA, .refl⟩

/-- Being joined is transitive. -/
theorem AreJoinedBy.trans (h : AreJoinedBy r P A B) (h' : AreJoinedBy r P B C) :
    AreJoinedBy r P A C :=
  ⟨h.1, h.2.trans h'.2⟩

/-- Being joined is symmetric, when the moves can be run backwards. -/
theorem AreJoinedBy.symm (hr : ∀ X Y, r X Y → r Y X) (h : AreJoinedBy r P A B) :
    AreJoinedBy r P B A := by
  obtain ⟨hA, hc⟩ := h
  suffices key : P B ∧ AreJoinedBy r P B A from key.2
  induction hc with
  | refl => exact ⟨hA, .refl hA⟩
  | tail _ hs ih => exact ⟨hs.2, (AreJoinedBy.of_step (hr _ _ hs.1) hs.2 ih.1).trans ih.2⟩

/-- More moves and a weaker property allow more sequences. -/
theorem AreJoinedBy.mono {r' : Stage M → Stage M → Prop} {Q : Stage M → Prop}
    (hr : ∀ X Y, r X Y → r' X Y) (hPQ : ∀ X, P X → Q X) (h : AreJoinedBy r P A B) :
    AreJoinedBy r' Q A B :=
  ⟨hPQ _ h.1, Relation.ReflTransGen.mono (fun _ _ hs => ⟨hr _ _ hs.1, hPQ _ hs.2⟩) _ _ h.2⟩

/-- Stages joined keeping a set are joined. -/
theorem AreJoinedBy.areJoined (h : AreJoinedBy (IsStepKeeping L) P A B) :
    AreJoined P A B :=
  h.mono (fun _ _ hs => hs.isStep) fun _ hX => hX

/-- One step between stages with the property joins them. -/
theorem AreJoined.of_step (h : IsStep A B) (hA : P A) (hB : P B) : AreJoined P A B :=
  AreJoinedBy.of_step h hA hB

/-- A stage with the property is joined to itself. -/
theorem AreJoined.refl (hA : P A) : AreJoined P A A :=
  AreJoinedBy.refl hA

/-- Being joined is transitive. -/
theorem AreJoined.trans (h : AreJoined P A B) (h' : AreJoined P B C) : AreJoined P A C :=
  AreJoinedBy.trans h h'

/-- Being joined is symmetric. -/
theorem AreJoined.symm (h : AreJoined P A B) : AreJoined P B A :=
  AreJoinedBy.symm (fun _ _ => IsStep.symm) h

/-- A weaker property allows more sequences. -/
theorem AreJoined.mono {Q : Stage M → Prop} (hPQ : ∀ X, P X → Q X) (h : AreJoined P A B) :
    AreJoined Q A B :=
  AreJoinedBy.mono (fun _ _ hs => hs) hPQ h

/-- Stages joined through admissible diagrams give diagrams joined by admissible moves. -/
theorem AreJoined.areJoinedByAdmissibleMoves
    (h : AreJoined (fun X => X.diagram.IsAdmissible) A B) :
    A.diagram.AreJoinedByAdmissibleMoves ∅ B.diagram ∅ :=
  ⟨h.1, Relation.ReflTransGen.lift
    (p := fun X Y : Σ E : PointedDiagram, Set E.Surface =>
      PointedDiagram.IsMove X.1 X.2 Y.1 Y.2 ∧ Y.1.IsAdmissible)
    (fun X : Stage M => (⟨X.diagram, ∅⟩ : Σ E : PointedDiagram, Set E.Surface))
    (fun _ _ hs => ⟨hs.1.isMove, hs.2⟩) _ _ h.2⟩

end Stage

end FloerAnalysis.MOV

end
