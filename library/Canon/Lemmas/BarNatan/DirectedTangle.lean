/-
Directions of the strands of a tangle diagram, and those of a composite diagram.
-/
import Canon.Lemmas.BarNatan.DottedBracketOperation

/-!
# Directions of the strands of tangle diagrams

An oriented tangle diagram is a tangle diagram with directions of its strands.  Here the directions
are bits at the marked points of an unoriented diagram; so the directions of the parts of a
composite diagram, when they agree at the seams, are those of the composite.

## Main definitions

* `BarNatan.TangleDiagram.IsDirected`: bits at the marked points that direct the strands.
* `BarNatan.TangleDiagram.signCount`: the number of crossings of a sign.
* `BarNatan.TangleDiagram.orient`: the oriented diagram.
* `BarNatan.ArcDiagram.wireStart`: the directions of a composite diagram.

## Main results

* `BarNatan.ArcDiagram.isDirected_wireStart`, `BarNatan.ArcDiagram.signCount_wireStart`.
-/

namespace BarNatan

variable {N : ℕ}

namespace TangleDiagram

/-- The marked points of a tangle diagram: its ends and the darts of its crossings. -/
abbrev MarkedPoint (T : TangleDiagram N) : Type := ArcEnd (Fin T.numCrossings) (fun _ => 4) N

/-- The bits `σ` at the marked points of a tangle diagram *direct* its strands when each arc, and
each strand through a crossing, starts at one of its two ends. -/
structure IsDirected (T : TangleDiagram N) (σ : T.MarkedPoint → Bool) : Prop where
  pair (x : T.MarkedPoint) : σ (T.arcs.pair x) = !σ x
  opp (c : Fin T.numCrossings) (p : Fin 4) : σ (.inr ⟨c, p + 2⟩) = !σ (.inr ⟨c, p⟩)

/-- The number of crossings of the sign `ε` in a directed tangle diagram. -/
def signCount (T : TangleDiagram N) (σ : T.MarkedPoint → Bool) (ε : ℤ) : ℕ :=
  (Finset.univ.filter fun c : Fin T.numCrossings =>
    (if (σ (.inr ⟨c, 0⟩) == σ (.inr ⟨c, 1⟩)) != T.oddOver c then (1 : ℤ) else -1) = ε).card

/-- A directed tangle diagram, as an oriented one with ends directed as `s`.  Of the directions of a
closed curve without crossings one is chosen. -/
noncomputable def orient (T : TangleDiagram N) {σ : T.MarkedPoint → Bool} (h : T.IsDirected σ)
    {s : List Bool} (hN : N = s.length) (hs : ∀ q : Fin N, σ (.inl q) = s.get (q.cast hN)) :
    OrientedTangleDiagram s :=
  match N, T, σ, h, hN, hs with
  | _, T, σ, h, rfl, hs =>
    { T with
      start := σ
      start_pair := h.pair
      start_opp := h.opp
      start_outer := hs
      left := fun l => (Quot.out (T.sides l)).1
      left_mem := fun _ => Sym2.out_fst_mem _ }

end TangleDiagram

namespace ArcDiagram

variable {d : ℕ} {ks : Fin d → ℕ} {T : ∀ i, TangleDiagram (ks i)}

/-- Directions at the marked points of an arc diagram and of the diagrams in its holes. -/
def seamStart (δ : ArcEnd (Fin d) ks N → Bool) (σ : ∀ i, (T i).MarkedPoint → Bool) :
    SubstEnd (Fin d) ks N (fun i => Fin (T i).numCrossings) (fun _ _ => 4) → Bool :=
  Sum.elim δ fun y => σ y.1 y.2

/-- The directions of a composite diagram, from those of its parts and of the arcs between them. -/
def wireStart (δ : ArcEnd (Fin d) ks N → Bool) (σ : ∀ i, (T i).MarkedPoint → Bool) :
    ArcEnd (Fin (∑ i, (T i).numCrossings)) (fun _ => 4) N → Bool :=
  fun x => seamStart δ σ (substIncl (reindexEndSymm finSigmaFinEquiv x))

variable {D : ArcDiagram (Fin d) ks N} (hD : D.IsDrawable) {δ : ArcEnd (Fin d) ks N → Bool}
  {σ : ∀ i, (T i).MarkedPoint → Bool}

/-- Parts that are directed alike at the seams make up a directed diagram. -/
theorem isDirected_wireStart (hδ : ∀ x, δ (D.pair x) = !δ x) (hσ : ∀ i, (T i).IsDirected (σ i))
    (hs : ∀ i p, δ (.inr ⟨i, p⟩) = !σ i (.inl p)) :
    (D.wireAct hD T).IsDirected (wireStart δ σ) where
  pair x := by
    change seamStart δ σ (substIncl (reindexEndSymm finSigmaFinEquiv (reindexEnd finSigmaFinEquiv
      ((D.subst fun i => (T i).arcs).pair (reindexEndSymm finSigmaFinEquiv x))))) = _
    rw [reindexEndSymm_reindexEnd, substIncl_subst_pair]
    refine through_flip (f := seamStart δ σ) ?_ ?_ _
    · rintro (x | ⟨i, x⟩)
      exacts [hδ x, (hσ i).pair x]
    · rintro ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩) hz
      · exact absurd rfl hz
      · exact ((congrArg not (hs i p)).trans (Bool.not_not _)).symm
      · exact hs i p
      · exact absurd rfl hz
  opp c p := (hσ (finSigmaFinEquiv.symm c).1).opp (finSigmaFinEquiv.symm c).2 p

/-- The crossings of a sign in a composite diagram are those of its parts. -/
theorem signCount_wireStart (ε : ℤ) :
    (D.wireAct hD T).signCount (wireStart δ σ) ε = ∑ i, (T i).signCount (σ i) ε := by
  unfold TangleDiagram.signCount
  simp only [Finset.card_filter]
  rw [← Fintype.sum_sigma' fun i (c : Fin (T i).numCrossings) =>
    if (if (σ i (.inr ⟨c, 0⟩) == σ i (.inr ⟨c, 1⟩)) != (T i).oddOver c then (1 : ℤ) else -1) = ε
      then 1 else 0]
  exact Fintype.sum_equiv finSigmaFinEquiv.symm _ _ fun c => rfl

end ArcDiagram

end BarNatan
