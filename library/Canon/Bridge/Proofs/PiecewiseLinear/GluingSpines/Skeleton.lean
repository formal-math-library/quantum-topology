/-
The singular graph of a spine with its wings, and gluings read from it.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineGraphs
import Canon.Lemmas.Topology.TetrahedralGluing.EndPair

/-!
# Gluings read from spines

A wing is a singular edge with one of its three triangles.  Wings follow each other along a triple
line when they lie on one arc of the link between them.  A gluing is read from a triangulated
spine when its tetrahedra are the nodes, the four triple lines at a node are the faces, and
following a wing from one end of a triple line to the other gives the partner face and, the wing
between the faces `a` and `b` standing for the edge of the face `a` opposite `b`, the vertex map.

## Main definitions

* `Canon.GluingSpines.nodes`, `IsWing`, `WingStep`, `WingLinked`: the graph and its wings.
* `Canon.GluingSpines.IsReading`: a gluing read from a spine.
-/

noncomputable section

open Set Geometry

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {L : SimplicialComplex ℝ E}

/-- The vertices with four triple lines. -/
def nodes (hL : L.faces.Finite) : Set E :=
  {q | {q} ∈ L.faces ∧ (branchVertices (linkEdges hL q)).card = 4}

/-- A singular edge and one of its triangles. -/
def IsWing (hL : L.faces.Finite) (p : Finset E × Finset E) : Prop :=
  p.1 ∈ L.faces ∧ p.1.card = 2 ∧ (trianglesAt hL p.1).card = 3 ∧ p.2 ∈ trianglesAt hL p.1

/-- Two wings at an inner point of a triple line on one arc of its link. -/
def WingStep (hL : L.faces.Finite) (p p' : Finset E × Finset E) : Prop :=
  IsWing hL p ∧ IsWing hL p' ∧ p.1 ≠ p'.1 ∧ ∃ w ∈ p.1, w ∈ p'.1 ∧
    (branchVertices (linkEdges hL w)).card = 2 ∧
    ArcLinked (linkEdges hL w) (p.2.erase w) (p'.2.erase w)

/-- Wings that follow each other along a triple line. -/
abbrev WingLinked (hL : L.faces.Finite) (p p' : Finset E × Finset E) : Prop :=
  Relation.ReflTransGen (WingStep hL) p p'

/-- The wing on the triple line towards the face `a` that leads to the face `b`. -/
def IsWingAt {σ : Type} (hL : L.faces.Finite) (η : σ → E) (germ : σ → Fin 4 → E) (t : σ)
    (a b : Fin 4) (τ : Finset E) : Prop :=
  τ ∈ trianglesAt hL {η t, germ t a} ∧
    arcEnds (linkEdges hL (η t)) (τ.erase (η t)) = {germ t a, germ t b}

/-- The gluing is read from the spine with tetrahedra at the nodes `η` and faces towards the
branch vertices `germ`. -/
structure IsReading {σ : Type} (hL : L.faces.Finite) (g : TetrahedralGluing σ) (η : σ → E)
    (germ : σ → Fin 4 → E) : Prop where
  /-- The tetrahedra are the nodes. -/
  node_bijOn : BijOn η univ (nodes hL)
  /-- The faces are the branch vertices. -/
  germ_bijOn : ∀ t, BijOn (germ t) univ (branchVertices (linkEdges hL (η t)) : Set E)
  /-- Wings are carried by the partner and the vertex map. -/
  wing : ∀ (t : σ) (a b : Fin 4), a ≠ b → ∀ τ, IsWingAt hL η germ t a b τ →
    ∃ τ', IsWingAt hL η germ (g.partner (t, a)).1 (g.partner (t, a)).2 (g.vertexMap (t, a) b) τ' ∧
      WingLinked hL ({η t, germ t a}, τ)
        ({η (g.partner (t, a)).1, germ (g.partner (t, a)).1 (g.partner (t, a)).2}, τ')

/-- Steps run both ways. -/
theorem WingStep.symm {hL : L.faces.Finite} {p p' : Finset E × Finset E} (h : WingStep hL p p') :
    WingStep hL p' p := by
  obtain ⟨h₁, h₂, hne, w, hw, hw', h2, harc⟩ := h
  exact ⟨h₂, h₁, hne.symm, w, hw', hw, h2, harc.symm⟩

/-- Linked wings are linked both ways. -/
theorem WingLinked.symm {hL : L.faces.Finite} {p p' : Finset E × Finset E}
    (h : WingLinked hL p p') : WingLinked hL p' p := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head h.symm

end Canon.GluingSpines
