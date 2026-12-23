import Canon.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.LegReach
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Pi

/-!
# Gluing legs of a Jacobi diagram

Two legs of a uni-trivalent graph are glued by removing the two univalent vertices and joining the
two edges that ended there into one edge. Gluing several pairs of legs at once, along a matching
`m` of the legs, joins whole chains of edges: an edge may run from a leg to a leg, so the new
edge through a glued leg continues until it reaches a half-edge that is not a glued leg.

All definitions here are plain functions and decidable conditions, so that small cases can be
evaluated. That gluing along an involution always gives a graph is proved in
`Canon.Lemmas.Jacobi.GlueMap`.

## Main definitions

* `Jacobi.Diagram.legMap m`: the map of half-edges that moves the legs by `m`.
* `Jacobi.Diagram.chase D m n y`: follow a chain of glued edges from `y`, for at most `n` steps.
* `Jacobi.Diagram.glueEnd D m x`: the far end of the chain of edges that starts at `x`.
* `Jacobi.Diagram.GlueValid D m`: the far ends pair up the half-edges that are not glued legs.
* `Jacobi.Diagram.GlueProper D m`: no closed circle without vertices arises in the gluing.
* `Jacobi.Diagram.glue D m h`: the diagram obtained from `D` by gluing its legs along `m`; its
  legs are the legs of `D` that `m` fixes.
* `Jacobi.Diagram.matching φ`: the matching that glues each leg `l` of a first family to the leg
  `φ l` of a second one.
-/

namespace Jacobi

namespace Diagram

variable {V L M : Type*}

/-- The map of the half-edges of a graph induced by a map `m` of its legs: the half-edges at the
trivalent vertices stay in place, and the leg `l` goes to the leg `m l`. -/
def legMap (m : L → L) : HalfEdge V L → HalfEdge V L :=
  Sum.map id m

variable [DecidableEq V] [DecidableEq L]

/-- Follow a chain of edges of `D` through the legs glued by `m`, for at most `n` steps: a
half-edge `y` that `m` does not move is the end of the chain; from a leg `y` that `m` moves, the
chain crosses to the matched leg and follows the edge of `D` that starts there. -/
def chase (D : Diagram V L) (m : L → L) : ℕ → HalfEdge V L → HalfEdge V L
  | 0, y => y
  | .succ n, y => if legMap m y = y then y else chase D m n (D.pair (legMap m y))

variable [Fintype L]

/-- The far end of the chain of edges of `D` that starts at the half-edge `x` and runs through
the legs glued by `m`. A chain crosses each glued leg at most once, so as many steps as there are
legs suffice. -/
def glueEnd (D : Diagram V L) (m : L → L) (x : HalfEdge V L) : HalfEdge V L :=
  D.chase m (Fintype.card L) (D.pair x)

/-- The chains of edges through the legs glued by `m` pair up the half-edges that `m` does not
move: the far end of the chain from such a half-edge `x` is again not moved by `m`, it is not
`x`, and the chain from it leads back to `x`. This always holds when `m` is an involution. -/
def GlueValid (D : Diagram V L) (m : L → L) : Prop :=
  ∀ x : HalfEdge V L, legMap m x = x →
    legMap m (D.glueEnd m x) = D.glueEnd m x ∧ D.glueEnd m (D.glueEnd m x) = x ∧
      D.glueEnd m x ≠ x

/-- No closed circle arises when the legs of `D` are glued along `m`: the chain of edges from
any leg reaches, in at most as many steps as there are legs, a half-edge that `m` does not
move. -/
def GlueProper (D : Diagram V L) (m : L → L) : Prop :=
  ∀ l : L, legMap m (D.chase m (Fintype.card L) (Sum.inr l))
    = D.chase m (Fintype.card L) (Sum.inr l)

/-- Whether the chains of glued edges pair up the half-edges that are not glued legs can be
decided by following the chain from each of them. -/
instance GlueValid.instDecidable [Fintype V] (D : Diagram V L) (m : L → L) :
    Decidable (D.GlueValid m) :=
  inferInstanceAs (Decidable (∀ x : HalfEdge V L, legMap m x = x →
    legMap m (D.glueEnd m x) = D.glueEnd m x ∧ D.glueEnd m (D.glueEnd m x) = x ∧
      D.glueEnd m x ≠ x))

/-- Whether no closed circle arises can be decided by following the chain from each leg. -/
instance GlueProper.instDecidable (D : Diagram V L) (m : L → L) : Decidable (D.GlueProper m) :=
  inferInstanceAs (Decidable (∀ l : L, legMap m (D.chase m (Fintype.card L) (Sum.inr l))
    = D.chase m (Fintype.card L) (Sum.inr l)))

/-- The half-edges of the glued graph, that is the half-edges at the trivalent vertices and the
legs that `m` fixes, as half-edges of the original graph. -/
def glueIncl (m : L → L) : HalfEdge V {l : L // m l = l} → HalfEdge V L :=
  Sum.map id Subtype.val

/-- A half-edge of the original graph that `legMap m` fixes, as a half-edge of the glued
graph. -/
def glueRestrict (m : L → L) (x : HalfEdge V L) (hx : legMap m x = x) :
    HalfEdge V {l : L // m l = l} :=
  match x, hx with
  | Sum.inl a, _ => Sum.inl a
  | Sum.inr l, h => Sum.inr ⟨l, Sum.inr_injective h⟩

omit [DecidableEq V] [DecidableEq L] [Fintype L] in
/-- A half-edge of the glued graph is not moved by the map of the legs. -/
theorem legMap_glueIncl (m : L → L) (x : HalfEdge V {l : L // m l = l}) :
    legMap m (glueIncl m x) = glueIncl m x := by
  rcases x with a | l
  · rfl
  · exact congrArg Sum.inr l.2

omit [DecidableEq V] [DecidableEq L] [Fintype L] in
/-- A half-edge that the map of the legs fixes is the same half-edge when it is read in the
glued graph and then again in the original graph. -/
theorem glueIncl_glueRestrict (m : L → L) (y : HalfEdge V L) (hy : legMap m y = y) :
    glueIncl m (glueRestrict m y hy) = y := by
  rcases y with a | l <;> rfl

omit [DecidableEq V] [DecidableEq L] [Fintype L] in
/-- Distinct half-edges of the glued graph are distinct half-edges of the original graph. -/
theorem glueIncl_injective (m : L → L) : Function.Injective (glueIncl (V := V) m) :=
  Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩

/-- The pairing of the glued graph: the half-edge `x` goes to the far end of its chain. -/
def gluePair (D : Diagram V L) (m : L → L) (h : D.GlueValid m)
    (x : HalfEdge V {l : L // m l = l}) : HalfEdge V {l : L // m l = l} :=
  glueRestrict m (D.glueEnd m (glueIncl m x)) (h (glueIncl m x) (legMap_glueIncl m x)).1

/-- The far end of the chain from the far end of a chain is its start. -/
theorem gluePair_gluePair (D : Diagram V L) (m : L → L) (h : D.GlueValid m)
    (x : HalfEdge V {l : L // m l = l}) : D.gluePair m h (D.gluePair m h x) = x := by
  apply glueIncl_injective m
  rw [gluePair, glueIncl_glueRestrict, gluePair, glueIncl_glueRestrict]
  exact (h _ (legMap_glueIncl m x)).2.1

/-- The far end of a chain is not its start. -/
theorem gluePair_ne (D : Diagram V L) (m : L → L) (h : D.GlueValid m)
    (x : HalfEdge V {l : L // m l = l}) : D.gluePair m h x ≠ x := by
  intro hxx
  apply (h _ (legMap_glueIncl m x)).2.2
  have := congrArg (glueIncl m) hxx
  rwa [gluePair, glueIncl_glueRestrict] at this

/-- The diagram obtained from `D` by gluing its legs along a matching `m`: a leg `l` with
`m l ≠ l` is glued to the leg `m l`, and the legs that `m` fixes are the legs of the new diagram.
The trivalent vertices and the cyclic orders at them are unchanged. The edge of the new diagram
at a half-edge `x` ends at the first half-edge, other than a glued leg, that one reaches from `x`
by following alternately an edge of `D` and the matching. A closed chain of glued edges that
contains no trivalent vertex leaves no trace in the new diagram. -/
def glue (D : Diagram V L) (m : L → L) (h : D.GlueValid m) : Diagram V {l : L // m l = l} where
  pair := Function.Involutive.toPerm (D.gluePair m h) (D.gluePair_gluePair m h)
  pair_pair := D.gluePair_gluePair m h
  pair_ne := D.gluePair_ne m h
  finite_vertices := D.finite_vertices

omit [DecidableEq V] in
/-- The matching of the legs `L ⊕ M` of two graphs along an injection `φ : L ↪ M`: the leg `l`
of the first graph and the leg `φ l` of the second are exchanged, and the legs of the second
graph outside the image of `φ` stay in place. -/
def matching [DecidableEq M] (φ : L ↪ M) : L ⊕ M → L ⊕ M
  | Sum.inl l => Sum.inr (φ l)
  | Sum.inr y => if h : ∃ l, φ l = y then Sum.inl (φ.invOfMemRange ⟨y, h⟩) else Sum.inr y

end Diagram

namespace TangleDiagram

variable {S : Type}

/-- The legs of the open diagram `C` can be glued to the legs `φ l` of the diagram `D` so as to
give a diagram again: the chains of edges through the glued legs pair up the remaining
half-edges, which always holds; no closed circle without vertices arises; and every trivalent
vertex of the result is joined to one of the remaining legs, so that each connected component of
the result has a leg. -/
def GlueAdmissible (C : TangleDiagram Unit) (D : TangleDiagram S) (φ : C.L ↪ D.L) : Prop :=
  ∃ h : (C.graph.sum D.graph).GlueValid (Diagram.matching φ),
    (C.graph.sum D.graph).GlueProper (Diagram.matching φ) ∧
      ∀ v : C.V ⊕ D.V, ∃ l : {x : C.L ⊕ D.L // Diagram.matching φ x = x},
        ((C.graph.sum D.graph).glue (Diagram.matching φ) h).Linked (Sum.inl v) (Sum.inr l)

/-- The diagram obtained by gluing every leg `l` of the open diagram `C` to the leg `φ l` of the
diagram `D`. Its trivalent vertices are those of `C` and those of `D`, with their cyclic orders;
its legs are the legs of `D` that are not glued, at their sites and in their order. -/
def glueInto (C : TangleDiagram Unit) (D : TangleDiagram S) (φ : C.L ↪ D.L)
    (h : C.GlueAdmissible D φ) : TangleDiagram S where
  V := C.V ⊕ D.V
  L := {x : C.L ⊕ D.L // Diagram.matching φ x = x}
  graph := (C.graph.sum D.graph).glue (Diagram.matching φ) h.fst
  legs := fun s => (D.legs s).filterMap fun l =>
    if hl : Diagram.matching φ (Sum.inr l) = Sum.inr l then some ⟨Sum.inr l, hl⟩ else none
  legs_nodup := fun s => by
    refine (D.legs_nodup s).filterMap ?_
    intro a a' b hb hb'
    by_cases ha : Diagram.matching φ (Sum.inr a) = Sum.inr a <;>
      by_cases ha' : Diagram.matching φ (Sum.inr a') = Sum.inr a' <;> simp_all
    · rw [← hb'] at hb
      exact Sum.inr_injective (congrArg Subtype.val hb)
  legs_disjoint := fun s t hst => by
    intro a ha hb
    obtain ⟨x, hx, hxa⟩ := List.mem_filterMap.mp ha
    obtain ⟨y, hy, hya⟩ := List.mem_filterMap.mp hb
    by_cases h1 : Diagram.matching φ (Sum.inr x) = Sum.inr x <;>
      by_cases h2 : Diagram.matching φ (Sum.inr y) = Sum.inr y <;> simp_all
    · rw [← hya] at hxa
      have hxy : x = y := Sum.inr_injective (congrArg Subtype.val hxa)
      subst hxy
      exact D.legs_disjoint s t hst hx hy
  legs_cover := fun l => by
    obtain ⟨x, hx⟩ := l
    rcases x with c | d
    · exact absurd hx (by simp [Diagram.matching])
    · obtain ⟨s, hs⟩ := D.legs_cover d
      exact ⟨s, List.mem_filterMap.mpr ⟨d, hs, by simp [hx]⟩⟩
  linked_leg := h.snd.2

open Classical in
/-- The sum of all ways of gluing the open diagram `C` into the diagram `D` at the site `s` of
`D`, which is meant to be a free colour: the sum, over all ways of gluing all the legs of `C` to
distinct legs of `D` placed at `s`, of the classes of the diagrams so obtained, where only those
gluings count that give a diagram with a leg on each connected component. A way of gluing is an
injective map `φ` from the legs of `C` to the legs of `D`. This is the value, on the classes of
`C` and `D`, of the diagrammatic differential operator `Jacobi.diffOp`. -/
noncomputable def diffOp (k : Type*) [CommRing k] (κ : S → SiteKind) (s : S)
    (C : TangleDiagram Unit) (D : TangleDiagram S) : TangleSpace k κ :=
  ∑ φ : C.L ↪ D.L,
    if h : (∀ l, φ l ∈ D.legs s) ∧ C.GlueAdmissible D φ then
      TangleSpace.of k κ (C.glueInto D φ h.2)
    else 0

/-- Whether the legs of `C` can be glued to the legs `φ l` of `D` can be decided: the chains of
edges are followed step by step, and the vertices joined to a leg are found by a search from the
legs. -/
instance GlueAdmissible.decidable (C : TangleDiagram Unit) (D : TangleDiagram S) (φ : C.L ↪ D.L) :
    Decidable (C.GlueAdmissible D φ) := by
  haveI := fun (h : (C.graph.sum D.graph).GlueValid (Diagram.matching φ)) (v : C.V ⊕ D.V) =>
    Diagram.decidableLinkedLeg ((C.graph.sum D.graph).glue (Diagram.matching φ) h) (Sum.inl v)
  unfold GlueAdmissible
  infer_instance

end TangleDiagram

end Jacobi
