import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum

/-!
# Oriented uni-trivalent graphs

An oriented uni-trivalent graph with trivalent vertices `V` and univalent vertices (legs) `L`
is encoded by its set of edges alone: every trivalent vertex `v` carries the three half-edges
`(v, 0), (v, 1), (v, 2)`, in this cyclic order, every leg is one half-edge, and the edges are a
perfect matching of the half-edges.
-/

namespace Jacobi

/-- The half-edges of a graph with trivalent vertices `V` and legs `L`: three at each trivalent
vertex, listed in the cyclic order `0, 1, 2` of the vertex orientation, and one at each leg. -/
abbrev HalfEdge (V L : Type*) : Type _ := (V × Fin 3) ⊕ L

/-- An oriented uni-trivalent graph: a finite graph each of whose vertices is trivalent or
univalent, with a cyclic order of the three half-edges at every trivalent vertex. Here `V` is the
set of trivalent vertices and `L` that of univalent vertices (legs), both finite. The graph is
given by its edges: `pair` sends each half-edge to the other half of its edge, and is an
involution without fixed points. The cyclic order at a trivalent vertex `v` is `(v, 0), (v, 1),
(v, 2)`. Self-loops, multiple edges and edges joining two legs occur. The graph may be empty or
disconnected, and some of its components may have no leg: it is the underlying graph of diagrams
with and without skeleton, and `Jacobi.OpenDiagram` adds that each component has a leg. A circle
without vertices is no part of a graph.

See more: le-murakami-ohtsuki p.4
Convention: the vertices are named, the trivalent ones by `V` and the univalent ones by `L`, and the orientation at `v` is the cyclic order of its half-edges `(v,0)`, `(v,1)`, `(v,2)`; graphs are finite and have no component that is a circle without vertices. -/
structure Diagram (V L : Type*) where
  /-- The other half of the edge of a half-edge. -/
  pair : Equiv.Perm (HalfEdge V L)
  /-- The two halves of an edge are exchanged. -/
  pair_pair : ∀ x, pair (pair x) = x
  /-- No half-edge is glued to itself. -/
  pair_ne : ∀ x, pair x ≠ x
  /-- The graph is finite: it has finitely many trivalent vertices. -/
  [finite_vertices : Finite V]
  /-- The graph is finite: it has finitely many univalent vertices. -/
  [finite_legs : Finite L]

namespace Diagram

variable {V W L M : Type*}

@[ext]
theorem ext {D E : Diagram V L} (h : ∀ x, D.pair x = E.pair x) : D = E := by
  cases D; cases E; congr; exact Equiv.ext h

attribute [simp] pair_pair

theorem pair_injective (D : Diagram V L) : Function.Injective D.pair := D.pair.injective

theorem pair_eq_iff (D : Diagram V L) {x y : HalfEdge V L} : D.pair x = y ↔ x = D.pair y :=
  ⟨fun h => by rw [← h, D.pair_pair], fun h => by rw [h, D.pair_pair]⟩

@[simp]
theorem pair_symm (D : Diagram V L) : D.pair.symm = D.pair :=
  Equiv.ext fun x => by rw [Equiv.symm_apply_eq, D.pair_pair]

/-- A graph has finitely many half-edges. -/
theorem finite_halfEdge (D : Diagram V L) : Finite (HalfEdge V L) :=
  haveI := D.finite_vertices
  haveI := D.finite_legs
  inferInstance

/-- Vertices whose half-edges, together with some legs, are in bijection with the half-edges of
a graph are finite in number. -/
theorem finite_vertices_of_equiv (D : Diagram V L) (e : HalfEdge V L ≃ HalfEdge W M) : Finite W :=
  haveI : Finite (HalfEdge W M) := Finite.of_equiv _ (h := D.finite_halfEdge) e
  Finite.of_injective (fun w : W => (Sum.inl (w, 0) : HalfEdge W M))
    fun _ _ h => congrArg Prod.fst (Sum.inl_injective h)

/-- Legs that, together with the half-edges at some vertices, are in bijection with the
half-edges of a graph are finite in number. -/
theorem finite_legs_of_equiv (D : Diagram V L) (e : HalfEdge V L ≃ HalfEdge W M) : Finite M :=
  haveI : Finite (HalfEdge W M) := Finite.of_equiv _ (h := D.finite_halfEdge) e
  Finite.of_injective (fun l : M => (Sum.inr l : HalfEdge W M)) Sum.inr_injective

/-- Transport of a diagram along a bijection of the half-edges. -/
def map (e : HalfEdge V L ≃ HalfEdge W M) (D : Diagram V L) : Diagram W M where
  pair := (e.symm.trans D.pair).trans e
  pair_pair x := by simp
  pair_ne x h := D.pair_ne (e.symm x) (e.eq_symm_apply.mpr h)
  finite_vertices := D.finite_vertices_of_equiv e
  finite_legs := D.finite_legs_of_equiv e

@[simp]
theorem map_pair (e : HalfEdge V L ≃ HalfEdge W M) (D : Diagram V L) (x : HalfEdge W M) :
    (D.map e).pair x = e (D.pair (e.symm x)) := rfl

theorem map_pair_apply (e : HalfEdge V L ≃ HalfEdge W M) (D : Diagram V L) (x : HalfEdge V L) :
    (D.map e).pair (e x) = e (D.pair x) := by simp

@[simp]
theorem map_refl (D : Diagram V L) : D.map (Equiv.refl _) = D := by ext x; simp

theorem map_map {V' L' : Type*} (e : HalfEdge V L ≃ HalfEdge W M)
    (f : HalfEdge W M ≃ HalfEdge V' L') (D : Diagram V L) :
    (D.map e).map f = D.map (e.trans f) := by ext x; simp

/-- The diagram obtained by letting a permutation `g` of the half-edges act: `g x` takes over the
role of `x`. For a transposition of two half-edges this lets them exchange their partners. -/
abbrev conj (g : Equiv.Perm (HalfEdge V L)) (D : Diagram V L) : Diagram V L := D.map g

theorem conj_mul (g h : Equiv.Perm (HalfEdge V L)) (D : Diagram V L) :
    D.conj (g * h) = (D.conj h).conj g := by
  ext x; simp [conj, Equiv.Perm.mul_def]

@[simp]
theorem conj_one (D : Diagram V L) : D.conj 1 = D := by ext x; simp [conj, Equiv.Perm.one_def]

/-- The bijection of half-edges induced by a bijection of the trivalent vertices. -/
def vertexEquiv (L : Type*) (f : V ≃ W) : HalfEdge V L ≃ HalfEdge W L :=
  Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) (Equiv.refl L)

@[simp]
theorem vertexEquiv_inl (f : V ≃ W) (v : V) (i : Fin 3) :
    vertexEquiv L f (Sum.inl (v, i)) = Sum.inl (f v, i) := rfl

@[simp]
theorem vertexEquiv_inr (f : V ≃ W) (l : L) :
    vertexEquiv L f (Sum.inr l) = Sum.inr l := rfl

@[simp]
theorem vertexEquiv_symm (f : V ≃ W) : (vertexEquiv L f).symm = vertexEquiv L f.symm := rfl

@[simp]
theorem vertexEquiv_refl : vertexEquiv L (Equiv.refl V) = Equiv.refl _ := by
  ext x; rcases x with ⟨v, i⟩ | l <;> rfl

theorem vertexEquiv_trans {U : Type*} (f : V ≃ W) (g : W ≃ U) :
    (vertexEquiv L f).trans (vertexEquiv L g) = vertexEquiv L (f.trans g) := by
  ext x; rcases x with ⟨v, i⟩ | l <;> rfl

/-- Renaming the trivalent vertices of a diagram along a bijection. -/
def relabel (f : V ≃ W) (D : Diagram V L) : Diagram W L := D.map (vertexEquiv L f)

@[simp]
theorem relabel_refl (D : Diagram V L) : D.relabel (Equiv.refl V) = D := by
  simp [relabel]

theorem relabel_relabel {U : Type*} (f : V ≃ W) (g : W ≃ U) (D : Diagram V L) :
    (D.relabel f).relabel g = D.relabel (f.trans g) := by
  simp [relabel, map_map, vertexEquiv_trans]

theorem map_conj {V' L' : Type*} (e : HalfEdge V L ≃ HalfEdge V' L')
    (g : Equiv.Perm (HalfEdge V L)) (D : Diagram V L) :
    (D.conj g).map e = (D.map e).conj ((e.symm.trans g).trans e) := by
  ext x; simp

theorem map_conj_swap {V' L' : Type*} [DecidableEq V] [DecidableEq L] [DecidableEq V']
    [DecidableEq L'] (e : HalfEdge V L ≃ HalfEdge V' L') (a b : HalfEdge V L) (D : Diagram V L) :
    (D.conj (Equiv.swap a b)).map e = (D.map e).conj (Equiv.swap (e a) (e b)) := by
  rw [map_conj, Equiv.symm_trans_swap_trans]

theorem relabel_conj_swap [DecidableEq V] [DecidableEq L] [DecidableEq W] (f : V ≃ W)
    (a b : HalfEdge V L) (D : Diagram V L) :
    (D.conj (Equiv.swap a b)).relabel f =
      (D.relabel f).conj (Equiv.swap (vertexEquiv L f a) (vertexEquiv L f b)) :=
  map_conj_swap _ a b D

theorem relabel_pair_inl (f : V ≃ W) (D : Diagram V L) (v : V) (i : Fin 3) :
    (D.relabel f).pair (Sum.inl (f v, i)) = vertexEquiv L f (D.pair (Sum.inl (v, i))) := by
  simp [relabel]

theorem relabel_pair_inr (f : V ≃ W) (D : Diagram V L) (l : L) :
    (D.relabel f).pair (Sum.inr l) = vertexEquiv L f (D.pair (Sum.inr l)) := by
  simp [relabel]

end Diagram

end Jacobi
