import Mathlib.Algebra.Group.End
import Mathlib.Combinatorics.Quiver.Subquiver
import Mathlib.Data.List.Rotate

/-!
# Arrow diagrams on a skeleton

Arrow diagrams in the sense of Ohtsuki's problem list (*Problems on invariants of knots and
3-manifolds*, Section 2.5): finitely many arrows (oriented chords) whose ends are distinct
points of a skeleton, considered up to the homeomorphisms of the skeleton that keep every
edge, with its direction, and every vertex and boundary point.

The skeleton is given by a quiver and a type of circles. The vertices of the quiver are the
vertices and the boundary points of the skeleton, its arrows are the labelled oriented edges
that run from one such point to another (the strands of a tangle skeleton, the edges of a
graph), and the circles are the closed components. A class of arrow diagrams is recorded by
the order in which the ends of the arrows are met along every edge.

## Main definitions

* `Arrow.IsEndWording`: the words along the edges in which every arrow end occurs once.
* `Arrow.Numbered`: arrow diagrams with numbered arrows, as the words of ends along the
  edges.
* `Arrow.Numbered.Equivalent`: two numbered diagrams that differ by a renumbering of the
  arrows and by the choice of the starting points on the circles.
* `Arrow.DiagramOn`: the arrow diagrams on a skeleton, with `Arrow.DiagramOn.mk` and
  `Arrow.DiagramOn.degree`.
-/

namespace Arrow

universe u v w

variable (V : Type u) [Quiver.{v} V] (C : Type w)

/-- The words `word e` of arrow ends along the edges `e` of a skeleton are the words of an
arrow diagram with `n` numbered arrows, the letter `Sum.inl i` being the tail of the arrow
`i` and `Sum.inr i` its head: no end occurs twice in a word, and every end of every arrow
lies on exactly one edge. So the `2n` ends are `2n` different points of the skeleton. -/
def IsEndWording {E : Type*} {n : ℕ} (word : E → List (Fin n ⊕ Fin n)) : Prop :=
  (∀ e, (word e).Nodup) ∧ ∀ x, ∃! e, x ∈ word e

/-- The arrow diagrams with `n` numbered arrows on the skeleton with the oriented edges of
the quiver `V` and the circles `C`. Such a diagram gives, for every edge and every circle,
the word of the arrow ends met along it in its direction, on a circle from some starting
point. -/
def Numbered (n : ℕ) : Type (max u v w) :=
  {word : Quiver.Total V ⊕ C → List (Fin n ⊕ Fin n) // IsEndWording word}

variable {V C}

/-- Two arrow diagrams with `n` numbered arrows are equivalent when, after some renumbering
of the arrows, they have the same word on every edge of the quiver and, on every circle, the
word of the second is the word of the first read from another starting point. -/
def Numbered.Equivalent {n : ℕ} (D D' : Numbered V C n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    (∀ e : Quiver.Total V, D'.1 (Sum.inl e) = (D.1 (Sum.inl e)).map (Sum.map σ σ)) ∧
    ∀ c : C, ∃ k : ℕ, D'.1 (Sum.inr c) = ((D.1 (Sum.inr c)).map (Sum.map σ σ)).rotate k

theorem Numbered.Equivalent.refl {n : ℕ} (D : Numbered V C n) : D.Equivalent D :=
  ⟨1, fun e => by simp, fun c => ⟨0, by simp⟩⟩

theorem Numbered.Equivalent.symm {n : ℕ} {D D' : Numbered V C n} (h : D.Equivalent D') :
    D'.Equivalent D := by
  obtain ⟨σ, h1, h2⟩ := h
  have hinv : ∀ l : List (Fin n ⊕ Fin n),
      (l.map (Sum.map σ σ)).map (Sum.map σ.symm σ.symm) = l := by
    intro l
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun x _ => ?_
    cases x <;> simp
  refine ⟨σ.symm, fun e => ?_, fun c => ?_⟩
  · rw [h1 e, hinv]
  · obtain ⟨k, hk⟩ := h2 c
    have hr : (D.1 (Sum.inr c)).map (Sum.map σ σ) ~r D'.1 (Sum.inr c) := ⟨k, hk.symm⟩
    obtain ⟨m, hm⟩ := hr.symm
    refine ⟨m, ?_⟩
    rw [← List.map_rotate, hm, hinv]

theorem Numbered.Equivalent.trans {n : ℕ} {D D' D'' : Numbered V C n} (h : D.Equivalent D')
    (h' : D'.Equivalent D'') : D.Equivalent D'' := by
  obtain ⟨σ, h1, h2⟩ := h
  obtain ⟨τ, h1', h2'⟩ := h'
  have hcomp : ∀ l : List (Fin n ⊕ Fin n),
      (l.map (Sum.map σ σ)).map (Sum.map τ τ) = l.map (Sum.map (σ.trans τ) (σ.trans τ)) := by
    intro l
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    cases x <;> simp
  refine ⟨σ.trans τ, fun e => ?_, fun c => ?_⟩
  · rw [h1' e, h1 e, hcomp]
  · obtain ⟨k, hk⟩ := h2 c
    obtain ⟨m, hm⟩ := h2' c
    refine ⟨k + m, ?_⟩
    rw [hm, hk, List.map_rotate, hcomp, List.rotate_rotate]

/-- The equivalence of numbered arrow diagrams, as a setoid. -/
def Numbered.setoid (V : Type u) [Quiver.{v} V] (C : Type w) (n : ℕ) : Setoid (Numbered V C n) :=
  ⟨Numbered.Equivalent, Numbered.Equivalent.refl, Numbered.Equivalent.symm,
    Numbered.Equivalent.trans⟩

variable (V C)

/-- The **arrow diagrams** on a skeleton. The skeleton is an oriented graph whose edges are
labelled: the quiver `V` gives its vertices and boundary points and the oriented edges that
run from one of these to another, and `C` is the set of its oriented circles. An arrow
diagram consists of finitely many arrows, each with a tail and a head at two points in the
interiors of the edges, all these points being different. Arrow diagrams are taken up to the
homeomorphisms of the skeleton that fix every vertex and boundary point and carry every edge
and every circle onto itself with its direction: a class is given by the number `n` of the
arrows and, for some numbering of the arrows, the order of their ends along every edge, up
to the numbering and, on the circles, up to the starting point.

See more: ohtsuki-problems-invariants p.37
See more: ohtsuki-problems-invariants p.37
Convention: a class of arrow diagrams is recorded by the words of arrow ends along the edges, the data kept by the homeomorphisms of the skeleton that fix every vertex, boundary point and directed edge; a loop at a vertex is an edge of the quiver, not a circle; the skeleton need not be finite. -/
def DiagramOn : Type (max u v w) :=
  Σ n : ℕ, Quotient (Numbered.setoid V C n)

namespace DiagramOn

variable {V C}

/-- The arrow diagram that a diagram with numbered arrows stands for. -/
def mk {n : ℕ} (D : Numbered V C n) : DiagramOn V C :=
  ⟨n, Quotient.mk (Numbered.setoid V C n) D⟩

/-- The degree of an arrow diagram: the number of its arrows. -/
def degree (D : DiagramOn V C) : ℕ :=
  D.1

end DiagramOn

end Arrow
