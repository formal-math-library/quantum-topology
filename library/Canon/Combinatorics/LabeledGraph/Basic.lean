import Canon.Combinatorics.LabeledGraph.Abstract
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Sign.Defs

/-!
# Labeled graphs with boundary

Constructions over `AbstractLabeledGraph`: partially directed graphs; labeled graphs whose
external vertices are indexed by a fixed set and carry prescribed labels, with their isomorphisms
and isomorphism classes; formal linear combinations of these classes.
-/

universe u v w

/-- Partially directed graphs: the labeled graphs whose labels are the signs `1`, `0` and `-1`,
with negation as the involution of the labels. -/
abbrev PartiallyDirectedGraph : Type (v + 1) :=
  AbstractLabeledGraph.{0, v} SignType Neg.neg

/-- The direction that a partially directed graph gives to the edge of the edge direction `e`:
`e` itself if `e` is labeled `1`, the reverse of `e` if it is labeled `-1`, and none if it is
labeled `0`. -/
def PartiallyDirectedGraph.direction (Γ : PartiallyDirectedGraph.{v}) (e : Γ.E) : Option Γ.E :=
  match Γ.label e with
  | .zero => none
  | .pos => some e
  | .neg => some (Γ.rev e)

namespace AbstractLabeledGraph

variable {Λ : Type u} (ν : Λ → Λ) {B : Type w} (β : B → Λ)

/-- A labeled graph with boundary `B` and boundary labels `β : B → Λ`: a labeled graph with a
bijection `boundary` from `B` to its external vertices, in which the edge direction starting at
the external vertex of `b` is labeled `β b`. -/
structure WithBoundary extends AbstractLabeledGraph.{u, v} Λ ν where
  boundary : B ≃ ext
  label_boundary : ∀ b e, tail e = boundary b → label e = β b

variable {ν β}

/-- An isomorphism of labeled graphs with the same boundary: bijections of the vertices and of
the edge directions that commute with the tail maps and with the changes of direction, keep the
labels and respect the boundary. -/
structure WithBoundary.Iso (Γ Γ' : WithBoundary.{u, v, w} ν β) where
  vert : Γ.V ≃ Γ'.V
  edge : Γ.E ≃ Γ'.E
  tail_edge : ∀ e, Γ'.tail (edge e) = vert (Γ.tail e)
  rev_edge : ∀ e, Γ'.rev (edge e) = edge (Γ.rev e)
  label_edge : ∀ e, Γ'.label (edge e) = Γ.label e
  vert_boundary : ∀ b, vert (Γ.boundary b) = Γ'.boundary b

namespace WithBoundary.Iso

/-- The identity isomorphism. -/
def refl (Γ : WithBoundary.{u, v, w} ν β) : Γ.Iso Γ where
  vert := Equiv.refl _
  edge := Equiv.refl _
  tail_edge _ := rfl
  rev_edge _ := rfl
  label_edge _ := rfl
  vert_boundary _ := rfl

/-- The inverse of an isomorphism. -/
def symm {Γ Γ' : WithBoundary.{u, v, w} ν β} (φ : Γ.Iso Γ') : Γ'.Iso Γ where
  vert := φ.vert.symm
  edge := φ.edge.symm
  tail_edge e := φ.vert.injective <| by
    rw [Equiv.apply_symm_apply, ← φ.tail_edge, Equiv.apply_symm_apply]
  rev_edge e := φ.edge.injective <| by
    rw [Equiv.apply_symm_apply, ← φ.rev_edge, Equiv.apply_symm_apply]
  label_edge e := by rw [← φ.label_edge, Equiv.apply_symm_apply]
  vert_boundary b := φ.vert.injective <| by rw [Equiv.apply_symm_apply, φ.vert_boundary]

/-- The composite of two isomorphisms. -/
def trans {Γ Γ' Γ'' : WithBoundary.{u, v, w} ν β} (φ : Γ.Iso Γ') (ψ : Γ'.Iso Γ'') :
    Γ.Iso Γ'' where
  vert := φ.vert.trans ψ.vert
  edge := φ.edge.trans ψ.edge
  tail_edge e := by simp only [Equiv.trans_apply, ψ.tail_edge, φ.tail_edge]
  rev_edge e := by simp only [Equiv.trans_apply, ψ.rev_edge, φ.rev_edge]
  label_edge e := by simp only [Equiv.trans_apply, ψ.label_edge, φ.label_edge]
  vert_boundary b := by simp only [Equiv.trans_apply, φ.vert_boundary, ψ.vert_boundary]

end WithBoundary.Iso

variable (ν β)

/-- Being isomorphic, as an equivalence relation on the labeled graphs with a given boundary. -/
instance WithBoundary.isoSetoid : Setoid (WithBoundary.{u, v, w} ν β) where
  r Γ Γ' := Nonempty (Γ.Iso Γ')
  iseqv := ⟨fun Γ => ⟨.refl Γ⟩, fun ⟨φ⟩ => ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ => ⟨φ.trans ψ⟩⟩

/-- The isomorphism classes of labeled graphs with boundary `B` and boundary labels `β`. -/
def WithBoundary.IsoClass : Type (max u w (v + 1)) :=
  Quotient (WithBoundary.isoSetoid.{u, v, w} ν β)

variable {ν β}

/-- The isomorphism class of a labeled graph with boundary. -/
def WithBoundary.toIsoClass (Γ : WithBoundary.{u, v, w} ν β) : WithBoundary.IsoClass ν β :=
  Quotient.mk _ Γ

variable (ν β)

/-- The isomorphism classes of graphs with one label and `n` boundary points. -/
abbrev UnorientedGraphs (n : ℕ) : Type (v + 1) :=
  WithBoundary.IsoClass.{0, v, 0} (id : Unit → Unit) (fun _ : Fin n => ())

/-- The formal linear combinations, with coefficients in `R`, of isomorphism classes of labeled
graphs with boundary `B` and boundary labels `β`. -/
abbrev LinearGraph (R : Type*) [Zero R] : Type _ :=
  WithBoundary.IsoClass.{u, v, w} ν β →₀ R

end AbstractLabeledGraph
