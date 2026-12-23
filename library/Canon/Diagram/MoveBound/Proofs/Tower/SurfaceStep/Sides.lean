/-
The data of a lettered surface and of a match of two boundaries.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.CutPotential
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Words

/-!
# Lettered surfaces

A lettered surface is a marked surface with vertex classes mod 2 whose changes along the edges are
the ends of the letters.  The copies over the boundary in the cut are its ends; every boundary copy
of the cut is joined along the boundary to an end, along the side of its arc.

## Main definitions

* `LowDimensionalTopology.Tower.IsLetteredSurface`, `LowDimensionalTopology.Tower.IsBoundaryMatch`.
* `LowDimensionalTopology.Tower.IsEndLift`, `LowDimensionalTopology.Tower.cutClass`.

## Main results

* `LowDimensionalTopology.Tower.exists_cutSide_eq`: both sides occur on an arc.
* `LowDimensionalTopology.Tower.reflTransGen_boundary_of_curve`: along one side of an arc.
* `LowDimensionalTopology.Tower.exists_isEndLift_linked`: every boundary copy reaches an end.
-/

open Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {α β : Type*} [DecidableEq α]

/-- The copies over the boundary in the cut. -/
def IsEndLift {κ : Type*} (S : Finset (Finset α)) (W : Finset α) (ψ : α → α → FreeGroup κ)
    (z : α × Option Bool) : Prop :=
  z ∈ vertices (cutSurface S W ψ) ∧ z.1 ∈ vertices (boundary S)

variable [LinearOrder β]

/-- The class of a copy: that of its vertex, changed by the letter at a head copy. -/
def cutClass (L : α → β → ZMod 2) (lab : α → β × β) (z : α × Option Bool) : β → ZMod 2 :=
  L z.1 + if z.2 = some true then Pi.single (lab z.1).1 1 + Pi.single (lab z.1).2 1 else 0

/-- **A lettered surface**: a marked connected surface with boundary, with potentials mod 2 on the
edges without letter, with classes changing by the ends of the letters, and with letters on the
boundary that have different ends and occur at most twice. -/
structure IsLetteredSurface (S : Finset (Finset α)) (W : Finset α)
    (ψ : α → α → FreeGroup (β × β)) (lab : α → β × β) (L : α → β → ZMod 2) : Prop where
  surface : IsSurface S
  connected : IsConnected S
  boundary_nonempty : (boundary S).Nonempty
  cocycle : IsCocycle S ψ
  marked : IsMarked S ψ W lab
  zero : ∀ e ∈ edges S, ∀ x ∈ e, ∀ y ∈ e, x ∉ W → y ∉ W → ψ x y = 1
  flat : HasFlatPotentials S ψ
  classes : ∀ e ∈ edges S, ∀ x ∈ e, ∀ y ∈ e,
    Multiplicative.ofAdd (L x + L y) = letterEnds (ψ x y)
  distinct : ∀ w ∈ W, w ∈ vertices (boundary S) → (lab w).1 ≠ (lab w).2
  two : ∀ i, (W.filter fun w => w ∈ vertices (boundary S) ∧ lab w = i).card ≤ 2

/-- **A match of boundaries**: a bijection of boundary vertices that keeps the edges, the marks,
their letters, the values and the classes. -/
structure IsBoundaryMatch {α' : Type*} [DecidableEq α'] (S : Finset (Finset α)) (W : Finset α)
    (ψ : α → α → FreeGroup (β × β)) (lab : α → β × β) (L : α → β → ZMod 2)
    (S' : Finset (Finset α')) (W' : Finset α') (ψ' : α' → α' → FreeGroup (β × β))
    (lab' : α' → β × β) (L' : α' → β → ZMod 2) (h : α → α') : Prop where
  bijOn : Set.BijOn h (vertices (boundary S)) (vertices (boundary S'))
  edge : ∀ x ∈ vertices (boundary S), ∀ y ∈ vertices (boundary S),
    ({x, y} : Finset α) ∈ boundary S ↔ ({h x, h y} : Finset α') ∈ boundary S'
  mark : ∀ x ∈ vertices (boundary S), (x ∈ W ↔ h x ∈ W')
  label : ∀ x ∈ vertices (boundary S), x ∈ W → lab' (h x) = lab x
  value : ∀ x y, ({x, y} : Finset α) ∈ boundary S → ψ x y = ψ' (h x) (h y)
  class_eq : ∀ x ∈ vertices (boundary S), L x = L' (h x)

variable {κ : Type*} [DecidableEq κ] {S : Finset (Finset α)} {W : Finset α}
  {ψ : α → α → FreeGroup κ} {lab : α → κ} (hS : IsSurface S) (hψ : IsCocycle S ψ)
  (hM : IsMarked S ψ W lab)
  (hzero : ∀ e ∈ edges S, ∀ x ∈ e, ∀ y ∈ e, x ∉ W → y ∉ W → ψ x y = 1)

include hS hψ hM hzero in
/-- Both sides occur at an edge between midpoints. -/
theorem exists_cutSide_eq {e : Finset α} (he : e ∈ edges S) (heW : e ⊆ W) (σ : Bool) :
    ∃ t ∈ S, e ⊆ t ∧ ∀ w ∈ e, cutSide W ψ t w = σ := by
  obtain ⟨p, hp, q, hq, hep, heq, -, -, hside⟩ := exists_sides_of_subset hS hψ hM hzero he heW
  cases σ
  · exact ⟨q, hq, heq, fun w hw => (hside w hw).2⟩
  · exact ⟨p, hp, hep, fun w hw => (hside w hw).1⟩

include hS hψ hM hzero in
/-- A copy of an edge of an arc is on the boundary of the cut. -/
theorem image_pair_mem_boundary_cutSurface {e : Finset α} (he : e ∈ edges S)
    (heA : e ⊆ arcVertices S W) (σ : Bool) :
    e.image (fun w => (w, some σ)) ∈ boundary (cutSurface S W ψ) := by
  obtain ⟨t, ht, het, hside⟩ :=
    exists_cutSide_eq hS hψ hM hzero he (heA.trans arcVertices_subset) σ
  refine (mem_boundary_cutSurface hψ hM hzero).2 ⟨t, ht, e, he, het, .inr heA,
    Finset.image_congr fun w hw => ?_⟩
  rw [cutLift, if_pos (heA hw), hside w hw]

include hS hψ hM hzero in
/-- **Along a side of an arc.** -/
theorem reflTransGen_boundary_of_curve {b w : α} (hb : b ∈ arcVertices S W)
    (h : Relation.ReflTransGen (EdgeLinked (curveEdges S W)) b w) (σ : Bool) :
    w ∈ arcVertices S W ∧ Relation.ReflTransGen (EdgeLinked (boundary (cutSurface S W ψ)))
      (b, some σ) (w, some σ) := by
  induction h with
  | refl => exact ⟨hb, .refl⟩
  | @tail p q _ hpq ih =>
    obtain ⟨e, he, hp, hq⟩ := hpq
    have heA := subset_arcVertices he hp ih.1
    exact ⟨heA hq, ih.2.tail ⟨_, image_pair_mem_boundary_cutSurface hS hψ hM hzero
      (Finset.mem_filter.1 he).1 heA σ, Finset.mem_image_of_mem _ hp,
      Finset.mem_image_of_mem _ hq⟩⟩

include hS hψ hM hzero in
/-- **Every boundary copy reaches an end.** -/
theorem exists_isEndLift_linked {z : α × Option Bool}
    (hz : z ∈ vertices (boundary (cutSurface S W ψ))) :
    ∃ z₀, IsEndLift S W ψ z₀ ∧
      Relation.ReflTransGen (EdgeLinked (boundary (cutSurface S W ψ))) z₀ z := by
  classical
  have hzc : z ∈ vertices (cutSurface S W ψ) := vertices_boundary_subset hz
  by_cases hzb : z.1 ∈ vertices (boundary S)
  · exact ⟨z, ⟨hzc, hzb⟩, .refl⟩
  obtain ⟨f, hf, hzf⟩ := TriangleSurface.mem_vertices.1 hz
  obtain ⟨t, ht, e, he, het, hor, rfl⟩ := (mem_boundary_cutSurface hψ hM hzero).1 hf
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hzf
  rw [cutLift_fst] at hzb
  rcases hor with hb | heA
  · exact absurd (TriangleSurface.mem_vertices.2 ⟨e, hb, hx⟩) hzb
  obtain ⟨-, b, hb, hbb, hlink⟩ := Finset.mem_filter.1 (heA hx)
  have hbA : b ∈ arcVertices S W := Finset.mem_filter.2 ⟨hb, b, hb, hbb, .refl⟩
  obtain ⟨-, h⟩ := reflTransGen_boundary_of_curve hS hψ hM hzero hbA hlink (cutSide W ψ t x)
  refine ⟨(b, some (cutSide W ψ t x)), ⟨?_, hbb⟩, by rwa [cutLift, if_pos (heA hx)]⟩
  rcases h.cases_head with e' | ⟨c, ⟨g, hg, hbg, -⟩, -⟩
  · rw [e']
    exact TriangleSurface.mem_vertices.2 ⟨_, Finset.mem_image_of_mem _ ht,
      Finset.mem_image.2 ⟨x, het hx, by rw [cutLift, if_pos (heA hx)]⟩⟩
  · exact vertices_boundary_subset (TriangleSurface.mem_vertices.2 ⟨g, hg, hbg⟩)

end LowDimensionalTopology.Tower
