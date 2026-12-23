import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Hamiltonian
import Canon.Topology.PiecewiseLinear.Bistellar
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Mathlib.Order.Antisymmetrization
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UnitInterval

open Module Matrix ManyBodyQuantumSystem
open scoped InnerProductSpace
noncomputable section
local notation "𝔼" => ℕ → ℝ

open Geometry
open scoped Classical in
/-- A *closed surface complex*: a simplicial complex in the space `ℕ → ℝ` of real sequences that
is a combinatorial `2`-manifold. It has finitely many simplices and the link of each of its
vertices is a combinatorial circle, so that it has no boundary; its polyhedron is compact. The
complexes of the triangulations of a surface (`SurfaceTriangulation`) are of this kind. The
boundary of a tetrahedron is one, and a single point is not.

See more: rowell-wang-math-tqc p.27
Convention: the complex of a triangulation of a closed surface is taken as a geometric one, in the space ℕ → ℝ of real sequences: finitely many simplices, and the link of each vertex a combinatorial circle, so that there is no boundary. The empty complex and disconnected ones are allowed. -/
abbrev ClosedSurfaceComplex : Type := {K : SimplicialComplex ℝ 𝔼 // K.IsCombinatorialManifold 2}

/-- A *triangulation* of the piecewise-linear surface `Y`, whose structure `P` is given by a
reference triangulation `P.homeo`: a closed surface complex with a homeomorphism `homeo` from
its polyhedron onto `Y` that is piecewise linear in both directions. That is, `homeo` followed by
the inverse of `P.homeo` is a piecewise-linear map on the complex, and `P.homeo` followed by the
inverse of `homeo` is one on the complex of `P`. A space with such a triangulation is compact.
The surface `Y` carries no orientation.

See more: rowell-wang-math-tqc p.27
See more: rowell-wang-math-tqc p.27
Convention: the surface is taken in the piecewise-linear category: Y carries a PL structure P, given by one reference triangulation, and the triangulations of Y are the piecewise-linear ones, with homeomorphism PL in both directions. No orientation of Y is asked: the notion does not use one. -/
structure SurfaceTriangulation {Y : Type*} [TopologicalSpace Y] (P : PLManifold 2 Y) where
  /-- The simplicial complex of the triangulation. -/
  complex : ClosedSurfaceComplex
  /-- The homeomorphism from the polyhedron of the complex onto the surface. -/
  homeo : complex.1.space ≃ₜ Y
  /-- The homeomorphism, read in the reference triangulation of `P`, is a piecewise-linear map on
  the complex. -/
  isPLMap_homeo :
    complex.1.IsPLMap fun x => (P.homeo.symm (homeo x) : EuclideanSpace ℝ (Fin P.N))
  /-- The inverse homeomorphism is a piecewise-linear map on the reference triangulation of `P`. -/
  isPLMap_homeo_symm : P.complex.IsPLMap fun y => (homeo.symm (P.homeo y) : 𝔼)

namespace SurfaceTriangulation
variable {Y : Type*} [TopologicalSpace Y] {P : PLManifold 2 Y}
/-- The closed cell of the triangulation `Δ` spanned by a finite set `s` of points of `ℕ → ℝ`:
the image, under the homeomorphism of `Δ`, of the points of the polyhedron that lie in the convex
hull of `s`. For a face `s` of the complex this is the closed simplex of the triangulation with
vertex set `s`. The cell of a vertex is a point of `Y`, and the cells of the faces cover `Y`.

See more: rowell-wang-math-tqc p.27
Convention: for a face s of the complex the cell is the closed simplex of the triangulation with vertex set s, as a subset of Y; for a finite set s of points that is not a face the value is the image of the part of the polyhedron in the convex hull of s, empty for the empty set. -/
def cell (Δ : SurfaceTriangulation P) (s : Finset 𝔼) : Set Y :=
  Δ.homeo '' {x | (x : 𝔼) ∈ convexHull ℝ (s : Set 𝔼)}

open scoped Classical in
/-- The refinement preorder on the triangulations of a surface: `Δ₁ ≤ Δ₂` when every cell of `Δ₁`
lies in a cell of `Δ₂`, the change of triangulation `Δ₂.homeo⁻¹ ∘ Δ₁.homeo` is affine on every
simplex of `Δ₁`, and the complex of `Δ₁` is obtained from that of `Δ₂` by finitely many bistellar
(Pachner) moves and relabellings of the vertices. -/
instance : Preorder (SurfaceTriangulation P) where
  le Δ₁ Δ₂ := (∀ s ∈ Δ₁.complex.1.faces, ∃ t ∈ Δ₂.complex.1.faces, Δ₁.cell s ⊆ Δ₂.cell t) ∧
    (∀ s ∈ Δ₁.complex.1.faces, ∃ g : 𝔼 →ᵃ[ℝ] 𝔼, ∀ x : Δ₁.complex.1.space,
      (x : 𝔼) ∈ convexHull ℝ (s : Set 𝔼) → (Δ₂.homeo.symm (Δ₁.homeo x) : 𝔼) = g x) ∧
    Δ₂.complex.1.toPreAbstractSimplicialComplex.BistellarEquivalent
      Δ₁.complex.1.toPreAbstractSimplicialComplex
  le_refl Δ := ⟨fun s hs => ⟨s, hs, subset_rfl⟩, fun _ _ => ⟨AffineMap.id ℝ 𝔼, fun x _ => by
    simp only [Homeomorph.symm_apply_apply, AffineMap.id_apply]⟩, Δ.complex.2.1, .refl⟩
  le_trans _ _ _ h₁ h₂ := ⟨fun s hs => (h₁.1 s hs).elim fun t ⟨ht, hst⟩ =>
    (h₂.1 t ht).imp fun _ ⟨hu, htu⟩ => ⟨hu, hst.trans htu⟩, fun s hs => by
      obtain ⟨t, ht, hst⟩ := h₁.1 s hs
      obtain ⟨g₁, hg₁⟩ := h₁.2.1 s hs
      obtain ⟨g₂, hg₂⟩ := h₂.2.1 t ht
      refine ⟨g₂.comp g₁, fun x hx => ?_⟩
      obtain ⟨z, hz, hzx⟩ := hst ⟨x, hx, rfl⟩
      rw [AffineMap.comp_apply, ← hzx, hg₂ z hz, ← hg₁ x hx, ← hzx, Homeomorph.symm_apply_apply],
    h₂.2.2.1, h₂.2.2.2.trans h₁.2.2.2⟩
end SurfaceTriangulation

/-- The *Pachner poset* of the surface `Y` with the piecewise-linear structure `P`: the
triangulations of `Y`, ordered by `Δ₁ ≤ Δ₂` when `Δ₁` refines `Δ₂` and is reached from it by
finitely many Pachner moves. It is the quotient of `SurfaceTriangulation P` that identifies two
triangulations each of which is `≤` the other; on the quotient the relation is antisymmetric, a
partial order.

See more: rowell-wang-math-tqc p.27
See more: rowell-wang-math-tqc p.27
Convention: Δ₁ ≤ Δ₂ when each simplex of Δ₁ lies in a simplex of Δ₂, affinely in the coordinates of the two complexes (Δ₁ refines Δ₂), and finitely many Pachner moves and relabellings of vertices lead from the complex of Δ₂ to that of Δ₁; Δ₁ and Δ₂ are identified when Δ₁ ≤ Δ₂ ≤ Δ₁. -/
abbrev TriangulationPoset {Y : Type*} [TopologicalSpace Y] (P : PLManifold 2 Y) : Type _ :=
  Antisymmetrization (SurfaceTriangulation P) (· ≤ ·)

/-- The *low-lying states* of a quantum system `S`: the span of its states of energy less than `Λ`
above the ground energy.  With a cutoff `Λ` inside an energy gap these are its ground states.

See more: rowell-wang-math-tqc p.7
See more: rowell-wang-math-tqc p.8
Convention: the states alone, not the relative ground state manifold they carry: the surface with its anyons is given by the system `S` on it, and the gap is a condition on `Λ`. -/
def ManyBodyQuantumSystem.lowEnergySpace {ι L : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] (S : ManyBodyQuantumSystem ι L) (Λ : ℝ) :
    Submodule ℂ L :=
  ⨆ (E : ℝ) (_ : E ∈ S.energyLevels) (_ : E < S.groundEnergy + Λ), S.operator.eigenspace (E : ℂ)

end
