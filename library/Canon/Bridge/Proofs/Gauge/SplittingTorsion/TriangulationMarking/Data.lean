/-
The marking of the splitting of a triangulated three-manifold.
-/
import Canon.Other.Proofs.CharacterVariety.GoldmanForm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Circles
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Trees
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.LowerSlabs
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.WireCycle
import Canon.Other.Proofs.Manifold.HeegaardSplitting
import Canon.Lemmas.FundamentalGroup.FramedCover

/-!
# Markings of the splitting of a triangulated three-manifold

The two bodies of a triangulation split the manifold.  A marking of this splitting adapted to a
spanning tree of the edges and one of the triangles has the loops of the triangles outside the
tree as generators of the lower body and those of the edges outside the tree as generators of the
upper body.  The standard generators `aᵢ` of the surface go to the generators of the upper body
and the `bᵢ` are trivial there; in the lower body `bᵢ` reads the wire of the `i`-th edge.

* `Gauge.SplittingTorsion.vertexPoint`, `Gauge.SplittingTorsion.centrePoint`: the points used.
* `Gauge.SplittingTorsion.wireWord`: the word of the wire of an edge.
* `Gauge.SplittingTorsion.TriangulationMarking`: the markings.
-/

noncomputable section

open Set Function
open Canon Canon.Kuperberg Canon.Kuperberg.TriangulationDiagram
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Gauge.SplittingTorsion

variable {n : ℕ} (T : OrientedSingularManifold (Fin n))

/-- A vertex as a point of the realisation. -/
def vertexPoint (v : Fin n) : geometricRealization T.toAbstractSimplicialComplex :=
  ⟨Pi.single v 1, mem_iUnion₂.2 ⟨{v}, T.singleton_mem v, single_mem_stdSimplex ℝ v,
    fun _ hw => Pi.single_eq_of_ne (Finset.notMem_singleton.1 hw) 1⟩⟩

/-- The centre of a tetrahedron. -/
def centrePoint (τ : T.Simplex 3) : geometricRealization T.toAbstractSimplicialComplex :=
  ⟨fun w => if w ∈ τ.vertices then 1 / 4 else 0, mem_iUnion₂.2 ⟨τ.vertices, τ.2.2,
    ⟨fun w => by positivity, by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        OrderedSimplicialComplex.Simplex.card_vertices]
      norm_num⟩,
    fun w hw => if_neg hw⟩⟩

/-- The word of the wire of an edge in the free generators of the triangles outside the tree:
each passing counts with the sign of the side that it crosses. -/
def wireWord {g : ℕ} (τ : Fin g → T.Simplex 2) (e : T.Simplex 1) : FreeGroup (Fin g) :=
  ((wireList T e).map fun p =>
    Function.extend τ FreeGroup.of 1 p.1 ^ ((tailSign p.2 : ℤˣ) : ℤ)).prod

variable {T} {M : Type*} [TopologicalSpace M]
  (f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M)

/-- A closed simplex in the manifold. -/
def cellImage (s : Finset (Fin n)) : Set M :=
  f '' (Subtype.val ⁻¹' closedSimplex s)

/-- The lower body in the manifold. -/
abbrev lowerPiece : Set M := f '' lowerBody T

/-- The upper body in the manifold. -/
abbrev upperPiece : Set M := f '' upperBody T

/-- A marking of the splitting of a triangulation, adapted to spanning trees of its edges and of
its triangles. -/
structure TriangulationMarking where
  /-- The genus. -/
  genus : ℕ
  /-- The edges outside the tree. -/
  edge : Fin genus → T.Simplex 1
  /-- The triangles outside the tree. -/
  triangle : Fin genus → T.Simplex 2
  edge_injective : Injective edge
  triangle_injective : Injective triangle
  edge_tree_connected : ∀ x y, Relation.ReflTransGen (fun a b => ∃ e, e ∉ range edge ∧
    s((edgeEnds T e).1, (edgeEnds T e).2) = s(a, b)) x y
  edge_tree_bridge : ∀ e, e ∉ range edge → ¬Relation.ReflTransGen (fun a b => ∃ e',
    e' ∉ range edge ∧ e' ≠ e ∧ s((edgeEnds T e').1, (edgeEnds T e').2) = s(a, b))
      (edgeEnds T e).1 (edgeEnds T e).2
  triangle_tree_connected : ∀ x y, Relation.ReflTransGen (fun a b => ∃ s, s ∉ range triangle ∧
    s((triangleEnds T s).1, (triangleEnds T s).2) = s(a, b)) x y
  triangle_tree_bridge : ∀ s, s ∉ range triangle → ¬Relation.ReflTransGen (fun a b => ∃ s',
    s' ∉ range triangle ∧ s' ≠ s ∧ s((triangleEnds T s').1, (triangleEnds T s').2) = s(a, b))
      (triangleEnds T s).1 (triangleEnds T s).2
  splitting : IsHeegaardSplitting genus (lowerPiece f) (upperPiece f)
  /-- The base point. -/
  base : ↥(lowerPiece f ∩ upperPiece f)
  /-- The generators `aᵢ` of the surface. -/
  a : Fin genus → FundamentalGroup ↥(lowerPiece f ∩ upperPiece f) base
  /-- The generators `bᵢ` of the surface. -/
  b : Fin genus → FundamentalGroup ↥(lowerPiece f ∩ upperPiece f) base
  generators : CharacterVariety.IsStandardSurfaceGenerators a b
  /-- Free generators of the lower body. -/
  freeLeft : FreeGroup (Fin genus) ≃*
    FundamentalGroup ↥(lowerPiece f) (Set.inclusion inter_subset_left base)
  /-- Free generators of the upper body. -/
  freeRight : FreeGroup (Fin genus) ≃*
    FundamentalGroup ↥(upperPiece f) (Set.inclusion inter_subset_right base)
  map_right_a : ∀ i, FundamentalGroup.map
    ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ base (a i) =
      freeRight (FreeGroup.of i)
  map_right_b : ∀ i, FundamentalGroup.map
    ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ base (b i) = 1
  /-- Classes of paths to the vertices. -/
  toVertex : ∀ v, Quotient (base : M) (f (vertexPoint T v))
  toVertex_trans : ∀ e, e ∉ range edge →
    ∀ p : Path (f (vertexPoint T (e.1 0))) (f (vertexPoint T (e.1 1))),
      range p ⊆ cellImage f e.vertices → (toVertex (e.1 0)).trans (mk p) = toVertex (e.1 1)
  /-- The image of the `i`-th generator of the upper body is the loop of its edge, or reverse. -/
  map_freeRight : ∀ i, ∀ p : Path (f (vertexPoint T ((edge i).1 0)))
      (f (vertexPoint T ((edge i).1 1))), range p ⊆ cellImage f (edge i).vertices →
    let y := FramedCover.between ((toVertex ((edge i).1 0)).trans (mk p)) (toVertex ((edge i).1 1))
    let h := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(upperPiece f), M))
      _ (freeRight (FreeGroup.of i))
    h = y ∨ h = y⁻¹
  /-- Classes of paths to the centres of the tetrahedra. -/
  toCentre : ∀ τ, Quotient (base : M) (f (centrePoint T τ))
  toCentre_trans : ∀ s, s ∉ range triangle →
    ∀ p : Path (f (centrePoint T (sideTet s false))) (f (centrePoint T (sideTet s true))),
      range p ⊆ cellImage f (sideTet s false).vertices ∪ cellImage f (sideTet s true).vertices →
        (toCentre (sideTet s false)).trans (mk p) = toCentre (sideTet s true)
  /-- The image of the `j`-th generator of the lower body is the loop of its triangle. -/
  map_freeLeft : ∀ j, ∀ p : Path (f (centrePoint T (sideTet (triangle j) false)))
      (f (centrePoint T (sideTet (triangle j) true))),
    range p ⊆ cellImage f (sideTet (triangle j) false).vertices ∪
      cellImage f (sideTet (triangle j) true).vertices →
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(lowerPiece f), M))
      _ (freeLeft (FreeGroup.of j)) =
      FramedCover.between ((toCentre (sideTet (triangle j) false)).trans (mk p))
        (toCentre (sideTet (triangle j) true))
  /-- The conjugator of the word of a wire. -/
  conjugator : Fin genus → FreeGroup (Fin genus)
  /-- The direction of a wire. -/
  direction : Fin genus → ℤˣ
  map_left_b : ∀ i, freeLeft.symm (FundamentalGroup.map
    ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩ base (b i)) =
      conjugator i * wireWord T triangle (edge i) ^ ((direction i : ℤˣ) : ℤ) * (conjugator i)⁻¹

end Gauge.SplittingTorsion
