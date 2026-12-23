/-
The surface of a pulled cut mapped by walks to the surface of its target.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.SurfaceTransfer
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapseFilling

/-!
# Binding of the surfaces

A point of the surface of a pulled cut has a vertex of its lift on the first side and the twin of
that vertex.  The middle of their crossed edge is its image in the surface of the target, and the
walks between the images of two neighbours have the value of any walk of band vertices in one
tetrahedron between their vertices.

## Main definitions

* `LowDimensionalTopology.Tower.IsSheetWalk`: a walk of band vertices of the first side in one tetrahedron.
* `LowDimensionalTopology.Tower.IsSurfaceBinding`: the map of the surface by walks and its tie to the cut.

This file contains auxiliary definitions only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Canon Canon.TriangleSurface Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A walk of band vertices on the first side whose points are over the labels in `C`. -/
structure IsSheetWalk {Y N : ℕ} (d₁ : ℕ × List (List ℕ))
    (q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin N → ℝ) (U : Set (Fin N → ℝ))
    (f₁ : Fin (d₁.1 + 1) → Fin Y) (pos : Fin Y → Fin Y → Prop) (C : Set (Fin N))
    (v : List (Fin (d₁.1 + 1))) (a b : Fin (d₁.1 + 1)) : Prop where
  head : v.head? = some a
  last : v.getLast? = some b
  chain : v.IsChain fun i i' => listFace d₁ i i i'
  sheet : ∀ c ∈ v, (Pi.single c 1 : Fin (d₁.1 + 1) → ℝ) ∈ endSheet d₁ q U f₁ pos
  support : ∀ c ∈ v, ∀ i, q (Pi.single c 1) i ≠ 0 → i ∈ C

/-- A triangulated surface `U` of a pulled cut is mapped to the middles of the crossed edges of the
twins `A`, `A'` over its points, and the walks of the edges have the values of the sheet walks. -/
structure IsSurfaceBinding {G : Type} [Group G] (w : ℕ) (dY : ℕ × List (List ℕ))
    (d : ℕ × List (List ℕ)) (Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
    (U : Set (Fin (d.1 + 1) → ℝ)) (d₁ : ℕ × List (List ℕ))
    (q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ)
    (f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1))
    (π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1)))
    (pos : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop)
    (σ : Fin (dY.1 + 1) → Fin (dY.1 + 1) → G)
    (T : Finset (Finset (Fin (d.1 + 1) → ℝ))) (R : Finset (Finset (Fin (dY.1 + 1) → ℝ)))
    (κ : (Fin (dY.1 + 1) → ℝ) → Fin (dY.1 + 1) × Fin (dY.1 + 1))
    (A A' : (Fin (d.1 + 1) → ℝ) → Fin (d₁.1 + 1))
    (F : (Fin (d.1 + 1) → ℝ) → Fin (dY.1 + 1) → ℝ)
    (π : (Fin (d.1 + 1) → ℝ) → (Fin (d.1 + 1) → ℝ) → List (Fin (dY.1 + 1) → ℝ)) : Prop where
  lift : ∀ z ∈ U, (A z : ℕ) ∈ d₁.2.flatten ∧ (A' z : ℕ) ∈ d₁.2.flatten ∧ A z ≠ A' z ∧
    IsTwin q (A z) (A' z) ∧ (Pi.single (A z) 1 : Fin (d₁.1 + 1) → ℝ) ∈ endSheet d₁ q U f₁ pos ∧
    ∃ u ∈ endSheet d₁ q U f₁ pos, q u = z ∧ u (A z) ≠ 0
  /-- A band vertex of the first side lifts its point. -/
  lift_vertex : ∀ c : Fin (d₁.1 + 1),
    (Pi.single c 1 : Fin (d₁.1 + 1) → ℝ) ∈ endSheet d₁ q U f₁ pos → A (q (Pi.single c 1)) = c
  middle : ∀ z, F z = edgeMiddle (f₁ (A z), f₁ (A' z))
  middle_pair : ∀ z ∈ U, κ (F z) = (f₁ (A z), f₁ (A' z))
  isWalkMap : ∃ N, IsWalkMap (triangleFill T) (triangleFill R) ((w + 1) * (4 * w + 2)) N F π
  value : ∀ z z' : Fin (d.1 + 1) → ℝ, triangleFill T z z z' →
    ∀ (t : Fin (tetraList d).length) (v : List (Fin (d₁.1 + 1))),
      (∀ i, z i ≠ 0 ∨ z' i ≠ 0 → i ∈ range (Vd t)) →
      IsSheetWalk d₁ q U f₁ pos (range (Vd t)) v (A z) (A z') →
        walkProd σ ((π z z').map fun r => (κ r).1) =
          walkProd (fun i i' => walkProd σ (π₁ i i')) v
  connected : ∀ z ∈ U, ∀ z' ∈ U, segment ℝ z z' ⊆ U →
    ∃ v, IsSheetWalk d₁ q U f₁ pos {i | z i ≠ 0 ∨ z' i ≠ 0} v (A z) (A z') ∧
      v.length ≤ 4 * w + 2
  /-- Backwards a walk of the cut has the inverse value. -/
  value_reverse : ∀ v : List (Fin (d₁.1 + 1)), v.IsChain (fun i i' => listFace d₁ i i i') →
    walkProd (fun i i' => walkProd σ (π₁ i i')) v.reverse =
      (walkProd (fun i i' => walkProd σ (π₁ i i')) v)⁻¹

end LowDimensionalTopology.Tower
