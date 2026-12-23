/-
The realisation of a spatial refinement of a diagram on the cube whose correspondences along
one coordinate are bijections is contractible.
-/
import Canon.Lemmas.Burnside.CubeConstantPair
import Canon.Lemmas.Burnside.PullbackContractible
import Canon.Lemmas.Burnside.RealizationBijective

/-!
# Realisations with bijective correspondences along one coordinate are contractible

Let `F` be a diagram in the Burnside category of the shape of the cube `2^n`, and let `i` be a
coordinate such that the correspondence of every edge in the direction `i` has bijective source
and target maps.  The space of the realisation of every spatial refinement of `F` is contracted
to its base point by a homotopy fixing the base point.

The part over the two ends of an edge in the direction `i` of the realisation of the identity
diagram of a pointed space is the realisation of a diagram that is constant in the direction
`i`, which is contractible.  The part over the two ends of such an edge of the realisation of
a spatial refinement is a retract of it up to homotopy, and the realisation is glued from these
parts by cofibre sequences.

## Main results

* `Burnside.CubePlus.exists_contraction_restrictHocolim_constDiagram_pair`: the part over the
  two ends of an edge of the realisation of an identity diagram is contractible.
* `Burnside.SpatialRefinement.exists_contraction_realization_of_bijective`: the realisation is
  contractible when the correspondences along one coordinate are bijections.
-/

universe w u

open CategoryTheory HomotopyCoherentDiagram Topology

namespace Burnside

namespace CubePlus

variable {n : ℕ}

/-- **The identity diagram over the two ends of an edge is contractible.** Let `v` be a vertex
of the cube whose coordinate `c` is `1` and `w` the vertex with the coordinate `c` changed to
`0`.  The part over `v` and `w` of the realisation of the identity diagram of a pointed space
is contracted to its base point by a homotopy fixing the base point. -/
theorem exists_contraction_restrictHocolim_constDiagram_pair {v w : Cube n} (c : Fin n)
    (hv : v.vertex c = true) (hw : w.vertex = Function.update v.vertex c false)
    (hS : IsConvex ({v, w} : Set (Cube n))) (Y : Type w) [TopologicalSpace Y] (y₀ : Y) :
    ∃ KP : C(unitInterval × (restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).right,
        (restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).right),
      (∀ z, KP (0, z) = z) ∧
      (∀ z, KP (1, z) = (restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).pt) ∧
      ∀ u, KP (u, (restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).pt) =
        (restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).pt :=
  exists_contraction_restrictHocolim_constDiagram_pair_of_pullback_up c hv hw hS Y y₀
    (exists_contraction_hocolim_extend_pullback_up _ c)

end CubePlus

namespace SpatialRefinement

variable {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}} {k : ℕ}

/-- **Bijective correspondences along one coordinate: the realisation is contractible.** Let
`F` be a diagram in the Burnside category of the shape of the cube `2^n` and `i` a coordinate
such that, for every edge in the direction `i`, the source and the target map of the
correspondence of the edge are bijections.  Then the space of the realisation of every spatial
refinement of `F` is contracted to its base point by a homotopy fixing the base point. -/
theorem exists_contraction_realization_of_bijective (R : SpatialRefinement F k) (i : Fin n)
    (hbij : ∀ (s : Fin n → Bool), s i = false →
      ∀ f : (⟨⟨Function.update s i true⟩⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨⟨s⟩⟩,
        Function.Bijective (F.map f).source ∧ Function.Bijective (F.map f).target) :
    ∃ K : C(unitInterval × R.realization.space.right, R.realization.space.right),
      (∀ z, K (0, z) = z) ∧ (∀ z, K (1, z) = R.realization.space.pt) ∧
        ∀ u, K (u, R.realization.space.pt) = R.realization.space.pt :=
  R.exists_contraction_realization_of_bijective_of_identity i hbij fun _ _ hS hv hw Y _ y₀ =>
    CubePlus.exists_contraction_restrictHocolim_constDiagram_pair i hv hw hS Y y₀

end SpatialRefinement

end Burnside
