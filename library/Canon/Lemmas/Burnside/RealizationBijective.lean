/-
The realisation of a spatial refinement of a diagram on the cube whose correspondences along
one coordinate are bijections.
-/
import Canon.Lemmas.BoxMap.Grow
import Canon.Lemmas.Burnside.CubeDevissage
import Canon.Lemmas.Burnside.RealizationEdge

/-!
# Realisations with bijective correspondences along one coordinate

Let `F` be a diagram in the Burnside category of the shape of the cube `2^n`, and let `i` be a
coordinate such that the correspondence of every edge in the direction `i` has bijective source
and target maps. Then the space of the realisation of every spatial refinement of `F` is
contracted to its base point by a homotopy fixing the base point: the generators over the two
ends of every edge in the direction `i` cancel.

The box map of a bijective correspondence is a homotopy equivalence in a strong sense, so the
part of the realisation over the two ends of an edge in the direction `i` is a retract of the
corresponding part for an identity diagram, which is contractible. The realisation is glued
from these parts by cofibre sequences.

The contractibility of the part over an edge of the realisation of an identity diagram is a
hypothesis of the results of this file; it is proved, and the hypothesis removed, in
`Canon.Lemmas.Burnside.RealizationContractible`.

## Main results

* `Burnside.SpatialRefinement.exists_contraction_restrictHocolim_pair_of_identity`: the part of
  the realisation over the two ends of an edge with a bijective correspondence.
* `Burnside.SpatialRefinement.exists_contraction_realization_of_bijective_of_identity`: the
  contraction of the realisation.
-/

universe u

open CategoryTheory HomotopyCoherentDiagram Topology

namespace Burnside

namespace SpatialRefinement

variable {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}} {k : ℕ}

/-- **The part of a realisation over an edge with a bijective correspondence.** Let `f : v ⟶ w`
be an edge of the cube such that the correspondence of `f` has bijective source and target
maps. If the part over `v` and `w` of the realisation of the identity diagram of every pointed
space is contracted to its base point by a homotopy fixing the base point, then so is the part
over `v` and `w` of the realisation of every spatial refinement: the map of `f` is the box map
of one little box in every sphere, which is homotopic to a homeomorphism through the box maps of
the boxes grown to the unit boxes. -/
theorem exists_contraction_restrictHocolim_pair_of_identity (R : SpatialRefinement F k)
    {v w : Cube n} (f : v ⟶ w) (hvw : v ≠ w) (hS : IsConvex ({v, w} : Set (Cube n)))
    (hsrc : Function.Bijective (F.map f.toLoc).source)
    (htgt : Function.Bijective (F.map f.toLoc).target)
    (hid : ∀ (Y : Type u) [TopologicalSpace Y] (y₀ : Y),
      ∃ KP : C(unitInterval × (CubePlus.restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).right,
          (CubePlus.restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).right),
        (∀ z, KP (0, z) = z) ∧
        (∀ z, KP (1, z) = (CubePlus.restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).pt) ∧
        ∀ u, KP (u, (CubePlus.restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).pt) =
          (CubePlus.restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).pt) :
    ∃ K : C(unitInterval × (CubePlus.restrictHocolim R.diagram {v, w} hS).right,
        (CubePlus.restrictHocolim R.diagram {v, w} hS).right),
      (∀ z, K (0, z) = z) ∧ (∀ z, K (1, z) = (CubePlus.restrictHocolim R.diagram {v, w} hS).pt) ∧
        ∀ u, K (u, (CubePlus.restrictHocolim R.diagram {v, w} hS).pt) =
          (CubePlus.restrictHocolim R.diagram {v, w} hS).pt := by
  have : Finite (F.map (composePath f.toPath).toLoc).carrier :=
    (F.map (composePath f.toPath).toLoc).finite
  obtain ⟨g, G₀, L, hg, hG0, hL0, hG1, hL1, hGpt, hLpt, hcomm⟩ :=
    BoxMap.exists_homotopy_of_bijective (F.map (composePath f.toPath).toLoc).source
      (F.map (composePath f.toPath).toLoc).target hsrc htgt (R.boxes f.toPath fun _ => 0)
  have hmap : ∀ a, R.diagram.map f.toPath (fun _ => 0, a) =
      BoxMap.induced (F.map (composePath f.toPath).toLoc).source
        (F.map (composePath f.toPath).toLoc).target (R.boxes f.toPath fun _ => 0) a :=
    fun a => R.map_eq f.toPath _ a
  exact CubePlus.exists_contraction_restrictHocolim_pair_of_identity f hvw hS R.diagram g hg G₀ L
    hG0 hL0 (fun y => (hG1 y).trans (hmap _).symm)
    (fun a => (hL1 a).trans (congrArg g (hmap a).symm)) hGpt hLpt
    (fun u a => ((hmap _).trans (hcomm u a)).trans (congrArg (fun b => G₀ (u, b)) (hmap a).symm))
    hid

/-- **Bijective correspondences along one coordinate: the realisation is contractible.** Let
`F` be a diagram in the Burnside category of the shape of the cube `2^n` and `i` a coordinate
such that, for every edge in the direction `i`, the source and the target map of the
correspondence of the edge are bijections. If the parts over the two ends of the edges in the
direction `i` of the realisations of the identity diagrams are contracted to their base points
by homotopies fixing the base points, then the space of the realisation of every spatial
refinement of `F` is contracted to its base point by a homotopy fixing the base point. -/
theorem exists_contraction_realization_of_bijective_of_identity (R : SpatialRefinement F k)
    (i : Fin n)
    (hbij : ∀ (s : Fin n → Bool), s i = false →
      ∀ f : (⟨⟨Function.update s i true⟩⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨⟨s⟩⟩,
        Function.Bijective (F.map f).source ∧ Function.Bijective (F.map f).target)
    (hid : ∀ (v w : Cube n) (hS : IsConvex ({v, w} : Set (Cube n))), v.vertex i = true →
      w.vertex = Function.update v.vertex i false →
      ∀ (Y : Type u) [TopologicalSpace Y] (y₀ : Y),
      ∃ KP : C(unitInterval × (CubePlus.restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).right,
          (CubePlus.restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).right),
        (∀ z, KP (0, z) = z) ∧
        (∀ z, KP (1, z) = (CubePlus.restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).pt) ∧
        ∀ u, KP (u, (CubePlus.restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).pt) =
          (CubePlus.restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).pt) :
    ∃ K : C(unitInterval × R.realization.space.right, R.realization.space.right),
      (∀ z, K (0, z) = z) ∧ (∀ z, K (1, z) = R.realization.space.pt) ∧
        ∀ u, K (u, R.realization.space.pt) = R.realization.space.pt := by
  refine CubePlus.exists_contraction_hocolim_extend_of_pairs R.diagram i
    R.hasCofibreSequences_diagram fun v w hS hv hw => ?_
  have hwi : w.vertex i = false := by rw [hw, Function.update_self]
  have hv' : v = ⟨Function.update w.vertex i true⟩ := by
    obtain ⟨v⟩ := v
    refine congrArg Cube.mk ?_
    rw [hw, Function.update_idem, ← hv, Function.update_eq_self]
  have hvw : v ≠ w := fun h => by
    rw [h, hwi] at hv
    exact Bool.false_ne_true hv
  subst hv'
  have f : (⟨Function.update w.vertex i true⟩ : Cube n) ⟶ w := ⟨⟨fun j => by
    change w.vertex j ≤ Function.update w.vertex i true j
    by_cases hj : j = i
    · rw [hj, hwi]
      exact Bool.false_le _
    · rw [Function.update_of_ne hj]⟩⟩
  obtain ⟨hsrc, htgt⟩ := hbij w.vertex hwi f.toLoc
  exact R.exists_contraction_restrictHocolim_pair_of_identity f hvw hS hsrc htgt
    (hid _ w hS hv hw)

end SpatialRefinement

end Burnside
