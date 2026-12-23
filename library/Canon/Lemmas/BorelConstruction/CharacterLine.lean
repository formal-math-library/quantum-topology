/-
Maps between the Borel constructions of equivariant line bundles.
-/
import Canon.Lemmas.BorelConstruction.LineAtlas
import Canon.Lemmas.OpenCochains.Naturality

/-!
# Maps of equivariant line bundles

An equivariant map of line bundles that is linear and injective on each fibre gives such a map
between the Borel constructions, and so pulls the Euler class back to the Euler class.

## Main results

* `BorelChart.isFibrewise_mapSpace`: an equivariant fibrewise map gives one between Borel
  constructions.
* `BorelChart.map_euler`: it pulls the Euler class back.
-/

open MilnorJoin MulAction Set Topology OpenCochains AlgebraicTopology

namespace BorelChart

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X X' W W' : Type}
  [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace X'] [TopologicalSpace W']
  [MulAction G X] [MulAction G W] [MulAction G X'] [MulAction G W'] [ContinuousSMul G X]
  [ContinuousSMul G W] [ContinuousSMul G X'] [ContinuousSMul G W'] {q : C(W, X)} {q' : C(W', X')}
  {D : Set W} {D' : Set W'} {A : LineAtlas q D} {A' : LineAtlas q' D'}
  (hq : ∀ (g : G) w, q (g • w) = g • q w) (hD : ∀ (g : G) w, g • w ∈ D ↔ w ∈ D)
  (hA : IsLinear (G := G) A) (hq' : ∀ (g : G) w, q' (g • w) = g • q' w)
  (hD' : ∀ (g : G) w, g • w ∈ D' ↔ w ∈ D') (hA' : IsLinear (G := G) A')

/-- An equivariant fibrewise map gives one between Borel constructions. -/
theorem isFibrewise_mapSpace {F : C(W', W)} (hF : LineAtlas.IsFibrewise A A' F)
    (hFG : ∀ (g : G) w, F (g • w) = g • F w) :
    LineAtlas.IsFibrewise (lineAtlas A hq hD hA) (lineAtlas A' hq' hD' hA')
      (mapSpace F hFG) := fun n y => by
  obtain ⟨j, x, g, hg, h⟩ := hF n.unpair.2 ⟨fibreCoord n.unpair.1 ⟨y.1, y.2.1⟩, y.2.2⟩
  obtain ⟨m, y', a, ha, h'⟩ :=
    exists_pairFibre_eq A hq hD hA (normalRep n.unpair.1 ⟨_, y.2.1⟩) j x g hg
  refine ⟨m, y', a, ha, (ContinuousMap.ext fun z => ?_).trans h'⟩
  exact congrArg
    (fun t : C(ℂ, W) => BorelConstruction.mk (normalRep n.unpair.1 ⟨_, y.2.1⟩) (t z)) h

omit [IsTopologicalGroup G] [ContinuousSMul G X] [ContinuousSMul G W] [ContinuousSMul G X']
  [ContinuousSMul G W'] in
/-- A map of Borel constructions respects the classes of the pairs in the subsets. -/
theorem mapsTo_mapSpace {F : C(W', W)} (hFG : ∀ (g : G) w, F (g • w) = g • F w)
    (hFD : MapsTo F D' D) : MapsTo (mapSpace F hFG) (subset (G := G) D') (subset (G := G) D) := by
  rintro _ ⟨⟨e, w⟩, hw, rfl⟩
  exact ⟨(e, F w), ⟨trivial, hFD hw.2⟩, rfl⟩

/-- An equivariant fibrewise map pulls the Euler class back to the Euler class. -/
theorem map_euler {R : Type} [CommRing R] {F : C(W', W)} (hF : LineAtlas.IsFibrewise A A' F)
    (hFG : ∀ (g : G) w, F (g • w) = g • F w) (hFD : MapsTo F D' D) {f : C(X', X)}
    (hfG : ∀ (g : G) x, f (g • x) = g • f x) (hf : ∀ w, q (F w) = f (q' w)) :
    singularCohomologyB.map R R 2 (mapSpace f hfG) ((lineAtlas A hq hD hA).euler R) =
      (lineAtlas A' hq' hD' hA').euler R := by
  refine LineAtlas.map_euler (isFibrewise_mapSpace hq hD hA hq' hD' hA' hF hFG)
    (mapsTo_mapSpace hFG hFD) (ContinuousMap.ext fun y => ?_)
  obtain ⟨e, w, rfl⟩ := exists_mk y
  exact congrArg (BorelConstruction.mk e) (hf w)

end BorelChart
