/-
A disc region without repeated crossings is a closed disc.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsRegionBoundary
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.ConformalChart

/-!
# The closed disc of a face

The half discs at the boundary of a disc region give barriers and boundary values for its
conformal map, which so extends to the closed disc.

## Main result

* `FloerAnalysis.Cells.CurvePair.exists_faceDisc`: the closed disc, its boundary on the edges of
  the orbit.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily

namespace FloerAnalysis.Cells

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

namespace CurvePair

variable {P : CurvePair S d}

/-- The closure of a disc region whose corners are at different crossings is a closed disc, and
the circle goes to the edges of its orbit. -/
theorem exists_faceDisc [CompactSpace S] [PreconnectedSpace S] {e : P.Dart}
    (hR : Nonempty (P.cornerRegion e ≃ₜ ball (0 : ℂ) 1)) (hinj : (P.face e).InjOn Prod.fst) :
    ∃ Φ : ℂ → S, ContinuousOn Φ (closedBall 0 1) ∧ InjOn Φ (closedBall 0 1) ∧
      Φ '' ball 0 1 = P.cornerRegion e ∧ Φ '' closedBall 0 1 = closure (P.cornerRegion e) ∧
      Φ '' sphere 0 1 = ⋃ a ∈ P.face e, P.edgePath a '' Icc 0 1 := by
  obtain ⟨h⟩ := hR
  set R := P.cornerRegion e
  have hRo : IsOpen R := P.isOpen_regionOf _
  set ψ : ℂ → S := Subtype.val ∘ (Homeomorph.unitBall.trans h.symm)
  have hψ : IsOpenEmbedding ψ :=
    hRo.isOpenEmbedding_subtypeVal.comp (Homeomorph.unitBall.trans h.symm).isOpenEmbedding
  have hψR : range ψ = R := by
    rw [(Homeomorph.unitBall.trans h.symm).surjective.range_comp, Subtype.range_coe]
  have hloc : HasBoundaryDiscs R := fun z hz => by
    obtain ⟨η, hc, hi, h0, hin, hfr, hnear⟩ := P.exists_halfDisc_of_mem_frontier ⟨h⟩ hinj hz
    exact exists_boundaryDisc_of_halfDisc hc hi h0
      (fun w hw him => hin w ⟨ball_subset_closedBall hw, him.le⟩ him)
      (fun w hw him => hfr w ⟨hw, him.ge⟩ him) hRo hnear
  obtain ⟨G, F, hGc, -, hFG, -, hG, hGb, hGs, -, -⟩ := exists_conformal_parametrisation_closure hψ
    hψR isClosed_closure.isCompact (P.closure_cornerRegion_ne_univ ⟨h⟩ hinj) hloc
  exact ⟨G, hGc, hG.injOn, hGb.image_eq, hG.image_eq,
    hGs.image_eq.trans (P.frontier_cornerRegion ⟨h⟩)⟩

end CurvePair

end FloerAnalysis.Cells
