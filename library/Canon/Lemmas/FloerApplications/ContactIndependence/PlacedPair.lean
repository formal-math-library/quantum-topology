/-
The circles of a placed connected sum with a torus are old ones with a pair appended.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.AppendedPair
import Canon.Lemmas.FloerTheory.ConjugationDegree.PlacedMap

/-!
# The circles of a placed connected sum

The surface of a diagram without the disc of a stabilisation lies in the surface of the
stabilisation.  The circles there are the old ones, carried, with the two new ones appended.

## Main definitions

* `Supplements.ContactIndependence.placedPart`: the old surface without the disc.

## Main results

* `Supplements.ContactIndependence.isAppendedPair_placedPart`: the circles.
-/

open scoped Manifold ContDiff
open Set Function Metric FloerAnalysis HeegaardFloer
open FloerTheory.ConjugationDegree FloerTheory.NaturalityStabilisation

noncomputable section

namespace Supplements.ContactIndependence

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)}

/-- The disc of a stabilisation is compact. -/
theorem isCompact_disc (K : StabilisationDatum D J) :
    IsCompact (K.chart.symm '' closedBall 0 1) :=
  (isCompact_closedBall 0 1).image_of_continuousOn
    (K.chart.continuousOn_symm.mono K.closedBall_subset)

/-- The old surface without the disc of the stabilisation, in the placed connected sum. -/
def placedPart (h : K.ConnectedSum ε ≃ₜ D'.Surface) : OpenPartialHomeomorph D.Surface D'.Surface :=
  (placedMap h).restrOpen _ (isCompact_disc K).isClosed.isOpen_compl

variable {h : K.ConnectedSum ε ≃ₜ D'.Surface}

theorem placedPart_source : (placedPart h).source = (K.chart.symm '' closedBall 0 1)ᶜ := by
  rw [placedPart, OpenPartialHomeomorph.restrOpen_source]
  exact inter_eq_right.2 fun q hq => mem_placedMap_source hq

/-- **The circles of a placed connected sum** are the old ones with the two new ones appended. -/
theorem isAppendedPair_placedPart (hh : K.IsPlacedBy ε D' J' h) :
    IsAppendedPair (placedPart h) (h '' (K.newPart ε).target)
      (h ∘ K.newPart ε '' range K.lowerCircle) (h ∘ K.newPart ε '' range K.upperCircle)
      (h (K.newPart ε K.crossing)) D.lower D.upper D'.lower D'.upper := by
  set e := placedPart h
  have he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source :=
    (mdifferentiableOn_placedMap hh).mono inter_subset_left
  have hnew : ∀ {c : Circle → K.Torus}, range c ⊆ range K.lowerCircle ∪ range K.upperCircle →
      h ∘ K.newPart ε '' range c ⊆ h '' (K.newPart ε).target := by
    rintro c hc _ ⟨t, ht, rfl⟩
    exact mem_image_of_mem h ((K.newPart ε).map_source (mem_newPart_source (hc ht)))
  have hold : ∀ {a : Circle → D.Surface},
      range a ⊆ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i) → range a ⊆ e.source :=
    fun ha q hq => placedPart_source.ge (notMem_disc (ha hq))
  exact
    { contMDiffOn := contMDiffOn_omega e.open_source he
      contMDiffOn_symm := contMDiffOn_omega e.open_target
        (RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn e.open_source e.open_target he
          e.bijOn e.invOn e.continuousOn_symm)
      isOpen := h.isOpenMap _ (K.newPart ε).open_target
      disjoint := by
        refine disjoint_left.2 ?_
        rintro q hq ⟨u, hu, huq⟩
        have hs := e.map_target hq
        refine placedPart_source.le hs (mem_disc_of_eq hs.1 ((K.newPart ε).map_target hu) ?_).1
        rw [(K.newPart ε).right_inv hu, huq]
        exact e.right_inv hq
      lower_new := hnew subset_union_left
      upper_new := hnew subset_union_right
      inter_eq := by
        rw [image_comp, image_comp, ← image_inter h.injective,
          ← ((K.newPart ε).injOn.mono (union_subset (fun t ht => mem_newPart_source (Or.inl ht))
            fun t ht => mem_newPart_source (Or.inr ht))).image_inter subset_union_left
              subset_union_right, K.inter_eq, image_singleton, image_singleton]
      lower_source := fun i => hold fun q hq => Or.inl (mem_iUnion.2 ⟨i, hq⟩)
      upper_source := fun i => hold fun q hq => Or.inr (mem_iUnion.2 ⟨i, hq⟩)
      lower_eq := hh.2.2.2.1
      upper_eq := hh.2.2.2.2.1 }

end Supplements.ContactIndependence

end
