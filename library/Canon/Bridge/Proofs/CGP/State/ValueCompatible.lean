/-
Triples read by compatible triples are compatible.
-/
import Canon.Bridge.Proofs.CGP.Colours
import Canon.Bridge.Proofs.CGP.State.Value.Compatible
import Canon.Bridge.Proofs.CGP.State.ValueSurgery
import Canon.Lemmas.RibbonGraph.MeridianDisc

/-!
# Compatibility read back from a reading

On every ribbon of a drawn graph a small disc crosses the ribbon at an inner point.  Its boundary
is homologous to a meridian of the strand that reads the ribbon, so a triple is compatible as
soon as one of its readings is.

## Main results

* `CGP.IsTripleReading.isCompatible_of`: a triple with a compatible reading is compatible.
-/

open CategoryTheory Set AlgebraicTopology QuantumGroup UnrolledSl2 RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace CGP

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {Y : Canon.ColouredTriple r}
  {T : InManifold (WeightModuleB r) (Manifold.Orientation.ofOther Y.manifold.orientation)}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- **A triple with a compatible reading is compatible.** -/
theorem IsTripleReading.isCompatible_of (hY : IsTripleReading Y T w) (hc : Y.IsCompatible) :
    IsCompatible r T w := by
  obtain ⟨P, R, θ, rfl, hK, hd, hθ⟩ := hY.exists_isDiffeomorphic
  have hc' := hc.of_isDiffeomorphic hd
  refine isCompatible_graph_of_discs P fun ρ => ?_
  obtain ⟨p, u, v, hdisc, hn⟩ :=
    P.diagram.exists_isMeridianDisc ρ P.isOpen_nhd P.support_subset_nhd
  obtain ⟨μ, -, hμ⟩ := P.exists_isMeridian_of_isMeridianDisc hdisc hn
  refine ⟨p, u, v, μ, hdisc, hn, hμ, ?_⟩
  obtain ⟨s, hs, rfl, hmeet, hdet⟩ := hdisc
  let E := (R.embedded (weightLabelling P.diagram.colouring) P.isEmbeddingOn P.support_subset_nhd
    P.diagram.not_isFree_empty).1
  obtain ⟨a, t, ht, ha, hts⟩ := R.exists_strand_embedded (weightLabelling P.diagram.colouring)
    P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty ρ (Ioo_subset_Icc_self hs)
  have hti : t ∈ interior (E.domain a) := by
    rcases a with i | i
    · simp [Canon.EmbeddedRibbonGraph.domain]
    · refine mem_of_subset_of_mem (interior_maximal Ioo_subset_Icc_self isOpen_Ioo) ?_
      show t ∈ Ioo (0 : ℝ) 1
      rw [← dirParam_dirParam (P.diagram.graph.dir ρ) t, hts]
      exact dirParam_mem_Ioo hs
  let i : C(Circle, ↥E.imageᶜ) :=
    ⟨fun z => ⟨μ z, fun h => (μ z).2 (hK.subset h)⟩,
      (continuous_subtype_val.comp μ.continuous).subtype_mk _⟩
  have hvel := R.velocity_embedded (weightLabelling P.diagram.colouring) P.isEmbeddingOn
    P.support_subset_nhd P.diagram.not_isFree_empty ht
  rw [ha, hts] at hvel
  obtain ⟨ν, hν, hclass⟩ := Canon.EmbeddedRibbonGraph.exists_isMeridianLoop_of_chart E
    (o := Manifold.Orientation.ofOther Y.manifold.orientation) P.isOpen_nhd P.isEmbeddingOn.smooth
    P.injOn_chart P.preservesAt_chart hti (p := P.diagram.strand ρ s) (u := u) (v := v)
    (w := P.diagram.dirVel ρ s) (by simpa using hn 0 0 (by norm_num))
    (by rw [R.curve_embedded, ha, hts]) one_pos (by rw [one_smul]; exact hvel) hdet hn
    (fun x y hxy hm => by
      rw [R.image_embedded] at hm
      obtain ⟨q, hq, he⟩ := hm
      exact hmeet x y hxy (P.injOn_chart (P.support_subset_nhd hq) (hn x y hxy) he ▸ hq))
    (γ := i) hμ
  rw [Manifold.Orientation.toOther_ofOther] at hν
  have h := hc' a ν hν
  rw [← hclass] at h
  have hcol : E.strandColour a = Bridge.toOtherObj (P.diagram.colouring.ribbon ρ) :=
    (R.strandColour_embedded _ _ _ _ a).trans (congrArg (weightLabelling _).col ha)
  change Canon.UnrolledWeightModule.weightDegree (θ (Canon.loopHomologyClass i))
    (E.strandColour a) at h
  rw [hθ i μ fun _ => rfl, hcol] at h
  exact (Bridge.weightDegree_toOtherObj _ _).1 h

end CGP

end
