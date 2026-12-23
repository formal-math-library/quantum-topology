/-
One-cycles near the curves of a bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.HomologyClass.SlitChain
import Canon.Lemmas.FoundationalLemmas.FixedPoints.EuclideanRetract
import Canon.Lemmas.SingularHomology.CurvePush

/-!
# One-cycles near the curves

A one-cycle near the curves of a bordered diagram and in the disc around the puncture is homologous
to the sum of a chain in the α-curves and this disc and a chain in the β-circles.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.exists_cycle_push_curves`: the sum.
-/

open Set Metric Topology SingularSubdivision Manifold.DeRhamPeriods

noncomputable section

namespace BorderedFloer.AnalyticBorderedDiagram

/-- A union of finitely many continuous images of a compact, locally path connected space is locally
path connected. -/
theorem locallyPathConnectedSpace_iUnion_range {X Y ι : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [LocallyPathConnectedSpace Y] [Finite ι] {f : ι → Y → X}
    (hf : ∀ i, Continuous (f i)) : LocallyPathConnectedSpace (⋃ i, range (f i)) := by
  let g : (Σ _ : ι, Y) → ⋃ i, range (f i) := fun p =>
    ⟨f p.1 p.2, mem_iUnion.2 ⟨p.1, mem_range_self p.2⟩⟩
  have hg : Continuous g := continuous_sigma fun i => (hf i).subtype_mk _
  have hsurj : Function.Surjective g := by
    rintro ⟨x, hx⟩
    obtain ⟨i, y, rfl⟩ := mem_iUnion.1 hx
    exact ⟨⟨i, y⟩, rfl⟩
  exact (hg.isClosedMap.isQuotientMap hg hsurj).locallyPathConnectedSpace

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

instance : LocallyPathConnectedSpace H.betaSet :=
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  locallyPathConnectedSpace_iUnion_range fun j => (H.circle_spec.1 j).1.isEmbedding.continuous

instance : LocallyPathConnectedSpace H.alphaSet := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have h : H.alphaSet = ⋃ i : Option (Fin H.alphaCount ⊕ Fin (2 * k)),
      range (i.elim (fun _ => H.puncture) (DomainFiniteness.alphaCurve H)) := by
    rw [iUnion_option, iUnion_sum, ← union_assoc]
    simp [alphaSet, DomainFiniteness.alphaCurve]
  rw [h]
  refine locallyPathConnectedSpace_iUnion_range ?_
  rintro (_ | i)
  · exact continuous_const
  · exact (DomainFiniteness.alphaCurve_spec H i).1.continuous

/-- **One-cycles near the curves.**  Let `F` be closed and off the curves.  A one-cycle near the
curves or in the disc of radius one quarter, off the slit and `F`, is homologous off these to the sum
of a chain in the α-curves and the disc of radius one half and a chain in the β-circles. -/
theorem exists_cycle_push_curves {F : Set H.Surface} (hF : IsClosed F)
    (hF' : Disjoint F (H.alphaSet ∪ H.betaSet)) :
    ∃ N, IsOpen N ∧ H.alphaSet ∪ H.betaSet ⊆ N ∪ H.endChart.symm '' ball 0 (1 / 4) ∧
      Disjoint N (H.slit ∪ F) ∧
      ∀ w ∈ chainsIn ((N ∪ H.endChart.symm '' ball 0 (1 / 4)) \ (H.slit ∪ F)) 1,
        sbdry H.Surface 0 w = 0 →
          ∃ c ∈ chainsIn (H.slit ∪ F)ᶜ 2,
            ∃ a ∈ chainsIn ((H.alphaSet ∪ H.innerDisc) \ (H.slit ∪ F)) 1,
              ∃ b ∈ chainsIn (H.betaSet \ (H.slit ∪ F)) 1,
                w = sbdry H.Surface 1 c + a + b := by
  have hsub : closedBall (0 : ℂ) (1 / 4) ⊆ H.endChart.target := fun z hz =>
    H.mem_endChart_target ((mem_closedBall_zero_iff.1 hz).trans (by norm_num))
  refine exists_cycle_push ?_ (DomainFiniteness.isClosed_alphaSet H)
    (DomainFiniteness.isClosed_betaSet H) (H.isClosed_slit.union hF)
    (H.endChart.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hsub))
    H.isOpen_innerDisc ?_ ?_
  · exact FoundationalLemmas.FixedPoints.isEuclideanNeighborhoodRetract_of_exists_chart H.Surface 2
      H.exists_chart
  · have hc : IsClosed (H.endChart.symm '' closedBall 0 (1 / 4)) :=
      ((isCompact_closedBall (0 : ℂ) (1 / 4)).image_of_continuousOn
        (H.endChart.continuousOn_symm.mono hsub)).isClosed
    exact (closure_minimal (image_mono ball_subset_closedBall) hc).trans
      (image_mono (closedBall_subset_ball (by norm_num)))
  · refine disjoint_left.2 ?_
    rintro x (⟨r, hr, rfl⟩ | hx) ⟨hc, hD⟩
    · have hr0 : 0 < r := hr.1.lt_of_ne fun h => hD ⟨r, by simp [← h], rfl⟩
      obtain ⟨hs, hA⟩ := DomainFiniteness.baseRay_subset H ⟨r, ⟨hr0, by linarith [hr.2]⟩, rfl⟩
      exact hc.elim hA fun hB => disjoint_left.1 disjoint_betaSet_source hB hs
    · exact disjoint_left.1 hF' hx hc

end BorderedFloer.AnalyticBorderedDiagram
