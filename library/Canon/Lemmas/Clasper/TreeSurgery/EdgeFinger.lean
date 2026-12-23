/-
The finger of an edge in a manifold.
-/
import Canon.Lemmas.Clasper.TreeSurgery.Tame
import Canon.Lemmas.Clasper.TreeSurgery.Zones

/-!
# The finger of an edge in a manifold

Pushed through the chart of an edge, the finger isotopy agrees at its end with the surgery map of
the edge outside the cylinder of the near end and the tube of the far end.  It can be chosen to
avoid the tube of either other slot at the near constituent.

## Main results

* `Clasper.TreeSurgery.PlaceSystem.exists_edgeFinger`: the isotopy.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper.TreeSurgery.PlaceSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {ι V : Type*} (S : PlaceSystem o ι V)

/-- The inner cylinder of an end in the domain of the chart of the edge. -/
theorem innerCylinder_subset_diskLeafDomain : innerCylinder ⊆ diskLeafDomain :=
  innerCylinder_subset.trans endCylinder_subset_diskLeafDomain

/-- The chart of an edge carries the flipped image of a set kept by turning over into the image
of that set under the chart of the far end. -/
theorem edgeChart_image_flip (x : ι) {A : Set (ℝ × ℂ)} (hA : A ⊆ diskLeafDomain)
    (ht : ∀ q ∈ A, turn (S.twist x) q ∈ A) :
    S.edgeChart x '' (stdFlip false '' A) ⊆ S.chart (S.partner x) '' A := by
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  exact ⟨_, ht q hq, (S.edgeChart_stdFlip x (hA hq)).symm⟩

variable {S} {x : ι} {f : M → M}

/-- Outside the tube of the near end and the cylinder at the far end the map of an edge is the
identity. -/
theorem IsEdgeMap.apply_of_notMem (hf : S.IsEdgeMap x f) {p : M}
    (h₁ : p ∉ S.chart x '' tubeRegion)
    (h₂ : p ∉ S.chart (S.partner x) '' cylinder (9 / 10) (206 / 100)) : f p = p := by
  refine hf.2 p ?_
  rintro ⟨q, hq | hq, rfl⟩
  · exact h₁ ⟨q, hq, (S.edgeChart_of_mem x
      (innerCylinder_subset_diskLeafDomain (tubeRegion_subset_innerCylinder hq))).symm⟩
  · exact h₂ (S.edgeChart_image_flip x (edgeCylinder_subset.trans endCylinder_subset_diskLeafDomain)
      (fun r hr => turn_mem_cylinder _ hr) (mem_image_of_mem _ hq))

/-- A moved point off the two tubes stays in the tube of the near end or the cylinder at the far
end. -/
theorem IsEdgeMap.apply_mem (hf : S.IsEdgeMap x f) {p : M} (h₁ : p ∉ S.chart x '' tubeRegion)
    (h₂ : p ∉ S.chart (S.partner x) '' tubeRegion) :
    f p = p ∨ f p ∈ S.chart x '' tubeRegion ∪
      S.chart (S.partner x) '' cylinder (9 / 10) (206 / 100) := by
  by_cases hp : p ∈ S.edgeChart x '' edgeSupport
  · obtain ⟨q, hq, rfl⟩ := hp
    have hc : q ∉ claspCores := by
      rw [mem_claspCores]
      rintro (⟨t, ht⟩ | ⟨t, ht⟩)
      · have hm := stdTube_mem_tubeRegion t (w := 0) (by norm_num)
        rw [ht] at hm
        exact h₁ ⟨q, hm, (S.edgeChart_of_mem x (innerCylinder_subset_diskLeafDomain
          (tubeRegion_subset_innerCylinder hm))).symm⟩
      · have hm := stdTube_mem_tubeRegion t (w := 0) (by norm_num)
        exact h₂ (S.edgeChart_image_flip x
          (tubeRegion_subset_innerCylinder.trans innerCylinder_subset_diskLeafDomain)
          (fun r hr => turn_mem_tubeRegion _ hr) ⟨q, ⟨_, hm, ht⟩, rfl⟩)
    right
    rw [hf.1 q (edgeSupport_subset_edgeDomain hq) hc]
    rcases claspSurgery_mapsTo hq hc with h | h
    · exact Or.inl ⟨_, h, (S.edgeChart_of_mem x (innerCylinder_subset_diskLeafDomain
        (tubeRegion_subset_innerCylinder h))).symm⟩
    · exact Or.inr (S.edgeChart_image_flip x
        (edgeCylinder_subset.trans endCylinder_subset_diskLeafDomain)
        (fun r hr => turn_mem_cylinder _ hr) (mem_image_of_mem _ h))
  · exact Or.inl (hf.2 p hp)

variable (S)
variable [IsManifold I ∞ M] [T2Space M] [CompleteSpace E]

/-- **The finger of an edge.**  An isotopy, read through the chart of the edge and inside the
inner cylinders of its ends, ends at the map of the edge off the cylinder of the near end and
the tube of the far end, and avoids the tube at a chosen other slot of the near constituent. -/
theorem exists_edgeFinger (x : ι) {σ : Fin 3} (hσ : σ ≠ 0) :
    ∃ (k : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) (kM : SupportedIsotopy I M),
      k.support ⊆ edgeDomain ∧ kM.support = S.edgeChart x '' k.support ∧
      (∀ t, ∀ q ∈ edgeDomain, kM.toFun t (S.edgeChart x q) = S.edgeChart x (k.toFun t q)) ∧
      kM.support ⊆ S.chart x '' innerCylinder ∪ S.chart (S.partner x) '' innerCylinder ∧
      (∀ u, S.con u = S.con x → S.slot u - S.slot x = σ →
        Disjoint kM.support (S.chart u '' tubeRegion)) ∧
      ∀ f, S.IsEdgeMap x f → ∀ p, p ∉ S.chart x '' endCylinder →
        p ∉ S.chart (S.partner x) '' tubeRegion → kM.toFun 1 p = f p := by
  obtain ⟨k, hkB, hkT, hk1⟩ := exists_fingerIsotopy hσ
  obtain ⟨hsm, hinj, hspec⟩ := S.edgeChart_spec x
  have hkd : k.support ⊆ edgeDomain := hkB.trans (union_subset_union
    innerCylinder_subset_diskLeafDomain (image_mono innerCylinder_subset_diskLeafDomain))
  obtain ⟨kM, hks, hkM, -⟩ := k.exists_push isOpen_edgeDomain
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hsm hinj
    (fun q hq => by
      obtain ⟨e, he, -⟩ := (hspec q hq).1
      exact funext he ▸ e.bijective) hkd
  refine ⟨k, kM, hkd, hks, hkM, ?_, fun u hu hσu => ?_, fun f hf p hp₁ hp₂ => ?_⟩
  · rw [hks]
    refine (image_mono hkB).trans ?_
    rw [image_union]
    refine union_subset_union ?_ (S.edgeChart_image_flip x innerCylinder_subset_diskLeafDomain
      fun r hr => turn_mem_cylinder _ hr)
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq, (S.edgeChart_of_mem x (innerCylinder_subset_diskLeafDomain hq)).symm⟩
  · rw [hks, disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨r, hr, he⟩
    have hrd := innerCylinder_subset_diskLeafDomain (tubeRegion_subset_innerCylinder hr)
    rcases hkB hq with hqB | ⟨q', hq', rfl⟩
    · rw [S.edgeChart_of_mem x (innerCylinder_subset_diskLeafDomain hqB)] at he
      have e := (S.chart_eq_iff_of_con_eq hu.symm (innerCylinder_subset_diskLeafDomain hqB)
        hrd).1 he.symm
      rw [hσu] at e
      exact disjoint_left.1 hkT hq ⟨r, hr, e.symm⟩
    · rw [S.edgeChart_stdFlip x (innerCylinder_subset_diskLeafDomain hq')] at he
      have hne : S.con u ≠ S.con (S.partner x) := fun e =>
        S.con_partner_ne x (e.symm.trans hu)
      obtain ⟨e, -, -⟩ := S.eq_partner_of_endCylinder hne
        (innerCylinder_subset (tubeRegion_subset_innerCylinder hr))
        (innerCylinder_subset (turn_mem_cylinder _ hq')) he
      refine hσ ?_
      have e' := congrArg S.partner e
      rw [S.partner_partner, S.partner_partner] at e'
      rw [← hσu, ← e', sub_self]
  · by_cases hr : p ∈ S.edgeChart x '' edgeDomain
    · obtain ⟨q, hq, rfl⟩ := hr
      have h1 : q ∉ endCylinder := fun h =>
        hp₁ ⟨q, h, (S.edgeChart_of_mem x (endCylinder_subset_diskLeafDomain h)).symm⟩
      have h2 : q ∉ stdFlip false '' tubeRegion := fun h =>
        hp₂ (S.edgeChart_image_flip x
          (tubeRegion_subset_innerCylinder.trans innerCylinder_subset_diskLeafDomain)
          (fun r hr => turn_mem_tubeRegion _ hr) (mem_image_of_mem _ h))
      have hc : q ∉ claspCores := by
        rw [mem_claspCores]
        rintro (⟨t, ht⟩ | ⟨t, ht⟩)
        · refine h1 (ht ▸ ?_)
          exact innerCylinder_subset (tubeRegion_subset_innerCylinder
            (stdTube_mem_tubeRegion t (by norm_num)))
        · exact h2 ⟨_, stdTube_mem_tubeRegion t (w := 0) (by norm_num), ht⟩
      rw [hkM 1 q hq, hf.1 q hq hc, hk1 q h1 h2]
    · rw [kM.fixed 1 p fun h => hr (image_mono hkd (hks ▸ h)),
        hf.2 p fun h => hr (image_mono edgeSupport_subset_edgeDomain h)]

end Clasper.TreeSurgery.PlaceSystem
