/-
Regions of the model of a layout at their corners.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.DartClosure
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripCornerCircles
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripCorners

/-!
# Regions at corners

A set which is open in the surface, connected, off the circles and closed off them is the image of
a region of the model.  If near a corner it is one open quadrant in the coordinates of a sheet,
then exactly one dart there has it as its region.

## Main results

* `FloerAnalysis.BDC.StripLayout.IsModel.image_regionSet_eq`.
* `FloerAnalysis.BDC.StripLayout.IsModel.exists_regionDart`.
-/

open Set Filter Topology Manifold Manifold3 BranchedCover BranchedCover.BridgeModel
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.BDC.StripLayout.IsModel

open StripModel Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {g : ℕ} {X : Type} {L : StripLayout g X} {Y : Type*} [TopologicalSpace Y]
  {π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {root : X}
  {s : Fin 2 → C(L.data.upperOff, Y)} {α β : Fin g → Circle → Y} {H : PointedHeegaardDiagram}
  {ι : H.surface → Y} (hM : L.IsModel π s α β H ι)
include hM

theorem continuous_proj_mem (u : H.surface) : π (ι u) ∈ equator :=
  hM.range_eq.le (mem_range_self u)

/-- **A region of the model.** -/
theorem image_regionSet_eq {P : Set Y}
    (hoff : P ⊆ π ⁻¹' equator \ ((⋃ a, range (α a)) ∪ ⋃ a, range (β a)))
    (hconn : IsPreconnected P) (hopen : ∃ V, IsOpen V ∧ P = V ∩ π ⁻¹' equator)
    (hcl : closure P ∩ (π ⁻¹' equator \ ((⋃ a, range (α a)) ∪ ⋃ a, range (β a))) ⊆ P)
    {R : (ownSystem H H.curves).Region} {u : H.surface}
    (hu : u ∈ (ownSystem H H.curves).regionSet R) (huP : ι u ∈ P) :
    ι '' (ownSystem H H.curves).regionSet R = P := by
  have himg : ι '' (ι ⁻¹' P) = P :=
    image_preimage_eq_of_subset fun y hy => hM.range_eq.ge (hoff hy).1
  have hsub : ι ⁻¹' P ⊆ (ownSystem H H.curves).complement := fun v hv => by
    rw [hM.mem_complement_iff]
    exact not_or.1 (hoff hv).2
  obtain ⟨V, hV, rfl⟩ := hopen
  rw [← himg]
  refine congrArg (ι '' ·) (regionSet_eq_of_isOpen ?_ ?_ hsub ?_ huP hu)
  · rw [show ι ⁻¹' (V ∩ π ⁻¹' equator) = ι ⁻¹' V from
      inter_eq_left.2 fun v _ => hM.continuous_proj_mem v]
    exact hV.preimage hM.isEmbedding.continuous
  · exact hM.isEmbedding.isInducing.isPreconnected_image.1 (himg.symm ▸ hconn)
  · rintro v ⟨hv, hvc⟩
    refine hcl ⟨?_, hM.continuous_proj_mem v, ?_⟩
    · exact closure_mono (image_preimage_subset ι _) <|
        image_closure_subset_closure_image hM.isEmbedding.continuous (mem_image_of_mem ι hv)
    · exact not_or.2 ((hM.mem_complement_iff v).1 hvc)

variable [T2Space Y]

/-- **The dart of a region at a corner.** -/
theorem exists_regionDart (hπ : IsDoubleBranchedCover π L.data.carrier)
    (hs : ∀ i y, π (s i y) = (y : Metric.sphere _ _)) (hne : ∀ y, s 0 y ≠ s 1 y)
    (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ k, s k ⟨π y, hy⟩ = y)
    (hc : L.IsStripCircles π root s α β)
    (F : (ownSystem H H.curves).CurveFrame H.orientation) (x : X) (k : Fin 6) {P : Set Y}
    (hP : ∀ (R : (ownSystem H H.curves).Region) (u : H.surface),
      u ∈ (ownSystem H H.curves).regionSet R → ι u ∈ P →
        ι '' (ownSystem H H.curves).regionSet R = P)
    {q₀ : Fin 4} {U : Set ℂ} (hU : U ∈ 𝓝 (sitePlace (k.castLE (by norm_num))))
    (hmem : ∀ w ∈ U,
      (cornerMap k w ∈ openQuadrant q₀ →
        L.onSheet s (siteSheet (L.num x) (k.castLE (by norm_num))) x w ∈ P) ∧
      (L.onSheet s (siteSheet (L.num x) (k.castLE (by norm_num))) x w ∈ P →
        cornerMap k w 0 ≠ 0 → cornerMap k w 1 ≠ 0 → cornerMap k w ∈ openQuadrant q₀)) :
    ∃ D : Fin 4 → (ownSystem H H.curves).Dart,
      (∀ q, ι (D q).1 = L.sitePoint π s x (k.castLE (by norm_num))) ∧
      (∀ a q, D (flipSide a q) = (ownSystem H H.curves).flipDart a (D q)) ∧
      (∀ q, ∀ᶠ w in 𝓝 (sitePlace (k.castLE (by norm_num))), cornerMap k w ∈ openQuadrant q →
        L.onSheet s (siteSheet (L.num x) (k.castLE (by norm_num))) x w ∈
          ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse (D q))) ∧
      ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse (D q₀)) = P ∧
      ∀ d : (ownSystem H H.curves).Dart, ι d.1 = L.sitePoint π s x (k.castLE (by norm_num)) →
        ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse d) = P → d = D q₀ := by
  set z := sitePlace (k.castLE (by norm_num : (6 : ℕ) ≤ 8)) with hz
  have hev := L.eventually_mem_circles_corner hs hne hc x k
  obtain ⟨D, hD, hDall, hflip, hquad⟩ := hM.exists_corner hs hne hπ hall F (cornerMap k)
    (cornerMap_sitePlace k) (sitePlace_small k)
    (notMem_of_cornerWindow (e := L.turn x) (mem_of_mem_nhds (cornerWindow_mem_nhds k))).2.1
    (hev.mono fun w hw => hw.1) (hev.mono fun w hw => hw.2)
  have hpt : L.sitePoint π s x (k.castLE (by norm_num)) =
      L.onSheet s (siteSheet (L.num x) (k.castLE (by norm_num))) x z :=
    L.sitePoint_of_ne π s fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
  have hq₀ : ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse (D q₀)) = P := by
    obtain ⟨w, hq, hwU, hw⟩ := ((frequently_openQuadrant (cornerMap k) (cornerMap_sitePlace k)
      q₀).and_eventually ((eventually_mem_set.2 hU).and (hquad q₀))).exists
    obtain ⟨u, hu, hue⟩ := hw hq
    exact hP _ u hu (hue ▸ (hmem w hwU).1 hq)
  refine ⟨D, fun q => (hD q).trans hpt.symm, hflip, hquad, hq₀, fun d hd hR => ?_⟩
  obtain ⟨q, rfl⟩ := hDall d (hd.trans hpt)
  obtain ⟨w, hq, hwU, hw⟩ := ((frequently_openQuadrant (cornerMap k) (cornerMap_sitePlace k)
    q).and_eventually ((eventually_mem_set.2 hU).and (hquad q))).exists
  have h0 : cornerMap k w 0 ≠ 0 ∧ cornerMap k w 1 ≠ 0 :=
    ⟨(mul_ne_zero_iff.1 hq.1.ne').1, (mul_ne_zero_iff.1 hq.2.ne').1⟩
  rw [eq_of_mem_openQuadrant hq ((hmem w hwU).2 (hR.le (hw hq)) h0.1 h0.2)]

end FloerAnalysis.BDC.StripLayout.IsModel

end
