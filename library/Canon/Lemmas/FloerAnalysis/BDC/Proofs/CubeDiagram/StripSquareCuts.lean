/-
The discs and crosscuts of the squares of a layout in the model.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripSquareEnds

/-!
# The discs and crosscuts of the squares

In the model the square at a crossing is the inside of a closed disc, crossed by the points over
a segment from the under strand to the end of the gap.  The ends of this crosscut are inner points
of the two edges of the circle over the under strand at the corners.

## Main results

* `FloerAnalysis.BDC.StripLayout.IsModel.exists_disc_cut`: the disc and the crosscut.
* `FloerAnalysis.BDC.StripLayout.IsModel.mem_edgeArc_first`,
  `FloerAnalysis.BDC.StripLayout.IsModel.mem_edgeArc_second`: its ends.
-/

open Set Filter Topology Metric Manifold Manifold3 BranchedCover BranchedCover.BridgeModel

noncomputable section

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) (⊤ : ℕ∞) S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {F : H.CurveFrame o}

/-- The edge does not depend on the side from which it is seen. -/
theorem edgeArc_flipDart (a : Bool) (d : H.Dart) :
    F.edgeArc a (H.flipDart a d) = F.edgeArc a d := by
  obtain ⟨i, t, t', σ, v, hlt, hfree, hd, hd', he⟩ := F.exists_edgeArc_eq a d
  rw [he, edgeArc_eq hlt hfree hd.flip_side hd'.mem_times]

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

namespace FloerAnalysis.BDC

open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

namespace StripLayout.IsModel

open StripModel

variable {g : ℕ} {X : Type} {L : StripLayout g X} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {root : X}
  {s : Fin 2 → C(L.data.upperOff, Y)} {α β : Fin g → Circle → Y} {H : PointedHeegaardDiagram}
  {ι : H.surface → Y} (hM : L.IsModel π s α β H ι)
  (hπ : IsDoubleBranchedCover π L.data.carrier)
  (hs : ∀ i y, π (s i y) = (y : sphere _ _)) (hne : ∀ y, s 0 y ≠ s 1 y)
  (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ k, s k ⟨π y, hy⟩ = y)
  (hc : L.IsStripCircles π root s α β)

include hM hπ hs hne hall in
/-- **The disc of a square and its crosscut.** -/
theorem exists_disc_cut (F : (ownSystem H H.curves).CurveFrame H.orientation) {x : X}
    {d : (ownSystem H H.curves).Dart}
    (hreg : ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse d) =
      L.squareSet π s x) {y : ℝ} (hy : y ∈ Ioo (-(2 / 5)) 0) :
    ∃ (disc : closedBall (0 : ℂ) 1 → H.surface) (cut : ℝ → H.surface),
      IsEmbedding disc ∧
      disc '' {z | ‖(z : ℂ)‖ < 1} =
        (ownSystem H H.curves).regionSet (dartRegion F.isTransverse d) ∧
      ContinuousOn cut (Icc 0 1) ∧ InjOn cut (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        cut t ∈ (ownSystem H H.curves).regionSet (dartRegion F.isTransverse d)) ∧
      ι '' (cut '' Icc 0 1) = π ⁻¹' (L.stripPoint x '' segment ℝ ⟨0, y⟩ endPoint) ∧
      ι (cut 0) = L.onSheet s (parity (L.num x)) x ⟨0, y⟩ ∧
      ι (cut 1) = L.onSheet s (parity (L.num x + 1)) x ⟨0, y⟩ := by
  obtain ⟨G, hG, himage, hrange, hdiam⟩ := L.exists_squareDisc hs hne hall hπ x
  obtain ⟨γ, hγ, hγi, hγeq, hγsub, hγin, hγ0, hγ1⟩ := hdiam y hy
  have hinj := hM.isEmbedding.injective
  have hsub : range G ⊆ range ι := by
    rw [hrange]
    exact closure_minimal (hreg ▸ image_subset_range ι _)
      (isCompact_range hM.isEmbedding.continuous).isClosed
  have : Nonempty H.surface := by
    obtain ⟨v, -⟩ := hsub ⟨⟨0, by simp⟩, rfl⟩
    exact ⟨v⟩
  choose disc hdisc using fun z => hsub (mem_range_self z)
  have hcut : ∀ t ∈ Icc (0 : ℝ) 1, ι (Function.invFun ι (γ t)) = γ t := fun t ht =>
    Function.invFun_eq (hsub (hγsub (mem_image_of_mem γ ht)))
  have hcomp : ι ∘ disc = G := funext hdisc
  have hdc : Continuous disc :=
    hM.isEmbedding.isInducing.continuous_iff.2 (hcomp ▸ hG.continuous)
  refine ⟨disc, fun t => Function.invFun ι (γ t),
    IsEmbedding.of_comp hdc hM.isEmbedding.continuous (hcomp ▸ hG), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hinj.image_injective ?_
    rw [← image_comp, hcomp, himage, hreg]
  · rw [hM.isEmbedding.isInducing.continuousOn_iff]
    exact hγ.congr hcut
  · exact fun t ht t' ht' e => hγi ht ht' ((hcut t ht).symm.trans ((congrArg ι e).trans (hcut t' ht')))
  · intro t ht
    have h := hγin t ht
    rw [← hreg, ← hcut t (Ioo_subset_Icc_self ht)] at h
    exact hinj.mem_set_image.1 h
  · rw [← image_comp, hγeq]
    exact image_congr hcut
  · exact (hcut 0 (by norm_num)).trans hγ0
  · exact (hcut 1 (by norm_num)).trans hγ1

omit [T2Space Y] in
include hM hπ hs hc in
/-- An inner point of a piece of an alpha circle between two named crossings is an inner point of
the edge which leads from one to the other. -/
theorem mem_edgeArc_of_piece (F : (ownSystem H H.curves).CurveFrame H.orientation) {x : X}
    {i j j' : Fin 8} (hji : j ≠ i) (hji' : j' ≠ i) (hjj : j ≠ j') {P : Set Y}
    (hP : IsPreconnected P) (hPs : P ⊆ (⋃ a, range (α a)) \ ⋃ b, range (β b))
    (hPi : L.sitePoint π s x i ∈ closure P) (hPj : L.sitePoint π s x j ∈ closure P)
    (hQ : ∃ Q : Set Y, IsPreconnected Q ∧ Q.Nonempty ∧
      Q ⊆ (⋃ a, range (α a)) \ (⋃ b, range (β b)) ∧
      L.sitePoint π s x i ∈ closure Q ∧ L.sitePoint π s x j' ∈ closure Q)
    {d : (ownSystem H H.curves).Dart} (hd : ι d.1 = L.sitePoint π s x i)
    (hstep : ι (F.edgeStep true d).1 = L.sitePoint π s x j) {u : H.surface} (hu : ι u ∈ P) :
    u ∈ F.edgeArc true d \ (ownSystem H H.curves).crossings := by
  have hinj := hM.isEmbedding.injective
  have hsite := fun {k k' : Fin 8} (h : L.sitePoint π s x k = L.sitePoint π s x k') =>
    congrArg Prod.snd (L.sitePoint_injective hπ hs (a₁ := (x, k)) (a₂ := (x, k')) h)
  have hother : ι (F.edgeStep true ((ownSystem H H.curves).flipDart false d)).1 =
      L.sitePoint π s x j' := by
    refine ((hM.hasEnds_of_pieces hπ hs hc F (a := true) hji hji' hjj (fun k hk => ?_) d
      hd).resolve_right fun h => hjj (hsite (hstep.symm.trans h.1))).2
    rcases hk with rfl | rfl
    exacts [⟨P, hP, ⟨_, hu⟩, hPs, hPi, hPj⟩, hQ]
  have himg : ι '' (ι ⁻¹' P) = P :=
    image_preimage_eq_of_subset fun v hv => hM.iUnion_range_subset true (hPs hv).1
  have hcl : ∀ v, ι v ∈ closure P → v ∈ closure (ι ⁻¹' P) := fun v hv => by
    rw [hM.isEmbedding.isInducing.closure_eq_preimage_closure_image, himg]
    exact hv
  have hcr : ∀ v ∈ ι ⁻¹' P, v ∉ (ownSystem H H.curves).crossings := fun v hv h =>
    (hPs hv).2 ((hM.mem_crossings_iff v).1 h).2
  have hsub : ι ⁻¹' P ⊆ (ownSystem H H.curves).circleUnion true := fun v hv =>
    (hM.mem_circleUnion_iff true v).2 (hPs hv).1
  obtain ⟨⟨p, q⟩, hp, hmeet⟩ := CurveFrame.exists_inter_edgeArc (F := F) hsub hcr d.1.2
    (hcl _ (hd ▸ hPi))
  obtain rfl : p = d.1 := Subtype.ext hp
  have hL := CurveFrame.subset_edgeArc_of_isPreconnected
    (hM.isEmbedding.isInducing.isPreconnected_image.1 (himg.symm ▸ hP)) hsub hcr hmeet
  obtain ⟨w, hw, hwe⟩ := hM.exists_sitePoint hπ hs hc x j
  have hend : ι (F.edgeStep true (d.1, q)).1 = L.sitePoint π s x j := by
    rcases CurveFrame.eq_or_eq_of_mem_edgeArc
      (closure_minimal hL CurveFrame.isClosed_edgeArc (hcl w (hwe ▸ hPj))) hw with rfl | h
    · exact absurd (hsite (hwe.symm.trans hd)) hji
    · exact h ▸ hwe
  have hflip : ∀ e, (F.edgeStep true ((ownSystem H H.curves).flipDart true e)).1 =
      (F.edgeStep true e).1 := fun e => by
    rw [CurveFrame.edgeStep_flipDart]
    rfl
  have hj : ∀ (q₀ r : Fin 4), r = q₀ ∨ r = flipSide true q₀ ∨ r = flipSide false q₀ ∨
      r = flipSide true (flipSide false q₀) := by decide
  refine ⟨?_, hcr u hu⟩
  have hu' := hL hu
  rcases hj d.2 q with rfl | rfl | rfl | rfl
  · exact hu'
  · rwa [← CurveFrame.edgeArc_flipDart true d]
  · exact absurd (hsite (hend.symm.trans hother)) hjj
  · refine absurd (hsite (hend.symm.trans ?_)) hjj
    rw [← hother]
    exact congrArg ι (congrArg Subtype.val (hflip ((ownSystem H H.curves).flipDart false d)))

include hM hπ hs hne hall hc in
/-- **The first end of the crosscut.** -/
theorem mem_edgeArc_first (F : (ownSystem H H.curves).CurveFrame H.orientation) {x : X}
    {d : (ownSystem H H.curves).Dart} (hd : ι d.1 = L.sitePoint π s x 0)
    (hA : ι (F.edgeStep true d).1 = L.sitePoint π s x 1) {y : ℝ} (hy : y ∈ Ioo (-(2 / 5)) 0)
    {u : H.surface} (hu : ι u = L.onSheet s (parity (L.num x)) x ⟨0, y⟩) :
    u ∈ F.edgeArc true d \ (ownSystem H H.curves).crossings := by
  obtain ⟨P, hP, -, hPs, hP0, hP1, hPm⟩ := L.exists_alphaPiece_zero_one hπ hs hne hall hc x
  exact hM.mem_edgeArc_of_piece hπ hs hc F (i := 0) (j := 1) (j' := 6) (by decide) (by decide)
    (by decide) hP hPs hP0 hP1 (L.exists_alphaPiece hπ hs hne hall hc x (by simp)) hd hA
    (hu ▸ hPm y hy)

include hM hπ hs hne hall hc in
/-- **The second end of the crosscut.** -/
theorem mem_edgeArc_second (F : (ownSystem H H.curves).CurveFrame H.orientation) {x : X}
    {d : (ownSystem H H.curves).Dart} (hB : ι (F.edgeStep false d).1 = L.sitePoint π s x 2)
    (hC : ι (F.edgeStep true (F.edgeStep false d)).1 = L.sitePoint π s x 3) {y : ℝ}
    (hy : y ∈ Ioo (-(2 / 5)) 0) {u : H.surface}
    (hu : ι u = L.onSheet s (parity (L.num x + 1)) x ⟨0, y⟩) :
    u ∈ F.edgeArc true (F.edgeStep false d) \ (ownSystem H H.curves).crossings := by
  obtain ⟨P, hP, -, hPs, hP2, hP3, hPm⟩ := L.exists_alphaPiece_two_three hπ hs hne hall hc x
  exact hM.mem_edgeArc_of_piece hπ hs hc F (i := 2) (j := 3) (j' := 7) (by decide) (by decide)
    (by decide) hP hPs hP2 hP3 (L.exists_alphaPiece hπ hs hne hall hc x (by simp)) hB hC
    (hu ▸ hPm y hy)

end StripLayout.IsModel

end FloerAnalysis.BDC

end
