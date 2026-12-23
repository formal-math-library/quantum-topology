import Canon.Bridge.Proofs.Export.CGP.SpaceTurn
import Canon.Bridge.Proofs.Export.CGP.SpaceUnion
import Canon.Export.CGP.ExistsUnitBundle.Statements

/-!
# A straight bundle near the twist wall: proof

Proof of the statement in `Statements`.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open QuantumGroup UnrolledSl2

namespace Export

open Canon (IsIsotopicToIdIn fullTwist)

attribute [local instance 0] ContMDiffAdd.toIsManifold CompletePartialOrder.toPartialOrder
  CompletePartialOrder.toOrderBot TopCat.of.chartedSpace

/-- **Unit bundle.**

Route: the isotopy onto a straight bundle is `Export.exists_bundle_image`, from the other
part of the library's `Canon.ClosedEmbeddedRibbonGraph.exists_isDiscBundle`, a shear of the framings and a
quarter turn; the twist images exist by `Export.SpaceImages.exists_isImage_fullTwist` and are
isotopic by `Canon.exists_isIsotopicToIdIn_fullTwist`, which pushes the isotopy through the twist;
the unions exist by `Export.SpaceUnion.exists_isUnionWithLink` and are carried to one another by
`Export.SpaceUnion.isImage_isUnionWithLink`, as the isotopy fixes a neighbourhood of the circle. -/
theorem exists_unit_bundle_proved {r : ℕ} [NeZero r]
    (R R' : RibbonGraphB.InManifold (WeightModuleB r) (Manifold.Orientation.euclidean 3))
    (hR : Disjoint R.support twistWall) (k : ℤ) (hR' : IsImageUnder (wallTwist k) R R') :
    ∃ (s : List (WeightModuleB r × Bool))
      (T T' : RibbonGraphB.InManifold (WeightModuleB r) (Manifold.Orientation.euclidean 3)),
      IsStraightBundle T s {p | p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2} 1 (-2) 2 ∧
      IsImageUnder (wallTwist k) T T' ∧
      RibbonSkein.EmbeddedRibbonGraph.Isotopic R' T' ∧
      (∃ h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        IsIsotopicToIdOff (𝓡 3) twistWall h ∧ IsImageUnder h R T) ∧
      ∀ (m : ℕ) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m),
        (∀ i t, L.toFun i t 0 ^ 2 + L.toFun i t 1 ^ 2 = 1 ∧ L.toFun i t 2 = 0) →
        ∀ c : Fin m → WeightModuleB r,
          (∃ A, IsUnionWithLink R L c A) ∧ (∃ B, IsUnionWithLink T L c B) ∧
            ∀ A B, IsUnionWithLink R L c A → IsUnionWithLink T L c B →
              RibbonSkein.EmbeddedRibbonGraph.Isotopic A B := by
  have htw : wallTwist k = fullTwist k := rfl
  rw [IsImageUnder, htw] at hR'
  obtain ⟨h, s, T, hh, hT, hTw, hb⟩ := exists_bundle_image hR
  obtain ⟨T', hT', -⟩ := SpaceImages.exists_isImage_fullTwist k hTw
  obtain ⟨H, hH, hHf⟩ := Canon.exists_isIsotopicToIdIn_fullTwist k hh
  have hoff : ∀ x ∈ R.support, x ∉ twistWall := fun x hx => disjoint_left.1 hR hx
  have hdiff : ∀ {x}, x ∉ twistWall → MDifferentiableAt (𝓡 3) (𝓡 3) (fullTwist k) x :=
    fun hx => (Canon.contDiffAt_fullTwist k hx).contMDiffAt.mdifferentiableAt (by simp)
  have hH' : RibbonGraphB.InManifold.IsImage H R' T' := by
    refine SpaceImages.isImage_of_comp hR'
      (SpaceImages.isImage_congr
        (SpaceImages.isImage_comp hT hT' (fun x _ => hh.contMDiff.mdifferentiable (by simp) x)
          fun x hx => hdiff (hh.mapsTo (hoff x hx)))
        fun x hx => ?_)
      (fun x hx => hdiff (hoff x hx)) fun x _ => hH.contMDiff.mdifferentiable (by simp) _
    filter_upwards [SpaceImages.isClosed_twistWall.isOpen_compl.mem_nhds (hoff x hx)] with y hy
    exact (hHf y hy).symm
  refine ⟨s, T, T', hb, hT', SpaceImages.isotopic_of_isImage hH hH', ?_, fun m L hL c => ?_⟩
  · obtain ⟨Φ, hs, -, h0, rfl, K, hK, hKw, hfix⟩ := hh
    exact ⟨_, ⟨Φ, ⟨hs, Diffeomorph.ext h0, K, hK, hfix⟩,
      ⟨K, hK, disjoint_left.2 fun x hx => hKw hx, hfix⟩, rfl⟩, hT⟩
  · have hwall : ∀ i t, L.toFun i t ∈ twistWall := fun i t =>
      ⟨(hL i t).1, by simp [(hL i t).2]⟩
    refine ⟨SpaceUnion.exists_isUnionWithLink R L (fun i t hm => hoff _ hm (hwall i t)) c,
      SpaceUnion.exists_isUnionWithLink T L
        (fun i t hm => disjoint_left.1 hTw hm (hwall i t)) c,
      fun A B hA hB => SpaceImages.isotopic_of_isImage hh
        (SpaceUnion.isImage_isUnionWithLink hT (fun i t => ?_) hA hB)⟩
    exact hh.eventually_eq_self fun hn => hn (hwall i t)

end Export
