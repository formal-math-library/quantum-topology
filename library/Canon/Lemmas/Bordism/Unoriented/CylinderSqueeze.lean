/-
The cylinder over a closed manifold is a gluing of two copies of itself, by the squeeze along a
shrunk collar of either end.
-/
import Canon.Bordism.Unoriented.TwoGluing
import Canon.Lemmas.Bordism.CylinderStacking
import Canon.Lemmas.Bordism.SegmentSqueeze
import Canon.Lemmas.Manifold.SeamSqueeze

/-!
# Squeezing a cylinder along a shrunk collar of an end

The cylinder over a closed manifold `M` is a gluing of two copies of itself in many ways.  This
file gives the ways which arise when a cylinder is glued to the target or to the source of a
bordism between bordisms from `M`: squeeze the cylinder into itself along the collar of the end
`{1} × M`, cut down to the height `δ`, and fill the room by the second copy, or squeeze it along
the collar of the end `{0} × M`, cut down likewise, and fill the room by the first copy.

## Main results

* `Unoriented.BordismB.isGluing_cylinder_squeezeOut`: the maps `(u, x) ↦ (k u, x)`, for
  `k = segmentSqueezeOut δ Φ` and `k = segmentFillOut δ β`, present the cylinder over `M` as a
  gluing of two copies of itself.
* `Unoriented.BordismB.isGluing_cylinder_squeezeIn`: the same for `k = segmentFillIn δ β` and
  `k = segmentSqueezeIn δ Φ`.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold
open _root_.BordismB (cylinderInCollar cylinderOutCollar cylinderChartDown cylinderChartUp
  segmentSqueezeOut segmentFillOut segmentSqueezeIn segmentFillIn IsCylinderReparam)

namespace Unoriented

noncomputable section

namespace BordismB

variable {m : ℕ} (M : ClosedManifold m) {δ : ℝ} {β : ℝ → ℝ}

/-- The map `(u, x) ↦ (segmentSqueezeOut δ Φ u, x)` of the cylinder over `M` is the twist of the
shrunk collar of its outgoing end. -/
theorem cylinderMap_segmentSqueezeOut (hδ : 0 < δ) (Φ : ℝ → ℝ) :
    cylinderMap M (segmentSqueezeOut δ Φ) =
      collarTwist (shrunkCollar (cylinder M).outCollar δ) Φ :=
  funext fun c => (_root_.BordismB.collarTwist_shrunkCollar_cylinderOutCollar hδ Φ
    (cylinderDiffeomorph M c)).symm

/-- The map `(u, x) ↦ (segmentSqueezeIn δ Φ u, x)` of the cylinder over `M` is the twist of the
shrunk collar of its incoming end. -/
theorem cylinderMap_segmentSqueezeIn (hδ : 0 < δ) (Φ : ℝ → ℝ) :
    cylinderMap M (segmentSqueezeIn δ Φ) =
      collarTwist (shrunkCollar (cylinder M).inCollar δ) Φ :=
  funext fun c => (_root_.BordismB.collarTwist_shrunkCollar_cylinderInCollar hδ Φ
    (cylinderDiffeomorph M c)).symm

/-- The map `(u, x) ↦ (segmentFillOut δ β u, x)` of the cylinder over `M` is the chart
`(u, x) ↦ (1 - β u, x)` followed by the shrunk collar of the outgoing end. -/
theorem cylinderMap_segmentFillOut (δ : ℝ) (β : ℝ → ℝ) :
    cylinderMap M (segmentFillOut δ β) = shrunkCollar (cylinder M).outCollar δ ∘
      (cylinderChartDown β M.carrier ∘ cylinderDiffeomorph M) :=
  rfl

/-- The map `(u, x) ↦ (segmentFillIn δ β u, x)` of the cylinder over `M` is the chart
`(u, x) ↦ (β u, x)` followed by the shrunk collar of the incoming end. -/
theorem cylinderMap_segmentFillIn (δ : ℝ) (β : ℝ → ℝ) :
    cylinderMap M (segmentFillIn δ β) = shrunkCollar (cylinder M).inCollar δ ∘
      (cylinderChartUp β M.carrier ∘ cylinderDiffeomorph M) :=
  rfl

/-- The cylinder over a closed manifold `M` is a gluing of two copies of itself: squeeze it into
itself along the collar of the end `{1} × M`, cut down to the height `δ`, by a shift `Φ`, and
fill the room by the second copy through the chart `(u, x) ↦ (1 - β u, x)`. -/
theorem isGluing_cylinder_squeezeOut (hδ : 0 < δ) (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ)
    (hmono : StrictMono Φ) (hΦ0 : ∀ t, t ≤ 1 → Φ t = t + 1) {R : ℝ} (hΦR : ∀ t, R ≤ t → Φ t = t)
    (hβ : IsCylinderReparam β) :
    IsGluing (cylinder M) (cylinder M) (cylinder M) (cylinderMap M (segmentSqueezeOut δ Φ))
      (cylinderMap M (segmentFillOut δ β)) := by
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (shrunkCollar (cylinder M).outCollar δ) :=
    isLocalDiffeomorph_shrunkCollar (cylinder M).isLocalDiffeomorph_outCollar hδ
  have hinj : Injective (shrunkCollar (cylinder M).outCollar δ) :=
    injective_shrunkCollar (cylinder M).injective_outCollar hδ
  have hseam := squeeze_seam_right (c₀ := (cylinder M).outCollar) (k := (cylinder M).inCollar)
    (g := cylinderChartDown β M.carrier ∘ cylinderDiffeomorph M) hc hinj
    (exists_eq_shrunkCollar _ hδ) Φ hmono one_pos hΦ0 hΦR
    ((_root_.BordismB.continuous_cylinderChartDown hβ).comp (cylinderDiffeomorph M).continuous)
    ((_root_.BordismB.injective_cylinderChartDown hβ).comp (cylinderDiffeomorph M).injective)
    (((cylinderDiffeomorph M).surjective.range_comp (cylinderChartDown β M.carrier)).trans
      (_root_.BordismB.range_cylinderChartDown hβ))
    (fun w hw => IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡 m)) (EuclideanHalfSpace 1 × M.carrier)
      ((cylinderDiffeomorph M).isLocalDiffeomorph w)
      (_root_.BordismB.isLocalDiffeomorphAt_cylinderChartDown (𝓡 m) hβ
        (_root_.BordismB.fst_pos_of_notMem_image_cylinderInCollar hw)))
    ⟨1 / 14, by norm_num, fun s y hs hs' =>
      _root_.BordismB.cylinderChartDown_cylinderInCollar hβ hs hs'.le y⟩
  rw [cylinderMap_segmentSqueezeOut M hδ, cylinderMap_segmentFillOut]
  refine ⟨hseam.1, hseam.2.1, hseam.2.2.1, hseam.2.2.2.1, hseam.2.2.2.2.1, hseam.2.2.2.2.2,
    ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range ?_ Φ⟩,
    ⟨min (1 / 14) (δ / 4), lt_min (by norm_num) (by linarith), fun p hp => ?_⟩⟩
  · rintro ⟨q, hq⟩
    obtain ⟨q', -, hq'⟩ := shrunkCollar_mem_image (cylinder M).outCollar hδ q
    exact Set.disjoint_left.1 (cylinder M).disjoint_range ⟨p, rfl⟩ ⟨q', hq'.trans hq⟩
  · change shrunkCollar (cylinder M).outCollar δ
      (cylinderChartDown β M.carrier (cylinderOutCollar M.carrier p)) = _
    rw [_root_.BordismB.cylinderChartDown_cylinderOutCollar hβ p
      (le_of_lt (lt_of_lt_of_le hp (min_le_left _ _))),
      shrunkCollar_of_lt hδ (lt_of_lt_of_le hp (min_le_right _ _))]

/-- The cylinder over a closed manifold `M` is a gluing of two copies of itself: squeeze it into
itself along the collar of the end `{0} × M`, cut down to the height `δ`, by a shift `Φ`, and
fill the room by the first copy through the chart `(u, x) ↦ (β u, x)`. -/
theorem isGluing_cylinder_squeezeIn (hδ : 0 < δ) (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ)
    (hmono : StrictMono Φ) (hΦ0 : ∀ t, t ≤ 1 → Φ t = t + 1) {R : ℝ} (hΦR : ∀ t, R ≤ t → Φ t = t)
    (hβ : IsCylinderReparam β) :
    IsGluing (cylinder M) (cylinder M) (cylinder M) (cylinderMap M (segmentFillIn δ β))
      (cylinderMap M (segmentSqueezeIn δ Φ)) := by
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (shrunkCollar (cylinder M).inCollar δ) :=
    isLocalDiffeomorph_shrunkCollar (cylinder M).isLocalDiffeomorph_inCollar hδ
  have hinj : Injective (shrunkCollar (cylinder M).inCollar δ) :=
    injective_shrunkCollar (cylinder M).injective_inCollar hδ
  have hseam := squeeze_seam_left (c₀ := (cylinder M).inCollar) (k := (cylinder M).outCollar)
    (g := cylinderChartUp β M.carrier ∘ cylinderDiffeomorph M) hc hinj
    (exists_eq_shrunkCollar _ hδ) Φ hmono one_pos hΦ0 hΦR
    ((_root_.BordismB.continuous_cylinderChartUp hβ).comp (cylinderDiffeomorph M).continuous)
    ((_root_.BordismB.injective_cylinderChartUp hβ).comp (cylinderDiffeomorph M).injective)
    (((cylinderDiffeomorph M).surjective.range_comp (cylinderChartUp β M.carrier)).trans
      (_root_.BordismB.range_cylinderChartUp hβ))
    (fun w hw => IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡 m)) (EuclideanHalfSpace 1 × M.carrier)
      ((cylinderDiffeomorph M).isLocalDiffeomorph w)
      (_root_.BordismB.isLocalDiffeomorphAt_cylinderChartUp (𝓡 m) hβ
        (_root_.BordismB.fst_lt_one_of_notMem_image_cylinderOutCollar hw)))
    ⟨1 / 14, by norm_num, fun s y hs hs' =>
      _root_.BordismB.cylinderChartUp_cylinderOutCollar hβ hs hs'.le y⟩
  rw [cylinderMap_segmentSqueezeIn M hδ, cylinderMap_segmentFillIn]
  refine ⟨hseam.1, hseam.2.1, hseam.2.2.1, hseam.2.2.2.1, hseam.2.2.2.2.1, hseam.2.2.2.2.2,
    ⟨min (1 / 14) (δ / 4), lt_min (by norm_num) (by linarith), fun p hp => ?_⟩,
    ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range ?_ Φ⟩⟩
  · change shrunkCollar (cylinder M).inCollar δ
      (cylinderChartUp β M.carrier (cylinderInCollar M.carrier p)) = _
    rw [_root_.BordismB.cylinderChartUp_cylinderInCollar hβ p
      (le_of_lt (lt_of_lt_of_le hp (min_le_left _ _))),
      shrunkCollar_of_lt hδ (lt_of_lt_of_le hp (min_le_right _ _))]
  · rintro ⟨q, hq⟩
    obtain ⟨q', -, hq'⟩ := shrunkCollar_mem_image (cylinder M).inCollar hδ q
    exact Set.disjoint_left.1 (cylinder M).disjoint_range ⟨q', hq'.trans hq⟩ ⟨p, rfl⟩

end BordismB

end

end Unoriented
