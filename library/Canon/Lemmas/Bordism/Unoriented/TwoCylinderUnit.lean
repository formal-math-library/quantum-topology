/-
Gluing a cylinder to the target or to the source of a bordism between bordisms gives back the
bordism.
-/
import Canon.Bordism.Unoriented.TwoCylinder
import Canon.Lemmas.Bordism.Unoriented.CylinderSqueeze
import Canon.Lemmas.Bordism.Unoriented.TwoFacesNear

/-!
# The unit laws for the vertical gluing of bordisms between bordisms

Let `W` be a bordism from the bordism `S` to the bordism `T`, both from `M` to `N`.  Then `W`
itself is a vertical gluing of `W` and the cylinder over `T`, and a vertical gluing of the
cylinder over `S` and `W`.

For the first, cut the collar of the target of `W` down to a height `δ` so small that this part
of the collar fits together with the collars of the two sides, and meets them only along the
collars of the ends of `T`.  Squeeze `W` into itself along the shrunk collar
(`Manifold.collarTwist`), and fill the room so made by the cylinder over `T`, through the chart
`(u, q) ↦ (1 - β u, q)` followed by the shrunk collar.  Near the sides both maps move the
segment coordinate only, by `BordismB.segmentSqueezeOut δ Φ` and `BordismB.segmentFillOut δ β`,
which glue the cylinders over `M` and over `N` out of two copies of themselves.  The second law
is the same on the other face.

## Main results

* `Unoriented.BordismB.TwoBordism.exists_isVGluing_cylinder_right`: for all small `δ`, the two
  maps present `W` as a vertical gluing of `W` and the cylinder over `T`.
* `Unoriented.BordismB.TwoBordism.exists_isVGluing_cylinder_left`: for all small `δ`, the two
  maps present `W` as a vertical gluing of the cylinder over `S` and `W`.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold
open _root_.BordismB (cylinderInCollar cylinderOutCollar cylinderChartDown cylinderChartUp
  segmentSqueezeOut segmentFillOut segmentSqueezeIn segmentFillIn IsCylinderReparam)

namespace Unoriented

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedManifold m} {S T : BordismB M N} (W : TwoBordism S T)

/-- **Right unit law for vertical gluing.**  For all small `δ > 0`, every shift `Φ` of the line
by `1` and every cylinder reparametrisation `β`, the bordism `W` is a vertical gluing of `W` and
the cylinder over its target `T`: the first map squeezes `W` into itself along the collar of the
target, cut down to the height `δ`, and the second puts the cylinder into the room so made. -/
theorem exists_isVGluing_cylinder_right :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono Φ →
      (∀ t, t ≤ 1 → Φ t = t + 1) → ∀ R : ℝ, (∀ t, R ≤ t → Φ t = t) → ∀ β : ℝ → ℝ,
      IsCylinderReparam β →
      IsVGluing (segmentSqueezeOut δ Φ) (segmentFillOut δ β) W (TwoBordism.cylinder T) W
        (collarTwist (shrunkCollar W.targetCollar δ) Φ)
        (shrunkCollar W.targetCollar δ ∘ cylinderChartDown β T.carrier) := by
  obtain ⟨a₁, ha₁, hcM⟩ := W.exists_targetCollar_inCollar
  obtain ⟨a₂, ha₂, hcN⟩ := W.exists_targetCollar_outCollar
  obtain ⟨a₃, ha₃, hFM⟩ := W.exists_of_inCollar_eq_targetCollar
  obtain ⟨a₄, ha₄, hFN⟩ := W.exists_of_outCollar_eq_targetCollar
  refine ⟨min (min a₁ a₂) (min a₃ a₄), lt_min (lt_min ha₁ ha₂) (lt_min ha₃ ha₄),
    fun δ hδ hδ₀ Φ hmono hΦ0 R hΦR β hβ => ?_⟩
  have hδ₁ : δ ≤ a₁ := hδ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₂ : δ ≤ a₂ := hδ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ₃ : δ ≤ a₃ := hδ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₄ : δ ≤ a₄ := hδ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (shrunkCollar W.targetCollar δ) :=
    isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_targetCollar hδ
  have hinj : Injective (shrunkCollar W.targetCollar δ) :=
    injective_shrunkCollar W.injective_targetCollar hδ
  have hseam := squeeze_seam_right (c₀ := W.targetCollar)
    (k := (TwoBordism.cylinder T).sourceCollar) (g := cylinderChartDown β T.carrier) hc hinj
    (exists_eq_shrunkCollar _ hδ) Φ hmono one_pos hΦ0 hΦR
    (_root_.BordismB.continuous_cylinderChartDown hβ)
    (_root_.BordismB.injective_cylinderChartDown hβ)
    (_root_.BordismB.range_cylinderChartDown hβ)
    (fun w hw => _root_.BordismB.isLocalDiffeomorphAt_cylinderChartDown (𝓡∂ (m + 1)) hβ
      (_root_.BordismB.fst_pos_of_notMem_image_cylinderInCollar hw))
    ⟨1 / 14, by norm_num, fun s y hs hs' =>
      _root_.BordismB.cylinderChartDown_cylinderInCollar hβ hs hs'.le y⟩
  refine ⟨hseam.1, hseam.2.1, hseam.2.2.1, hseam.2.2.2.1, hseam.2.2.2.2.1, hseam.2.2.2.2.2,
    ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range ?_ Φ⟩,
    ⟨min (1 / 14) (δ / 4), lt_min (by norm_num) (by linarith), fun p hp => ?_⟩,
    isGluing_cylinder_squeezeOut M hδ Φ hmono hΦ0 hΦR hβ,
    isGluing_cylinder_squeezeOut N hδ Φ hmono hΦ0 hΦR hβ,
    δ, hδ, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · -- the collar of the source is not moved
    rintro ⟨q, hq⟩
    obtain ⟨q', -, hq'⟩ := shrunkCollar_mem_image W.targetCollar hδ q
    exact W.sourceCollar_ne_targetCollar p q' (hq.symm.trans hq'.symm)
  · -- the collar of the target of the cylinder becomes that of `W`
    change shrunkCollar W.targetCollar δ
      (cylinderChartDown β T.carrier (cylinderOutCollar T.carrier p)) = _
    rw [_root_.BordismB.cylinderChartDown_cylinderOutCollar hβ p
      (le_of_lt (lt_of_lt_of_le hp (min_le_left _ _))),
      shrunkCollar_of_lt hδ (lt_of_lt_of_le hp (min_le_right _ _))]
  · -- the side over `M`, first piece
    rw [cylinderMap_segmentSqueezeOut M hδ]
    exact collarTwist_shrunkCollar_apply_of_corner W.injective_targetCollar
      (BordismB.cylinder M).injective_outCollar hδ
      (fun s t x hs ht => hcM s t x (lt_of_lt_of_le hs hδ₁) (lt_of_lt_of_le ht hδ₁))
      (fun s t c q hs ht => hFM s t c q (lt_of_lt_of_le hs hδ₃) (lt_of_lt_of_le ht hδ₃))
      Φ hp p.2
  · -- the side over `M`, second piece
    exact hcM _ p.1 _ (lt_of_lt_of_le (halfLineCoord_halfLineMap_shrink_lt hδ _) hδ₁)
      (lt_of_lt_of_le hp hδ₁)
  · -- the side over `N`, first piece
    rw [cylinderMap_segmentSqueezeOut N hδ]
    exact collarTwist_shrunkCollar_apply_of_corner W.injective_targetCollar
      (BordismB.cylinder N).injective_outCollar hδ
      (fun s t y hs ht => hcN s t y (lt_of_lt_of_le hs hδ₂) (lt_of_lt_of_le ht hδ₂))
      (fun s t c q hs ht => hFN s t c q (lt_of_lt_of_le hs hδ₄) (lt_of_lt_of_le ht hδ₄))
      Φ hp p.2
  · -- the side over `N`, second piece
    exact hcN _ p.1 _ (lt_of_lt_of_le (halfLineCoord_halfLineMap_shrink_lt hδ _) hδ₂)
      (lt_of_lt_of_le hp hδ₂)

/-- **Left unit law for vertical gluing.**  For all small `δ > 0`, every shift `Φ` of the line
by `1` and every cylinder reparametrisation `β`, the bordism `W` is a vertical gluing of the
cylinder over its source `S` and `W`: the second map squeezes `W` into itself along the collar
of the source, cut down to the height `δ`, and the first puts the cylinder into the room so
made. -/
theorem exists_isVGluing_cylinder_left :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono Φ →
      (∀ t, t ≤ 1 → Φ t = t + 1) → ∀ R : ℝ, (∀ t, R ≤ t → Φ t = t) → ∀ β : ℝ → ℝ,
      IsCylinderReparam β →
      IsVGluing (segmentFillIn δ β) (segmentSqueezeIn δ Φ) (TwoBordism.cylinder S) W W
        (shrunkCollar W.sourceCollar δ ∘ cylinderChartUp β S.carrier)
        (collarTwist (shrunkCollar W.sourceCollar δ) Φ) := by
  obtain ⟨a₁, ha₁, hcM⟩ := W.exists_sourceCollar_inCollar
  obtain ⟨a₂, ha₂, hcN⟩ := W.exists_sourceCollar_outCollar
  obtain ⟨a₃, ha₃, hFM⟩ := W.exists_of_inCollar_eq_sourceCollar
  obtain ⟨a₄, ha₄, hFN⟩ := W.exists_of_outCollar_eq_sourceCollar
  refine ⟨min (min a₁ a₂) (min a₃ a₄), lt_min (lt_min ha₁ ha₂) (lt_min ha₃ ha₄),
    fun δ hδ hδ₀ Φ hmono hΦ0 R hΦR β hβ => ?_⟩
  have hδ₁ : δ ≤ a₁ := hδ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₂ : δ ≤ a₂ := hδ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ₃ : δ ≤ a₃ := hδ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₄ : δ ≤ a₄ := hδ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (shrunkCollar W.sourceCollar δ) :=
    isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_sourceCollar hδ
  have hinj : Injective (shrunkCollar W.sourceCollar δ) :=
    injective_shrunkCollar W.injective_sourceCollar hδ
  have hseam := squeeze_seam_left (c₀ := W.sourceCollar)
    (k := (TwoBordism.cylinder S).targetCollar) (g := cylinderChartUp β S.carrier) hc hinj
    (exists_eq_shrunkCollar _ hδ) Φ hmono one_pos hΦ0 hΦR
    (_root_.BordismB.continuous_cylinderChartUp hβ)
    (_root_.BordismB.injective_cylinderChartUp hβ)
    (_root_.BordismB.range_cylinderChartUp hβ)
    (fun w hw => _root_.BordismB.isLocalDiffeomorphAt_cylinderChartUp (𝓡∂ (m + 1)) hβ
      (_root_.BordismB.fst_lt_one_of_notMem_image_cylinderOutCollar hw))
    ⟨1 / 14, by norm_num, fun s y hs hs' =>
      _root_.BordismB.cylinderChartUp_cylinderOutCollar hβ hs hs'.le y⟩
  refine ⟨hseam.1, hseam.2.1, hseam.2.2.1, hseam.2.2.2.1, hseam.2.2.2.2.1, hseam.2.2.2.2.2,
    ⟨min (1 / 14) (δ / 4), lt_min (by norm_num) (by linarith), fun p hp => ?_⟩,
    ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range ?_ Φ⟩,
    isGluing_cylinder_squeezeIn M hδ Φ hmono hΦ0 hΦR hβ,
    isGluing_cylinder_squeezeIn N hδ Φ hmono hΦ0 hΦR hβ,
    δ, hδ, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · -- the collar of the source of the cylinder becomes that of `W`
    change shrunkCollar W.sourceCollar δ
      (cylinderChartUp β S.carrier (cylinderInCollar S.carrier p)) = _
    rw [_root_.BordismB.cylinderChartUp_cylinderInCollar hβ p
      (le_of_lt (lt_of_lt_of_le hp (min_le_left _ _))),
      shrunkCollar_of_lt hδ (lt_of_lt_of_le hp (min_le_right _ _))]
  · -- the collar of the target is not moved
    rintro ⟨q, hq⟩
    obtain ⟨q', -, hq'⟩ := shrunkCollar_mem_image W.sourceCollar hδ q
    exact W.sourceCollar_ne_targetCollar q' p (hq'.trans hq)
  · -- the side over `M`, first piece
    exact hcM _ p.1 _ (lt_of_lt_of_le (halfLineCoord_halfLineMap_shrink_lt hδ _) hδ₁)
      (lt_of_lt_of_le hp hδ₁)
  · -- the side over `M`, second piece
    rw [cylinderMap_segmentSqueezeIn M hδ]
    exact collarTwist_shrunkCollar_apply_of_corner W.injective_sourceCollar
      (BordismB.cylinder M).injective_inCollar hδ
      (fun s t x hs ht => hcM s t x (lt_of_lt_of_le hs hδ₁) (lt_of_lt_of_le ht hδ₁))
      (fun s t c q hs ht => hFM s t c q (lt_of_lt_of_le hs hδ₃) (lt_of_lt_of_le ht hδ₃))
      Φ hp p.2
  · -- the side over `N`, first piece
    exact hcN _ p.1 _ (lt_of_lt_of_le (halfLineCoord_halfLineMap_shrink_lt hδ _) hδ₂)
      (lt_of_lt_of_le hp hδ₂)
  · -- the side over `N`, second piece
    rw [cylinderMap_segmentSqueezeIn N hδ]
    exact collarTwist_shrunkCollar_apply_of_corner W.injective_sourceCollar
      (BordismB.cylinder N).injective_inCollar hδ
      (fun s t y hs ht => hcN s t y (lt_of_lt_of_le hs hδ₂) (lt_of_lt_of_le ht hδ₂))
      (fun s t c q hs ht => hFN s t c q (lt_of_lt_of_le hs hδ₄) (lt_of_lt_of_le ht hδ₄))
      Φ hp p.2

end TwoBordism

end BordismB

end

end Unoriented
