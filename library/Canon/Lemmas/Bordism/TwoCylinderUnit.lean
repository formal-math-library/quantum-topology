/-
Gluing a cylinder to the target or to the source of an oriented bordism between bordisms gives
back the bordism.
-/
import Canon.Bordism.TwoGluing
import Canon.Lemmas.Bordism.TwoForget
import Canon.Lemmas.Bordism.Unoriented.TwoCylinderUnit
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Bordism.FaceCollar

/-!
# The unit laws for the vertical gluing of oriented bordisms between bordisms

Let `W` be an oriented bordism from the bordism `S` to the bordism `T`.  Then `W` itself is a
vertical gluing of `W` and the cylinder over `T`, and a vertical gluing of the cylinder over `S`
and `W`.  The maps are those of `Canon.Lemmas.Bordism.Unoriented.TwoCylinderUnit`: squeeze `W`
into itself along the collar of the target (of the source), cut down to a small height, and fill
the room by the cylinder.  What is added here is that both maps preserve orientation: the
squeeze preserves every orientation, and the chart of the cylinder does because it undoes a
collar of the cylinder near the far end.

## Main results

* `BordismB.TwoBordism.exists_isVerticalGluing_cylinder_right`: `W` is a vertical gluing of `W`
  and the cylinder over its target.
* `BordismB.TwoBordism.exists_isVerticalGluing_cylinder_left`: `W` is a vertical gluing of the
  cylinder over its source and `W`.
* `BordismB.TwoBordism.exists_isVerticalGluing_isVGluing_cylinder_right`,
  `BordismB.TwoBordism.exists_isVerticalGluing_isVGluing_cylinder_left`: the same, together
  with the vertical gluing of the underlying bordisms, which names the maps of the segment.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N} (W : TwoBordism S T)

/-- **Right unit law for vertical gluing, with the underlying gluing.**  Every oriented bordism
`W` from `S` to `T` is a vertical gluing of `W` and the cylinder over its target `T`, by maps
for which the underlying bordisms are a vertical gluing in the sense of
`Unoriented.BordismB.TwoBordism.IsVGluing`, for a pair `k₁`, `k₂` of maps of the segment. -/
theorem exists_isVerticalGluing_isVGluing_cylinder_right :
    ∃ (j₁ : W.carrier → W.carrier) (j₂ : (cylinder T).carrier → W.carrier)
      (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1),
      IsVerticalGluing W (cylinder T) W j₁ j₂ ∧
        Unoriented.BordismB.TwoBordism.IsVGluing k₁ k₂ W.forget (cylinder T).forget W.forget
          j₁ j₂ := by
  obtain ⟨δ, hδ, h⟩ := W.forget.exists_isVGluing_cylinder_right
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := exists_diffeomorph_shift_eq_id (a := 1) one_pos
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  have hV := h δ hδ le_rfl Φ hmono hΦ0 (1 + 2) hΦR β hβ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -, ε, hε, hM₁, hM₂, hN₁, hN₂⟩ := id hV
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (shrunkCollar W.targetCollar δ) :=
    isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_targetCollar hδ
  have hinj : Injective (shrunkCollar W.targetCollar δ) :=
    injective_shrunkCollar W.injective_targetCollar hδ
  have hcrev : (halfLine.prod T.orientation).Preserves (-W.orientation)
      (shrunkCollar W.targetCollar δ) :=
    Orientation.Preserves.shrunkCollar W.isLocalDiffeomorph_targetCollar
      W.reverses_targetCollar hδ
  have h0 : (0 : ℝ) ≤ Φ 0 := by rw [hΦ0 0 zero_le_one]; norm_num
  have hloc : ∀ w : (cylinder T).carrier, 0 < ((show Icc (0 : ℝ) 1 × T.carrier from w).1 : ℝ) →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
        (cylinderChartDown β T.carrier) w := fun w hw =>
    isLocalDiffeomorphAt_cylinderChartDown (𝓡∂ (m + 1)) hβ hw
  have hgo : ∀ w : (cylinder T).carrier, 0 < ((show Icc (0 : ℝ) 1 × T.carrier from w).1 : ℝ) →
      (-(cylinder T).orientation).PreservesAt (halfLine.prod T.orientation)
        (cylinderChartDown β T.carrier) w := fun w hw =>
    Orientation.preservesAt_of_collar_chart one_pos (cylinder T).isLocalDiffeomorph_targetCollar
      (cylinder T).reverses_targetCollar (continuous_cylinderChartDown hβ)
      (injective_cylinderChartDown hβ) (range_cylinderChartDown hβ)
      (fun w' hw' => hloc w' ((halfLineCoord_cylinderChartDown_lt_one_iff hβ w').1 hw'))
      ⟨1 / 14, by norm_num, fun p hp => cylinderChartDown_cylinderOutCollar hβ p hp.le⟩
      ((halfLineCoord_cylinderChartDown_lt_one_iff hβ w).2 hw)
  refine ⟨collarTwist (shrunkCollar W.targetCollar δ) Φ,
    shrunkCollar W.targetCollar δ ∘ cylinderChartDown β T.carrier,
    segmentSqueezeOut δ Φ, segmentFillOut δ β,
    ⟨⟨h1, h2, h3, fun a ha => ⟨h4 a ha, ?_⟩, fun b hb => ⟨h5 b hb, ?_⟩, h6,
      isFaceCollar_targetCollar _, isFaceCollar_sourceCollar _⟩, h7, h8,
      segmentSqueezeOut δ Φ, segmentFillOut δ β, ε, hε,
      fun t u x ht => ⟨hM₁ (t, (cylinderDiffeomorph M).symm (u, x)) ht,
        hM₂ (t, (cylinderDiffeomorph M).symm (u, x)) ht⟩,
      fun t u y ht => ⟨hN₁ (t, (cylinderDiffeomorph N).symm (u, y)) ht,
        hN₂ (t, (cylinderDiffeomorph N).symm (u, y)) ht⟩⟩, hV⟩
  · refine W.orientation.preservesAt_collarTwist_of_notMem_zero hc hinj Φ hmono h0 hΦR ?_
    rw [← image_zero_eq_of_eq_near (exists_eq_shrunkCollar W.targetCollar hδ)]
    exact ha
  · have hb' := fst_pos_of_notMem_image_cylinderInCollar hb
    exact Orientation.preservesAt_neg_neg_iff.1 ((hcrev _).comp (hgo b hb')
      ((hc _).mdifferentiableAt (by simp)) ((hloc b hb').mdifferentiableAt (by simp)))

/-- **Right unit law for vertical gluing.**  Every oriented bordism `W` from `S` to `T` is a
vertical gluing of `W` and the cylinder over its target `T`. -/
theorem exists_isVerticalGluing_cylinder_right :
    ∃ (j₁ : W.carrier → W.carrier) (j₂ : (cylinder T).carrier → W.carrier),
      IsVerticalGluing W (cylinder T) W j₁ j₂ := by
  obtain ⟨j₁, j₂, -, -, h, -⟩ := W.exists_isVerticalGluing_isVGluing_cylinder_right
  exact ⟨j₁, j₂, h⟩

/-- **Left unit law for vertical gluing, with the underlying gluing.**  Every oriented bordism
`W` from `S` to `T` is a vertical gluing of the cylinder over its source `S` and `W`, by maps
for which the underlying bordisms are a vertical gluing in the sense of
`Unoriented.BordismB.TwoBordism.IsVGluing`, for a pair `k₁`, `k₂` of maps of the segment. -/
theorem exists_isVerticalGluing_isVGluing_cylinder_left :
    ∃ (j₁ : (cylinder S).carrier → W.carrier) (j₂ : W.carrier → W.carrier)
      (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1),
      IsVerticalGluing (cylinder S) W W j₁ j₂ ∧
        Unoriented.BordismB.TwoBordism.IsVGluing k₁ k₂ (cylinder S).forget W.forget W.forget
          j₁ j₂ := by
  obtain ⟨δ, hδ, h⟩ := W.forget.exists_isVGluing_cylinder_left
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := exists_diffeomorph_shift_eq_id (a := 1) one_pos
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  have hV := h δ hδ le_rfl Φ hmono hΦ0 (1 + 2) hΦR β hβ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -, ε, hε, hM₁, hM₂, hN₁, hN₂⟩ := id hV
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (shrunkCollar W.sourceCollar δ) :=
    isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_sourceCollar hδ
  have hinj : Injective (shrunkCollar W.sourceCollar δ) :=
    injective_shrunkCollar W.injective_sourceCollar hδ
  have hcpre : (halfLine.prod S.orientation).Preserves W.orientation
      (shrunkCollar W.sourceCollar δ) :=
    Orientation.Preserves.shrunkCollar W.isLocalDiffeomorph_sourceCollar
      W.preserves_sourceCollar hδ
  have h0 : (0 : ℝ) ≤ Φ 0 := by rw [hΦ0 0 zero_le_one]; norm_num
  have hloc : ∀ w : (cylinder S).carrier, ((show Icc (0 : ℝ) 1 × S.carrier from w).1 : ℝ) < 1 →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
        (cylinderChartUp β S.carrier) w := fun w hw =>
    isLocalDiffeomorphAt_cylinderChartUp (𝓡∂ (m + 1)) hβ hw
  have hgo : ∀ w : (cylinder S).carrier, ((show Icc (0 : ℝ) 1 × S.carrier from w).1 : ℝ) < 1 →
      (cylinder S).orientation.PreservesAt (halfLine.prod S.orientation)
        (cylinderChartUp β S.carrier) w := fun w hw =>
    Orientation.preservesAt_of_collar_chart one_pos (cylinder S).isLocalDiffeomorph_sourceCollar
      (cylinder S).preserves_sourceCollar (continuous_cylinderChartUp hβ)
      (injective_cylinderChartUp hβ) (range_cylinderChartUp hβ)
      (fun w' hw' => hloc w' ((halfLineCoord_cylinderChartUp_lt_one_iff hβ w').1 hw'))
      ⟨1 / 14, by norm_num, fun p hp => cylinderChartUp_cylinderInCollar hβ p hp.le⟩
      ((halfLineCoord_cylinderChartUp_lt_one_iff hβ w).2 hw)
  refine ⟨shrunkCollar W.sourceCollar δ ∘ cylinderChartUp β S.carrier,
    collarTwist (shrunkCollar W.sourceCollar δ) Φ, segmentFillIn δ β, segmentSqueezeIn δ Φ,
    ⟨⟨h1, h2, h3, fun a ha => ⟨h4 a ha, ?_⟩, fun b hb => ⟨h5 b hb, ?_⟩, h6,
      isFaceCollar_targetCollar _, isFaceCollar_sourceCollar _⟩, h7, h8,
      segmentFillIn δ β, segmentSqueezeIn δ Φ, ε, hε,
      fun t u x ht => ⟨hM₁ (t, (cylinderDiffeomorph M).symm (u, x)) ht,
        hM₂ (t, (cylinderDiffeomorph M).symm (u, x)) ht⟩,
      fun t u y ht => ⟨hN₁ (t, (cylinderDiffeomorph N).symm (u, y)) ht,
        hN₂ (t, (cylinderDiffeomorph N).symm (u, y)) ht⟩⟩, hV⟩
  · have ha' := fst_lt_one_of_notMem_image_cylinderOutCollar ha
    exact (hcpre _).comp (hgo a ha') ((hc _).mdifferentiableAt (by simp))
      ((hloc a ha').mdifferentiableAt (by simp))
  · refine W.orientation.preservesAt_collarTwist_of_notMem_zero hc hinj Φ hmono h0 hΦR ?_
    rw [← image_zero_eq_of_eq_near (exists_eq_shrunkCollar W.sourceCollar hδ)]
    exact hb

/-- **Left unit law for vertical gluing.**  Every oriented bordism `W` from `S` to `T` is a
vertical gluing of the cylinder over its source `S` and `W`. -/
theorem exists_isVerticalGluing_cylinder_left :
    ∃ (j₁ : (cylinder S).carrier → W.carrier) (j₂ : W.carrier → W.carrier),
      IsVerticalGluing (cylinder S) W W j₁ j₂ := by
  obtain ⟨j₁, j₂, -, -, h, -⟩ := W.exists_isVerticalGluing_isVGluing_cylinder_left
  exact ⟨j₁, j₂, h⟩

end TwoBordism

end BordismB
