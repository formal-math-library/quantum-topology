/-
Gluing the cylinder over a cylinder to a side of an oriented bordism between bordisms gives back
the bordism.
-/
import Canon.Bordism.TwoGluing
import Canon.Lemmas.Bordism.TwoForget
import Canon.Lemmas.Bordism.TwoOrientation
import Canon.Lemmas.Bordism.Unoriented.TwoCylinderHUnit
import Canon.Lemmas.Bordism.Unoriented.TwoCylinderHUnitLeft
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Bordism.FaceCollar

/-!
# The unit laws for the horizontal gluing of oriented bordisms between bordisms

Let `W` be an oriented bordism from the bordism `S` to the bordism `T`, both from `M` to `N`.
Then `W` itself is a horizontal gluing of `W` and the cylinder over the cylinder over `N`, and a
horizontal gluing of the cylinder over the cylinder over `M` and `W`.  The maps are those of
`Canon.Lemmas.Bordism.Unoriented.TwoCylinderHUnit` and of
`Canon.Lemmas.Bordism.Unoriented.TwoCylinderHUnitLeft`: squeeze `W` into itself along the collar
of its side over `N` (over `M`), cut down to a small width, and fill the room by the cylinder
over the cylinder.  What is added here is that both maps preserve orientation: the squeeze
preserves every orientation, and the chart of the cylinder does because it undoes a collar of
the cylinder near the far side.

## Main results

* `BordismB.isGluing_squeezeOut`, `BordismB.isGluing_squeezeIn`: an oriented bordism is a gluing
  of itself and the cylinder over its outgoing end, and of the cylinder over its incoming end
  and itself, by the squeeze along a shrunk collar.
* `BordismB.TwoBordism.exists_isHorizontalGluing_cylinder_right`,
  `BordismB.TwoBordism.exists_isHorizontalGluing_cylinder_left`: the unit laws.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- An oriented bordism `W` from `M` to `N` is a gluing of itself and the cylinder over `N`:
squeeze `W` into itself along the collar of its outgoing end, cut down to the width `δ`, by a
shift `Φ`, and fill the room by the cylinder through the chart `(u, y) ↦ (1 - β u, y)`. -/
theorem isGluing_squeezeOut (W : BordismB M N) {δ : ℝ} (hδ : 0 < δ)
    (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Φ) (hΦ0 : ∀ t, t ≤ 1 → Φ t = t + 1) {R : ℝ}
    (hΦR : ∀ t, R ≤ t → Φ t = t) {β : ℝ → ℝ} (hβ : IsCylinderReparam β) :
    IsGluing W (cylinder N) W (collarTwist (shrunkCollar W.outCollar δ) Φ)
      (shrunkCollar W.outCollar δ ∘ (cylinderChartDown β N.carrier ∘ cylinderDiffeomorph N)) := by
  have h := Unoriented.BordismB.isGluing_squeezeOut W.forget hδ Φ hmono hΦ0 hΦR hβ
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (shrunkCollar W.outCollar δ) :=
    isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_outCollar hδ
  have hinj : Injective (shrunkCollar W.outCollar δ) :=
    injective_shrunkCollar W.injective_outCollar hδ
  have hcrev : (halfLine.prod N.orientation).Preserves (-W.orientation)
      (shrunkCollar W.outCollar δ) :=
    Orientation.Preserves.shrunkCollar W.isLocalDiffeomorph_outCollar W.reverses_outCollar hδ
  have h0 : (0 : ℝ) ≤ Φ 0 := by rw [hΦ0 0 zero_le_one]; norm_num
  have hloc : ∀ w : (cylinder N).carrier, 0 < ((cylinderDiffeomorph N w).1 : ℝ) →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞
        (cylinderChartDown β N.carrier ∘ cylinderDiffeomorph N) w := fun w hw =>
    IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡 m)) (EuclideanHalfSpace 1 × N.carrier)
      ((cylinderDiffeomorph N).isLocalDiffeomorph w)
      (isLocalDiffeomorphAt_cylinderChartDown (𝓡 m) hβ hw)
  have hgo : ∀ w : (cylinder N).carrier, 0 < ((cylinderDiffeomorph N w).1 : ℝ) →
      (-(cylinder N).orientation).PreservesAt (halfLine.prod N.orientation)
        (cylinderChartDown β N.carrier ∘ cylinderDiffeomorph N) w := fun w hw =>
    Orientation.preservesAt_of_collar_chart one_pos (cylinder N).isLocalDiffeomorph_outCollar
      (cylinder N).reverses_outCollar
      ((continuous_cylinderChartDown hβ).comp (cylinderDiffeomorph N).continuous)
      ((injective_cylinderChartDown hβ).comp (cylinderDiffeomorph N).injective)
      (((cylinderDiffeomorph N).surjective.range_comp (cylinderChartDown β N.carrier)).trans
        (range_cylinderChartDown hβ))
      (fun w' hw' => hloc w' ((halfLineCoord_cylinderChartDown_lt_one_iff hβ _).1 hw'))
      ⟨1 / 14, by norm_num, fun p hp => cylinderChartDown_cylinderOutCollar hβ p hp.le⟩
      ((halfLineCoord_cylinderChartDown_lt_one_iff hβ _).2 hw)
  refine IsGluing.mk h.continuous_left h.continuous_right h.injective_left h.injective_right
    h.range_union h.eq_iff h.isLocalDiffeomorphAt_left (fun w hw => ?_)
    h.isLocalDiffeomorphAt_right (fun w hw => ?_) h.isLocalDiffeomorphAt_bicollar
    h.exists_inCollar h.exists_outCollar
  · refine W.orientation.preservesAt_collarTwist_of_notMem_zero hc hinj Φ hmono h0 hΦR ?_
    rw [← image_zero_eq_of_eq_near (exists_eq_shrunkCollar W.outCollar hδ)]
    exact hw
  · have hw' := fst_pos_of_notMem_image_cylinderInCollar hw
    exact Orientation.preservesAt_neg_neg_iff.1 ((hcrev _).comp (hgo w hw')
      ((hc _).mdifferentiableAt (by simp)) ((hloc w hw').mdifferentiableAt (by simp)))

/-- An oriented bordism `W` from `M` to `N` is a gluing of the cylinder over `M` and itself:
squeeze `W` into itself along the collar of its incoming end, cut down to the width `δ`, by a
shift `Φ`, and fill the room by the cylinder through the chart `(u, x) ↦ (β u, x)`. -/
theorem isGluing_squeezeIn (W : BordismB M N) {δ : ℝ} (hδ : 0 < δ)
    (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Φ) (hΦ0 : ∀ t, t ≤ 1 → Φ t = t + 1) {R : ℝ}
    (hΦR : ∀ t, R ≤ t → Φ t = t) {β : ℝ → ℝ} (hβ : IsCylinderReparam β) :
    IsGluing (cylinder M) W W
      (shrunkCollar W.inCollar δ ∘ (cylinderChartUp β M.carrier ∘ cylinderDiffeomorph M))
      (collarTwist (shrunkCollar W.inCollar δ) Φ) := by
  have h := Unoriented.BordismB.isGluing_squeezeIn W.forget hδ Φ hmono hΦ0 hΦR hβ
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (shrunkCollar W.inCollar δ) :=
    isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_inCollar hδ
  have hinj : Injective (shrunkCollar W.inCollar δ) :=
    injective_shrunkCollar W.injective_inCollar hδ
  have hcpre : (halfLine.prod M.orientation).Preserves W.orientation
      (shrunkCollar W.inCollar δ) :=
    Orientation.Preserves.shrunkCollar W.isLocalDiffeomorph_inCollar W.preserves_inCollar hδ
  have h0 : (0 : ℝ) ≤ Φ 0 := by rw [hΦ0 0 zero_le_one]; norm_num
  have hloc : ∀ w : (cylinder M).carrier, ((cylinderDiffeomorph M w).1 : ℝ) < 1 →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞
        (cylinderChartUp β M.carrier ∘ cylinderDiffeomorph M) w := fun w hw =>
    IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡 m)) (EuclideanHalfSpace 1 × M.carrier)
      ((cylinderDiffeomorph M).isLocalDiffeomorph w)
      (isLocalDiffeomorphAt_cylinderChartUp (𝓡 m) hβ hw)
  have hgo : ∀ w : (cylinder M).carrier, ((cylinderDiffeomorph M w).1 : ℝ) < 1 →
      (cylinder M).orientation.PreservesAt (halfLine.prod M.orientation)
        (cylinderChartUp β M.carrier ∘ cylinderDiffeomorph M) w := fun w hw =>
    Orientation.preservesAt_of_collar_chart one_pos (cylinder M).isLocalDiffeomorph_inCollar
      (cylinder M).preserves_inCollar
      ((continuous_cylinderChartUp hβ).comp (cylinderDiffeomorph M).continuous)
      ((injective_cylinderChartUp hβ).comp (cylinderDiffeomorph M).injective)
      (((cylinderDiffeomorph M).surjective.range_comp (cylinderChartUp β M.carrier)).trans
        (range_cylinderChartUp hβ))
      (fun w' hw' => hloc w' ((halfLineCoord_cylinderChartUp_lt_one_iff hβ _).1 hw'))
      ⟨1 / 14, by norm_num, fun p hp => cylinderChartUp_cylinderInCollar hβ p hp.le⟩
      ((halfLineCoord_cylinderChartUp_lt_one_iff hβ _).2 hw)
  refine IsGluing.mk h.continuous_left h.continuous_right h.injective_left h.injective_right
    h.range_union h.eq_iff h.isLocalDiffeomorphAt_left (fun w hw => ?_)
    h.isLocalDiffeomorphAt_right (fun w hw => ?_) h.isLocalDiffeomorphAt_bicollar
    h.exists_inCollar h.exists_outCollar
  · have hw' := fst_lt_one_of_notMem_image_cylinderOutCollar hw
    exact (hcpre _).comp (hgo w hw') ((hc _).mdifferentiableAt (by simp))
      ((hloc w hw').mdifferentiableAt (by simp))
  · refine W.orientation.preservesAt_collarTwist_of_notMem_zero hc hinj Φ hmono h0 hΦR ?_
    rw [← image_zero_eq_of_eq_near (exists_eq_shrunkCollar W.inCollar hδ)]
    exact hw

namespace TwoBordism

variable {S T : BordismB M N} (W : TwoBordism S T)

/-- **Right unit law for horizontal gluing.**  For all small `δ > 0`, every shift `Φ` of the
line by `1` and every cylinder reparametrisation `β`, the oriented bordism `W` is a horizontal
gluing of `W` and the cylinder over the cylinder over `N`: the first map squeezes `W` into
itself along the collar of its side over `N`, cut down to the width `δ`, and the second puts the
cylinder into the room so made.  The source and the target are presented by the squeezes of `S`
and of `T` along their outgoing collars. -/
theorem exists_isHorizontalGluing_cylinder_right :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono Φ →
      (∀ t, t ≤ 1 → Φ t = t + 1) → ∀ R : ℝ, (∀ t, R ≤ t → Φ t = t) → ∀ β : ℝ → ℝ,
      IsCylinderReparam β →
      IsHorizontalGluing W (TwoBordism.cylinder (BordismB.cylinder N)) W
        (collarTwist (shrunkCollar S.outCollar δ) Φ)
        (shrunkCollar S.outCollar δ ∘ (cylinderChartDown β N.carrier ∘ cylinderDiffeomorph N))
        (collarTwist (shrunkCollar T.outCollar δ) Φ)
        (shrunkCollar T.outCollar δ ∘ (cylinderChartDown β N.carrier ∘ cylinderDiffeomorph N))
        (collarTwist (shrunkCollar W.outCollar δ) Φ)
        (shrunkCollar W.outCollar δ ∘ Unoriented.BordismB.sideChartDown β N.forget) := by
  obtain ⟨δ₀, hδ₀, h⟩ := W.forget.exists_isHGluing_cylinder_right
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' Φ hmono hΦ0 R hΦR β hβ => ?_⟩
  have hH := h δ hδ hδ' Φ hmono hΦ0 R hΦR β hβ
  obtain ⟨-, hcont, hi, hcm, hl, hl', hbi, ⟨ε, hε, hs₁, hs₂, ht₁, ht₂⟩, hin, hout⟩ := id hH
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (shrunkCollar W.outCollar δ) :=
    isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_outCollar hδ
  have hinj : Injective (shrunkCollar W.outCollar δ) :=
    injective_shrunkCollar W.injective_outCollar hδ
  have hcpre : (halfLine.prod (BordismB.cylinder N).orientation).Preserves W.orientation
      (shrunkCollar W.outCollar δ) :=
    Orientation.Preserves.shrunkCollar W.isLocalDiffeomorph_outCollar W.preserves_outCollar hδ
  have h0 : (0 : ℝ) ≤ Φ 0 := by rw [hΦ0 0 zero_le_one]; norm_num
  have hpos : ∀ w : (TwoBordism.cylinder (BordismB.cylinder N)).carrier,
      halfLineCoord (Unoriented.BordismB.sideChartDown β N.forget w).1 < 1 ↔
        0 < ((cylinderDiffeomorph N
          (show Icc (0 : ℝ) 1 × (BordismB.cylinder N).carrier from w).2).1 : ℝ) := fun w =>
    halfLineCoord_cylinderChartDown_lt_one_iff hβ _
  have hloc : ∀ w : (TwoBordism.cylinder (BordismB.cylinder N)).carrier,
      halfLineCoord (Unoriented.BordismB.sideChartDown β N.forget w).1 < 1 →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
        (Unoriented.BordismB.sideChartDown β N.forget) w := fun w hw =>
    Unoriented.BordismB.isLocalDiffeomorphAt_sideChartDown hβ ((hpos w).1 hw)
  have hgo : ∀ w : (TwoBordism.cylinder (BordismB.cylinder N)).carrier,
      halfLineCoord (Unoriented.BordismB.sideChartDown β N.forget w).1 < 1 →
      (TwoBordism.cylinder (BordismB.cylinder N)).orientation.PreservesAt
        (halfLine.prod (BordismB.cylinder N).orientation)
        (Unoriented.BordismB.sideChartDown β N.forget) w := fun w hw =>
    Orientation.preservesAt_of_collar_chart one_pos
      (TwoBordism.cylinder (BordismB.cylinder N)).isLocalDiffeomorph_outCollar
      (TwoBordism.cylinder (BordismB.cylinder N)).preserves_outCollar
      (Unoriented.BordismB.continuous_sideChartDown hβ N.forget)
      (Unoriented.BordismB.injective_sideChartDown hβ N.forget)
      (Unoriented.BordismB.range_sideChartDown hβ N.forget) hloc
      ⟨1 / 14, by norm_num, fun p hp =>
        Unoriented.BordismB.sideChartDown_outCollar (N := N.forget) hβ p hp.le⟩ hw
  refine ⟨isGluing_squeezeOut S hδ Φ hmono hΦ0 hΦR hβ,
    isGluing_squeezeOut T hδ Φ hmono hΦ0 hΦR hβ,
    ⟨hcont, hi, hcm, fun a ha => ⟨hl a ha, ?_⟩, fun b hb => ⟨hl' b hb, ?_⟩, hbi,
      isFaceCollar_outCollar _, isFaceCollar_inCollar _⟩, hin, hout,
    ⟨ε, hε, fun t ht => ⟨fun p => hs₁ (t, p) ht, fun p => hs₂ (t, p) ht⟩⟩,
    ⟨ε, hε, fun t ht => ⟨fun p => ht₁ (t, p) ht, fun p => ht₂ (t, p) ht⟩⟩⟩
  · refine W.orientation.preservesAt_collarTwist_of_notMem_zero hc hinj Φ hmono h0 hΦR ?_
    rw [← image_zero_eq_of_eq_near (exists_eq_shrunkCollar W.outCollar hδ)]
    exact ha
  · have hb' : halfLineCoord (Unoriented.BordismB.sideChartDown β N.forget b).1 < 1 := by
      refine (hpos b).2 (fst_pos_of_notMem_image_cylinderInCollar fun hb'' => hb ?_)
      exact (Set.ext_iff.1 (image_sideCollar_comp (cylinderDiffeomorph N)
        (BordismB.cylinder N).inCollar) b).2 ⟨mem_univ _, hb''⟩
    exact (hcpre _).comp (hgo b hb') ((hc _).mdifferentiableAt (by simp))
      ((hloc b hb').mdifferentiableAt (by simp))

/-- **Left unit law for horizontal gluing.**  For all small `δ > 0`, every shift `Φ` of the
line by `1` and every cylinder reparametrisation `β`, the oriented bordism `W` is a horizontal
gluing of the cylinder over the cylinder over `M` and `W`: the second map squeezes `W` into
itself along the collar of its side over `M`, cut down to the width `δ`, and the first puts the
cylinder into the room so made.  The source and the target are presented by the squeezes of `S`
and of `T` along their incoming collars. -/
theorem exists_isHorizontalGluing_cylinder_left :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono Φ →
      (∀ t, t ≤ 1 → Φ t = t + 1) → ∀ R : ℝ, (∀ t, R ≤ t → Φ t = t) → ∀ β : ℝ → ℝ,
      IsCylinderReparam β →
      IsHorizontalGluing (TwoBordism.cylinder (BordismB.cylinder M)) W W
        (shrunkCollar S.inCollar δ ∘ (cylinderChartUp β M.carrier ∘ cylinderDiffeomorph M))
        (collarTwist (shrunkCollar S.inCollar δ) Φ)
        (shrunkCollar T.inCollar δ ∘ (cylinderChartUp β M.carrier ∘ cylinderDiffeomorph M))
        (collarTwist (shrunkCollar T.inCollar δ) Φ)
        (shrunkCollar W.inCollar δ ∘ Unoriented.BordismB.sideChartUp β M.forget)
        (collarTwist (shrunkCollar W.inCollar δ) Φ) := by
  obtain ⟨δ₀, hδ₀, h⟩ := W.forget.exists_isHGluing_cylinder_left
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' Φ hmono hΦ0 R hΦR β hβ => ?_⟩
  have hH := h δ hδ hδ' Φ hmono hΦ0 R hΦR β hβ
  obtain ⟨-, hcont, hi, hcm, hl, hl', hbi, ⟨ε, hε, hs₁, hs₂, ht₁, ht₂⟩, hin, hout⟩ := id hH
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (shrunkCollar W.inCollar δ) :=
    isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_inCollar hδ
  have hinj : Injective (shrunkCollar W.inCollar δ) :=
    injective_shrunkCollar W.injective_inCollar hδ
  have hcrev : (halfLine.prod (BordismB.cylinder M).orientation).Preserves (-W.orientation)
      (shrunkCollar W.inCollar δ) :=
    Orientation.Preserves.shrunkCollar W.isLocalDiffeomorph_inCollar W.reverses_inCollar hδ
  have h0 : (0 : ℝ) ≤ Φ 0 := by rw [hΦ0 0 zero_le_one]; norm_num
  have h5 : ∀ y : (BordismB.cylinder M).carrier,
      Unoriented.BordismB.sideChartUp β M.forget
        ((TwoBordism.cylinder (BordismB.cylinder M)).outCollar (halfLineMk 0, y)) =
        (halfLineMk 1, y) := fun y => by
    have e := Unoriented.BordismB.sideChartUp_outCollar (N := M.forget) hβ le_rfl
      (by norm_num : (0 : ℝ) ≤ 1 / 14) y
    rw [sub_zero] at e
    exact e
  have hloc : ∀ w : (TwoBordism.cylinder (BordismB.cylinder M)).carrier,
      halfLineCoord (Unoriented.BordismB.sideChartUp β M.forget w).1 < 1 →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
        (Unoriented.BordismB.sideChartUp β M.forget) w := fun w hw =>
    Unoriented.BordismB.isLocalDiffeomorphAt_sideChartUp hβ
      (notMem_image_zero_of_halfLineCoord_lt one_pos h5 hw)
  have hgo : ∀ w : (TwoBordism.cylinder (BordismB.cylinder M)).carrier,
      halfLineCoord (Unoriented.BordismB.sideChartUp β M.forget w).1 < 1 →
      (-(TwoBordism.cylinder (BordismB.cylinder M)).orientation).PreservesAt
        (halfLine.prod (BordismB.cylinder M).orientation)
        (Unoriented.BordismB.sideChartUp β M.forget) w := fun w hw =>
    Orientation.preservesAt_of_collar_chart one_pos
      (TwoBordism.cylinder (BordismB.cylinder M)).isLocalDiffeomorph_inCollar
      (TwoBordism.cylinder (BordismB.cylinder M)).reverses_inCollar
      (Unoriented.BordismB.continuous_sideChartUp hβ M.forget)
      (Unoriented.BordismB.injective_sideChartUp hβ M.forget)
      (Unoriented.BordismB.range_sideChartUp hβ M.forget) hloc
      ⟨1 / 14, by norm_num, fun p hp =>
        Unoriented.BordismB.sideChartUp_inCollar (N := M.forget) hβ p hp.le⟩ hw
  refine ⟨isGluing_squeezeIn S hδ Φ hmono hΦ0 hΦR hβ,
    isGluing_squeezeIn T hδ Φ hmono hΦ0 hΦR hβ,
    ⟨hcont, hi, hcm, fun a ha => ⟨hl a ha, ?_⟩, fun b hb => ⟨hl' b hb, ?_⟩, hbi,
      isFaceCollar_outCollar _, isFaceCollar_inCollar _⟩, hin, hout,
    ⟨ε, hε, fun t ht => ⟨fun p => hs₁ (t, p) ht, fun p => hs₂ (t, p) ht⟩⟩,
    ⟨ε, hε, fun t ht => ⟨fun p => ht₁ (t, p) ht, fun p => ht₂ (t, p) ht⟩⟩⟩
  · have ha' : halfLineCoord (Unoriented.BordismB.sideChartUp β M.forget a).1 < 1 :=
      halfLineCoord_lt_of_notMem_image_zero one_pos
        (Unoriented.BordismB.injective_sideChartUp hβ M.forget)
        (Unoriented.BordismB.range_sideChartUp hβ M.forget) h5 ha
    exact Orientation.preservesAt_neg_neg_iff.1 ((hcrev _).comp (hgo a ha')
      ((hc _).mdifferentiableAt (by simp)) ((hloc a ha').mdifferentiableAt (by simp)))
  · refine W.orientation.preservesAt_collarTwist_of_notMem_zero hc hinj Φ hmono h0 hΦR ?_
    rw [← image_zero_eq_of_eq_near (exists_eq_shrunkCollar W.inCollar hδ)]
    exact hb

end TwoBordism

end BordismB
