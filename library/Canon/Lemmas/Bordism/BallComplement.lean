/-
A bordism without a ball, with a collar along the rays of the ball.
-/
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# A bordism without a ball

Let `i` embed the open ball of radius two in a bordism with empty source.  The complement of the
image of the open unit ball is a bordism from the sphere, whose collar is the part of the rays of
the ball above the sphere.

## Main results

* `BordismB.exists_complement_ball`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {N : ClosedOrientedManifold m}

/-- **A bordism without a ball.** A map `i` which embeds the open ball of radius two in a bordism
with empty source, preserving orientation, gives a bordism from the sphere: the complement of the
image of the open unit ball, with a collar of the sphere along the rays of the ball. -/
theorem exists_complement_ball (hm : 0 < m) (W : BordismB (ClosedOrientedManifold.empty m) N)
    {i : EuclideanSpace ℝ (Fin (m + 1)) → W.carrier}
    (hd : ∀ x ∈ ball 0 2, IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ i x)
    (hi : InjOn i (ball 0 2))
    (ho : ∀ x ∈ ball 0 2, (Manifold.Orientation.euclidean (m + 1)).PreservesAt W.orientation i x) :
    ∃ (V : BordismB (ClosedOrientedManifold.sphere m) N) (j : V.carrier → W.carrier),
      ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j ∧ Injective j ∧ range j = (i '' ball 0 1)ᶜ ∧
      (∀ v, v ∉ V.inCollar '' {p | p.1.1 0 = 0} →
        IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j v) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε →
        j (V.inCollar p) = i (Manifold.radial (p.1.1 0, p.2))) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε → j (V.outCollar p) = W.outCollar p := by
  have hlt : ∀ {p : ℝ × (ClosedOrientedManifold.sphere m).carrier}, |p.1| < 1 / 2 → -1 < p.1 :=
    fun hp => by linarith [(abs_lt.1 hp).1]
  have hmem : ∀ {p : ℝ × (ClosedOrientedManifold.sphere m).carrier}, |p.1| < 1 / 2 →
      Manifold.radial p ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 2 := fun hp => by
    rw [mem_ball_zero_iff, Manifold.norm_radial (hlt hp)]
    linarith [(abs_lt.1 hp).2]
  -- the height of a point above the unit sphere
  let i' : ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 2 → W.carrier := fun x => i x
  let h : ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 2 → ℝ := fun x => min (‖x.1‖ - 1) (1 / 2)
  let g : W.carrier → ℝ := Function.extend i' h fun _ => 1 / 2
  have hi' : IsOpenEmbedding i' := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_iff_continuousAt.2 fun x => ?_) (fun x y e => Subtype.ext (hi x.2 y.2 e)) ?_
    · exact ContinuousAt.comp (g := i) (hd x x.2).contMDiffAt.continuousAt
        continuous_subtype_val.continuousAt
    · refine isOpenMap_iff_nhds_le.2 fun x => ?_
      have h1 : map i' (𝓝 x) = map i (map Subtype.val (𝓝 x)) := map_map.symm
      rw [h1, map_nhds_subtype_coe_eq_nhds x.2 (isOpen_ball.mem_nhds x.2),
        (hd x x.2).map_nhds_eq']
  have hgi : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 2, g (i v) = min (‖v‖ - 1) (1 / 2) :=
    fun v hv => hi'.injective.extend_apply h _ ⟨v, hv⟩
  have hg : Continuous g := by
    refine hi'.continuous_extend_const (by fun_prop)
      (C := Subtype.val ⁻¹' closedBall 0 (3 / 2)) ?_ fun x hx => ?_
    · refine (IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 (isCompact_closedBall _ _)
      rw [Subtype.range_coe]
      exact closedBall_subset_ball (by norm_num)
    · rw [mem_preimage, mem_closedBall_zero_iff, not_le] at hx
      exact min_eq_right (by linarith)
  have hone : ∀ x ∉ i '' ball 0 2, g x = 1 / 2 := fun x hx =>
    Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => hx ⟨v, v.2, hv⟩
  have hout : ∀ x ∉ i '' closedBall 0 (3 / 2), g x = 1 / 2 := fun x hx => by
    by_cases hr : x ∈ i '' ball 0 2
    · obtain ⟨v, hv, rfl⟩ := hr
      rw [hgi v hv, min_eq_right]
      have : ¬‖v‖ ≤ 3 / 2 := fun h => hx ⟨v, mem_closedBall_zero_iff.2 h, rfl⟩
      linarith
    · exact hone x hr
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 2) ⊆ ball 0 2 :=
    closedBall_subset_ball (by norm_num)
  obtain ⟨ε, hε, hav⟩ := exists_collar_avoid W W.isLocalDiffeomorph_outCollar.contMDiff.continuous
    (fun y => outEnd_mem_boundary W y)
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 2)).image_of_continuousOn
      fun v hv => (hd v (hsub hv)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
    (fun x ⟨v, hv, e⟩ hx => (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ (m + 1))
      (M := W.carrier)).le_bot ⟨((hd v (hsub hv)).isInteriorPoint_iff (by simp)).1
        BoundarylessManifold.isInteriorPoint, e ▸ hx⟩)
  have hβ : ∀ p : ℝ × (ClosedOrientedManifold.sphere m).carrier, |p.1| < 1 / 2 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (i ∘ Manifold.radial) p :=
    fun p hp => IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorphAt_radial (hlt hp))
      (hd _ (hmem hp))
  obtain ⟨V, j, hjs, hji, hr, hl, hc, ho', -⟩ := exists_isGluing_of_bicollar
    (L := ClosedOrientedManifold.sphere m) W (i ∘ Manifold.radial) g (δ := 1 / 2) (by norm_num) hg
    hβ
    (fun p hp q hq hpq => by
      have e : Manifold.radial p = Manifold.radial q := hi (hmem hp) (hmem hq) hpq
      have e1 : p.1 = q.1 := by
        linarith [(Manifold.norm_radial (hlt hp)).symm.trans
          ((congrArg norm e).trans (Manifold.norm_radial (hlt hq)))]
      refine Prod.ext e1 (Subtype.ext ?_)
      simp only [Manifold.radial, e1] at e
      exact smul_right_injective _ (by linarith [hlt (p := q) hq]) e)
    (fun p hp => by
      have hp' : |((p.1.1 0, p.2) : ℝ × (ClosedOrientedManifold.sphere m).carrier).1| < 1 / 2 :=
        (abs_of_nonneg (Manifold.halfLineCoord_nonneg p.1)).trans_lt hp
      have hpo : (Manifold.lineOrientation.prod
          (ClosedOrientedManifold.sphere m).orientation).PreservesAt W.orientation
            (i ∘ Manifold.radial) (p.1.1 0, p.2) :=
        Manifold.Orientation.PreservesAt.comp (ho _ (hmem hp'))
          (Manifold.preservesAt_radial hm (hlt hp'))
          ((hd _ (hmem hp')).contMDiffAt.mdifferentiableAt (by simp))
          (Manifold.contMDiff_radial.mdifferentiableAt (by simp))
      exact hpo.halfCollar ((hβ _ hp').contMDiffAt.mdifferentiableAt (by simp)))
    (fun p hp => by
      show g (i (Manifold.radial p)) = p.1
      rw [hgi _ (hmem hp), Manifold.norm_radial (hlt hp), add_sub_cancel_left,
        min_eq_left (abs_lt.1 hp).2.le])
    (fun x hx => by
      have hx2 : x ∈ i '' ball 0 2 := by
        by_contra h'
        rw [hone x h'] at hx
        norm_num at hx
      obtain ⟨v, hv, rfl⟩ := hx2
      rw [hgi v hv] at hx
      have h1 : |‖v‖ - 1| < 1 / 2 := by
        rcases le_total (‖v‖ - 1) (1 / 2) with h | h
        · rwa [min_eq_left h] at hx
        · rw [min_eq_right h] at hx
          norm_num at hx
      have hv0 : v ≠ 0 := by
        rintro rfl
        norm_num at h1
      exact ⟨(‖v‖ - 1, Schoenflies.sphereRetraction m v), h1,
        congrArg i (Manifold.radial_sub_one_retraction hv0)⟩)
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩ ⟨ε, hε, fun p hp => (hout _ (hav p hp)).ge⟩
  refine ⟨V, j, hjs, hji, ?_, fun v hv => (hl v hv).1, hc, ho'⟩
  rw [hr]
  ext x
  constructor
  · rintro hx ⟨v, hv, rfl⟩
    rw [mem_ofPred_eq, hgi v (ball_subset_ball one_le_two hv)] at hx
    have := hx.trans (min_le_left _ _)
    linarith [mem_ball_zero_iff.1 hv]
  · intro hx
    by_cases hr' : x ∈ i '' ball 0 2
    · obtain ⟨v, hv, rfl⟩ := hr'
      rw [mem_ofPred_eq, hgi v hv]
      have : ¬‖v‖ < 1 := fun h => hx ⟨v, mem_ball_zero_iff.2 h, rfl⟩
      exact le_min (by linarith) (by norm_num)
    · rw [mem_ofPred_eq, hone x hr']
      norm_num

end BordismB
