import Canon.CyclicExpansion.Proofs.Existence.Regions
import Canon.CyclicExpansion.Proofs.Existence.SaddleValue

/-!
# Regions about a window of a saddle

Every region of two strands, or of two turns, in a window leaves a compact rectangle of the
window. So points outside it meet all regions of both curve systems of a saddle.

## Main results

* `Canon.CurveSystem.exists_points_outside_window`
* `Canon.CurveSystem.exists_orientedWindow`: a window or its mirror image is positive.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

open Skein.Torus (planeManifoldOrientation planeOrientation)

namespace Saddle

theorem turnPair_iff_of_notMem_bigRect {p : ℝ × ℝ} (hp : p ∉ bigRect) :
    p ∈ turnPair ↔ p ∈ strandPair :=
  turnPair_iff_of_notMem fun h => hp
    ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, by linarith [h.2.1], by linarith [h.2.2]⟩

/-- A point off the strands leaves the rectangle vertically. -/
theorem exists_escape_strandPair {p : ℝ × ℝ} (hp : p ∉ strandPair) :
    ∃ q, q ∉ bigRect ∪ strandPair ∧ segment ℝ p q ⊆ strandPairᶜ := by
  refine ⟨(p.1, 7), ?_, ?_⟩
  · rintro (h | h)
    · exact absurd h.2.2 (by norm_num)
    · exact hp h
  · rintro z hz (h : 4 * z.1 ^ 2 = 1)
    rw [← Prod.image_mk_segment_right, mem_image] at hz
    obtain ⟨y, -, rfl⟩ := hz
    exact hp h

/-- A point off the turns leaves the rectangle horizontally or vertically. -/
theorem exists_escape_turnPair {p : ℝ × ℝ} (hp : p ∉ turnPair) :
    ∃ q, q ∉ bigRect ∪ turnPair ∧ segment ℝ p q ⊆ turnPairᶜ := by
  rcases lt_or_gt_of_ne (show 4 * p.1 ^ 2 ≠ saddleProfile p.2 from hp) with h | h
  · -- between the two arcs: outwards along the vertical line
    have hy : ∀ y : ℝ, |p.2| ≤ |y| → (p.1, y) ∉ turnPair := fun y hy (e : 4 * p.1 ^ 2 = _) => by
      linarith [saddleProfile_mono (sq_le_sq.2 hy)]
    refine ⟨(p.1, if 0 ≤ p.2 then max p.2 7 else min p.2 (-7)), ?_, ?_⟩
    · rintro (h' | h')
      · split_ifs at h' with hs
        · linarith [h'.2.2, le_max_right p.2 7]
        · linarith [h'.2.1, min_le_right p.2 (-7)]
      · refine hy _ ?_ h'
        split_ifs with hs
        · rw [abs_of_nonneg hs, abs_of_nonneg (hs.trans (le_max_left _ _))]
          exact le_max_left _ _
        · rw [abs_of_neg (not_le.1 hs),
            abs_of_neg ((min_le_left _ _).trans_lt (not_le.1 hs))]
          exact neg_le_neg (min_le_left _ _)
    · rintro z hz hz'
      rw [← Prod.image_mk_segment_right, mem_image] at hz
      obtain ⟨y, hy', rfl⟩ := hz
      refine hy y ?_ hz'
      rw [segment_eq_uIcc] at hy'
      split_ifs at hy' with hs
      · rw [uIcc_of_le (le_max_left _ _)] at hy'
        rw [abs_of_nonneg hs, abs_of_nonneg (hs.trans hy'.1)]
        exact hy'.1
      · rw [uIcc_of_ge (min_le_left _ _)] at hy'
        rw [abs_of_neg (not_le.1 hs), abs_of_neg (hy'.2.trans_lt (not_le.1 hs))]
        exact neg_le_neg hy'.2
  · -- beyond the arcs: outwards along the horizontal line
    have hx : ∀ x : ℝ, |p.1| ≤ |x| → (x, p.2) ∉ turnPair := fun x hx (e : 4 * x ^ 2 = _) => by
      linarith [sq_le_sq.2 hx]
    refine ⟨(if 0 ≤ p.1 then max p.1 4 else min p.1 (-4), p.2), ?_, ?_⟩
    · rintro (h' | h')
      · split_ifs at h' with hs
        · linarith [h'.1.2, le_max_right p.1 4]
        · linarith [h'.1.1, min_le_right p.1 (-4)]
      · refine hx _ ?_ h'
        split_ifs with hs
        · rw [abs_of_nonneg hs, abs_of_nonneg (hs.trans (le_max_left _ _))]
          exact le_max_left _ _
        · rw [abs_of_neg (not_le.1 hs),
            abs_of_neg ((min_le_left _ _).trans_lt (not_le.1 hs))]
          exact neg_le_neg (min_le_left _ _)
    · rintro z hz hz'
      rw [← Prod.image_mk_segment_left, mem_image] at hz
      obtain ⟨x, hx', rfl⟩ := hz
      refine hx x ?_ hz'
      rw [segment_eq_uIcc] at hx'
      split_ifs at hx' with hs
      · rw [uIcc_of_le (le_max_left _ _)] at hx'
        rw [abs_of_nonneg hs, abs_of_nonneg (hs.trans hx'.1)]
        exact hx'.1
      · rw [uIcc_of_ge (min_le_left _ _)] at hx'
        rw [abs_of_neg (not_le.1 hs), abs_of_neg (hx'.2.trans_lt (not_le.1 hs))]
        exact neg_le_neg hx'.2

/-- The reflection of the plane in the vertical axis. -/
def flip : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

theorem flip_apply (p : ℝ × ℝ) : flip p = (-p.1, p.2) := rfl

theorem preimage_flip_strandPair : flip ⁻¹' strandPair = strandPair := by
  ext p; simp [strandPair, flip_apply]

theorem preimage_flip_turnPair : flip ⁻¹' turnPair = turnPair := by
  ext p; simp [turnPair, flip_apply]

theorem image_flip_box :
    flip '' (Icc (-1) 1 ×ˢ Icc (-1) 1) = Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  ext p
  constructor
  · rintro ⟨q, ⟨⟨a, a'⟩, hb⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, hb⟩ <;> rw [flip_apply] <;> dsimp only <;> linarith
  · rintro ⟨⟨a, a'⟩, hb⟩
    exact ⟨(-p.1, p.2), ⟨⟨by linarith, by linarith⟩, hb⟩, by simp [flip_apply]⟩

theorem isOrientationReversing_flip :
    IsOrientationPreserving planeManifoldOrientation (-planeManifoldOrientation) flip := by
  intro p
  change PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) flip p).toLinearMap
    planeOrientation (-planeOrientation)
  rw [differential, mfderiv_eq_fderiv, flip.fderiv]
  refine (preservesOrientation_or_neg flip.bijective _ _).resolve_left fun h => ?_
  have h' := (preservesOrientation_self_iff_det_pos _ _).1 h
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two] at h'
  simp [LinearMap.toMatrix_apply, flip_apply] at h'
  linarith

end Saddle

namespace CurveSystem

open Saddle (bigRect)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {C D : CurveSystem X} {w : ℝ × ℝ → X}

/-- Every region of the first of two systems which agree outside the rectangle of a window
reaches outside the rectangle and the second system. -/
theorem exists_mem_component_outside (hwo : IsOpenEmbedding w) {P Q : Set (ℝ × ℝ)}
    (hC : w ⁻¹' C.support = P) (hD : w ⁻¹' D.support = Q)
    (hout : C.support \ range w = D.support \ range w) (hPQ : ∀ p ∉ bigRect, p ∈ Q → p ∈ P)
    (hesc : ∀ p ∉ P, ∃ q, q ∉ bigRect ∪ P ∧ segment ℝ p q ⊆ Pᶜ) {x : X} (hx : x ∉ C.support) :
    ∃ y ∈ connectedComponentIn C.supportᶜ x, y ∉ C.support ∪ D.support ∪ w '' bigRect := by
  by_cases hw : x ∈ range w
  · obtain ⟨p, rfl⟩ := hw
    obtain ⟨q, hq, hseg⟩ := hesc p fun h => hx (hC.symm.subset h)
    refine ⟨w q, ?_, ?_⟩
    · refine (((convex_segment p q).isPreconnected).image w
        hwo.continuous.continuousOn).subset_connectedComponentIn
          ⟨p, left_mem_segment _ _ _, rfl⟩ ?_ ⟨q, right_mem_segment _ _ _, rfl⟩
      rintro _ ⟨z, hz, rfl⟩ hc
      exact hseg hz (hC.subset hc)
    · rintro ((h | h) | h)
      · exact hq (.inr (hC.subset h))
      · exact hq (.inr (hPQ q (fun hb => hq (.inl hb)) (hD.subset h)))
      · exact hq (.inl (hwo.injective.mem_set_image.1 h))
  · refine ⟨x, mem_connectedComponentIn hx, ?_⟩
    rintro ((h | h) | h)
    · exact hx h
    · exact hx (hout.symm.subset ⟨h, hw⟩).1
    · exact hw (image_subset_range _ _ h)

variable [IsManifold (𝓡 2) ∞ X] [T2Space X] [ConnectedSpace X]

/-- Finitely many points outside the rectangle of a saddle meet all regions of both systems. -/
theorem exists_points_outside_window (o : ManifoldOrientation (𝓡 2) X) (hwo : IsOpenEmbedding w)
    (hC : w ⁻¹' C.support = strandPair) (hD : w ⁻¹' D.support = turnPair)
    (hout : C.support \ range w = D.support \ range w) :
    ∃ S : Finset X, (∀ x ∈ S, x ∉ C.support ∪ D.support ∪ w '' bigRect) ∧
      (∀ x ∉ C.support, ∃ j ∈ S, j ∈ connectedComponentIn C.supportᶜ x) ∧
      ∀ x ∉ D.support, ∃ j ∈ S, j ∈ connectedComponentIn D.supportᶜ x := by
  classical
  have key : ∀ {E F : CurveSystem X}, (∀ x ∉ E.support, ∃ y ∈ connectedComponentIn E.supportᶜ x,
      y ∉ E.support ∪ F.support ∪ w '' bigRect) →
      ∃ S : Finset X, (∀ x ∈ S, x ∉ E.support ∪ F.support ∪ w '' bigRect) ∧
        ∀ x ∉ E.support, ∃ j ∈ S, j ∈ connectedComponentIn E.supportᶜ x := by
    intro E F h
    have hV : ∀ V ∈ E.regions, ∃ y ∈ V, y ∉ E.support ∪ F.support ∪ w '' bigRect := fun V hV => by
      obtain ⟨x, hx, rfl⟩ := hV
      exact h x hx
    choose f hf hf' using hV
    refine ⟨(E.finite_regions o).toFinset.attach.image fun V =>
      f V.1 ((E.finite_regions o).mem_toFinset.1 V.2), fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨V, -, rfl⟩ := Finset.mem_image.1 hx
      exact hf' _ _
    · refine ⟨f _ (connectedComponentIn_mem_regions hx), Finset.mem_image.2
        ⟨⟨_, (E.finite_regions o).mem_toFinset.2 (connectedComponentIn_mem_regions hx)⟩,
          Finset.mem_attach _ _, rfl⟩, hf _ _⟩
  obtain ⟨S, hS, hSC⟩ := key fun x hx => exists_mem_component_outside hwo hC hD hout
    (fun p hp => (Saddle.turnPair_iff_of_notMem_bigRect hp).1)
    (fun p hp => Saddle.exists_escape_strandPair hp) hx
  obtain ⟨T, hT, hTD⟩ := key fun x hx => exists_mem_component_outside hwo hD hC hout.symm
    (fun p hp => (Saddle.turnPair_iff_of_notMem_bigRect hp).2)
    (fun p hp => Saddle.exists_escape_turnPair hp) hx
  refine ⟨S ∪ T, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rcases Finset.mem_union.1 hx with h | h
    · exact hS x h
    · rw [union_comm C.support]; exact hT x h
  · exact (hSC x hx).imp fun j hj => ⟨Finset.mem_union_left _ hj.1, hj.2⟩
  · exact (hTD x hx).imp fun j hj => ⟨Finset.mem_union_right _ hj.1, hj.2⟩

omit [T2Space X] [ConnectedSpace X] in
/-- A window or its mirror image preserves orientations. -/
theorem exists_orientedWindow (o : ManifoldOrientation (𝓡 2) X)
    (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
    (hwi : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w p)) :
    IsOrientationPreserving planeManifoldOrientation o w ∨
      IsOrientationPreserving planeManifoldOrientation o (w ∘ Saddle.flip) := by
  have hbij : ∀ q, Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w q) := fun q =>
    ⟨hwi q, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w q).toLinearMap)
        (show Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) by simp)).1
      (hwi q)⟩
  have hall : ∀ o' : ManifoldOrientation (𝓡 2) X,
      PreservesOrientationAt planeManifoldOrientation o' w 0 →
      IsOrientationPreserving planeManifoldOrientation o' w := fun o' h y =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun z _ => (hws.of_le (by simp)) z) (fun z _ => hbij z) (mem_univ _) h (mem_univ y)
  rcases preservesOrientationAt_or_neg (o := planeManifoldOrientation) (o' := o) (hbij 0) with h | h
  · exact .inl (hall o h)
  · refine .inr fun p => ?_
    refine PreservesOrientationAt.comp (o' := -planeManifoldOrientation) ?_
      (Saddle.isOrientationReversing_flip p) (hws.mdifferentiableAt (by simp))
      Saddle.flip.differentiableAt.mdifferentiableAt
    exact preservesOrientationAt_neg_left_iff.2 (hall (-o) h _)

end CurveSystem

end Canon

end
