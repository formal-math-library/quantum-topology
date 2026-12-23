/-
The filling of the sphere by the dotted model is the ball.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Ball
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.FlowEnd
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.ModelSurgery

/-!
# The dotted model as a filling of the sphere

In the ball of radius `3` every orbit of the dotted model which leaves the unit ball crosses the
sphere once and runs radially from there, so this filling of the sphere is isomorphic to the ball.

## Main results

* `BordismPresentation.Signature.isFlowEnd_model`: the filling.
* `BordismPresentation.Signature.nonempty_iso_model`: it is the ball.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Canon
open Canon.DottedModel (field flow)

noncomputable section

namespace BordismPresentation.Signature

open BordismB

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable (k : ℕ)

/-- Near the sphere the orbits of the model are those of the radial end of the ball. -/
theorem flow_eq_ball_endMap {t : ℝ} (y : (ClosedOrientedManifold.sphere 3).carrier)
    (ht : -(3 / 4) < t) (ht' : Real.exp t ≤ 2) : flow k t y.val = Filling.ball.endMap (t, y) := by
  rw [Filling.ball_endMap]
  exact DottedModel.flow_sphere y ht ht'

/-- The sphere is a slice of the model. -/
theorem isFlowSlice_model :
    IsFlowSlice (Manifold.Orientation.euclidean 4).toOther (field k)
      (ClosedOrientedManifold.sphere 3).orientation.toOther
      (Subtype.val : (ClosedOrientedManifold.sphere 3).carrier → E4) := by
  have hev : ∀ y : (ClosedOrientedManifold.sphere 3).carrier,
      Filling.ball.endMap =ᶠ[𝓝 ((0 : ℝ), y)] fun p => flow k p.1 p.2.val := fun y => by
    filter_upwards [continuousAt_fst.eventually
        (lt_mem_nhds (show (-(3 / 4) : ℝ) < 0 by norm_num)),
      ((Real.continuous_exp.comp continuous_fst).tendsto' ((0 : ℝ), y) 1 (by simp)).eventually
        (Iic_mem_nhds one_lt_two)] with p hp hp' using (flow_eq_ball_endMap k p.2 hp hp').symm
  exact isFlowSlice_of_preserves (DottedModel.isFlowOf_flow k) contMDiff_coe_sphere
    (fun y => Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (Filling.ball.isLocalDiffeomorph_endMap _) (hev y))
    fun y => (Filling.ball.preserves_endMap _).congr_of_eventuallyEq (hev y)

variable {k}

/-- After the sphere the length exceeds one. -/
theorem one_lt_norm_flow {t : ℝ} (y : (ClosedOrientedManifold.sphere 3).carrier) (ht : 0 < t) :
    1 < ‖flow k t y.val‖ := by
  have hy : ‖(y.val : E4)‖ = 1 := norm_eq_of_mem_sphere y
  refine lt_of_le_of_ne
    (hy.symm.le.trans (DottedModel.le_norm_flow (hy.symm ▸ DottedModel.radialRadius_lt_one) ht.le))
    fun e => ht.ne ?_
  exact DottedModel.eq_of_norm_eq_one (k := k) (x := y.val) (by simp [DottedModel.flow_zero, hy])
    e.symm

variable (k)

/-- The ball of radius three, its compact part the unit ball, fills the sphere. -/
theorem isFlowEnd_model :
    IsFlowEnd (Y := ClosedOrientedManifold.sphere 3) (flow k) (field k)
      (Manifold.Orientation.euclidean 4) (ball (0 : E4) 3) (closedBall (0 : E4) 1)
      (Subtype.val : (ClosedOrientedManifold.sphere 3).carrier → E4) := by
  refine ⟨DottedModel.isFlowOf_flow k, isOpen_ball, fun x hx t => ?_, isFlowSlice_model k, ?_,
    isCompact_closedBall _ _, closedBall_subset_ball (by norm_num), ?_, ?_⟩
  · rw [mem_ball_zero_iff] at hx ⊢
    exact DottedModel.norm_flow_lt_three hx t
  · rintro ⟨s, y⟩ ⟨t, z⟩ (e : flow k s y.val = flow k t z.val)
    have hy : ‖flow k (0 : ℝ) y.val‖ = 1 := by
      rw [DottedModel.flow_zero]; exact norm_eq_of_mem_sphere y
    have e' : flow k (-t + s) y.val = z.val := by
      rw [DottedModel.flow_add, e, ← DottedModel.flow_add, neg_add_cancel, DottedModel.flow_zero]
    have h0 : -t + s = 0 := DottedModel.eq_of_norm_eq_one
      (by rw [e']; exact norm_eq_of_mem_sphere z) hy
    rw [h0, DottedModel.flow_zero] at e'
    rw [Subtype.ext e', show s = t by linarith]
  · ext x
    simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le]
    constructor
    · rintro ⟨h3, h1⟩
      rcases DottedModel.exists_norm_eq_one_or (k := k) h3
        (norm_pos_iff.1 (zero_lt_one.trans h1)) with ⟨t, ht⟩ | ⟨j, p, -, rfl, hp, -⟩
      · refine ⟨(-t, ⟨flow k t x, mem_sphere_zero_iff_norm.2 ht⟩),
          show (0 : ℝ) < -t from lt_of_not_ge fun hle => ?_, ?_⟩
        · have := DottedModel.le_norm_flow (k := k) (DottedModel.radialRadius_lt_one.trans h1)
            (show 0 ≤ t by linarith)
          linarith
        · show flow k (-t) (flow k t x) = x
          rw [← DottedModel.flow_add, neg_add_cancel, DottedModel.flow_zero]
      · rw [DottedModel.norm_place] at h1
        linarith [Real.one_lt_exp_iff.1 h1]
    · rintro ⟨⟨t, y⟩, ht : 0 < t, rfl⟩
      exact ⟨DottedModel.norm_flow_lt_three (by rw [norm_eq_of_mem_sphere y]; norm_num) t,
        one_lt_norm_flow y ht⟩
  · exact (congrArg IsOpen ((congrArg (closedBall (0 : E4) 1 \ ·) Subtype.range_coe_subtype).trans
      closedBall_sdiff_sphere)).mpr isOpen_ball

/-- The model filling of the sphere is the ball. -/
theorem nonempty_iso_model :
    Nonempty (Filling.Iso (isFlowEnd_model k).filling Filling.ball) := by
  set F := (isFlowEnd_model k).filling with hF
  let D : F.carrier → E4 := fun x => if ‖x.1‖ ≤ 1 then x.1 else Filling.ball.endMap (F.coord x)
  have hout : ∀ t y, 0 < t → D (F.endMap (t, y)) = Filling.ball.endMap (t, y) := fun t y ht => by
    exact (if_neg (not_le.2 (one_lt_norm_flow y ht))).trans
      (congrArg Filling.ball.endMap (F.coord_endMap (t, y)))
  have hend : ∀ x : F.carrier, 1 < ‖x.1‖ → ∃ t y, 0 < t ∧ F.endMap (t, y) = x := fun x hx => by
    obtain ⟨⟨t, y⟩, ht, he⟩ := (isFlowEnd_model k).diff_eq.subset
      ⟨x.2, fun h => (mem_closedBall_zero_iff.1 h).not_gt hx⟩
    exact ⟨t, y, ht, Subtype.ext he⟩
  have hid : ∀ x : F.carrier, ‖x.1‖ < 2 → D x = x.1 := fun x hx => by
    by_cases h1 : ‖x.1‖ ≤ 1
    · exact if_pos h1
    set y : (ClosedOrientedManifold.sphere 3).carrier := ⟨‖x.1‖⁻¹ • x.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
      linarith⟩
    have hpos : 0 < Real.log ‖x.1‖ := Real.log_pos (not_le.1 h1)
    have hb : Filling.ball.endMap (Real.log ‖x.1‖, y) = x.1 := by
      rw [Filling.ball_endMap, Real.exp_log (zero_lt_one.trans (not_le.1 h1))]
      exact (smul_inv_smul₀ (by linarith) x.1)
    have hx' : F.endMap (Real.log ‖x.1‖, y) = x := Subtype.ext <| by
      show flow k (Real.log ‖x.1‖) y.val = x.1
      rw [flow_eq_ball_endMap k y (by linarith)
        (by rw [Real.exp_log (by linarith)]; exact hx.le), hb]
    calc D x = D (F.endMap (Real.log ‖x.1‖, y)) := by rw [hx']
      _ = x.1 := (hout _ _ hpos).trans hb
  have hloc : ∀ x : F.carrier, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ D x ∧
      F.orientation.PreservesAt (Manifold.Orientation.euclidean 4) D x := fun x => by
    by_cases h2 : ‖x.1‖ < 2
    · have hev : Subtype.val =ᶠ[𝓝 x] D := by
        filter_upwards [(isOpen_lt (continuous_subtype_val.norm) continuous_const).mem_nhds h2]
          with z hz using (hid z hz).symm
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (Manifold.isLocalDiffeomorph_subtype_val _ x) hev,
        ((Manifold.Orientation.euclidean 4).restrictOpens_preserves _ x).congr_of_eventuallyEq hev⟩
    obtain ⟨t, y, ht, rfl⟩ := hend x (by linarith [not_lt.1 h2])
    have hev : D ∘ F.endMap =ᶠ[𝓝 (t, y)] Filling.ball.endMap := by
      filter_upwards [continuousAt_fst.eventually (lt_mem_nhds ht)] with p hp using hout _ _ hp
    have hl := Manifold.isLocalDiffeomorphAt_of_comp_right (F.isLocalDiffeomorph_endMap (t, y))
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (Filling.ball.isLocalDiffeomorph_endMap (t, y)) hev.symm)
    exact ⟨hl, Manifold.Orientation.PreservesAt.of_comp_right (F.preserves_endMap (t, y))
      ((Filling.ball.preserves_endMap (t, y)).congr_of_eventuallyEq hev.symm)
      (hl.mdifferentiableAt (by simp))
      ((F.isLocalDiffeomorph_endMap (t, y)).mdifferentiableAt (by simp))⟩
  have hle : ∀ x : F.carrier, ‖x.1‖ ≤ 1 ↔ ‖D x‖ ≤ 1 := fun x => by
    refine ⟨fun h => by rwa [hid x (h.trans_lt one_lt_two)], fun h => le_of_not_gt fun hgt => ?_⟩
    obtain ⟨t, y, ht, rfl⟩ := hend x hgt
    rw [hout t y ht, Filling.ball_endMap, norm_smul, norm_eq_of_mem_sphere y, mul_one,
      Real.norm_of_nonneg (Real.exp_pos t).le] at h
    exact ((Real.exp_le_one_iff).1 h).not_gt ht
  have hinj : Injective D := fun x z e => by
    by_cases hx : ‖x.1‖ ≤ 1
    · have hz : ‖z.1‖ ≤ 1 := (hle z).2 (e ▸ (hle x).1 hx)
      exact Subtype.ext ((hid x (hx.trans_lt one_lt_two)).symm.trans
        (e.trans (hid z (hz.trans_lt one_lt_two))))
    · have hz : ¬‖z.1‖ ≤ 1 := fun h => hx ((hle x).2 (e ▸ (hle z).1 h))
      obtain ⟨t, y, ht, rfl⟩ := hend x (not_le.1 hx)
      obtain ⟨t', y', ht', rfl⟩ := hend z (not_le.1 hz)
      rw [hout t y ht, hout t' y' ht'] at e
      rw [Filling.ball.injective_endMap e]
  have hsurj : Surjective D := fun w => by
    by_cases hw : ‖w‖ ≤ 1
    · exact ⟨⟨w, mem_ball_zero_iff.2 (hw.trans_lt (by norm_num))⟩, if_pos hw⟩
    refine ⟨F.endMap (Real.log ‖w‖, ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 ?_⟩), ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
      linarith
    · refine (hout _ _ (Real.log_pos (not_le.1 hw))).trans ?_
      refine (Filling.ball_endMap _ _).trans ?_
      show Real.exp (Real.log ‖w‖) • ‖w‖⁻¹ • w = w
      rw [Real.exp_log (zero_lt_one.trans (not_le.1 hw))]
      exact smul_inv_smul₀ (by linarith) w
  refine ⟨⟨(show IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ D from fun x => (hloc x).1)
    |>.diffeomorphOfBijective ⟨hinj, hsurj⟩, fun x => (hloc x).2, 0, 0, fun t y ht => ?_⟩⟩
  show D (F.endMap (t, y)) = _
  rw [add_zero, hout t y ht]

end BordismPresentation.Signature

end
