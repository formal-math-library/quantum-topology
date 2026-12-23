/-
The upper open side with a straightened arc.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Berge.Meridian
import Canon.Lemmas.FloerApplications.LensSpace.Berge.Straighten

/-!
# The upper open side with a straightened arc

Straightening the arc in the disc factor turns the upper open side into the open solid torus
without any other given arc.  At the middle of the arc the meridian passes inside and outside the
new arc as it does for the old one.

## Main results

* `FarFloer.LensBerge.Datum.exists_homeomorph_upperSide_straighten`: the homeomorphism.
* `FarFloer.LensBerge.Datum.straighten_meridian_radius`: the sides of the meridian.
-/

open Set Metric Real Topology
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensBerge

/-- Inside the old radius is inside the new one, outside is outside. -/
theorem radial_sides {a b r : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    (r < a → radial a b r < b) ∧ (a < r → b < radial a b r) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [radial, if_pos h.le]
    calc r * (b / a) < a * (b / a) := mul_lt_mul_of_pos_right h (div_pos hb.1 ha.1)
      _ = b := mul_div_cancel₀ _ ha.1.ne'
  · rw [radial, if_neg h.not_ge]
    have h1 : (1 - r) * ((1 - b) / (1 - a)) < (1 - a) * ((1 - b) / (1 - a)) :=
      mul_lt_mul_of_pos_right (by linarith) (div_pos (by linarith [hb.2]) (by linarith [ha.2]))
    rw [mul_div_cancel₀ _ (by linarith [ha.2] : (1 - a) ≠ 0)] at h1
    linarith

/-- The polar equation of the arc is a radius function. -/
theorem isArcRadius_arcRadius : IsArcRadius arcRadius :=
  ⟨continuous_arcRadius.continuousOn, arcRadius_zero.1, arcRadius_zero.2, fun _ => arcRadius_mem⟩

/-- The open solid torus without the arc of polar equation `b` over `[0, c]`. -/
def polarArcComplement (c : ℝ) (b : ℝ → ℝ) : Set (ℂ × Circle) :=
  {x | ‖x.1‖ < 1 ∧ ¬ (x.2 = 1 ∧ ∃ s ∈ Ioo (0 : ℝ) 1,
    x.1 = (b s : ℂ) * Complex.exp ((c * s : ℝ) * Complex.I))}

namespace Datum

variable (d : Datum) {L : Type} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
  {oL : Manifold.Orientation (𝓡 3) L} (π' : Projection d.p d.q oL)
  {c₁ : ℝ} {b : ℝ → ℝ}

/-- The upper open side as the solid torus without the straightened arc. -/
theorem exists_homeomorph_upperSide_straighten (hc₁ : c₁ ∈ Ioo 0 (2 * π)) (hb : IsArcRadius b) :
    ∃ e : d.upperSide π' ≃ₜ polarArcComplement c₁ b, ∀ (x : d.upperSide π') (c : ℂ × Circle),
      ‖c.1‖ < 1 → (x : L) = π'.solidCoords c →
        (e x : ℂ × Circle) = (straighten d.riseB c₁ arcRadius b c.1, c.2) := by
  obtain ⟨e₀, he₀⟩ := d.exists_homeomorph_upperSide π'
  have hc := d.riseB_mem
  have ha := isArcRadius_arcRadius
  let S := straightenHomeomorph hc hc₁ ha hb
  have hmem : ∀ x : ℂ × Circle, x ∈ d.arcComplement →
      (straighten d.riseB c₁ arcRadius b x.1, x.2) ∈ polarArcComplement c₁ b := fun x hx => by
    refine ⟨mem_ball_zero_iff.1
      (straighten_straighten hc hc₁ ha hb (mem_ball_zero_iff.2 hx.1)).1, fun h => hx.2 ⟨h.1, ?_⟩⟩
    exact (exists_straighten_eq_arc_iff hc hc₁ ha hb (mem_ball_zero_iff.2 hx.1)).1 h.2
  have hmem' : ∀ x : ℂ × Circle, x ∈ polarArcComplement c₁ b →
      (straighten c₁ d.riseB b arcRadius x.1, x.2) ∈ d.arcComplement := fun x hx => by
    refine ⟨mem_ball_zero_iff.1
      (straighten_straighten hc₁ hc hb ha (mem_ball_zero_iff.2 hx.1)).1, fun h => hx.2 ⟨h.1, ?_⟩⟩
    exact (exists_straighten_eq_arc_iff hc₁ hc hb ha (mem_ball_zero_iff.2 hx.1)).1 h.2
  let E : d.arcComplement ≃ₜ polarArcComplement c₁ b :=
    { toFun := fun x => ⟨_, hmem x x.2⟩
      invFun := fun x => ⟨_, hmem' x x.2⟩
      left_inv := fun x => Subtype.ext (Prod.ext
        (straighten_straighten hc hc₁ ha hb (mem_ball_zero_iff.2 x.2.1)).2 rfl)
      right_inv := fun x => Subtype.ext (Prod.ext
        (straighten_straighten hc₁ hc hb ha (mem_ball_zero_iff.2 x.2.1)).2 rfl)
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_
          (continuous_snd.comp continuous_subtype_val)) _
        exact (continuousOn_straighten hc ha hb).comp_continuous
          (continuous_fst.comp continuous_subtype_val) fun x => mem_ball_zero_iff.2 x.2.1
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_
          (continuous_snd.comp continuous_subtype_val)) _
        exact (continuousOn_straighten hc₁ hb ha).comp_continuous
          (continuous_fst.comp continuous_subtype_val) fun x => mem_ball_zero_iff.2 x.2.1 }
  refine ⟨e₀.symm.trans E, fun x c hc1 hx => ?_⟩
  have h : π'.solidCoords (e₀.symm x : ℂ × Circle) = π'.solidCoords c := by
    rw [← he₀, e₀.apply_symm_apply, hx]
  have := (π'.isOpenEmbedding_solidCoords d.p_pos).injective h
  change (straighten _ _ _ _ (e₀.symm x : ℂ × Circle).1, (e₀.symm x : ℂ × Circle).2) = _
  rw [this]

/-- Over the middle of the arc the straightened meridian is inside the new arc where its height
is above that of the arc, and outside where it is below. -/
theorem straighten_meridian_radius (hb : IsArcRadius b) {x : ℝ} (hx : x ∈ Ioo (-(1 / 2)) (1 / 2)) :
    ∃ ρ : ℝ, straighten d.riseB c₁ arcRadius b ((radius (1 / 2 + x) : ℂ) *
        Complex.exp (((d.riseB * turn (π / 2) : ℝ) : ℂ) * Complex.I)) =
      (ρ : ℂ) * Complex.exp (((c₁ * turn (π / 2) : ℝ) : ℂ) * Complex.I) ∧
      (0 < x → ρ < b (turn (π / 2))) ∧ (x < 0 → b (turn (π / 2)) < ρ) := by
  have hc := d.riseB_mem
  have hs := turn_pi_div_two_mem
  have ha := isArcRadius_arcRadius
  have hr : radius (1 / 2 + x) ∈ Ico (0 : ℝ) 1 := by
    refine ⟨radius_nonneg _, ?_⟩
    calc radius (1 / 2 + x) < radius 0 :=
          radius_lt_radius (by norm_num) (by linarith [hx.1]) (by linarith [hx.2])
      _ = 1 := by simp [radius, radiusW, radiusZ]
  have h1 : d.riseB * turn (π / 2) ≤ d.riseB := mul_le_of_le_one_right hc.1.le hs.2.le
  have hp : arcPlace d.riseB (d.riseB * turn (π / 2)) = turn (π / 2) := by
    rw [arcPlace, mul_div_cancel_left₀ _ hc.1.ne', max_eq_right hs.1.le, min_eq_right hs.2.le]
  refine ⟨radial (arcRadius (turn (π / 2))) (b (turn (π / 2))) (radius (1 / 2 + x)), ?_, ?_⟩
  · rw [straighten_mul_exp hc ha hb hr ⟨mul_nonneg hc.1.le hs.1.le, h1.trans hc.2.le⟩,
      straightenPolar, hp, ramp, if_pos h1, ← mul_assoc, div_mul_cancel₀ _ hc.1.ne']
  · have hsides := radial_sides (r := radius (1 / 2 + x)) (ha.mem _ hs) (hb.mem _ hs)
    refine ⟨fun h => hsides.1 ?_, fun h => hsides.2 ?_⟩ <;> rw [arcRadius_turn_pi_div_two]
    · exact radius_lt_radius (by norm_num) (by linarith) (by linarith [hx.2])
    · exact radius_lt_radius (by linarith [hx.1]) (by linarith) (by norm_num)

end Datum

end FarFloer.LensBerge

end
