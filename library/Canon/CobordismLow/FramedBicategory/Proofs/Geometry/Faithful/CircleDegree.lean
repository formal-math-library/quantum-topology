import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.FrameTurning
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.StdCircles

/-!
# The turns of the standard circles along themselves

A loop around a closed curve is positive for a framing if the upward vector is to the left of its
velocity. Along a positive loop around the circle whose coevaluation is turned `n` times the
velocity turns `n` times: untwisted, it is a multiple of the second vector of the framing, and the
turns are made where the loop passes the turned strand, once, backwards in time.

## Main definitions

* `CobordismLow.FramedBordism.IsPositiveLoop`: a parametrised closed curve positive for a framing.
* `CobordismLow.FramedBordism.loopTurning`: the turns of the velocity along a loop.

## Main results

* `CobordismLow.FramedModel.loopTurning_circleTurn`: the standard circle turns `n` times.
-/

open Set Filter Topology Complex
open scoped ContDiff Real

noncomputable section

namespace CobordismLow

/-- A periodic curve turns equally over all intervals of one period. -/
theorem winding_periodic {z : ℝ → ℂ} (hz : Continuous z) (h0 : ∀ t, z t ≠ 0)
    (hp : Function.Periodic z 1) (a : ℝ) : winding z a (a + 1) = winding z 0 1 := by
  obtain ⟨L, hL, hLe⟩ := exists_continuous_lift hz h0
  have h := lift_sub_eq_of_eqOn isPreconnected_univ (hL.comp (continuous_id.add continuous_const)
    (f := fun t : ℝ ↦ t + 1)).continuousOn hL.continuousOn
    (fun t _ ↦ show exp (L (t + 1)) = exp (L t) by rw [hLe, hLe, hp t])
    (mem_univ a) (mem_univ 0)
  rw [winding_eq_of_lift hL hLe, winding_eq_of_lift hL hLe]
  simp only [Function.comp_apply, zero_add] at h
  rw [h]

namespace FramedBordism

variable {X Y : FramedPoints}

/-- A loop once around a curve of `M`, with velocity `v`, with the upward vector to the left of
the velocity for the framing of `M`. -/
structure IsPositiveLoop (M : FramedBordism X Y) (γ v : ℝ → ℝ × Ambient) : Prop where
  /-- The velocity. -/
  hasDerivAt : ∀ t, HasDerivAt γ (v t) t
  /-- The velocity is continuous. -/
  continuous_velocity : Continuous v
  /-- The velocity is periodic. -/
  periodic_velocity : Function.Periodic v 1
  /-- The loop closes after one period. -/
  periodic : Function.Periodic γ 1
  /-- The loop runs on the curve. -/
  mem : ∀ t, γ t ∈ M.curve
  /-- The loop passes every point once in a period. -/
  injective_mod : ∀ a b, γ a = γ b → ∃ k : ℤ, b = a + k
  /-- The loop passes every point of the curve. -/
  subset_range : M.curve ⊆ range γ
  /-- The upward vector is to the left of the velocity. -/
  positive : ∀ t, 0 < ((starRingEnd ℂ) (frameCoord (M.toSurface.frame (0, γ t)) (0, v t)) *
    frameCoord (M.toSurface.frame (0, γ t)) (1, 0)).im

/-- The turns of the velocity of a loop in the framing, over one period. -/
def loopTurning (M : FramedBordism X Y) (γ v : ℝ → ℝ × Ambient) : ℝ :=
  M.toSurface.pathTurning (fun t ↦ (0, γ t)) (fun t ↦ (0, v t)) 0 1

variable {M : FramedBordism X Y} {γ v : ℝ → ℝ × Ambient}

/-- A loop on the curve with its velocity, if nowhere zero, is a path of tangent vectors. -/
theorem isVectorPath_loop (hd : ∀ t, HasDerivAt γ (v t) t) (hv : Continuous v)
    (hmem : ∀ t, γ t ∈ M.curve) (h0 : ∀ t, v t ≠ 0) :
    M.toSurface.IsVectorPath (fun t ↦ (0, γ t)) fun t ↦ (0, v t) where
  continuous_point := continuous_const.prodMk
    (continuous_iff_continuousAt.2 fun t ↦ (hd t).continuousAt)
  continuous_vector := continuous_const.prodMk hv
  mem := hmem
  tangent t := by
    have hc : HasDerivAt (fun t ↦ ((0 : ℝ), γ t)) (0, v t) t :=
      (hasDerivAt_const t (0 : ℝ)).prodMk (hd t)
    have := mapsTo_span_tangentConeAt (v := (1 : ℝ)) (t := M.toSurface.carrier)
      (hc.hasFDerivAt.hasFDerivWithinAt (s := univ)) (fun t _ ↦ hmem t)
      (Submodule.subset_span (by rw [tangentConeAt_of_mem_nhds univ_mem]; trivial))
    simpa using this
  ne_zero t h := h0 t (congrArg Prod.snd h)

/-- A positive loop with its velocity is a path of tangent vectors. -/
theorem IsPositiveLoop.isVectorPath (h : M.IsPositiveLoop γ v) :
    M.toSurface.IsVectorPath (fun t ↦ (0, γ t)) fun t ↦ (0, v t) :=
  isVectorPath_loop h.hasDerivAt h.continuous_velocity h.mem fun t h0 ↦ by
    have hp := h.positive t
    rw [h0, show ((0 : ℝ), (0 : ℝ × Ambient)) = 0 from rfl,
      show frameCoord (M.toSurface.frame (0, γ t)) 0 = 0 by
        simpa using frameCoord_smul (M.toSurface.frame (0, γ t)) 0 0] at hp
    simp at hp

/-- The turns of a loop are those over any interval of one period. -/
theorem IsPositiveLoop.loopTurning_eq (h : M.IsPositiveLoop γ v) (a : ℝ) :
    M.loopTurning γ v = M.toSurface.pathTurning (fun t ↦ (0, γ t)) (fun t ↦ (0, v t)) a (a + 1) :=
  (winding_periodic h.isVectorPath.continuous_frameCoord h.isVectorPath.frameCoord_ne_zero
    (fun t ↦ by rw [h.periodic t, h.periodic_velocity t]) a).symm

end FramedBordism

namespace FramedModel

open Canon.Bord2 (elbowFn sheet)

/-- The untwisted circle is framed by the upward vector and a horizontal vector. -/
theorem frame_circle {q : SurfaceSpace} (hq : q ∈ (coev.comp ev).toSurface.carrier) :
    (coev.comp ev).toSurface.frame q 0 = (1, 0) ∧ ((coev.comp ev).toSurface.frame q 1).1 = 0 := by
  have key : ∀ {g : ℝ → ℝ} (hg : Canon.Bord2.IsRegularFunction g) {p : SurfaceSpace},
      p ∈ (tangentialFraming hg).surface.carrier →
        (tangentialFraming hg).surface.frame p 0 = (1, 0) ∧
          ((tangentialFraming hg).surface.frame p 1).1 = 0 := fun hg p hp ↦ by
    rw [BandFraming.frame_surface _ hp, BandFraming.frame_surface _ hp]
    simp [tangentialFraming, tangentialField, bandEmbed_apply, Prod.ext_iff]
  rcases le_or_gt q.2.1 1 with h | h
  · obtain ⟨h1, h2⟩ := FramedSurface.agreeOn_glueTime_of_le (coev.exists_agreeOn ev) q h
    change (coev.compSurface ev).frame q 0 = _ ∧ ((coev.compSurface ev).frame q 1).1 = 0
    rw [show (coev.compSurface ev).frame q = coev.toSurface.frame q from h2]
    exact key isRegularFunction_neg_elbowFn (h1.1 hq)
  · obtain ⟨h1, h2⟩ := FramedSurface.agreeOn_glueTime_of_gt (coev.exists_agreeOn ev) q h
    change (coev.compSurface ev).frame q 0 = _ ∧ ((coev.compSurface ev).frame q 1).1 = 0
    rw [show (coev.compSurface ev).frame q = (ev.toSurface.translate 0 coev.length).frame q from h2]
    exact key isRegularFunction_elbowFn (p := q - (0, (coev.length, 0))) (h1.1 hq)

/-- The curve of the standard circles is that of the untwisted one. -/
theorem curve_circleTurn (n : ℤ) : (circleTurn n).curve = (coev.comp ev).curve := rfl

/-- Up to the middle a standard circle is the untwisted one turned. -/
theorem frame_circleTurn_of_le (n : ℤ) {q : SurfaceSpace} (h : q.2.1 ≤ 1) :
    (circleTurn n).toSurface.frame q =
      recombine (rotation2 (stateAngle n q.2)) ((coev.comp ev).toSurface.frame q) := by
  have h1 := (FramedSurface.agreeOn_glueTime_of_le ((stateTurn n).exists_agreeOn ev) q h).2
  have h2 := (FramedSurface.agreeOn_glueTime_of_le (coev.exists_agreeOn ev) q h).2
  change ((stateTurn n).compSurface ev).frame q =
    recombine (rotation2 (stateAngle n q.2)) ((coev.compSurface ev).frame q)
  rw [show ((stateTurn n).compSurface ev).frame q = (stateTurn n).toSurface.frame q from h1,
    show (coev.compSurface ev).frame q = coev.toSurface.frame q from h2]
  rfl

/-- After the middle a standard circle is the untwisted one. -/
theorem frame_circleTurn_of_gt (n : ℤ) {q : SurfaceSpace} (h : 1 < q.2.1) :
    (circleTurn n).toSurface.frame q = (coev.comp ev).toSurface.frame q :=
  (FramedSurface.agreeOn_glueTime_of_gt ((stateTurn n).exists_agreeOn ev) q h).2.trans
    (FramedSurface.agreeOn_glueTime_of_gt (coev.exists_agreeOn ev) q h).2.symm

/-- At the middle a standard circle has two points. -/
theorem circle_curve_middle {x : ℝ × Ambient} (hx : x ∈ (coev.comp ev).curve) (h : x.1 = 1) :
    x = (1, 0) ∨ x = (1, Canon.firstAxis) :=
  (coev_curve_of_gt ((FramedSurface.agreeOn_glueTime_of_le (coev.exists_agreeOn ev)
    ((0 : ℝ), x) h.le).1.1 hx) (by rw [h]; norm_num)).imp (fun e ↦ Prod.ext h e)
    fun e ↦ Prod.ext h e

/-- The point at the middle on the turned strand is on every standard circle. -/
theorem middle_mem_circleTurn (n : ℤ) : ((1 : ℝ), (0 : Ambient)) ∈ (circleTurn n).curve := by
  rw [curve_circleTurn]
  exact (FramedSurface.agreeOn_glueTime_of_le (coev.exists_agreeOn ev)
    ((0 : ℝ), (1 : ℝ), (0 : Ambient)) (le_refl (1 : ℝ))).1.2
    ((agreeOn_coev_pairEnd ((0 : ℝ), (1 : ℝ), (0 : Ambient))
      (show (3 / 4 : ℝ) < 1 by norm_num)).1.2 (mem_pairEnd.2 (Or.inl rfl)))

/-- Rotating by the angles along the circle keeps the sense of a vector and the upward vector. -/
theorem coord_circle {q : SurfaceSpace} {n : ℤ} {w : ℝ × Ambient}
    (hq : q ∈ (circleTurn n).toSurface.carrier)
    (hw : ((0 : ℝ), w) ∈ Submodule.span ℝ (tangentConeAt ℝ (circleTurn n).toSurface.carrier q)) :
    ∃ b : ℝ, frameCoord ((coev.comp ev).toSurface.frame q) (0, w) = b * I ∧
      ((0 : ℝ), w) = b • (coev.comp ev).toSurface.frame q 1 ∧
      ((starRingEnd ℂ) (frameCoord ((circleTurn n).toSurface.frame q) (0, w)) *
        frameCoord ((circleTurn n).toSurface.frame q) (1, 0)).im = -b := by
  have hq' : q ∈ (coev.comp ev).toSurface.carrier := hq
  obtain ⟨h0, h1⟩ := frame_circle hq'
  have hsum := FramedSurface.comb_frameCoord (S := (coev.comp ev).toSurface) hq' hw
  have hre : (frameCoord ((coev.comp ev).toSurface.frame q) (0, w)).re = 0 := by
    simpa [h0, h1] using congrArg Prod.fst hsum
  have hz := (Complex.re_add_im (frameCoord ((coev.comp ev).toSurface.frame q) (0, w))).symm
  rw [hre, Complex.ofReal_zero, zero_add] at hz
  refine ⟨_, hz, by rw [hre, zero_smul, zero_add] at hsum; exact hsum.symm, ?_⟩
  have hup : frameCoord ((coev.comp ev).toSurface.frame q) (1, 0) = 1 := by
    rw [← h0]
    simpa [Complex.ext_iff] using
      frameCoord_combination ((coev.comp ev).toSurface.isTangentFrame q hq').2.1 1 0
  have hrot : ∃ θ : ℝ, (circleTurn n).toSurface.frame q =
      recombine (rotation2 θ) ((coev.comp ev).toSurface.frame q) := by
    rcases le_or_gt q.2.1 1 with hle | hgt
    · exact ⟨_, frame_circleTurn_of_le n hle⟩
    · exact ⟨0, by rw [frame_circleTurn_of_gt n hgt, rotation2_zero, recombine_one2]⟩
  obtain ⟨θ, hθ⟩ := hrot
  have hw1 : ((1 : ℝ), (0 : ℝ × Ambient)) ∈
      Submodule.span ℝ (tangentConeAt ℝ (circleTurn n).toSurface.carrier q) := by
    rw [← h0]
    exact ((coev.comp ev).toSurface.isTangentFrame q hq').2.2 0
  have e1 := FramedSurface.frameCoord_of_rotation (S := (coev.comp ev).toSurface)
    (T := (circleTurn n).toSurface) hq' hq hθ hw
  have e2 := FramedSurface.frameCoord_of_rotation (S := (coev.comp ev).toSurface)
    (T := (circleTurn n).toSurface) hq' hq hθ hw1
  have hsame : ((starRingEnd ℂ) (frameCoord ((coev.comp ev).toSurface.frame q) (0, w)) *
      frameCoord ((coev.comp ev).toSurface.frame q) (1, 0)).im =
    ((starRingEnd ℂ) (frameCoord ((circleTurn n).toSurface.frame q) (0, w)) *
      frameCoord ((circleTurn n).toSurface.frame q) (1, 0)).im := by
    have hn : (starRingEnd ℂ) (exp ((θ : ℂ) * I)) * exp ((θ : ℂ) * I) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      simp
    rw [e1, e2, map_mul, mul_mul_mul_comm, hn, one_mul]
  rw [← hsame, hup]
  conv_lhs => rw [hz]
  simp

/-- After passing the turned strand at the middle a positive loop runs back in time as far as the
middle of the other strand, and stays after the middle for the rest of the period. -/
theorem exists_crossing {n : ℤ} {γ v : ℝ → ℝ × Ambient} (h : (circleTurn n).IsPositiveLoop γ v)
    {τ : ℝ} (hτ : γ τ = ((1 : ℝ), (0 : Ambient))) :
    ∃ σ ∈ Ioo τ (τ + 1), γ σ = (1, Canon.firstAxis) ∧ (∀ t ∈ Icc τ σ, (γ t).1 ≤ 1) ∧
      ∀ t ∈ Ioo σ (τ + 1), 1 < (γ t).1 := by
  set f : ℝ → ℝ := fun t ↦ (γ t).1
  have hf : ∀ t, HasDerivAt f (v t).1 t := fun t ↦
    (hasFDerivAt_fst (p := γ t)).comp_hasDerivAt t (h.hasDerivAt t)
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t ↦ (hf t).continuousAt
  have hP := h.isVectorPath
  choose b hcoord hvel him using fun t ↦ coord_circle (hP.mem t) (hP.tangent t)
  have hb : ∀ t, b t < 0 := fun t ↦ by linarith [h.positive t, him t]
  have hfτ : f τ = 1 := show (γ τ).1 = 1 by rw [hτ]
  have hneg : (v τ).1 < 0 := by
    have hval := congrArg (fun p : SurfaceSpace ↦ p.2.1) (hvel τ)
    have he : ((coev.comp ev).toSurface.frame (0, γ τ) 1).2.1 = 1 := by
      have hm : ((0 : ℝ), γ τ) ∈ coev.toSurface.carrier :=
        (FramedSurface.agreeOn_glueTime_of_le (coev.exists_agreeOn ev) _
          (show (γ τ).1 ≤ 1 from hfτ.le)).1.1 (h.mem τ)
      rw [show (coev.comp ev).toSurface.frame (0, γ τ) = coev.toSurface.frame (0, γ τ) from
        (FramedSurface.agreeOn_glueTime_of_le (coev.exists_agreeOn ev) _
          (show (γ τ).1 ≤ 1 from hfτ.le)).2]
      change (((tangentialFraming isRegularFunction_neg_elbowFn).surface.frame (0, γ τ)) 1).2.1 = 1
      rw [BandFraming.frame_surface _ hm, hτ]
      simp [tangentialFraming, tangentialField, bandEmbed_apply, bandCoords_apply]
    simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, he, mul_one] at hval
    exact hval ▸ hb τ
  obtain ⟨δ, hδ, hside⟩ : ∃ δ > 0, δ < 1 / 2 ∧
      (∀ t ∈ Ioo τ (τ + δ), f t < 1) ∧ ∀ t ∈ Ioo (τ - δ) τ, 1 < f t := by
    have hev := (hasDerivAt_iff_tendsto_slope.1 (hf τ)).eventually (eventually_lt_nhds hneg)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hev⟩ := hev
    have hkey : ∀ t, |t - τ| < ε → t ≠ τ → (f t - 1) / (t - τ) < 0 := fun t ht hne ↦ by
      have := hev (y := t) ht hne
      rwa [slope_def_field, hfτ] at this
    refine ⟨min ε (1 / 3), lt_min hε (by norm_num), by linarith [min_le_right ε (1 / 3 : ℝ)],
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rcases div_neg_iff.1 (hkey t (abs_lt.2 ⟨by linarith [ht.1],
        by linarith [ht.2, min_le_left ε (1 / 3 : ℝ)]⟩) ht.1.ne') with h' | h' <;>
        linarith [ht.1, h'.1, h'.2]
    · rcases div_neg_iff.1 (hkey t (abs_lt.2 ⟨by linarith [ht.1, min_le_left ε (1 / 3 : ℝ)],
        by linarith [ht.2]⟩) ht.2.ne) with h' | h' <;> linarith [ht.2, h'.1, h'.2]
  obtain ⟨hδ2, hright, hleft⟩ := hside
  have hlow := hright (τ + δ / 2) ⟨by linarith, by linarith⟩
  have hhigh : 1 < f (τ + 1 - δ / 2) := by
    have he : f (τ - δ / 2 + 1) = f (τ - δ / 2) := congrArg Prod.fst (h.periodic _)
    rw [show τ + 1 - δ / 2 = τ - δ / 2 + 1 by ring, he]
    exact hleft _ ⟨by linarith, by linarith⟩
  obtain ⟨σ, hσ, hσ1⟩ := intermediate_value_Ioo
    (show τ + δ / 2 ≤ τ + 1 - δ / 2 by linarith) hfc.continuousOn ⟨hlow, hhigh⟩
  have haxis : ∀ t ∈ Ioo τ (τ + 1), f t = 1 → γ t = (1, Canon.firstAxis) := fun t ht ht1 ↦ by
    rcases circle_curve_middle (show γ t ∈ (coev.comp ev).curve from h.mem t) ht1 with e | e
    · obtain ⟨k, hk⟩ := h.injective_mod τ t (by rw [hτ, e])
      have hk0 : (0 : ℝ) < k := by linarith [ht.1]
      have hk1 : (k : ℝ) < 1 := by linarith [ht.2]
      norm_cast at hk0 hk1
      omega
    · exact e
  have hσ' : σ ∈ Ioo τ (τ + 1) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have huniq : ∀ t ∈ Ioo τ (τ + 1), f t = 1 → t = σ := fun t ht ht1 ↦ by
    obtain ⟨k, hk⟩ := h.injective_mod σ t (by rw [haxis t ht ht1, haxis σ hσ' hσ1])
    have hk0 : (-1 : ℝ) < k := by linarith [ht.1, hσ'.2]
    have hk1 : (k : ℝ) < 1 := by linarith [ht.2, hσ'.1]
    norm_cast at hk0 hk1
    simp [hk, show k = 0 by omega]
  have hbefore : ∀ t ∈ Icc τ σ, f t ≤ 1 := fun t ht ↦ le_of_not_gt fun hgt ↦ by
    rcases eq_or_lt_of_le ht.1 with e | e
    · linarith [e ▸ hfτ]
    have hd : τ < min (τ + δ / 2) t := lt_min (by linarith) e
    obtain ⟨u, hu, hu1⟩ := intermediate_value_Icc (min_le_right (τ + δ / 2) t) hfc.continuousOn
      ⟨(hright _ ⟨hd, (min_le_left _ _).trans_lt (by linarith)⟩).le, hgt.le⟩
    have := huniq u ⟨hd.trans_le hu.1, by linarith [hu.2, ht.2, hσ'.2]⟩ hu1
    rcases eq_or_lt_of_le hu.2 with e' | e'
    · linarith [e' ▸ hu1]
    · linarith [ht.2]
  have hafter : ∀ t ∈ Ioo σ (τ + 1), 1 < f t := fun t ht ↦ lt_of_not_ge fun hle ↦ by
    have hm : t ≤ max (τ + 1 - δ / 2) t := le_max_right _ _
    have hlt : max (τ + 1 - δ / 2) t < τ + 1 := max_lt (by linarith) ht.2
    have hbig : 1 < f (max (τ + 1 - δ / 2) t) := by
      rcases le_total t (τ + 1 - δ / 2) with hc | hc
      · rwa [max_eq_left hc]
      · rw [max_eq_right hc]
        have he : f (t - 1 + 1) = f (t - 1) := congrArg Prod.fst (h.periodic _)
        rw [sub_add_cancel] at he
        exact he ▸ hleft _ ⟨by linarith, by linarith [ht.2]⟩
    obtain ⟨u, hu, hu1⟩ := intermediate_value_Icc hm hfc.continuousOn ⟨hle, hbig.le⟩
    linarith [huniq u ⟨by linarith [hσ'.1, ht.1, hu.1], hu.2.trans_lt hlt⟩ hu1, hu.1, ht.1]
  exact ⟨σ, hσ', haxis σ hσ' hσ1, hbefore, hafter⟩

/-- The velocity of a positive loop around the standard circle turned `n` times turns `n`
times. -/
theorem loopTurning_circleTurn {n : ℤ} {γ v : ℝ → ℝ × Ambient}
    (h : (circleTurn n).IsPositiveLoop γ v) :
    (circleTurn n).loopTurning γ v = n := by
  obtain ⟨τ, hτ⟩ := h.subset_range (middle_mem_circleTurn n)
  obtain ⟨σ, hσ', hσax, hbefore, hafter⟩ := exists_crossing h hτ
  have hP := h.isVectorPath
  choose b hcoord _ him using fun t ↦ coord_circle (hP.mem t) (hP.tangent t)
  have hb : ∀ t, b t < 0 := fun t ↦ by linarith [h.positive t, him t]
  -- paths stopped outside one period
  set r : ℝ → ℝ := fun t ↦ max τ (min (τ + 1) t)
  have hr : Continuous r := by fun_prop
  have hmem : ∀ t, r t ∈ Icc τ (τ + 1) := fun t ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hrid : ∀ t ∈ uIcc τ (τ + 1), r t = t := fun t ht ↦ by
    rw [uIcc_of_le (by linarith)] at ht
    simp [r, ht.1, ht.2]
  let θ : ℝ → ℝ := fun t ↦ stateAngle n (γ (min σ (r t)))
  have hθ : Continuous θ := (contDiff_stateAngle n).continuous.comp
    ((hP.continuous_point.snd).comp (continuous_const.min hr))
  have hS : (coev.comp ev).toSurface.IsVectorPath (fun t ↦ (0, γ (r t)))
      fun t ↦ (0, v (r t)) :=
    ⟨hP.continuous_point.comp hr, hP.continuous_vector.comp hr, fun t ↦ hP.mem (r t),
      fun t ↦ hP.tangent (r t), fun t ↦ hP.ne_zero (r t)⟩
  have hT : (circleTurn n).toSurface.IsVectorPath (fun t ↦ (0, γ (r t)))
      fun t ↦ (0, v (r t)) :=
    ⟨hP.continuous_point.comp hr, hP.continuous_vector.comp hr, fun t ↦ hP.mem (r t),
      fun t ↦ hP.tangent (r t), fun t ↦ hP.ne_zero (r t)⟩
  have hzero : stateAngle n (γ σ) = 0 := by
    rw [hσax, stateAngle_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num),
      Canon.firstCoord_firstAxis, sub_self, mul_zero]
  have hone : stateAngle n (γ τ) = n * (2 * π) := by
    rw [hτ, stateAngle_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)]
    simp
  have hframe : ∀ t, (circleTurn n).toSurface.frame (0, γ (r t)) =
      recombine (rotation2 (θ t)) ((coev.comp ev).toSurface.frame (0, γ (r t))) := fun t ↦ by
    rcases le_or_gt (r t) σ with hle | hgt
    · rw [show θ t = stateAngle n (γ (r t)) by simp only [θ, min_eq_right hle]]
      exact frame_circleTurn_of_le n (hbefore _ ⟨(hmem t).1, hle⟩)
    · rw [show θ t = 0 by simp only [θ, min_eq_left hgt.le, hzero], rotation2_zero, recombine_one2]
      rcases eq_or_lt_of_le (hmem t).2 with e | e
      · rw [e, h.periodic τ, frame_circleTurn_of_le n (show (γ τ).1 ≤ 1 from hτ ▸ le_rfl), hone,
          rotation2_int, recombine_one2]
      · exact frame_circleTurn_of_gt n (hafter _ ⟨hgt, e⟩)
  have hflat : (coev.comp ev).toSurface.pathTurning (fun t ↦ (0, γ (r t)))
      (fun t ↦ (0, v (r t))) τ (τ + 1) = 0 := by
    refine (winding_polar (r := fun t ↦ ‖frameCoord ((coev.comp ev).toSurface.frame (0, γ (r t)))
      (0, v (r t))‖) (θ := fun _ ↦ -(π / 2)) hS.continuous_frameCoord.norm
      (fun t ↦ norm_pos_iff.2 (hS.frameCoord_ne_zero t)) continuous_const fun t ↦ ?_).trans
      (by simp)
    rw [hcoord (r t)]
    simp [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, abs_of_neg (hb (r t))]
  rw [h.loopTurning_eq τ]
  calc (circleTurn n).toSurface.pathTurning (fun t ↦ (0, γ t)) (fun t ↦ (0, v t)) τ (τ + 1)
      = (circleTurn n).toSurface.pathTurning (fun t ↦ (0, γ (r t))) (fun t ↦ (0, v (r t)))
          τ (τ + 1) :=
        winding_congr hP.continuous_frameCoord hP.frameCoord_ne_zero hT.continuous_frameCoord
          hT.frameCoord_ne_zero fun t ht ↦ by simp only [hrid t ht]
    _ = 0 - (θ (τ + 1) - θ τ) / (2 * π) := by
        rw [FramedSurface.pathTurning_of_rotation hS hT hθ hframe, hflat]
    _ = n := by
        simp only [θ, hrid _ right_mem_uIcc, hrid _ left_mem_uIcc, min_eq_left hσ'.2.le,
          min_eq_right hσ'.1.le, hzero, hone]
        field_simp [Real.pi_ne_zero]
        ring

end FramedModel

end CobordismLow
