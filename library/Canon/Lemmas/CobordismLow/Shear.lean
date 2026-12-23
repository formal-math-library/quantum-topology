import Canon.CobordismLow.Framed.Whiskering
import Canon.Lemmas.CobordismLow.Glue
import Canon.Lemmas.CobordismLow.Profiles
import Canon.Lemmas.CobordismLow.TimeImage
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Surfaces slid in time with straightened framing

A framed surface slid in time by a function of the height, with the change of the framing by the
differential switched off where the surface contains the direction of time, is a framed surface.
A framed 1-bordism has a switch that is `0` on its collars and `1` off them.

## Main results

* `CobordismLow.FramedSurface.exists_shear`: slid surfaces exist.
* `CobordismLow.FramedBordism.exists_switch`: switches for the framing of a framed 1-bordism.
* `CobordismLow.FramedTwoBordism.exists_adapted_bound`: a 2-bordism is the sheet of its target to
  the right of every curve that is high enough.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- Near a point where a set is a union of lines in the direction of time, that direction is
tangent. -/
theorem timeVec_mem_span_of_eventually {C : Set SurfaceSpace} {p : SurfaceSpace}
    (h : ∀ᶠ r in 𝓝 (0 : ℝ), p + r • timeVec ∈ C) :
    timeVec ∈ Submodule.span ℝ (tangentConeAt ℝ C p) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  have hseg : segment ℝ p (p + (ε / 2) • timeVec) ⊆ C := by
    rw [segment_eq_image']
    rintro _ ⟨r, hr, rfl⟩
    rw [add_sub_cancel_left]
    change p + r • (ε / 2) • timeVec ∈ C
    rw [smul_smul]
    refine hball ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hr.1 (half_pos hε).le)]
    nlinarith [hr.2]
  have := Submodule.subset_span (R := ℝ) (mem_tangentConeAt_of_segment_subset hseg)
  rw [add_sub_cancel_left] at this
  exact (Submodule.smul_mem_iff _ (half_pos hε).ne').1 this

namespace FramedSurface

variable {c μ : ℝ → ℝ} {A : FramedSurface}

/-- The points to the left of a continuous curve form an open set. -/
theorem isOpen_leftOfCurve (hc : Continuous c) : IsOpen (leftOfCurve c) :=
  isOpen_lt (continuous_fst.comp continuous_snd) (hc.comp continuous_fst)

/-- The points to the right of a continuous curve form an open set. -/
theorem isOpen_rightOfCurve (hc : Continuous c) : IsOpen (rightOfCurve c) :=
  isOpen_lt (hc.comp continuous_fst) (continuous_fst.comp continuous_snd)

/-- Where a surface agrees with a sheet on an open set, the direction of time is tangent to it. -/
theorem timeVec_mem_span_of_agreeOn_sheet {U : Set SurfaceSpace} {Y : FramedPoints}
    (hU : IsOpen U) (h : AgreeOn U A Y.sheet) {p : SurfaceSpace} (hp : p ∈ A.carrier)
    (hpU : p ∈ U) : timeVec ∈ Submodule.span ℝ (tangentConeAt ℝ A.carrier p) := by
  refine timeVec_mem_span_of_eventually ?_
  have hcont : Continuous fun r : ℝ ↦ p + r • timeVec := by fun_prop
  filter_upwards [hcont.continuousAt.preimage_mem_nhds
    (t := U) (by simpa using hU.mem_nhds hpU)] with r hr
  refine (h _ hr).1.2 ?_
  change (p + r • timeVec).2.2 ∈ Y.carrier
  have hu : (p + r • timeVec).2.2 = p.2.2 := by simp [timeVec]
  rw [hu]
  exact (h p hpU).1.1 hp

/-- The slid frame is the frame moved by a triangular linear map. -/
theorem shearFrame_eq_timeLinear (A : FramedSurface) (c μ : ℝ → ℝ) (q : SurfaceSpace) (i : Fin 2) :
    A.shearFrame c μ q i =
      timeLinear (μ (q.2.1 - c q.1) * deriv c q.1) 1 (A.frame (unshear c q) i) := by
  simp only [shearFrame, timeLinear_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add, one_mul,
    add_zero, true_and, and_true]
  ring

/-- The partial slopes of sliding in time by `c` are the derivative of `c` and `1`. -/
theorem fderiv_shear (hc : ContDiff ℝ ∞ c) (x : ℝ × ℝ) :
    fderiv ℝ (fun x : ℝ × ℝ ↦ x.2 + c x.1) x (1, 0) = deriv c x.1 ∧
      fderiv ℝ (fun x : ℝ × ℝ ↦ x.2 + c x.1) x (0, 1) = 1 := by
  have h : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2 + c x.1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ + (fderiv ℝ c x.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) x :=
    hasFDerivAt_snd.fun_add
      ((hc.differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst)
  rw [h.fderiv]
  simp

/-- Sliding in time by a smooth function of the height is a change of time. -/
theorem isTimeChange_shear (hc : ContDiff ℝ ∞ c) :
    IsTimeChange (fun x ↦ x.2 + c x.1) fun x ↦ x.2 - c x.1 :=
  ⟨contDiff_snd.add (hc.comp contDiff_fst), contDiff_snd.sub (hc.comp contDiff_fst),
    fun _ ↦ sub_add_cancel _ _, fun _ ↦ add_sub_cancel_right _ _,
    fun x ↦ by rw [(fderiv_shear hc x).2]; exact one_pos⟩

/-- The slid surface exists when the change of the framing is the differential wherever the
direction of time is not tangent. -/
theorem exists_shear (A : FramedSurface) (hc : ContDiff ℝ ∞ c) (hμ : ContDiff ℝ ∞ μ)
    (htan : ∀ p ∈ A.carrier, μ p.2.1 ≠ 1 →
      timeVec ∈ Submodule.span ℝ (tangentConeAt ℝ A.carrier p)) :
    ∃ B : FramedSurface, ∀ q, (q ∈ B.carrier ↔ unshear c q ∈ A.carrier) ∧
      B.frame q = A.shearFrame c μ q := by
  obtain ⟨B, hB⟩ := exists_isTimeImage A (isTimeChange_shear hc)
    (γ := fun x ↦ μ x.2 * deriv c x.1) (μ := fun _ ↦ 1)
    ((hμ.comp contDiff_snd).mul ((hc.iterate_deriv 1).comp contDiff_fst)) contDiff_const
    (fun _ ↦ one_pos) fun p hp ↦ by
      by_cases h : μ p.2.1 = 1
      · obtain ⟨h₁, h₂⟩ := fderiv_shear hc (heightTime p)
        exact .inl ⟨by rw [h₁]; simp [heightTime, h], h₂.symm⟩
      · exact .inr (htan p hp h)
  refine ⟨B, fun q ↦ ⟨hB.mem_iff (isTimeChange_shear hc) q, funext fun i ↦ ?_⟩⟩
  rw [hB.frame_eq (isTimeChange_shear hc) q i, shearFrame_eq_timeLinear]
  rfl

/-- The slid frame of a surface is its frame where the switch or the slope vanishes. -/
theorem shearFrame_eq_frame (A : FramedSurface) {q : SurfaceSpace}
    (h : μ (q.2.1 - c q.1) = 0 ∨ deriv c q.1 = 0) :
    A.shearFrame c μ q = A.frame (unshear c q) := by
  funext i
  rcases h with h | h <;> simp [shearFrame, h]

/-- A constant slide is a translation. -/
theorem frame_unshear_eq_translate (A : FramedSurface) {L : ℝ} {q : SurfaceSpace}
    (h : c q.1 = L) :
    (unshear c q ∈ A.carrier ↔ q ∈ (A.translate 0 L).carrier) ∧
      A.frame (unshear c q) = (A.translate 0 L).frame q := by
  rw [mem_translate, frame_translate, unshear, h, sub_zero]
  exact ⟨Iff.rfl, rfl⟩

end FramedSurface

namespace FramedBordism

open FramedSurface

variable {X Y : FramedPoints}

/-- The framing of a framed 1-bordism has a switch: a smooth function of the time which vanishes
near and beyond the two ends, and which is `1` where the direction of time is not tangent. -/
theorem exists_switch (N : FramedBordism X Y) : ∃ μ : ℝ → ℝ, ∃ η > 0, ContDiff ℝ ∞ μ ∧
    (∀ r < η, μ r = 0) ∧ (∀ r, N.length - η < r → μ r = 0) ∧
    ∀ p ∈ N.toSurface.carrier, μ p.2.1 ≠ 1 →
      timeVec ∈ Submodule.span ℝ (tangentConeAt ℝ N.toSurface.carrier p) := by
  obtain ⟨δ, hδ, hX, hY⟩ := N.exists_collar
  refine ⟨fun r ↦ Real.smoothTransition ((r - δ / 3) / (δ / 3)) *
      Real.smoothTransition ((N.length - δ / 3 - r) / (δ / 3)), δ / 3, by positivity,
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)),
    fun r hr ↦ ?_, fun r hr ↦ ?_, fun p hp hμ ↦ ?_⟩
  · simp [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hr.le) (by positivity : 0 ≤ δ / 3))]
  · simp [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (show N.length - δ / 3 - r ≤ 0 by linarith)
        (by positivity : 0 ≤ δ / 3))]
  · rcases lt_or_ge p.2.1 δ with h | h
    · exact timeVec_mem_span_of_agreeOn_sheet (isOpen_beforeTime δ) hX hp h
    rcases lt_or_ge (N.length - δ) p.2.1 with h' | h'
    · exact timeVec_mem_span_of_agreeOn_sheet (isOpen_afterTime _) hY hp h'
    refine absurd ?_ hμ
    simp only [Real.smoothTransition.one_of_one_le
        ((one_le_div (by positivity : 0 < δ / 3)).2 (show δ / 3 ≤ p.2.1 - δ / 3 by linarith)),
      Real.smoothTransition.one_of_one_le
        ((one_le_div (by positivity : 0 < δ / 3)).2
          (show δ / 3 ≤ N.length - δ / 3 - p.2.1 by linarith)), mul_one]

end FramedBordism

namespace FramedTwoBordism

open FramedSurface

variable {X Y : FramedPoints} {M M' : FramedBordism X Y}

/-- A profile is bounded above. -/
theorem IsProfile.exists_le {L L' : ℝ} {c : ℝ → ℝ} (h : IsProfile L L' c) :
    ∃ D, ∀ s, c s ≤ D :=
  let ⟨_, hl, hr⟩ := h.exists_eq
  let ⟨D, hD⟩ := exists_abs_le_of_eq_const h.contDiff.continuous hl hr
  ⟨D, fun s ↦ (le_abs_self _).trans (hD s)⟩

/-- A 2-bordism is the sheet of its target to the right of every curve that is high enough over a
long enough interval of heights and not below the lengths of the two ends outside it. -/
theorem exists_adapted_bound (S : FramedTwoBordism M M') : ∃ η B₀ D₀, 0 < η ∧ 0 ≤ B₀ ∧
    M.length ≤ D₀ ∧ M'.length ≤ D₀ ∧
    ∀ B, B₀ ≤ B → ∀ k : ℝ → ℝ, (∀ s ∈ Icc (-B) B, D₀ ≤ k s) →
      (∀ s, s ≤ -B → M.length ≤ k s) → (∀ s, B ≤ s → M'.length ≤ k s) →
      AgreeOn (rightOfCurve fun s ↦ k s - η) S.toSurface Y.sheet := by
  obtain ⟨a, ha⟩ := S.exists_bottom
  obtain ⟨b, hb⟩ := S.exists_top
  obtain ⟨R, hR⟩ := S.exists_right
  obtain ⟨δ₁, hδ₁, -, hM⟩ := M.exists_collar
  obtain ⟨δ₂, hδ₂, -, hM'⟩ := M'.exists_collar
  set η := min 1 (min δ₁ δ₂)
  refine ⟨η, max (max (-a) b) 0, max (max M.length M'.length) (R + 1),
    lt_min one_pos (lt_min hδ₁ hδ₂), le_max_right _ _,
    (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    fun B hB k hk hkL hkR q hq ↦ ?_⟩
  obtain ⟨⟨hBa, hBb⟩, -⟩ : (-a ≤ B ∧ b ≤ B) ∧ 0 ≤ B := by
    simpa only [max_le_iff] using hB
  have hη : η ≤ 1 ∧ η ≤ δ₁ ∧ η ≤ δ₂ := ⟨min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hq' : k q.1 - η < q.2.1 := hq
  rcases lt_or_ge R q.2.1 with h | hqR
  · exact hR q h
  rcases lt_or_ge q.1 (-B) with h | hqa
  · have h' : q ∈ afterTime (M.length - δ₁) :=
      show M.length - δ₁ < q.2.1 by linarith [hkL q.1 h.le]
    have hq₁ : q ∈ belowHeight a := show q.1 < a by linarith
    exact ⟨(ha q hq₁).1.trans (hM q h').1, (ha q hq₁).2.trans (hM q h').2⟩
  rcases lt_or_ge B q.1 with h | hqb
  · have h' : q ∈ afterTime (M'.length - δ₂) :=
      show M'.length - δ₂ < q.2.1 by linarith [hkR q.1 h.le]
    have hq₁ : q ∈ aboveHeight b := show b < q.1 by linarith
    exact ⟨(hb q hq₁).1.trans (hM' q h').1, (hb q hq₁).2.trans (hM' q h').2⟩
  · linarith [hk q.1 ⟨hqa, hqb⟩, le_max_right (max M.length M'.length) (R + 1)]

/-- Profiles with a plateau of any height not below the two lengths exist. -/
theorem exists_plateau_profile {L L' B D : ℝ} (hL0 : 0 ≤ L) (hL0' : 0 ≤ L') (hB : 0 ≤ B)
    (hL : L ≤ D) (hL' : L' ≤ D) :
    ∃ k, IsProfile L L' k ∧ (∀ s ∈ Icc (-B) B, k s = D) ∧
      (∀ s, s ≤ -B → L ≤ k s) ∧ ∀ s, B ≤ s → L' ≤ k s := by
  obtain ⟨k, hk, hkl, hkr, hkm, hkL, hkR, hkb⟩ :=
    exists_profile (a := -B) (b := B) (by linarith) hL hL'
  exact ⟨k, ⟨hk, fun s ↦ (le_min hL0 hL0').trans (hkb s).1, B + 1,
    fun s hs ↦ hkl s (by linarith), hkr⟩, hkm, hkL, hkR⟩

/-- A 2-bordism read between equal 1-bordisms. -/
theorem exists_copy {N N' : FramedBordism X Y} (S : FramedTwoBordism M M') (h : M = N)
    (h' : M' = N') : ∃ S' : FramedTwoBordism N N', S'.toSurface = S.toSurface := by
  subst h h'
  exact ⟨S, rfl⟩

end FramedTwoBordism

end CobordismLow
