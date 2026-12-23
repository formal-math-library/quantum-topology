/-
Positive flows of disoriented one-manifolds.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.Directions
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.PositiveField
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.RayFlow
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.SmoothFlow

/-!
# Positive flows

The flow of a positive field of a closed disoriented one-manifold leads from sources to sinks.

## Main definitions and results

* `ClarkMorrisonWalker.DisorientedCurve.PositiveFlow`: the flow of a positive field.
* `ClarkMorrisonWalker.DisorientedCurve.nonempty_positiveFlow`: there is one.
* `ClarkMorrisonWalker.DisorientedCurve.PositiveFlow.isRayFlow`: it leads from sources to sinks.
-/

open Set Filter Function Topology Module Manifold
open scoped ContDiff

noncomputable section

namespace ClarkMorrisonWalker.DisorientedCurve

variable (X : DisorientedCurve)

/-- The flow of a vector field which is positive off the marks, with coordinates `s` around marks in
which the field is `κ s ∂/∂s`, for a sign `κ`.  The mark is a source or a sink as `κ` is `1` or
`-1`. -/
structure PositiveFlow where
  /-- The vector field. -/
  field : (x : X.carrier) → TangentSpace (𝓡 1) x
  /-- Its flow. -/
  flow : ℝ → X.carrier → X.carrier
  /-- The signs of the marks. -/
  sign : X.mark → ℝ
  /-- The inverses of the coordinates. -/
  curve : X.mark → ℝ → X.carrier
  contMDiff_field : ContMDiff (𝓡 1) (𝓡 1).tangent ∞
    (fun x => (⟨x, field x⟩ : TangentBundle (𝓡 1) X.carrier))
  isPositive_field : ∀ x ∉ X.mark, X.IsPositive x (field x)
  flow_zero : ∀ x, flow 0 x = x
  flow_add : ∀ s t x, flow (s + t) x = flow s (flow t x)
  isMIntegralCurve : ∀ x, IsMIntegralCurve (fun t => flow t x) field
  sign_eq : ∀ m, sign m = 1 ∨ sign m = -1
  isMarkCurve : ∀ m, IsMarkCurve field (sign m) m (curve m)
  eq_of_eq : ∀ {m m' s s'}, s ∈ Ioo (-1 : ℝ) 1 → s' ∈ Ioo (-1 : ℝ) 1 → curve m s = curve m' s' →
    m = m'
  flow_curve : ∀ m {s t}, s ∈ Ioo (-1 : ℝ) 1 → sign m * t ≤ 0 →
    flow t (curve m s) = curve m (s * Real.exp (sign m * t))

variable {X}

/-- In the coordinate the integral curves are exponential functions. -/
theorem IsMarkCurve.isMIntegralCurveOn {v : (x : X.carrier) → TangentSpace (𝓡 1) x} {κ : ℝ}
    {m : X.carrier} {c : ℝ → X.carrier} (h : IsMarkCurve v κ m c) {s : ℝ} {J : Set ℝ}
    (hJ : ∀ t ∈ J, s * Real.exp (κ * t) ∈ Ioo (-1 : ℝ) 1) :
    IsMIntegralCurveOn (fun t => c (s * Real.exp (κ * t))) v J := fun t ht => by
  have h1 := (h.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds (hJ t ht))).mdifferentiableAt (by simp)
  have h2 : HasDerivAt (fun t => s * Real.exp (κ * t)) (κ * (s * Real.exp (κ * t))) t := by
    have h := ((hasDerivAt_id t).const_mul κ).exp.const_mul s
    exact h.congr_deriv (by simp only [id, mul_one]; ring)
  have h3 := h1.hasMFDerivAt.comp t h2.hasFDerivAt.hasMFDerivAt
  refine HasMFDerivAt.hasMFDerivWithinAt (h3.congr_mfderiv (ContinuousLinearMap.ext_ring ?_))
  have h4 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) c (s * Real.exp (κ * t)) ((κ * (s * Real.exp (κ * t))) •
      (1 : ℝ)) = v (c (s * Real.exp (κ * t))) := (map_smul _ _ _).trans (h.field _ (hJ t ht)).symm
  rw [smul_eq_mul, mul_one] at h4
  refine Eq.trans (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) c (s * Real.exp (κ * t))) ?_)
    (h4.trans (one_smul ℝ _).symm)
  exact one_smul ℝ _

variable (X)

/-- There is a positive flow. -/
theorem nonempty_positiveFlow : Nonempty X.PositiveFlow := by
  obtain ⟨v, hv, hpos, κ, c, hκ, hc, hcc⟩ := X.exists_positiveField
  obtain ⟨Θ, -, h0, hint, hadd, -, -, huniq⟩ := exists_contMDiff_flow hv isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  refine ⟨⟨v, Θ, κ, c, hv, hpos, h0, hadd, hint, hκ, hc, fun hs hs' h => hcc _ _ _ hs _ hs' h,
    fun m s t hs ht => ?_⟩⟩
  -- the curve stays in the coordinate for a while before and after
  have h1 : |s| * Real.exp (1 - |s|) < 1 := by
    have h := Real.add_one_lt_exp (sub_ne_zero.2 (abs_lt.2 hs).ne)
    rw [sub_add_cancel] at h
    calc |s| * Real.exp (1 - |s|) < Real.exp (|s| - 1) * Real.exp (1 - |s|) :=
          mul_lt_mul_of_pos_right h (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero]
  have h2 {u : ℝ} (hu : κ m * u < 1 - |s|) : s * Real.exp (κ m * u) ∈ Ioo (-1 : ℝ) 1 := by
    refine abs_lt.1 (lt_of_le_of_lt ?_ h1)
    rw [abs_mul, Real.abs_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hu.le) (abs_nonneg s)
  have h3 : 0 < 1 - |s| := sub_pos.2 (abs_lt.2 hs)
  have h4 : ∃ a b, 0 ∈ Ioo a b ∧ t ∈ Ioo a b ∧ ∀ u ∈ Ioo a b, κ m * u < 1 - |s| := by
    rcases hκ m with h | h <;> rw [h] at ht ⊢
    · exact ⟨t - 1, 1 - |s|, ⟨by linarith, h3⟩, ⟨by linarith, by linarith⟩, fun u hu => by
        linarith [hu.2]⟩
    · exact ⟨-(1 - |s|), t + 1, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        fun u hu => by linarith [hu.1]⟩
  obtain ⟨a, b, h0ab, htab, hab⟩ := h4
  have h5 := huniq _ a b h0ab ((hc m).isMIntegralCurveOn fun u hu => h2 (hab u hu)) t htab
  simpa using h5.symm

namespace PositiveFlow

variable {X} (P : X.PositiveFlow)

/-- The ray on the side `b` of the mark `m`: that of the fringe if `b` is true, and the other one if
not. -/
def ray (m : X.mark) (b : Bool) (s : ℝ) : X.carrier := P.curve m ((if b then 1 else -1) * s)

variable {P} in
theorem side_mul_mem {b : Bool} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (if b then 1 else -1) * s ∈ Ioo (-1 : ℝ) 1 := by
  cases b <;> simp only [mem_Ioo] at hs ⊢ <;> simp <;> constructor <;> linarith

theorem flow_ray (m : X.mark) (b : Bool) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : P.sign m * t ≤ 0) : P.flow t (P.ray m b s) = P.ray m b (s * Real.exp (P.sign m * t)) := by
  rw [ray, P.flow_curve m (side_mul_mem hs) ht, ray, mul_assoc]

theorem eq_of_ray_eq {m m' : X.mark} {b b' : Bool} {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) (h : P.ray m b s = P.ray m' b' s') : m = m' ∧ b = b' ∧ s = s' := by
  obtain rfl := P.eq_of_eq (side_mul_mem hs) (side_mul_mem hs') h
  have h1 := (P.isMarkCurve m).injOn (side_mul_mem hs) (side_mul_mem hs') h
  have h2 := hs.1
  have h3 := hs'.1
  cases b <;> cases b' <;> simp at h1 ⊢ <;> linarith

theorem curve_notMem {m : X.mark} {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (h0 : s ≠ 0) :
    P.curve m s ∉ X.mark := fun h => by
  have h1 := P.eq_of_eq (by simp) hs (P.isMarkCurve ⟨_, h⟩).zero
  exact h0 ((P.isMarkCurve m).injOn (by simp) hs
    ((P.isMarkCurve m).zero.trans (congrArg Subtype.val h1).symm)).symm

theorem flow_mark (m : X.mark) (t : ℝ) : P.flow t m = m := by
  have key {t : ℝ} (ht : P.sign m * t ≤ 0) : P.flow t m = m := by
    have h := P.flow_curve m (s := 0) (by simp) ht
    rwa [zero_mul, (P.isMarkCurve m).zero] at h
  rcases le_total (P.sign m * t) 0 with h | h
  · exact key h
  · conv_lhs => rw [← key (t := -t) (by linarith)]
    rw [← P.flow_add, add_neg_cancel, P.flow_zero]

/-- **A positive flow leads from sources to sinks.** -/
theorem isRayFlow : IsRayFlow X.mark P.flow
    (fun p : {m : X.mark // P.sign m = 1} × Bool => P.ray p.1 p.2)
    (fun p : {m : X.mark // P.sign m = -1} × Bool => P.ray p.1 p.2) where
  zero := P.flow_zero
  add := P.flow_add
  mem_of_mem t x h := by
    have h1 := P.flow_mark ⟨_, h⟩ (-t)
    rw [← P.flow_add, neg_add_cancel, P.flow_zero] at h1
    exact h1 ▸ h
  orbit_mem_nhds x hx ε hε := by
    have h1 := mfderiv_apply_one_of_isMIntegralCurve (P.isMIntegralCurve x) 0
    have h2 := map_nhds_eq_of_bijective_mfderiv (x := (0 : ℝ)) ((contMDiff_of_isMIntegralCurve
      (n := 1) (P.isMIntegralCurve x) (P.contMDiff_field.of_le (by simp))).contMDiffAt)
      (bijective_of_apply_one_ne_zero finrank_euclideanSpace_fin _ (h1.trans_ne
        (P.isPositive_field _ (by rwa [P.flow_zero])).ne_zero))
    rw [P.flow_zero] at h2
    exact h2 ▸ image_mem_map (Ioo_mem_nhds (neg_lt_zero.2 hε) hε)
  source := ⟨fun hs ht h => by
    obtain ⟨h1, h2, h3⟩ := P.eq_of_ray_eq hs ht h
    exact ⟨Prod.ext (Subtype.ext h1) h2, h3⟩, fun i s t hs ht => by
      rw [P.flow_ray _ _ hs (by rwa [i.1.2, one_mul]), i.1.2, one_mul]⟩
  sink := ⟨fun hs ht h => by
    obtain ⟨h1, h2, h3⟩ := P.eq_of_ray_eq hs ht h
    exact ⟨Prod.ext (Subtype.ext h1) h2, h3⟩, fun i s t hs ht => by
      rw [P.flow_ray _ _ hs (by rwa [i.1.2, neg_one_mul, neg_neg]), i.1.2, neg_one_mul, neg_neg]⟩
  source_notMem i s hs := P.curve_notMem (side_mul_mem hs) (by cases i.2 <;> simp [hs.1.ne'])
  sink_notMem i s hs := P.curve_notMem (side_mul_mem hs) (by cases i.2 <;> simp [hs.1.ne'])
  eventually x hx := by
    filter_upwards [(P.isMarkCurve ⟨x, hx⟩).image_mem_nhds]
    rintro _ ⟨s, hs, rfl⟩
    rcases eq_or_ne s 0 with rfl | h0
    · exact Or.inl ((P.isMarkCurve ⟨x, hx⟩).zero ▸ hx)
    have h1 : ∃ b, ∃ s' ∈ Ioo (0 : ℝ) 1, P.ray ⟨x, hx⟩ b s' = P.curve ⟨x, hx⟩ s := by
      rcases h0.lt_or_gt with h | h
      · exact ⟨false, -s, ⟨by linarith, by linarith [hs.1]⟩, by simp [ray]⟩
      · exact ⟨true, s, ⟨h, hs.2⟩, by simp [ray]⟩
    obtain ⟨b, s', hs', h⟩ := h1
    exact Or.inr ((P.sign_eq ⟨x, hx⟩).imp (fun h1 => ⟨(⟨⟨x, hx⟩, h1⟩, b), s', hs', h⟩)
      fun h1 => ⟨(⟨⟨x, hx⟩, h1⟩, b), s', hs', h⟩)

end PositiveFlow

end ClarkMorrisonWalker.DisorientedCurve
