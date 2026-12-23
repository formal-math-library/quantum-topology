/-
The ends of simple arcs in polar coordinates at a marked point of the boundary.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Regular.Curves
import Canon.Lemmas.MarkedSurface.PolarGerm
import Canon.Lemmas.Skein.PositivePairDet

/-!
# Ends in polar coordinates

In the centred half-plane coordinates at a marked point of the boundary a short end of a smooth
simple arc is given by a smooth radius, which grows with positive derivative, and a smooth
angle.  In these coordinates the determinant of two vectors of equal length is given by the
difference of their angles.

## Main results

* `Canon.MarkedSurface.exists_polarEnd`: the polar coordinates of an end.
* `Canon.MarkedSurface.isPositivePair_iff_of_upperAngle`: positive pairs of vectors of equal
  length, by their angles.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology Real

namespace Canon.MarkedSurface

open _root_.MarkedSurface (polarPoint upperAngle halfPlane)
open _root_.Skein.MullerSkein.IsQuantumBracelet (IsPositivePair planeCross)

variable {S : MarkedSurface}

@[simp] lemma planeToComplex_re (v : EuclideanSpace ℝ (Fin 2)) : (planeToComplex v).re = v 1 := rfl

/-- Reading the plane in `ℂ` keeps the norm. -/
lemma norm_planeToComplex' (v : EuclideanSpace ℝ (Fin 2)) : ‖planeToComplex v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply, planeToComplex_re, planeToComplex_im,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  ring

/-- The centred coordinates are the centred chart read in `ℂ`. -/
lemma complexCoords_eq_sub (x y : S.carrier) :
    complexCoords x y = planeToComplex (extChartAt (𝓡∂ 2) x y - extChartAt (𝓡∂ 2) x x) := by
  rw [complexCoords_eq, map_sub]

/-- An interior point has a positive height in the coordinates at a boundary point. -/
lemma im_complexCoords_pos {x y : S.carrier} (hx : ¬ (𝓡∂ 2).IsInteriorPoint x)
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x).source) (hi : (𝓡∂ 2).IsInteriorPoint y) :
    0 < (complexCoords x y).im := by
  rw [im_complexCoords, extChartAt_self_zero_eq hx, sub_zero]
  exact (isInteriorPoint_iff_chartCoords (x := x) (by simpa [chartCoords] using hy)).1 hi

/-- **The polar coordinates of an end** of a simple arc at a marked point `p` of the boundary, in
a chart at `p` by centred coordinates. -/
theorem exists_polarEnd {p : S.carrier} (hp : ¬ (𝓡∂ 2).IsInteriorPoint p)
    {e : OpenPartialHomeomorph S.carrier halfPlane} (hpe : p ∈ e.source)
    (hes : e.source ⊆ (chartAt (EuclideanHalfSpace 2) p).source)
    (hev : ∀ y ∈ e.source, (e y : ℂ) = complexCoords p y)
    {γ : ℝ → S.carrier} (h : IsSimpleCurve S true γ) {b : Bool} (hb : γ (endParam b) = p) :
    ∃ ε : ℝ, ε ∈ Ioc 0 (1 / 4) ∧ ∃ ρ θ : ℝ → ℝ, ContDiffOn ℝ ∞ ρ (Icc 0 ε) ∧
      ContDiffOn ℝ ∞ θ (Icc 0 ε) ∧ ρ 0 = 0 ∧
      (∀ τ ∈ Icc 0 ε, 0 < derivWithin ρ (Icc 0 ε) τ) ∧ StrictMonoOn ρ (Icc 0 ε) ∧
      (∀ τ ∈ Icc 0 ε, γ (endInto b τ) ∈ e.source ∧
        (e (γ (endInto b τ)) : ℂ) = polarPoint (ρ τ) (θ τ)) ∧
      (∀ τ ∈ Icc 0 ε, θ τ ∈ Icc 0 π) ∧ ∀ τ ∈ Ioc 0 ε, θ τ ∈ Ioo 0 π := by
  have hc : ContinuousOn (fun τ => γ (endInto b τ)) (Icc 0 1) :=
    h.contMDiffOn.continuousOn.comp (contDiff_endInto b).continuous.continuousOn
      fun τ hτ => endInto_mem_Icc b hτ
  have h0 : γ (endInto b 0) = p := by rw [endInto_zero]; exact hb
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhdsWithin_iff.1 ((hc 0 (left_mem_Icc.2 zero_le_one))
    |>.preimage_mem_nhdsWithin (e.open_source.mem_nhds (h0.symm ▸ hpe)))
  set ε₁ := min (d / 2) (1 / 4)
  have hε₁ : 0 < ε₁ := lt_min (half_pos hd) (by norm_num)
  have hε₁' : Icc 0 ε₁ ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc_right ((min_le_right _ _).trans (by norm_num))
  have hsrc : ∀ τ ∈ Icc 0 ε₁, γ (endInto b τ) ∈ e.source := fun τ hτ => by
    refine hsub ⟨?_, hε₁' hτ⟩
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hτ.1]
    linarith [hτ.2.trans (min_le_left _ _)]
  set z : ℝ → ℂ := fun τ => complexCoords p (γ (endInto b τ)) with hz
  have hzs : ContDiffOn ℝ ∞ z (Icc 0 ε₁) := contDiffOn_complexCoords_comp_smooth h.contMDiffOn
    (contDiff_endInto b) fun τ hτ => ⟨endInto_mem_Icc b (hε₁' hτ), hes (hsrc τ hτ)⟩
  have hd0 : derivWithin z (Icc 0 ε₁) 0 ≠ 0 := by
    have h1 : HasDerivWithinAt (fun u => complexCoords p (γ u))
        (planeToComplex (curveVelocityWithin S true γ (endParam b))) (Icc 0 1) (endInto b 0) := by
      rw [endInto_zero]
      exact hasDerivWithinAt_complexCoords (a := true) h.contMDiffOn (endParam_mem_paramDomain _) hb
    have h2 : HasDerivWithinAt z _ (Icc 0 ε₁) 0 := h1.scomp (0 : ℝ)
      (hasDerivWithinAt_endInto b (Icc 0 ε₁)) fun τ hτ => endInto_mem_Icc b (hε₁' hτ)
    rw [h2.derivWithin (uniqueDiffOn_Icc hε₁ 0 (left_mem_Icc.2 hε₁.le))]
    refine smul_ne_zero (by cases b <;> simp) ?_
    simpa using h.velocity_ne _ (endParam_mem_paramDomain _)
  have him : ∀ τ ∈ Ioc 0 ε₁, 0 < (z τ).im := fun τ hτ => by
    refine im_complexCoords_pos hp (hes (hsrc τ (Ioc_subset_Icc_self hτ))) (h.interior _ ?_)
    have h1 : τ < 1 := lt_of_le_of_lt (hτ.2.trans (min_le_right _ _)) (by norm_num)
    cases b
    · exact ⟨hτ.1, h1⟩
    · exact ⟨by show 0 < 1 - τ; linarith, by show 1 - τ < 1; linarith [hτ.1]⟩
  obtain ⟨ε, hε, ρ, θ, hρ, hθ, hρ0, hρd, hρm, hpol, hθI, hθo⟩ :=
    _root_.MarkedSurface.exists_polar_germ hε₁ hzs (by simp [hz, hb]) hd0 him
  refine ⟨ε, ⟨hε.1, hε.2.trans (min_le_right _ _)⟩, ρ, θ, hρ, hθ, hρ0, hρd, hρm,
    fun τ hτ => ⟨hsrc τ ⟨hτ.1, hτ.2.trans hε.2⟩, ?_⟩, hθI, hθo⟩
  rw [hev _ (hsrc τ ⟨hτ.1, hτ.2.trans hε.2⟩)]
  exact hpol τ hτ

/-- The determinant of two vectors of length `r` is `r ^ 2` times the sine of the difference of
their angles. -/
lemma planeCross_of_polarPoint {v v' : EuclideanSpace ℝ (Fin 2)} {r α α' : ℝ}
    (hv : planeToComplex v = polarPoint r α) (hv' : planeToComplex v' = polarPoint r α') :
    planeCross v v' = r ^ 2 * Real.sin (α - α') := by
  rw [planeCross, ← planeToComplex_im v, ← planeToComplex_re v, ← planeToComplex_im v',
    ← planeToComplex_re v', hv, hv', _root_.MarkedSurface.polarPoint_im,
    _root_.MarkedSurface.polarPoint_re, _root_.MarkedSurface.polarPoint_im,
    _root_.MarkedSurface.polarPoint_re, Real.sin_sub]
  ring

/-- Whether two vectors above the axis of one length form a positive pair depends only on the
order of their angles. -/
theorem isPositivePair_iff_of_upperAngle {n : ℕ}
    {w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin n)}
    {v v' u u' : EuclideanSpace ℝ (Fin 2)}
    (hv : 0 < (planeToComplex v).im) (hv' : 0 < (planeToComplex v').im)
    (hu : 0 < (planeToComplex u).im) (hu' : 0 < (planeToComplex u').im)
    (hn : ‖v‖ = ‖v'‖) (hn' : ‖u‖ = ‖u'‖)
    (hlt : upperAngle (planeToComplex v) < upperAngle (planeToComplex v') →
      upperAngle (planeToComplex u) < upperAngle (planeToComplex u'))
    (hgt : upperAngle (planeToComplex v') < upperAngle (planeToComplex v) →
      upperAngle (planeToComplex u') < upperAngle (planeToComplex u))
    (heq : v = v' → u = u') :
    IsPositivePair w v v' ↔ IsPositivePair w u u' := by
  have hpol : ∀ x : EuclideanSpace ℝ (Fin 2),
      planeToComplex x = polarPoint ‖x‖ (upperAngle (planeToComplex x)) := fun x => by
    rw [← norm_planeToComplex' x, _root_.MarkedSurface.polarPoint_upperAngle]
  have hpos : ∀ x : EuclideanSpace ℝ (Fin 2), 0 < (planeToComplex x).im → 0 < ‖x‖ := fun x hx => by
    rw [← norm_planeToComplex']
    exact norm_pos_iff.2 fun h => by rw [h] at hx; exact lt_irrefl _ hx
  have hcv : planeCross v v' = ‖v‖ ^ 2 *
      Real.sin (upperAngle (planeToComplex v) - upperAngle (planeToComplex v')) :=
    planeCross_of_polarPoint (hpol v) (hn ▸ hpol v')
  have hcu : planeCross u u' = ‖u‖ ^ 2 *
      Real.sin (upperAngle (planeToComplex u) - upperAngle (planeToComplex u')) :=
    planeCross_of_polarPoint (hpol u) (hn' ▸ hpol u')
  have hIv := _root_.MarkedSurface.upperAngle_mem_Ioo hv
  have hIv' := _root_.MarkedSurface.upperAngle_mem_Ioo hv'
  have hIu := _root_.MarkedSurface.upperAngle_mem_Ioo hu
  have hIu' := _root_.MarkedSurface.upperAngle_mem_Ioo hu'
  have hne : upperAngle (planeToComplex v) ≠ upperAngle (planeToComplex v') ↔ v ≠ v' := by
    refine ⟨fun h e => h (by rw [e]), fun h e => h (planeToComplex.injective ?_)⟩
    rw [hpol v, hpol v', hn, e]
  have hmul : upperAngle (planeToComplex v) ≠ upperAngle (planeToComplex v') →
      0 < planeCross v v' * planeCross u u' := by
    intro h
    rw [hcv, hcu, mul_mul_mul_comm]
    refine mul_pos (mul_pos (pow_pos (hpos v hv) 2) (pow_pos (hpos u hu) 2)) ?_
    rcases lt_or_gt_of_ne h with h | h
    · exact mul_pos_of_neg_of_neg
        (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hIv.1, hIv'.2]))
        (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hlt h]) (by linarith [hIu.1, hIu'.2]))
    · exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hIv'.1, hIv.2]))
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hgt h]) (by linarith [hIu'.1, hIu.2]))
  constructor
  · intro hp
    refine hp.of_mul_pos (hmul fun e => hp.planeCross_ne_zero ?_)
    rw [hcv, e, sub_self, Real.sin_zero, mul_zero]
  · intro hp
    refine hp.of_mul_pos (mul_comm (planeCross v v') _ ▸ hmul fun e => hp.planeCross_ne_zero ?_)
    have : u = u' := heq (by
      by_contra h
      exact hne.2 h e)
    rw [hcu, this, sub_self, Real.sin_zero, mul_zero]

end Canon.MarkedSurface

end
