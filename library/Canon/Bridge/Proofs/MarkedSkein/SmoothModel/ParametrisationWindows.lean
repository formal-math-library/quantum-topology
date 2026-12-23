/-
Coordinates along a simple curve which is straight in charts, for the smooth models of marked
surfaces.
-/
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.ParametrisationTools
import Canon.Lemmas.MarkedSurface.SimpleCurves
import Canon.Lemmas.MarkedSurface.StarRigidity
import Canon.MarkedSurface.Skein
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Coordinates along straight simple curves

A connected irreducible curve of a marked surface is the image of the line, periodically, or of
the unit interval.  Where the curve is a line, or a star of rays, in a chart, a short piece of
this parametrisation has a continuous increasing coordinate.

## Main results

* `Canon.MarkedSurface.exists_simple_param`: the parametrisation.
* `Canon.MarkedSurface.exists_line_window`, `Canon.MarkedSurface.exists_ray_window`: the
  coordinates.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.MarkedSurface

variable {T : Canon.MarkedSurface} {C : Set T.carrier}

/-- A connected irreducible curve has a continuous parametrisation by the line with period one,
or by the unit interval, which is injective in the interior. -/
lemma exists_simple_param (hC : _root_.MarkedSurface.IsIrreducible (T.marked : Set T.carrier) C)
    (hconn : IsConnected (C \ (T.marked : Set T.carrier))) :
    ∃ (b : Bool) (h : ℝ → T.carrier), Continuous h ∧ (b = false → Periodic h 1) ∧
      (b = true → ∀ e, h (endParam e) ∈ T.marked) ∧ h '' paramDomain b = C ∧
      (∀ s ∈ innerDomain b, h s ∈ C \ (T.marked : Set T.carrier)) ∧
      ∀ s ∈ innerDomain b, ∀ t ∈ innerDomain b, h s = h t → ∃ k : ℤ, t = s + k := by
  obtain ⟨hK, hlines, -⟩ := hC
  have hc : ∀ p, ¬ _root_.MarkedSurface.IsCrossing (T.marked : Set T.carrier) C p := by
    rintro p ⟨hpC, hpM, e₂, h₂, h₂0, h₂K⟩
    obtain ⟨e₁, h₁, h₁0, h₁K⟩ := hlines p hpC hpM
    exact _root_.MarkedSurface.not_line_and_cross e₁ e₂ h₁ h₁0 h₁K h₂ h₂0 h₂K
  obtain ⟨𝒞, hfin, hU, hd, hmem⟩ := hK.exists_finite_simple_curves hc
  obtain ⟨x, hxC, hxM⟩ := hconn.nonempty
  obtain ⟨C₁, hC₁, hxC₁⟩ : x ∈ ⋃₀ 𝒞 := by rwa [hU]
  have hclosed : ∀ C' ∈ 𝒞, IsClosed C' := fun C' hC' => by
    rcases hmem C' hC' with ⟨-, γ, hγ, rfl⟩ | ⟨γ, hγ, rfl, -⟩
    · exact (isCompact_range hγ.continuous).isClosed
    · exact (isCompact_range hγ).isClosed
  have hCC₁ : C₁ = C := by
    refine Subset.antisymm (hU ▸ subset_sUnion_of_mem hC₁) fun y hy => ?_
    by_contra hy₁
    obtain ⟨C₂, hC₂, hyC₂⟩ : y ∈ ⋃₀ 𝒞 := by rwa [hU]
    have hne : C₂ ≠ C₁ := fun e => hy₁ (e ▸ hyC₂)
    obtain ⟨z, hzC₂, hzM⟩ : ∃ z ∈ C₂, z ∉ T.marked := by
      rcases hmem C₂ hC₂ with ⟨hM, γ, -, rfl⟩ | ⟨γ, -, rfl, -, -, hin, -⟩
      · exact ⟨y, hyC₂, fun h => eq_empty_iff_forall_notMem.1 hM y ⟨hyC₂, h⟩⟩
      · exact ⟨_, mem_range_self ⟨1 / 2, by norm_num, by norm_num⟩,
          hin _ (by simp [Subtype.ext_iff]) (by simp [Subtype.ext_iff])⟩
    have hzC : z ∈ C := hU ▸ mem_sUnion_of_mem hzC₂ hC₂
    obtain ⟨w, ⟨-, hwM⟩, hw₁, hw₂⟩ := isPreconnected_closed_iff.1 hconn.isPreconnected C₁
      (⋃₀ (𝒞 \ {C₁})) (hclosed _ hC₁)
      (by
        rw [sUnion_eq_biUnion]
        exact (hfin.subset sdiff_subset).isClosed_biUnion fun C' hC' => hclosed _ hC'.1)
      (fun w hw => by
        obtain ⟨C', hC', hwC'⟩ : w ∈ ⋃₀ 𝒞 := by rw [hU]; exact hw.1
        by_cases e : C' = C₁
        · exact .inl (e ▸ hwC')
        · exact .inr ⟨C', ⟨hC', e⟩, hwC'⟩)
      ⟨x, ⟨hxC, hxM⟩, hxC₁⟩ ⟨z, ⟨hzC, hzM⟩, C₂, ⟨hC₂, hne⟩, hzC₂⟩
    obtain ⟨C', ⟨hC', hne'⟩, hwC'⟩ := hw₂
    exact hwM (hd C₁ hC₁ C' hC' (fun e => hne' e.symm) ⟨hw₁, hwC'⟩)
  rcases hmem C₁ hC₁ with ⟨hM, γ, hγ, hrange⟩ | ⟨γ, hγ, hrange, h0, h1, hin, hinj⟩
  · rw [hCC₁] at hM hrange
    refine ⟨false, fun s => γ (Circle.exp (s * (2 * Real.pi))), hγ.continuous.comp (by fun_prop),
      fun _ s => ?_, fun h => absurd h Bool.false_ne_true, ?_, fun s _ => ?_,
      fun s _ t _ e => ?_⟩
    · simp only [add_mul, one_mul, Circle.exp_add_two_pi]
    · rw [show paramDomain false = univ from rfl, image_univ, ← hrange]
      refine Surjective.range_comp (f := fun s : ℝ => Circle.exp (s * (2 * Real.pi)))
        (fun z => ⟨Complex.arg z / (2 * Real.pi), ?_⟩) γ
      show Circle.exp (Complex.arg z / (2 * Real.pi) * (2 * Real.pi)) = z
      rw [div_mul_cancel₀ _ (by positivity), Circle.exp_arg]
    · have hs : γ (Circle.exp (s * (2 * Real.pi))) ∈ C := hrange ▸ mem_range_self _
      exact ⟨hs, fun h => eq_empty_iff_forall_notMem.1 hM _ ⟨hs, h⟩⟩
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hγ.injective e).symm
      exact ⟨m, mul_right_cancel₀ (b := 2 * Real.pi) (by positivity) (by linear_combination hm)⟩
  · rw [hCC₁] at hrange
    have hval : ∀ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1),
        IccExtend zero_le_one γ s = γ ⟨s, hs⟩ := fun hs => IccExtend_of_mem _ _ hs
    refine ⟨true, IccExtend zero_le_one γ, hγ.Icc_extend', fun h => absurd h (by decide),
      fun _ e => ?_, ?_, fun s hs => ?_, fun s hs t ht e => ⟨0, ?_⟩⟩
    · cases e
      · rw [show endParam false = 0 from rfl, hval (left_mem_Icc.2 zero_le_one)]
        exact h0
      · rw [show endParam true = 1 from rfl, hval (right_mem_Icc.2 zero_le_one)]
        exact h1
    · rw [← hrange]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨s, hs, rfl⟩
        exact ⟨⟨s, hs⟩, (hval hs).symm⟩
      · rintro _ ⟨s, rfl⟩
        exact ⟨s, s.2, hval s.2⟩
    · rw [hval (Ioo_subset_Icc_self hs)]
      exact ⟨hrange ▸ mem_range_self _, hin _ (fun e => hs.1.ne' (congrArg Subtype.val e))
        (fun e => hs.2.ne (congrArg Subtype.val e))⟩
    · rw [hval (Ioo_subset_Icc_self hs), hval (Ioo_subset_Icc_self ht)] at e
      rcases hinj _ _ e with h | ⟨h, -⟩ | ⟨h, -⟩
      · simpa using (congrArg Subtype.val h).symm
      · exact absurd (congrArg Subtype.val h) hs.1.ne'
      · exact absurd (congrArg Subtype.val h) hs.2.ne

/-- Near an interior parameter of a curve which is a line in a chart, the position on that line is
a continuous increasing coordinate. -/
lemma exists_line_window
    (hline : ∀ p ∈ C, p ∉ T.marked → (𝓡∂ 2).IsInteriorPoint p ∧
      ∃ c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier, p ∈ c.source ∧ ∃ w : (EuclideanSpace ℝ (Fin
          2)), w ≠ 0 ∧
        ∀ y ∈ c.source, (y ∈ C ↔ ∃ r : ℝ, c.extend (𝓡∂ 2) y = c.extend (𝓡∂ 2) p + r • w))
    {b : Bool} {h : ℝ → T.carrier} (hh : Continuous h)
    (hin : ∀ s ∈ innerDomain b, h s ∈ C \ (T.marked : Set T.carrier))
    (hinj : ∀ s ∈ innerDomain b, ∀ t ∈ innerDomain b, h s = h t → ∃ k : ℤ, t = s + k)
    {t : ℝ} (ht : t ∈ innerDomain b) :
    ∃ δ : ℝ, ∃ r : ℝ → ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ Icc (t - δ) (t + δ) ⊆ innerDomain b ∧
      ContinuousOn r (Icc (t - δ) (t + δ)) ∧ StrictMonoOn r (Icc (t - δ) (t + δ)) ∧
      ∃ c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier, ∃ p w : (EuclideanSpace ℝ (Fin 2)), w ≠ 0 ∧
        ∀ u ∈ Icc (t - δ) (t + δ),
          h u ∈ c.source ∧ c.extend (𝓡∂ 2) (h u) = p + r u • w := by
  obtain ⟨htC, htM⟩ := hin t ht
  obtain ⟨-, c, hc, htc, w, hw, hcw⟩ := hline _ htC htM
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem ((isOpen_innerDomain b).mem_nhds ht)
    (hh.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds htc)))
  refine ⟨min (ε / 2) (1 / 4), ?_⟩
  set δ := min (ε / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hI : ∀ u ∈ Icc (t - δ) (t + δ), u ∈ innerDomain b ∧ h u ∈ c.source := fun u hu =>
    hsub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2, min_le_left (ε / 2) (1 / 4 : ℝ)])
  set p := c.extend (𝓡∂ 2) (h t)
  set r : ℝ → ℝ := fun u => ⟪c.extend (𝓡∂ 2) (h u) - p, w⟫ / ⟪w, w⟫ with hr
  have hru : ∀ u ∈ Icc (t - δ) (t + δ), c.extend (𝓡∂ 2) (h u) = p + r u • w := fun u hu => by
    obtain ⟨s, hs⟩ := (hcw _ (hI u hu).2).1 (hin u (hI u hu).1).1
    rw [hs, show r u = s by
      simp only [hr, hs, add_sub_cancel_left, real_inner_smul_left]
      rw [mul_div_assoc, div_self (inner_self_ne_zero.2 hw), mul_one]]
  have hcont : ContinuousOn r (Icc (t - δ) (t + δ)) :=
    ((((c.continuousOn_extend (I := 𝓡∂ 2)).comp hh.continuousOn fun u hu => by
      rw [c.extend_source]; exact (hI u hu).2).sub continuousOn_const).inner
        continuousOn_const).div_const _
  have hinjr : InjOn r (Icc (t - δ) (t + δ)) := fun u hu v hv e => by
    have h1 : h u = h v := (c.extend (𝓡∂ 2)).injOn (by rw [c.extend_source]; exact (hI u hu).2)
      (by rw [c.extend_source]; exact (hI v hv).2) (by rw [hru u hu, hru v hv, e])
    obtain ⟨k, hk⟩ := hinj u (hI u hu).1 v (hI v hv).1 h1
    have hk1 : |(k : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [hu.1, hu.2, hv.1, hv.2, min_le_right (ε / 2) (1 / 4 : ℝ)]
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
    simp [hk, hk0]
  rcases hcont.strictMonoOn_of_injOn_Icc' (by linarith) hinjr with hm | hm
  · exact ⟨r, hδ, min_le_right _ _, fun u hu => (hI u hu).1, hcont, hm, c, hc, p, w, hw,
      fun u hu => ⟨(hI u hu).2, hru u hu⟩⟩
  · exact ⟨fun u => -r u, hδ, min_le_right _ _, fun u hu => (hI u hu).1, hcont.neg,
      hm.neg, c, hc, p, -w, neg_ne_zero.2 hw,
      fun u hu => ⟨(hI u hu).2, by rw [neg_smul_neg]; exact hru u hu⟩⟩

/-- At an end of an arc which is a star of rays in a chart, the arc starts along one ray, and the
distance from the centre is a continuous increasing coordinate. -/
lemma exists_ray_window {g : ℝ → T.carrier} (hg : Continuous g) (hgM : g 0 ∈ T.marked)
    (hgin : ∀ s ∈ Ioo (0 : ℝ) 1, g s ∈ C \ (T.marked : Set T.carrier))
    (hginj : InjOn g (Ioo 0 1)) {c : OpenPartialHomeomorph T.carrier (EuclideanHalfSpace 2)}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hp : g 0 ∈ c.source) (hD : D.Finite) (hD0 : ∀ u ∈ D, u ≠
        0)
    (hcD : ∀ y ∈ c.source, y ≠ g 0 →
      (y ∈ C ↔ ∃ u ∈ D, ∃ r : ℝ, 0 < r ∧ c.extend (𝓡∂ 2) y = c.extend (𝓡∂ 2) (g 0) + r • u)) :
    ∃ δ : ℝ, ∃ v ∈ D, ∃ r : ℝ → ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ r 0 = 0 ∧
      ContinuousOn r (Icc 0 δ) ∧ StrictMonoOn r (Icc 0 δ) ∧
      ∀ u ∈ Icc 0 δ, g u ∈ c.source ∧
        c.extend (𝓡∂ 2) (g u) = c.extend (𝓡∂ 2) (g 0) + r u • v := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1
    (hg.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp))
  set δ := min (ε / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  have hI : ∀ u ∈ Icc 0 δ, g u ∈ (c.extend (𝓡∂ 2)).source := fun u hu => by
    rw [c.extend_source]
    exact hsub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2, min_le_left (ε / 2) (1 / 4 : ℝ)])
  have hio : ∀ u ∈ Ioc 0 δ, u ∈ Ioo (0 : ℝ) 1 := fun u hu => ⟨hu.1, by linarith [hu.2]⟩
  set d : ℝ → (EuclideanSpace ℝ (Fin 2)) := fun u => c.extend (𝓡∂ 2) (g u) - c.extend (𝓡∂ 2) (g 0)
      with hd
  have hdc : ContinuousOn d (Icc 0 δ) :=
    ((c.continuousOn_extend (I := 𝓡∂ 2)).comp hg.continuousOn hI).sub continuousOn_const
  have hdu : ∀ u ∈ Ioc 0 δ, ∃ v ∈ D, ∃ r : ℝ, 0 < r ∧ d u = r • v := fun u hu => by
    have hus : g u ∈ c.source := by
      rw [← c.extend_source (I := 𝓡∂ 2)]
      exact hI u ⟨hu.1.le, hu.2⟩
    obtain ⟨v, hv, r, hr, e⟩ := (hcD _ hus fun e => (hgin u (hio u hu)).2 (e ▸ hgM)).1
      (hgin u (hio u hu)).1
    exact ⟨v, hv, r, hr, sub_eq_of_eq_add' e⟩
  have hunit : ∀ u ∈ Ioc 0 δ, d u ≠ 0 ∧ ‖d u‖⁻¹ • d u ∈ (fun v => ‖v‖⁻¹ • v) '' D :=
    fun u hu => by
      obtain ⟨v, hv, r, hr, e⟩ := hdu u hu
      refine ⟨e ▸ smul_ne_zero hr.ne' (hD0 v hv), v, hv, ?_⟩
      rw [e, norm_smul, Real.norm_of_nonneg hr.le, smul_smul]
      field_simp
  obtain ⟨v, hv, r₁, hr₁, hv₁⟩ := hdu δ ⟨hδ, le_rfl⟩
  have hconst : ∀ u ∈ Ioc 0 δ, ‖d u‖⁻¹ • d u = ‖v‖⁻¹ • v := fun u hu => by
    have hcd : ContinuousOn (fun u => ‖d u‖⁻¹ • d u) (Ioc 0 δ) :=
      ((hdc.mono Ioc_subset_Icc_self).norm.inv₀ fun u hu => norm_ne_zero_iff.2 (hunit u hu).1).smul
        (hdc.mono Ioc_subset_Icc_self)
    rw [isPreconnected_Ioc.constant_of_mapsTo (hD.image _).isDiscrete hcd
      (fun u hu => (hunit u hu).2) hu ⟨hδ, le_rfl⟩]
    rw [hv₁, norm_smul, Real.norm_of_nonneg hr₁.le, smul_smul]
    congr 1
    field_simp
  set r : ℝ → ℝ := fun u => ‖d u‖ / ‖v‖ with hr
  have hr0 : r 0 = 0 := by simp [hr, hd]
  have hru : ∀ u ∈ Icc 0 δ, d u = r u • v := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · rw [← h, hr0, zero_smul]
      simp [hd]
    · have h1 := congrArg (‖d u‖ • ·) (hconst u ⟨h, hu.2⟩)
      simp only [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hunit u ⟨h, hu.2⟩).1),
        one_smul] at h1
      rw [h1, hr]
      simp only [div_eq_mul_inv]
  have hcont : ContinuousOn r (Icc 0 δ) := hdc.norm.div_const _
  have hinjr : InjOn r (Icc 0 δ) := fun u hu v' hv' e => by
    have h1 : g u = g v' := (c.extend (𝓡∂ 2)).injOn (hI u hu) (hI v' hv')
      (sub_left_inj.1 (show d u = d v' by rw [hru u hu, hru v' hv', e]))
    rcases hu.1.eq_or_lt with h | h <;> rcases hv'.1.eq_or_lt with h' | h'
    · exact h.symm.trans h'
    · exact absurd (h1 ▸ h ▸ hgM) (hgin v' (hio v' ⟨h', hv'.2⟩)).2
    · exact absurd (h1.symm ▸ h' ▸ hgM) (hgin u (hio u ⟨h, hu.2⟩)).2
    · exact hginj (hio u ⟨h, hu.2⟩) (hio v' ⟨h', hv'.2⟩) h1
  refine ⟨δ, v, hv, r, hδ, hδ4, hr0, hcont,
    hcont.strictMonoOn_of_injOn_Icc hδ.le (by rw [hr0, hr]; positivity) hinjr, fun u hu => ?_⟩
  refine ⟨by rw [← c.extend_source (I := 𝓡∂ 2)]; exact hI u hu, ?_⟩
  rw [← hru u hu]
  simp [hd]

end Canon.MarkedSurface
