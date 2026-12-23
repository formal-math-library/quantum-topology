/-
Families of curves pushed upwards in a chart at a boundary point.
-/
import Canon.Lemmas.Analysis.EdgeNorm
import Canon.Lemmas.Export.Skein.BoundaryPush.Chart
import Canon.Lemmas.Export.Skein.MulticurveHomotopy

/-!
# Pushing families of curves

A smooth family of curves of a surface with marked points stays one when it is pushed upwards in
a chart at a boundary point, by an amount that may change in the course of the family.  At a
marked point, where the push is conical, a curve leaves with non-zero speed, so that the norm of
its chart coordinate is smooth up to the end.

## Main definitions

* `Export.BoundaryPush.IsCurveFamily M l p q G`: the maps `G s` are a smooth family of curves.

## Main results

* `Export.BoundaryPush.IsCurveFamily.push`: the pushed family is a smooth family of curves.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export.BoundaryPush

open Skein.HomotopicMulticurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The maps `G s`, `s ∈ [0, 1]`, are a smooth family of curves of the surface `S` with the
marked points `M`, loops or arcs from `p` to `q`. -/
structure IsCurveFamily (M : Set S) (l : Bool) (p q : S) (G : ℝ → ℝ → S) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun z : ℝ × ℝ => G z.1 z.2)
    (Icc 0 1 ×ˢ MarkedCurve.domain l)
  periodic : ∀ s ∈ Icc (0 : ℝ) 1, l = true → Function.Periodic (G s) 1
  immersed : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ MarkedCurve.domain l,
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (G s) (MarkedCurve.domain l) t ≠ 0
  notMem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (l = true ∨ t ∈ Ioo 0 1) → G s t ∉ M
  ends : l = false → p ∈ M ∧ q ∈ M ∧ ∀ s ∈ Icc (0 : ℝ) 1, G s 0 = p ∧ G s 1 = q

section Chart

variable [IsManifold (𝓡∂ 2) ∞ S] {b : S} {g : ℝ → S} {D : Set ℝ} {t : ℝ}

/-- The velocity of a curve vanishes exactly when its velocity in a chart does. -/
theorem mfderivWithin_eq_zero_iff (hD : UniqueDiffWithinAt ℝ D t)
    (hg : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) g D t)
    (hb : g t ∈ (extChartAt (𝓡∂ 2) b).source) :
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) g D t = 0 ↔
      derivWithin (fun t => extChartAt (𝓡∂ 2) b (g t)) D t = 0 := by
  have hb' : g t ∈ (chartAt (EuclideanHalfSpace 2) b).source := by rwa [extChartAt_source] at hb
  have hinv := (isInvertible_mfderiv_extChartAt (I := 𝓡∂ 2) hb).injective
  have h1 := mfderiv_comp_mfderivWithin t
    ((contMDiffAt_extChartAt' (n := ∞) hb').mdifferentiableAt (by simp)) hg hD.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at h1
  have h2 : derivWithin (fun t => extChartAt (𝓡∂ 2) b (g t)) D t =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) b) (g t)
        (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) g D t (1 : ℝ)) := DFunLike.congr_fun h1 (1 : ℝ)
  rw [h2]
  constructor
  · intro h
    rw [h]
    exact map_zero _
  · intro h
    have h3 := hinv (h.trans (map_zero _).symm)
    exact ContinuousLinearMap.ext_ring h3

end Chart

section Smooth

variable [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {M : Set S} {b : S}
  {K : Set (EuclideanSpace ℝ (Fin 2))} {χ : EuclideanSpace ℝ (Fin 2) → ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Set X} {g : X → S} {τ : X → ℝ} {z : X}

/-- A pushed map is smooth where the map is and where the profile, read along the map, is. -/
theorem IsProfile.contMDiffWithinAt_push (h : IsProfile M b K χ) (hz : z ∈ D)
    (hg : ContMDiffWithinAt 𝓘(ℝ, X) (𝓡∂ 2) ∞ g D z) (hτ : ContDiffWithinAt ℝ ∞ τ D z)
    (hτD : ∀ w ∈ D, τ w ∈ Icc (0 : ℝ) 1)
    (hχ : g z ∈ (extChartAt (𝓡∂ 2) b).source →
      ContDiffWithinAt ℝ ∞ (fun w => χ (extChartAt (𝓡∂ 2) b (g w))) D z) :
    ContMDiffWithinAt 𝓘(ℝ, X) (𝓡∂ 2) ∞ (fun w => push b χ (τ w) (g w)) D z := by
  by_cases hb : g z ∈ (extChartAt (𝓡∂ 2) b).source
  · have hb' : g z ∈ (chartAt (EuclideanHalfSpace 2) b).source := by rwa [extChartAt_source] at hb
    have hev : ∀ᶠ w in 𝓝[D] z, g w ∈ (extChartAt (𝓡∂ 2) b).source :=
      hg.continuousWithinAt.eventually ((isOpen_extChartAt_source b).mem_nhds hb)
    have h1 : ContMDiffWithinAt 𝓘(ℝ, X) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun w => extChartAt (𝓡∂ 2) b (g w)) D z :=
      (contMDiffAt_extChartAt' hb').comp_contMDiffWithinAt z hg
    have h2 : ContMDiffWithinAt 𝓘(ℝ, X) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun w => extChartAt (𝓡∂ 2) b (g w) +
          (τ w * χ (extChartAt (𝓡∂ 2) b (g w))) • up) D z :=
      (h1.contDiffWithinAt.add ((hτ.mul (hχ hb)).smul contDiffWithinAt_const)).contMDiffWithinAt
    have h3 : ContMDiffWithinAt 𝓘(ℝ, X) (𝓡∂ 2) ∞
        (fun w => (extChartAt (𝓡∂ 2) b).symm (extChartAt (𝓡∂ 2) b (g w) +
          (τ w * χ (extChartAt (𝓡∂ 2) b (g w))) • up))
        (D ∩ {w | g w ∈ (extChartAt (𝓡∂ 2) b).source})
          z :=
      (contMDiffOn_extChartAt_symm b _ (h.add_mem_target (hτD z hz)
        ((extChartAt (𝓡∂ 2) b).map_source hb))).comp z (h2.mono inter_subset_left)
        fun w hw => h.add_mem_target (hτD w hw.1) ((extChartAt (𝓡∂ 2) b).map_source hw.2)
    have h4 := h3.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hev)
    exact h4.congr_of_eventuallyEq (hev.mono fun w hw => push_of_mem hw) (push_of_mem hb)
  · have hb' := h.notMem_image hb
    refine hg.congr_of_eventuallyEq ?_ (h.push_of_notMem_image hb')
    exact (hg.continuousWithinAt.eventually (h.isClosed_image.isOpen_compl.mem_nhds hb')).mono
      fun w hw => h.push_of_notMem_image hw

/-- A pushed curve is immersed where the curve is. -/
theorem IsProfile.mfderivWithin_push_ne_zero (h : IsProfile M b K χ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {g : ℝ → S} {D : Set ℝ} {t : ℝ} (hD : UniqueDiffWithinAt ℝ D t)
    (hg : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) g D t)
    (hg' : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun t => push b χ s (g t)) D t)
    (hne : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) g D t ≠ 0) :
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun t => push b χ s (g t)) D t ≠ 0 := by
  by_cases hb : g t ∈ (extChartAt (𝓡∂ 2) b).source
  · intro h0
    apply hne
    rw [mfderivWithin_eq_zero_iff hD hg' (h.push_mem_source hs hb)] at h0
    rw [mfderivWithin_eq_zero_iff hD hg hb]
    have hb' : ∀ y ∈ (extChartAt (𝓡∂ 2) b).source, MDifferentiableAt (𝓡∂ 2)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) b) y := fun y hy =>
      (contMDiffAt_extChartAt' (n := ∞) (by rwa [extChartAt_source] at hy)).mdifferentiableAt
        (by simp)
    have h1 : DifferentiableWithinAt ℝ (fun t => extChartAt (𝓡∂ 2) b (push b χ s (g t))) D t :=
      ((hb' _ (h.push_mem_source hs hb)).comp_mdifferentiableWithinAt t hg').differentiableWithinAt
    have h2 := h1.hasDerivWithinAt
    rw [h0, hasDerivWithinAt_iff_isLittleO] at h2
    have hev : ∀ᶠ w in 𝓝[D] t, g w ∈ (extChartAt (𝓡∂ 2) b).source :=
      hg.continuousWithinAt.eventually ((isOpen_extChartAt_source b).mem_nhds hb)
    have h3 : HasDerivWithinAt (fun t => extChartAt (𝓡∂ 2) b (g t)) 0 D t := by
      rw [hasDerivWithinAt_iff_isLittleO]
      refine Asymptotics.IsBigO.trans_isLittleO ?_ h2
      refine Asymptotics.IsBigO.of_bound 2 (hev.mono fun w hw => ?_)
      rw [smul_zero, sub_zero, sub_zero, h.extChartAt_push hs hw, h.extChartAt_push hs hb]
      exact h.norm_le hs _ _
    exact h3.derivWithin hD
  · have hb' := h.notMem_image hb
    have hev : (fun t => push b χ s (g t)) =ᶠ[𝓝[D] t] g :=
      (hg.continuousWithinAt.eventually (h.isClosed_image.isOpen_compl.mem_nhds hb')).mono
        fun w hw => h.push_of_notMem_image hw
    rwa [hev.mfderivWithin_eq (h.push_of_notMem_image hb')]

omit [T2Space S] in
/-- The distance of a family of arcs to the marked point at one of its ends, read in a chart, is
smooth up to this end. -/
theorem IsCurveFamily.contDiffWithinAt_norm {p q : S} {G : ℝ → ℝ → S}
    (hG : IsCurveFamily M false p q G) {u₀ t₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (ht₀ : t₀ = 0 ∨ t₀ = 1) (hb : G u₀ t₀ ∈ (extChartAt (𝓡∂ 2) b).source) :
    ContDiffWithinAt ℝ ∞ (fun z : ℝ × ℝ =>
      ‖extChartAt (𝓡∂ 2) b (G z.1 z.2) - extChartAt (𝓡∂ 2) b (G u₀ t₀)‖)
      (Icc 0 1 ×ˢ Icc 0 1) (u₀, t₀) := by
  -- the parameter counted from the end
  obtain ⟨e, he, hee, heI, he0, he'⟩ : ∃ e : ℝ → ℝ, ContDiff ℝ ∞ e ∧ (∀ t, e (e t) = t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, e t ∈ Icc (0 : ℝ) 1) ∧ e 0 = t₀ ∧ ∃ c : ℝ, c ≠ 0 ∧
        ∀ t, HasDerivAt e c t := by
    rcases ht₀ with rfl | rfl
    · exact ⟨id, contDiff_id, fun _ => rfl, fun _ ht => ht, rfl, 1, one_ne_zero, hasDerivAt_id⟩
    · refine ⟨fun t => 1 - t, contDiff_const.sub contDiff_id, fun t => by ring, fun t ht =>
        ⟨by linarith [ht.2], by linarith [ht.1]⟩, by norm_num, -1, by norm_num, fun t => ?_⟩
      simpa using (hasDerivAt_id t).const_sub 1
  obtain ⟨c, hc, he'⟩ := he'
  have hends := (hG.ends rfl).2.2
  have hend : ∀ u ∈ Icc (0 : ℝ) 1, G u t₀ = G u₀ t₀ := fun u hu => by
    rcases ht₀ with rfl | rfl
    · rw [(hends u hu).1, (hends u₀ hu₀).1]
    · rw [(hends u hu).2, (hends u₀ hu₀).2]
  have hGs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun z : ℝ × ℝ => G z.1 z.2)
    (Icc 0 1 ×ˢ Icc 0 1) := hG.contMDiffOn
  -- the family run from the end
  set F : ℝ × ℝ → S := fun z => G z.1 (e z.2) with hF
  have hes : ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.1, e z.2) :=
    contDiff_fst.prodMk (he.comp contDiff_snd)
  have hFs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ F (Icc 0 1 ×ˢ Icc 0 1) :=
    hGs.comp hes.contMDiff.contMDiffOn fun z hz => ⟨hz.1, heI _ hz.2⟩
  have hmem₀ : ((u₀, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hu₀, left_mem_Icc.2 zero_le_one⟩
  have hb₀ : F (u₀, 0) ∈ (extChartAt (𝓡∂ 2) b).source := by
    show G u₀ (e 0) ∈ _
    rwa [he0]
  -- a small box inside the chart
  obtain ⟨r, hr, hrb⟩ : ∃ r > 0, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, dist z (u₀, 0) < r →
      F z ∈ (extChartAt (𝓡∂ 2) b).source := by
    have h1 := (hFs.continuousOn _ hmem₀).eventually ((isOpen_extChartAt_source b).mem_nhds hb₀)
    obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨r, hr, fun z hz hd => h2 ⟨hd, hz⟩⟩
  set δ : ℝ := min (r / 2) 1 with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hr) one_pos
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδ1 : δ ≤ 1 := min_le_right _ _
  set K₀ : Set ℝ := Icc (max 0 (u₀ - δ)) (min 1 (u₀ + δ)) with hK₀
  have hK₀lt : max 0 (u₀ - δ) < min 1 (u₀ + δ) :=
    max_lt (lt_min one_pos (by linarith [hu₀.1])) (lt_min (by linarith [hu₀.2]) (by linarith))
  have hK₀m : u₀ ∈ K₀ := ⟨max_le hu₀.1 (by linarith), le_min hu₀.2 (by linarith)⟩
  have hK₀I : K₀ ⊆ Icc 0 1 := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hbox : K₀ ×ˢ Icc (0 : ℝ) δ ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono hK₀I (Icc_subset_Icc_right hδ1)
  have hboxb : ∀ z ∈ K₀ ×ˢ Icc (0 : ℝ) δ, F z ∈ (extChartAt (𝓡∂ 2) b).source := fun z hz => by
    refine hrb z (hbox hz) ?_
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hz.2.1]
    have h1 := (le_max_right _ _).trans hz.1.1
    have h2 := hz.1.2.trans (min_le_right _ _)
    exact ⟨(abs_le.2 ⟨by linarith, by linarith⟩ : |z.1 - u₀| ≤ δ).trans_lt hδr,
      hz.2.2.trans_lt hδr⟩
  -- the chart coordinate counted from the marked point
  set f : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun z =>
    extChartAt (𝓡∂ 2) b (F z) - extChartAt (𝓡∂ 2) b (G u₀ t₀) with hf
  have hfs : ContDiffOn ℝ ∞ f (K₀ ×ˢ Icc 0 δ) := by
    refine ContDiffOn.sub (ContMDiffOn.contDiffOn ?_) contDiffOn_const
    refine (contMDiffOn_extChartAt (x := b)).comp (hFs.mono hbox) fun z hz => ?_
    have := hboxb z hz
    rwa [extChartAt_source] at this
  have hf0 : ∀ u ∈ K₀, f (u, 0) = 0 := fun u hu => by
    show extChartAt (𝓡∂ 2) b (G u (e 0)) - _ = 0
    rw [he0, hend u (hK₀I hu), sub_self]
  have hne : derivWithin (fun t => f (u₀, t)) (Icc 0 δ) 0 ≠ 0 := by
    have ht₀I : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht₀ with rfl | rfl <;> simp
    have h1 : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (G u₀) (Icc 0 1) t₀ :=
      ((hGs.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
        fun t ht => (⟨hu₀, ht⟩ : ((u₀, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) t₀
          ht₀I).mdifferentiableWithinAt (by simp)
    have h2 : derivWithin (fun t => extChartAt (𝓡∂ 2) b (G u₀ t)) (Icc 0 1) t₀ ≠ 0 := by
      rw [Ne, ← mfderivWithin_eq_zero_iff (uniqueDiffOn_Icc zero_lt_one _ ht₀I) h1 hb]
      exact hG.immersed u₀ hu₀ t₀ ht₀I
    have h3 : DifferentiableWithinAt ℝ (fun t => extChartAt (𝓡∂ 2) b (G u₀ t)) (Icc 0 1) t₀ :=
      (((contMDiffAt_extChartAt' (n := ∞) (by rwa [extChartAt_source] at hb)).mdifferentiableAt
        (by simp)).comp_mdifferentiableWithinAt t₀ h1).differentiableWithinAt
    have h4 := h3.hasDerivWithinAt
    rw [← he0] at h4
    have h5 := (h4.scomp (0 : ℝ) (he' 0).hasDerivWithinAt
      (fun t ht => heI t ⟨ht.1, ht.2.trans hδ1⟩ : MapsTo e (Icc 0 δ) (Icc 0 1))).sub_const
        (extChartAt (𝓡∂ 2) b (G u₀ t₀))
    have h6 : derivWithin (fun t => f (u₀, t)) (Icc 0 δ) 0 =
        c • derivWithin (fun t => extChartAt (𝓡∂ 2) b (G u₀ t)) (Icc 0 1) (e 0) :=
      h5.derivWithin (uniqueDiffOn_Icc hδ0 0 ⟨le_rfl, hδ0.le⟩)
    rw [h6, he0]
    exact smul_ne_zero hc h2
  have key := EdgeNorm.contDiffWithinAt_norm (convex_Icc _ _) (uniqueDiffOn_Icc hK₀lt) hδ0 hfs hf0
    hK₀m hne
  -- back to the whole square and to the given parameter
  have hnhds : K₀ ×ˢ Icc (0 : ℝ) δ ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] ((u₀, 0) : ℝ × ℝ) := by
    refine Metric.mem_nhdsWithin_iff.2 ⟨δ, hδ0, fun z hz => ?_⟩
    have h1 := hz.1
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at h1
    have h2 := abs_lt.1 h1.1
    have h3 := abs_lt.1 h1.2
    exact ⟨⟨max_le hz.2.1.1 (by linarith), le_min hz.2.1.2 (by linarith)⟩, hz.2.2.1, by linarith⟩
  have key₁ : ContDiffWithinAt ℝ ∞ (fun z => ‖f z‖) (Icc 0 1 ×ˢ Icc 0 1) (u₀, 0) :=
    key.mono_of_mem_nhdsWithin hnhds
  have he1 : e t₀ = 0 := by rw [← he0, hee]
  have key₂ := ContDiffWithinAt.comp (x := ((u₀, t₀) : ℝ × ℝ)) (g := fun z => ‖f z‖)
    (f := fun z : ℝ × ℝ => (z.1, e z.2)) (s := Icc 0 1 ×ˢ Icc 0 1) (t := Icc 0 1 ×ˢ Icc 0 1)
    (by rw [he1]; exact key₁) hes.contDiffWithinAt fun z hz => ⟨hz.1, heI _ hz.2⟩
  refine key₂.congr (fun z hz => ?_) ?_ <;> simp only [hf, hF, Function.comp_apply, hee]

omit [T2Space S] in
/-- The profile of a push, read along a smooth family of curves, is smooth. -/
theorem IsCurveFamily.contDiffWithinAt_profile {l : Bool} {p q : S} {G : ℝ → ℝ → S}
    (hG : IsCurveFamily M l p q G) (h : IsProfile M b K χ) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ MarkedCurve.domain l)
    (hb : G z.1 z.2 ∈ (extChartAt (𝓡∂ 2) b).source) :
    ContDiffWithinAt ℝ ∞ (fun z : ℝ × ℝ => χ (extChartAt (𝓡∂ 2) b (G z.1 z.2)))
      (Icc 0 1 ×ˢ MarkedCurve.domain l) z := by
  have hφ : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun z : ℝ × ℝ => extChartAt (𝓡∂ 2) b (G z.1 z.2)) (Icc 0 1 ×ˢ MarkedCurve.domain l) z :=
    (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hb)).comp_contMDiffWithinAt z
      (hG.contMDiffOn z hz)
  have hsymm := (extChartAt (𝓡∂ 2) b).left_inv hb
  by_cases hM : G z.1 z.2 ∈ M
  · -- a marked point is an end
    have hl : ¬(l = true ∨ z.2 ∈ Ioo 0 1) := fun h => hG.notMem z.1 hz.1 z.2 h hM
    push Not at hl
    obtain rfl : l = false := by simpa using hl.1
    have hz2 : z.2 ∈ Icc (0 : ℝ) 1 := hz.2
    have hend : z.2 = 0 ∨ z.2 = 1 := by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hz2 with h | h | h
      exacts [Or.inl h, Or.inr h, absurd h hl.2]
    obtain ⟨κ, -, -, hκ⟩ := h.cone _ ((extChartAt (𝓡∂ 2) b).map_source hb) (by rwa [hsymm])
    have h1 := hG.contDiffWithinAt_norm hz.1 hend hb
    have h2 : ContDiffWithinAt ℝ ∞ (fun w : ℝ × ℝ =>
        κ * ‖extChartAt (𝓡∂ 2) b (G w.1 w.2) - extChartAt (𝓡∂ 2) b (G z.1 z.2)‖)
        (Icc 0 1 ×ˢ Icc 0 1) z := contDiffWithinAt_const.mul h1
    exact h2.congr_of_eventuallyEq (hφ.continuousWithinAt.eventually hκ) hκ.self_of_nhds
  · exact (h.contDiffAt _ ((extChartAt (𝓡∂ 2) b).map_source hb)
      (by rwa [hsymm])).comp_contDiffWithinAt z hφ.contDiffWithinAt

/-- **A pushed family of curves is a family of curves.** -/
theorem IsCurveFamily.push {l : Bool} {p q : S} {G : ℝ → ℝ → S} (hG : IsCurveFamily M l p q G)
    (h : IsProfile M b K χ) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hτI : ∀ s ∈ Icc (0 : ℝ) 1, τ s ∈ Icc (0 : ℝ) 1) :
    IsCurveFamily M l p q fun s t => push b χ (τ s) (G s t) := by
  have hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
      (fun z : ℝ × ℝ => BoundaryPush.push b χ (τ z.1) (G z.1 z.2))
      (Icc 0 1 ×ˢ MarkedCurve.domain l) := fun z hz =>
    h.contMDiffWithinAt_push hz (hG.contMDiffOn z hz) (hτ.comp contDiff_fst).contDiffWithinAt
      (fun w hw => hτI _ hw.1) fun hb => hG.contDiffWithinAt_profile h hz hb
  have hslice : ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → MapsTo (fun t : ℝ => (s, t)) (MarkedCurve.domain l)
      (Icc 0 1 ×ˢ MarkedCurve.domain l) := fun s hs t ht => ⟨hs, ht⟩
  have hpair : ∀ s : ℝ, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t : ℝ => (s, t))
      (MarkedCurve.domain l) := fun s =>
    (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
  refine ⟨hs, fun s hsI hl t => ?_, fun s hsI t ht => ?_, fun s hsI t ht hM => ?_, fun hl => ?_⟩
  · show BoundaryPush.push b χ (τ s) (G s (t + 1)) = _
    rw [hG.periodic s hsI hl t]
  · exact h.mfderivWithin_push_ne_zero (hτI s hsI) (uniqueDiffOn_domain l t ht)
      (((hG.contMDiffOn.comp (hpair s) (hslice s hsI)) t ht).mdifferentiableWithinAt (by simp))
      (((hs.comp (hpair s) (hslice s hsI)) t ht).mdifferentiableWithinAt (by simp))
      (hG.immersed s hsI t ht)
  · exact hG.notMem s hsI t ht ((h.push_mem_iff (hτI s hsI)).1 hM)
  · obtain ⟨hp, hq, he⟩ := hG.ends hl
    refine ⟨hp, hq, fun s hsI => ?_⟩
    rw [(he s hsI).1, (he s hsI).2, h.push_eq_self hp, h.push_eq_self hq]
    exact ⟨rfl, rfl⟩

end Smooth

end Export.BoundaryPush
