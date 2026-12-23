import Canon.Lemmas.AdditionalLemmas.InstantonFloer.ArcFrame
import Canon.Lemmas.AdditionalLemmas.InstantonFloer.TubeCoordinates
import Canon.Lemmas.AdditionalLemmas.Manifold.CoordinateChart

/-!
# A chart near the arc of a cobordism of based links

Coordinates near the arc and the discs at its ends in which the edges of a strip are the boundary
are, after bending, those of a chart.

## Main result

* `AdditionalLemmas.IsArcFrame.exists_chart`: the chart.
-/

open Set Topology Filter InstantonFloer AdditionalLemmas.ArcTube
open scoped Manifold ContDiff

namespace AdditionalLemmas

variable {X₁ X₀ : BasedLink} {c : BasedLinkCobordism X₁ X₀} {δ₁ : ℂ → X₁.Y} {δ₀ : ℂ → X₀.Y}
  {r₁ r₀ : ℝ} {f : c.W → EuclideanSpace ℝ (Fin (3 + 1))}

/-- The arc and the two discs form a compact set. -/
theorem isCompact_arcSkeleton (hδ₁ : ContinuousOn δ₁ (Metric.closedBall 0 r₁))
    (hδ₀ : ContinuousOn δ₀ (Metric.closedBall 0 r₀)) : IsCompact (arcSkeleton c δ₁ δ₀ r₁ r₀) := by
  have h := c.isClosedEmbedding.continuous
  exact (isCompact_range c.arc.continuous).union
    (((isCompact_closedBall 0 r₁).image_of_continuousOn
      ((h.comp continuous_inl).comp_continuousOn hδ₁)).union
      ((isCompact_closedBall 0 r₀).image_of_continuousOn
        ((h.comp continuous_inr).comp_continuousOn hδ₀)))

/-- The arc lies in the skeleton. -/
theorem arc_mem_arcSkeleton (t : unitInterval) : c.arc t ∈ arcSkeleton c δ₁ δ₀ r₁ r₀ :=
  .inl (mem_range_self t)

namespace IsArcFrame

/-- The coordinates of a point of the arc. -/
theorem apply_arc (hf : IsArcFrame c δ₁ δ₀ r₁ r₀ f) (t : unitInterval) :
    f (c.arc t) = !₂[f (c.arc t) 0, 0, 0, 0] := by
  have h := (hf.mem_surface_iff.self_of_nhdsSet _ (arc_mem_arcSkeleton t)).1
    (c.range_arc (mem_range_self t))
  ext i
  fin_cases i
  · rfl
  · exact hf.arc_one t
  · exact h.1
  · exact h.2

/-- The first coordinate of the point where the arc starts. -/
theorem apply_source (hf : IsArcFrame c δ₁ δ₀ r₁ r₀ f) (hr₁ : 0 ≤ r₁) : f (c.arc 0) 0 = -1 := by
  have h := hf.bottom 0 (by simpa using hr₁)
  rw [hf.apply_zero.1] at h
  rw [c.arc.source, h]
  rfl

/-- The first coordinate of the point where the arc ends. -/
theorem apply_target (hf : IsArcFrame c δ₁ δ₀ r₁ r₀ f) (hr₀ : 0 ≤ r₀) : f (c.arc 1) 0 = 1 := by
  rw [c.arc.target, ← hf.apply_zero.2]
  rcases hf.top with h | h <;> rw [h 0 (by simpa using hr₀)] <;> rfl

/-- The second coordinate vanishes on the arc and the two discs. -/
theorem apply_one (hf : IsArcFrame c δ₁ δ₀ r₁ r₀ f) :
    ∀ y ∈ arcSkeleton c δ₁ δ₀ r₁ r₀, f y 1 = 0 := by
  rintro _ (⟨t, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
  · exact hf.arc_one t
  · simp [hf.bottom z (by simpa using hz)]
  · rcases hf.top with h | h <;> simp [h z (by simpa using hz)]

/-- The coordinates separate the points of the arc and the two discs. -/
theorem injOn (hf : IsArcFrame c δ₁ δ₀ r₁ r₀ f) (hr₁ : 0 ≤ r₁) (hr₀ : 0 ≤ r₀) :
    InjOn f (arcSkeleton c δ₁ δ₀ r₁ r₀) := by
  have h1 (t : unitInterval) (z : ℂ) (hz : ‖z‖ ≤ r₁)
      (h : f (c.arc t) = f (c.incl (.inl (δ₁ z)))) : c.arc t = c.incl (.inl (δ₁ z)) := by
    rw [hf.apply_arc, hf.bottom z hz] at h
    have h0 : f (c.arc t) 0 = -1 := congrArg (· 0) h
    have h2 : 0 = z.re := congrArg (· 2) h
    have h3 : 0 = z.im := congrArg (· 3) h
    obtain rfl : t = 0 := hf.injective_arc (h0.trans (hf.apply_source hr₁).symm)
    obtain rfl : z = 0 := Complex.ext h2.symm h3.symm
    rw [hf.apply_zero.1, c.arc.source]
  have h2 (t : unitInterval) (z : ℂ) (hz : ‖z‖ ≤ r₀)
      (h : f (c.arc t) = f (c.incl (.inr (δ₀ z)))) : c.arc t = c.incl (.inr (δ₀ z)) := by
    have h' : f (c.arc t) 0 = 1 ∧ z = 0 := by
      rcases hf.top with h' | h' <;> rw [hf.apply_arc, h' z hz] at h
      · exact ⟨congrArg (· 0) h, Complex.ext (congrArg (· 2) h).symm (congrArg (· 3) h).symm⟩
      · exact ⟨congrArg (· 0) h, Complex.ext (congrArg (· 2) h).symm
          (neg_eq_zero.1 (congrArg (· 3) h).symm)⟩
    obtain rfl : t = 1 := hf.injective_arc (h'.1.trans (hf.apply_target hr₀).symm)
    rw [h'.2, hf.apply_zero.2, c.arc.target]
  have h3 (z w : ℂ) (hz : ‖z‖ ≤ r₁) (hw : ‖w‖ ≤ r₀) :
      f (c.incl (.inl (δ₁ z))) ≠ f (c.incl (.inr (δ₀ w))) := fun h => by
    have h0 : f (c.incl (.inl (δ₁ z))) 0 = f (c.incl (.inr (δ₀ w))) 0 := congrArg (· 0) h
    rcases hf.top with h' | h' <;> simp [hf.bottom z hz, h' w hw] at h0 <;> linarith
  rintro _ (⟨t, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) _ (⟨s, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) h
  · exact congrArg c.arc (hf.injective_arc (congrArg (· 0) h))
  · exact h1 t w (by simpa using hw) h
  · exact h2 t w (by simpa using hw) h
  · exact (h1 s z (by simpa using hz) h.symm).symm
  · rw [hf.bottom z (by simpa using hz), hf.bottom w (by simpa using hw)] at h
    have : z = w := Complex.ext (congrArg (· 2) h) (congrArg (· 3) h)
    rw [this]
  · exact absurd h (h3 z w (by simpa using hz) (by simpa using hw))
  · exact (h2 s z (by simpa using hz) h.symm).symm
  · exact absurd h.symm (h3 w z (by simpa using hw) (by simpa using hz))
  · have : z = w := by
      rcases hf.top with h' | h' <;>
        rw [h' z (by simpa using hz), h' w (by simpa using hw)] at h
      · exact Complex.ext (congrArg (· 2) h) (congrArg (· 3) h)
      · exact Complex.ext (congrArg (· 2) h) (neg_injective (congrArg (· 3) h))
    rw [this]

/-- **The coordinates as a chart.**  Near the arc and the two discs the bent coordinates are those
of a chart of the cobordism. -/
theorem exists_chart (hf : IsArcFrame c δ₁ δ₀ r₁ r₀ f) (hr₁ : 0 ≤ r₁) (hr₀ : 0 ≤ r₀)
    (hδ₁ : ContinuousOn δ₁ (Metric.closedBall 0 r₁))
    (hδ₀ : ContinuousOn δ₀ (Metric.closedBall 0 r₀)) {U : Set c.W}
    (hU : U ∈ 𝓝ˢ (arcSkeleton c δ₁ δ₀ r₁ r₀)) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ c.W, arcSkeleton c δ₁ δ₀ r₁ r₀ ⊆ φ.source ∧
      φ.source ⊆ U ∧ ∀ y ∈ φ.source, ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) ∞ f y ∧
        Function.Injective (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f y) ∧ |f y 1| ≤ 1 / 2 ∧
        (φ y).1 = bend (f y) := by
  have h1 : ∀ᶠ y in 𝓝ˢ (arcSkeleton c δ₁ δ₀ r₁ r₀),
      ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) ∞ (bend ∘ f) y :=
    hf.contMDiffAt.mono fun y hy => contDiff_bend.contMDiff.contMDiffAt.comp y hy
  have h2 : ∀ x ∈ arcSkeleton c δ₁ δ₀ r₁ r₀,
      Function.Injective (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) (bend ∘ f) x) := fun x hx => by
    have h1 := (hf.contMDiffAt.self_of_nhdsSet x hx).mdifferentiableAt (by simp)
    have h2 := contDiff_bend.contMDiff.mdifferentiable (by simp) (f x)
    rw [mfderiv_comp x h2 h1, mfderiv_eq_fderiv]
    exact (injective_fderiv_bend (hf.apply_one x hx)).comp (hf.injective_mfderiv x hx)
  have h3 : InjOn (bend ∘ f) (arcSkeleton c δ₁ δ₀ r₁ r₀) := fun x hx y hy h => by
    have h (i) : bend (f x) i = bend (f y) i := congrArg (· i) h
    have h1 := h 1
    have h2 : f x 2 = f y 2 := h 2
    have h3 : f x 3 = f y 3 := h 3
    refine hf.injOn hr₁ hr₀ hx hy ?_
    ext i
    fin_cases i
    · simpa [bend, hf.apply_one x hx, hf.apply_one y hy] using h1
    · exact (hf.apply_one x hx).trans (hf.apply_one y hy).symm
    · exact h2
    · exact h3
  have h4 : ∀ᶠ y in 𝓝ˢ (arcSkeleton c δ₁ δ₀ r₁ r₀), |f y 1| ≤ 1 / 2 := by
    refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    have h := (hf.contMDiffAt.self_of_nhdsSet x hx).continuousAt
    have h' : Tendsto (fun y => |f y 1|) (𝓝 x) (𝓝 |f x 1|) :=
      ((continuous_abs.comp (EuclideanSpace.proj (1 : Fin (3 + 1))).continuous).tendsto _).comp h
    rw [hf.apply_one x hx, abs_zero] at h'
    exact (h'.eventually_lt_const (by norm_num)).mono fun y hy => hy.le
  have h5 : ∀ᶠ y in 𝓝ˢ (arcSkeleton c δ₁ δ₀ r₁ r₀), 0 ≤ (bend ∘ f) y 0 ∧
      (y ∈ (𝓡∂ (3 + 1)).boundary c.W → (bend ∘ f) y 0 = 0) := by
    filter_upwards [h4, hf.mem_range_incl_iff] with y hy hy'
    have h0 : bend (f y) 0 = (1 - |f y 0| ^ 2) * (1 + f y 1) := by
      rw [sq_abs]
      rfl
    rw [← c.range_incl, Function.comp_apply, h0]
    refine ⟨mul_nonneg ?_ ?_, fun h => ?_⟩
    · nlinarith [hy'.1, abs_nonneg (f y 0)]
    · linarith [(abs_le.1 hy).1]
    · rw [hy'.2.2 h]
      ring
  obtain ⟨φ, hφ, h6, h7⟩ := exists_chart_eq_of_isCompact (isCompact_arcSkeleton hδ₁ hδ₀)
    ⟨_, arc_mem_arcSkeleton 0⟩ h1 h2 h3 h5
  obtain ⟨O, hO, hKO, hOU⟩ := mem_nhdsSet_iff_exists.1
    (inter_mem hU (inter_mem h4 hf.contMDiffAt))
  refine ⟨φ.restr O, restr_mem_maximalAtlas _ hφ hO, ?_, ?_⟩ <;>
    rw [OpenPartialHomeomorph.restr_source, hO.interior_eq]
  · exact subset_inter h6 hKO
  · refine ⟨fun y hy => (hOU hy.2).1, fun y hy => ⟨(hOU hy.2).2.2, ?_, (hOU hy.2).2.1, h7 y hy.1⟩⟩
    have hφd : φ.MDifferentiable (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
    have h8 : HasMFDerivAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) (bend ∘ f) y
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (3 + 1)))).comp
          (mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) φ y)) :=
      ((𝓡∂ (3 + 1)).hasMFDerivAt.comp y
        (hφd.mdifferentiableAt hy.1).hasMFDerivAt).congr_of_eventuallyEq
        (eventually_of_mem (φ.open_source.mem_nhds hy.1) fun z hz => (h7 z hz).symm)
    have h9 := mfderiv_comp y (contDiff_bend.contMDiff.mdifferentiable (by simp) (f y))
      ((hOU hy.2).2.2.mdifferentiableAt (by simp))
    rw [h8.mfderiv] at h9
    refine Function.Injective.of_comp (f := mfderiv (𝓡 (3 + 1)) (𝓡 (3 + 1)) bend (f y)) ?_
    rw [← ContinuousLinearMap.coe_comp, ← h9]
    exact hφd.mfderiv_injective hy.1

end IsArcFrame

end AdditionalLemmas
