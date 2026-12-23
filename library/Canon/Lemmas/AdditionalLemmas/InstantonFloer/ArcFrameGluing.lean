import Canon.Lemmas.AdditionalLemmas.InstantonFloer.ArcFrame
import Canon.Lemmas.AdditionalLemmas.InstantonFloer.EndFrame
import Canon.Lemmas.AdditionalLemmas.Manifold.StraightFrame

/-!
# Coordinates near the arc of a cobordism from straight coordinates

## Main result

* `AdditionalLemmas.exists_isArcFrame_of_isFrameAt`: straight coordinates along the arc which have the
  right form near the discs at its ends become coordinates near the arc and the discs.
-/

open Set Filter Topology Metric InstantonFloer
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

open NormalDiscs (E₄)

/-- A continuous function on the unit interval without local extrema inside is injective. -/
theorem injective_of_not_isLocalExtr {u : unitInterval → ℝ} (hu : Continuous u)
    (h : ∀ t, 0 < t → t < 1 → ¬ IsLocalExtr u t) : Function.Injective u := by
  have h1 (a b) (hab : a < b) : u a ≠ u b := fun hu' => by
    obtain ⟨t, ht, hut⟩ := exists_isLocalExtr_Ioo hab hu.continuousOn hu'
    exact h t (unitInterval.nonneg'.trans_lt ht.1) (ht.2.trans_le unitInterval.le_one') hut
  intro a b hab
  by_contra hne
  exact (lt_or_gt_of_ne hne).elim (fun h2 => h1 a b h2 hab) fun h2 => h1 b a h2 hab.symm

variable {X₁ X₀ : BasedLink} (c : BasedLinkCobordism X₁ X₀)
  {V : ∀ x : c.W, TangentSpace (𝓡∂ (3 + 1)) x}

/-- The first of straight coordinates has no local extremum along the arc. -/
theorem IsFrameAt.not_isLocalExtr {f : c.W → E₄} {t : unitInterval}
    (hf : IsFrameAt c.surface (range c.arc) V f (c.arc t)) (h0 : 0 < t) (h1 : t < 1) :
    ¬ IsLocalExtr (fun t => f (c.arc t) 0) t := by
  have hint : (𝓡∂ (3 + 1)).IsInteriorPoint (c.arc t) := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun h => c.arc_not_mem_range_incl t h0 h1 (c.range_incl.symm.subset h)
  obtain ⟨Ψ, htΨ, hΨ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hint
    hf.contMDiffAt hf.bijective
  obtain ⟨a, b, hatb, hab, hs⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((c.arc.continuous.tendsto t).eventually
      (((Ψ.open_source.eventually_mem htΨ).and hf.curve).and hf.contMDiffAt))
  have hc : ContinuousOn (fun t => f (c.arc t) 0) (Icc a b) := fun s hs' => by
    have h2 : ContinuousAt f (c.arc s) := (hs hs').2.continuousAt
    exact ((pr 0).continuous.continuousAt.comp
      (h2.comp c.arc.continuous.continuousAt)).continuousWithinAt
  have hi : InjOn (fun t => f (c.arc t) 0) (Icc a b) := fun s hs' r hr' hsr => by
    have h2 := (hs hs').1.2 (mem_range_self s)
    have h3 := (hs hr').1.2 (mem_range_self r)
    refine c.isEmbedding_arc.injective (Ψ.injOn (hs hs').1.1 (hs hr').1.1 ?_)
    refine (hΨ (hs hs').1.1).symm.trans (Eq.trans ?_ (hΨ (hs hr').1.1))
    rw [h2, h3]
    exact congrArg axisPoint hsr
  have : (𝓝[>] t).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, h1⟩
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have hl {p : unitInterval → Prop} (hp : ∀ᶠ s in 𝓝 t, p s) : ∃ s < t, s ∈ Icc a b ∧ p s := by
    obtain ⟨s, h3, h4⟩ := (((hp.and hab).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[<] t, s < t)).exists
    exact ⟨s, h4, h3.2, h3.1⟩
  have hr {p : unitInterval → Prop} (hp : ∀ᶠ s in 𝓝 t, p s) : ∃ s > t, s ∈ Icc a b ∧ p s := by
    obtain ⟨s, h3, h4⟩ := (((hp.and hab).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] t, t < s)).exists
    exact ⟨s, h4, h3.2, h3.1⟩
  rcases hc.strictMonoOn_of_injOn_Icc' (hatb.1.trans hatb.2) hi with hm | hm <;> rintro (h | h)
  · obtain ⟨s, h2, h3, h4⟩ := hl h
    exact absurd (hm h3 hatb h2) (not_lt.2 h4)
  · obtain ⟨s, h2, h3, h4⟩ := hr h
    exact absurd (hm hatb h3 h2) (not_lt.2 h4)
  · obtain ⟨s, h2, h3, h4⟩ := hr h
    exact absurd (hm hatb h3 h2) (not_lt.2 h4)
  · obtain ⟨s, h2, h3, h4⟩ := hl h
    exact absurd (hm h3 hatb h2) (not_lt.2 h4)

/-- The change of the coordinates near the end of the arc. -/
def endChange (k : ℝ → ℝ) (s t : ℝ) (y : E₄) : E₄ := !₂[k (y 0), s * y 1, y 2, t * y 3]

section EndChange

variable {k : ℝ → ℝ} {s t : ℝ}

/-- It is smooth. -/
theorem contDiff_endChange (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (endChange k s t) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact hk.comp (pr 0).contDiff
  · exact contDiff_const.mul (pr 1).contDiff
  · exact (pr 2).contDiff
  · exact contDiff_const.mul (pr 3).contDiff

/-- Its differential. -/
theorem fderiv_endChange (hk : ContDiff ℝ ∞ k) (y v : E₄) :
    fderiv ℝ (endChange k s t) y v = !₂[deriv k (y 0) * v 0, s * v 1, v 2, t * v 3] := by
  have h (i : Fin (3 + 1)) {c : E₄ →L[ℝ] ℝ} (hc : HasFDerivAt (fun y => endChange k s t y i) c y) :
      fderiv ℝ (endChange k s t) y v i = c v := by
    rw [hc.unique ((pr i).hasFDerivAt.comp y
      ((contDiff_endChange hk).differentiable (by simp) y).hasFDerivAt)]
    rfl
  ext i
  fin_cases i
  · exact h 0 (((hk.differentiable (by simp) (y 0)).hasDerivAt).comp_hasFDerivAt y
      (pr 0).hasFDerivAt)
  · exact h 1 ((pr 1).hasFDerivAt.const_mul s)
  · exact h 2 (pr 2).hasFDerivAt
  · exact h 3 ((pr 3).hasFDerivAt.const_mul t)

/-- Its differential is injective. -/
theorem injective_fderiv_endChange (hk : ContDiff ℝ ∞ k) (hk' : ∀ u, deriv k u ≠ 0) (hs : s * s = 1)
    (ht : t * t = 1) (y : E₄) : Function.Injective (fderiv ℝ (endChange k s t) y) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_endChange hk] at hv
  have h (i : Fin (3 + 1)) := congrArg (fun w : E₄ => w i) hv
  ext i
  fin_cases i
  · exact (mul_eq_zero.1 (h 0)).resolve_left (hk' _)
  · exact (mul_eq_zero.1 (h 1)).resolve_left fun h => by simp [h] at hs
  · exact h 2
  · exact (mul_eq_zero.1 (h 3)).resolve_left fun h => by simp [h] at ht

end EndChange

/-- The scale on the interval between `0` and `a`. -/
theorem abs_scale {a v : ℝ} (ha : 0 < a) (h0 : 0 ≤ v) (h1 : v ≤ a) :
    |2 / a * v - 1| ≤ 1 ∧ (|2 / a * v - 1| = 1 ↔ v = 0 ∨ v = a) := by
  have h2 : 2 / a * v - 1 = (2 * v - a) / a := by field_simp
  rw [h2, abs_div, abs_of_pos ha, div_le_one ha, div_eq_one_iff_eq ha.ne', abs_eq ha.le]
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun h => ?_, fun h => ?_⟩
  · exact h.symm.imp (fun h => by linarith) fun h => by linarith
  · exact h.symm.imp (fun h => by linarith) fun h => by linarith

section Regular

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (3 + 1)) W]

/-- The components of `f` are coordinates near `x`. -/
def IsRegularAt (f : W → E₄) (x : W) : Prop :=
  (∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) ∞ f y) ∧
    Function.Injective (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f x)

variable {f g : W → E₄} {x : W}

/-- This depends on the germ only. -/
theorem IsRegularAt.congr (hf : IsRegularAt f x) (h : g =ᶠ[𝓝 x] f) : IsRegularAt g x := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hf.1, h.eventuallyEq_nhds] with y h1 h2
    exact h1.congr_of_eventuallyEq h2
  · rw [h.mfderiv_eq]
    exact hf.2

/-- The differential of the changed coordinates. -/
theorem mfderiv_endChange {k : ℝ → ℝ} {s t : ℝ} (hk : ContDiff ℝ ∞ k)
    (hf : ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) ∞ f x) :
    mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) (fun y => endChange k s t (f y)) x =
      (fderiv ℝ (endChange k s t) (f x)).comp (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f x) := by
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp x ((contDiff_endChange hk).contMDiff.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))

/-- The changed coordinates are coordinates. -/
theorem IsRegularAt.endChange {k : ℝ → ℝ} {s t : ℝ} (hk : ContDiff ℝ ∞ k)
    (hk' : ∀ u, deriv k u ≠ 0) (hs : s * s = 1) (ht : t * t = 1) (hf : IsRegularAt f x) :
    IsRegularAt (fun y => endChange k s t (f y)) x := by
  refine ⟨hf.1.mono fun y hy => (contDiff_endChange hk).contMDiff.contMDiffAt.comp y hy, ?_⟩
  rw [mfderiv_endChange hk hf.1.self_of_nhds]
  exact (injective_fderiv_endChange hk hk' hs ht _).comp hf.2

end Regular

/-- **Coordinates near the arc and the discs.**  Let `f` be straight along the arc.  Near the first
disc it is the given coordinates there, and near the second one it is so up to a change of the first
coordinate and two signs.  Then `f` becomes an arc frame when the first coordinate is scaled. -/
theorem exists_isArcFrame_of_isFrameAt {δ₁ : ℂ → X₁.Y} {δ₀ : ℂ → X₀.Y} {r₁ r₀ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₀ : 0 ≤ r₀) (hδ₁ : δ₁ 0 = X₁.basepoint) (hδ₀ : δ₀ 0 = X₀.basepoint)
    (hδ₁L : ∀ z, ‖z‖ ≤ r₁ → δ₁ z ∈ X₁.link → z = 0) (hδ₀L : ∀ z, ‖z‖ ≤ r₀ → δ₀ z ∈ X₀.link → z = 0)
    {f₁ f₀ f : c.W → EuclideanSpace ℝ (Fin (3 + 1))}
    (h₁ : IsEndFrame c (fun z => c.incl (.inl (δ₁ z))) r₁ f₁)
    (h₀ : IsEndFrame c (fun z => c.incl (.inr (δ₀ z))) r₀ f₀) (hVn : ∀ t, V (c.arc t) = c.normal t)
    (hf : ∀ t, IsFrameAt c.surface (range c.arc) V f (c.arc t))
    (hfS : ∀ t, ∀ᶠ y in 𝓝 (c.arc t),
      f y 2 = 0 → f y 3 = 0 → y ∈ c.surface ∧ (f y 1 = 0 → y ∈ range c.arc))
    (hf₁ : f =ᶠ[𝓝ˢ ((fun z => c.incl (.inl (δ₁ z))) '' closedBall 0 r₁)] f₁)
    (hf₀ : ∃ (k : ℝ → ℝ) (s t : ℝ), ContDiff ℝ ∞ k ∧ (∀ u, deriv k u ≠ 0) ∧ s * s = 1 ∧ t * t = 1 ∧
      f =ᶠ[𝓝ˢ ((fun z => c.incl (.inr (δ₀ z))) '' closedBall 0 r₀)]
        fun w => !₂[k (f₀ w 0), s * f₀ w 1, f₀ w 2, t * f₀ w 3]) :
    ∃ g, IsArcFrame c δ₁ δ₀ r₁ r₀ g := by
  obtain ⟨k, s, r, hk, hk', hs, hr, hf₀⟩ := hf₀
  let u (t : unitInterval) : ℝ := f (c.arc t) 0
  have hpr : Continuous fun y : E₄ => y 0 := (pr 0).continuous
  have hu : Continuous u := continuous_iff_continuousAt.2 fun t =>
    hpr.continuousAt.comp ((hf t).contMDiffAt.self_of_nhds.continuousAt.comp
      c.arc.continuous.continuousAt)
  have hui : Function.Injective u :=
    injective_of_not_isLocalExtr hu fun t h0 h1 => (hf t).not_isLocalExtr c h0 h1
  -- germs at the points of the discs
  have g₁ (z : ℂ) (hz : ‖z‖ ≤ r₁) : f =ᶠ[𝓝 (c.incl (.inl (δ₁ z)))] f₁ :=
    eventually_nhdsSet_iff_forall.1 hf₁ _ ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
  have g₀ (z : ℂ) (hz : ‖z‖ ≤ r₀) :
      f =ᶠ[𝓝 (c.incl (.inr (δ₀ z)))] fun w => endChange k s r (f₀ w) :=
    eventually_nhdsSet_iff_forall.1 hf₀ _ ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
  have b₁ (z : ℂ) (hz : ‖z‖ ≤ r₁) : ∀ᶠ w in 𝓝 (c.incl (.inl (δ₁ z))), 0 ≤ f w 0 ∧
      (f w 0 = 0 ↔ w ∈ range c.incl) := by
    filter_upwards [g₁ z hz, eventually_nhdsSet_iff_forall.1 h₁.boundary _
      ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩] with w h1 h2
    rwa [h1]
  have b₀ (z : ℂ) (hz : ‖z‖ ≤ r₀) : ∀ᶠ w in 𝓝 (c.incl (.inr (δ₀ z))), 0 ≤ f₀ w 0 ∧
      (f₀ w 0 = 0 ↔ w ∈ range c.incl) :=
    eventually_nhdsSet_iff_forall.1 h₀.boundary _ ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
  have e₁ (z : ℂ) (hz : ‖z‖ ≤ r₁) : f (c.incl (.inl (δ₁ z))) = !₂[0, 0, z.re, z.im] :=
    (g₁ z hz).self_of_nhds.trans (h₁.apply z hz)
  have e₀ (z : ℂ) (hz : ‖z‖ ≤ r₀) : f (c.incl (.inr (δ₀ z))) = !₂[k 0, 0, z.re, r * z.im] := by
    refine (g₀ z hz).self_of_nhds.trans ((congrArg (endChange k s r) (h₀.apply z hz)).trans ?_)
    ext i
    fin_cases i <;> simp [endChange]
  have a₁ : c.arc 0 = c.incl (.inl (δ₁ 0)) := by rw [hδ₁, c.arc.source]
  have a₀ : c.arc 1 = c.incl (.inr (δ₀ 0)) := by rw [hδ₀, c.arc.target]
  have hu0 : u 0 = 0 := by
    show f (c.arc 0) 0 = 0
    rw [a₁, e₁ 0 (by simpa using hr₁)]
    simp
  have hu1 : u 1 = k 0 := by
    show f (c.arc 1) 0 = k 0
    rw [a₀, e₀ 0 (by simpa using hr₀)]
    simp
  have hum : StrictMono u := by
    refine (hu.strictMono_of_inj hui).resolve_right fun h => ?_
    have h1 : ∀ᶠ t in 𝓝 0, 0 ≤ u t := (c.arc.continuous.tendsto 0).eventually
      (a₁ ▸ (b₁ 0 (by simpa using hr₁)).mono fun w hw => hw.1)
    have : (𝓝[>] (0 : unitInterval)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
    obtain ⟨t, ht, ht0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : unitInterval), 0 < t)).exists
    exact absurd (h ht0) (not_lt.2 (hu0.trans_le ht))
  have hkm : StrictAnti k := by
    have hki : Function.Injective k := by
      have h1 (x y) (hxy : x < y) : k x ≠ k y := fun h => by
        obtain ⟨v, -, hv⟩ := exists_deriv_eq_zero hxy hk.continuous.continuousOn h
        exact hk' v hv
      intro x y hxy
      by_contra hne
      exact (lt_or_gt_of_ne hne).elim (fun h2 => h1 x y h2 hxy) fun h2 => h1 y x h2 hxy.symm
    refine (hk.continuous.strictMono_of_inj hki).resolve_left fun h => ?_
    have h1 : ∀ᶠ w in 𝓝 (c.incl (.inr (δ₀ 0))), k 0 ≤ f w 0 := by
      filter_upwards [b₀ 0 (by simpa using hr₀), g₀ 0 (by simpa using hr₀)] with w h2 h3
      rw [h3]
      exact h.monotone h2.1
    rw [← a₀] at h1
    have h1 : ∀ᶠ t in 𝓝 1, k 0 ≤ u t := (c.arc.continuous.tendsto 1).eventually h1
    have : (𝓝[<] (1 : unitInterval)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
    obtain ⟨t, ht, ht0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[<] (1 : unitInterval), t < 1)).exists
    exact absurd (hum ht0) (not_lt.2 (hu1.trans_le ht))
  have hk0 : 0 < k 0 := by
    have h := hum zero_lt_one
    rwa [hu0, hu1] at h
  -- the given coordinates near the arc and the discs
  have hreg : ∀ x ∈ arcSkeleton c δ₁ δ₀ r₁ r₀, IsRegularAt f x := by
    rintro _ (⟨t, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨(hf t).contMDiffAt, (hf t).injective⟩
    · have hz' := mem_closedBall_zero_iff.1 hz
      exact IsRegularAt.congr ⟨eventually_nhdsSet_iff_forall.1 h₁.contMDiffAt _ ⟨z, hz, rfl⟩,
        h₁.injective z hz'⟩ (g₁ z hz')
    · have hz' := mem_closedBall_zero_iff.1 hz
      exact IsRegularAt.congr (IsRegularAt.endChange hk hk' hs hr
        ⟨eventually_nhdsSet_iff_forall.1 h₀.contMDiffAt _ ⟨z, hz, rfl⟩, h₀.injective z hz'⟩)
        (g₀ z hz')
  have hsurf : ∀ x ∈ arcSkeleton c δ₁ δ₀ r₁ r₀,
      ∀ᶠ y in 𝓝 x, y ∈ c.surface ↔ f y 2 = 0 ∧ f y 3 = 0 := by
    have h1 (t) : ∀ᶠ y in 𝓝 (c.arc t), y ∈ c.surface ↔ f y 2 = 0 ∧ f y 3 = 0 := by
      filter_upwards [(hf t).surface, hfS t] with y h1 h2
      exact ⟨h1, fun h => (h2 h.1 h.2).1⟩
    have h2 (x) (hx : x ∈ arcSkeleton c δ₁ δ₀ r₁ r₀) (hxS : x ∉ c.surface)
        (hfx : ¬ (f x 2 = 0 ∧ f x 3 = 0)) : ∀ᶠ y in 𝓝 x, y ∈ c.surface ↔ f y 2 = 0 ∧ f y 3 = 0 := by
      have h3 : IsClosed {y : E₄ | y 2 = 0 ∧ y 3 = 0} :=
        (isClosed_eq (pr 2).continuous continuous_const).inter
          (isClosed_eq (pr 3).continuous continuous_const)
      have h4 := (hreg x hx).1.self_of_nhds.continuousAt
      filter_upwards [c.isSmoothSubmanifold.1.isOpen_compl.mem_nhds hxS,
        h4.eventually (h3.isOpen_compl.mem_nhds hfx)] with y h5 h6
      exact iff_of_false h5 h6
    rintro x (⟨t, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact h1 t
    · have hz' := mem_closedBall_zero_iff.1 hz
      rcases eq_or_ne z 0 with rfl | hz0
      · have h3 := h1 0
        rwa [a₁] at h3
      · refine h2 _ (.inr (.inl ⟨z, hz, rfl⟩)) (fun h => ?_) fun h => ?_
        · rcases c.preimage_incl.subset h with ⟨y, hy, h3⟩ | ⟨y, -, h3⟩
          · exact hz0 (hδ₁L z hz' (Sum.inl_injective h3 ▸ hy))
          · exact Sum.inr_ne_inl h3
        · rw [e₁ z hz'] at h
          exact hz0 (Complex.ext h.1 h.2)
    · have hz' := mem_closedBall_zero_iff.1 hz
      rcases eq_or_ne z 0 with rfl | hz0
      · have h3 := h1 1
        rwa [a₀] at h3
      · refine h2 _ (.inr (.inr ⟨z, hz, rfl⟩)) (fun h => ?_) fun h => ?_
        · rcases c.preimage_incl.subset h with ⟨y, -, h3⟩ | ⟨y, hy, h3⟩
          · exact Sum.inl_ne_inr h3
          · exact hz0 (hδ₀L z hz' (Sum.inr_injective h3 ▸ hy))
        · rw [e₀ z hz'] at h
          exact hz0 (Complex.ext h.1 ((mul_eq_zero.1 h.2).resolve_left fun h => by simp [h] at hr))
  have hinc : ∀ x ∈ arcSkeleton c δ₁ δ₀ r₁ r₀, ∀ᶠ y in 𝓝 x, 0 ≤ f y 0 ∧ f y 0 ≤ k 0 ∧
      (f y 0 = 0 ∨ f y 0 = k 0 ↔ y ∈ range c.incl) := by
    have h1 (z : ℂ) (hz : ‖z‖ ≤ r₁) : ∀ᶠ y in 𝓝 (c.incl (.inl (δ₁ z))), 0 ≤ f y 0 ∧ f y 0 ≤ k 0 ∧
        (f y 0 = 0 ∨ f y 0 = k 0 ↔ y ∈ range c.incl) := by
      have h2 : ContinuousAt (fun y => f y 0) (c.incl (.inl (δ₁ z))) := hpr.continuousAt.comp
        (hreg _ (.inr (.inl ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩))).1.self_of_nhds.continuousAt
      filter_upwards [b₁ z hz, h2.eventually_lt_const (u := k 0) (by simpa [e₁ z hz] using hk0)]
        with y h3 h4
      exact ⟨h3.1, h4.le, by rw [← h3.2, or_iff_left h4.ne]⟩
    have h0 (z : ℂ) (hz : ‖z‖ ≤ r₀) : ∀ᶠ y in 𝓝 (c.incl (.inr (δ₀ z))), 0 ≤ f y 0 ∧ f y 0 ≤ k 0 ∧
        (f y 0 = 0 ∨ f y 0 = k 0 ↔ y ∈ range c.incl) := by
      have h2 : ContinuousAt (fun y => f y 0) (c.incl (.inr (δ₀ z))) := hpr.continuousAt.comp
        (hreg _ (.inr (.inr ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩))).1.self_of_nhds.continuousAt
      filter_upwards [b₀ z hz, g₀ z hz,
        h2.eventually_const_lt (u := 0) (by simpa [e₀ z hz] using hk0)] with y h3 h4 h5
      have h6 : f y 0 = k (f₀ y 0) := congrArg (fun y : E₄ => y 0) h4
      refine ⟨h5.le, h6.trans_le (hkm.antitone h3.1), ?_⟩
      rw [← h3.2, or_iff_right h5.ne', h6, hkm.injective.eq_iff]
    rintro x (⟨t, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · rcases eq_or_ne t 0 with rfl | ht0
      · rw [a₁]
        exact h1 0 (by simpa using hr₁)
      rcases eq_or_ne t 1 with rfl | ht1
      · rw [a₀]
        exact h0 0 (by simpa using hr₀)
      have ht0 := unitInterval.pos_iff_ne_zero.2 ht0
      have ht1 := unitInterval.lt_one_iff_ne_one.2 ht1
      have h2 : ContinuousAt (fun y => f y 0) (c.arc t) := hpr.continuousAt.comp
        (hf t).contMDiffAt.self_of_nhds.continuousAt
      filter_upwards [h2.eventually_const_lt (u := 0) (hu0 ▸ hum ht0),
        h2.eventually_lt_const (u := k 0) (hu1 ▸ hum ht1),
        c.isClosedEmbedding.isClosed_range.isOpen_compl.mem_nhds
          (c.arc_not_mem_range_incl t ht0 ht1)] with y h3 h4 h5
      exact ⟨h3.le, h4.le, iff_of_false (not_or.2 ⟨h3.ne', h4.ne⟩) h5⟩
    · exact h1 z (mem_closedBall_zero_iff.1 hz)
    · exact h0 z (mem_closedBall_zero_iff.1 hz)
  -- the first coordinate is scaled
  let l (x : ℝ) : ℝ := 2 / k 0 * x - 1
  have hl : ContDiff ℝ ∞ l := (contDiff_const.mul contDiff_id).sub contDiff_const
  have hl' (x) : deriv l x ≠ 0 := by
    have h : deriv l x = 2 / k 0 * 1 := (((hasDerivAt_id x).const_mul (2 / k 0)).sub_const 1).deriv
    rw [h]
    positivity
  refine ⟨fun w => endChange l 1 1 (f w),
    { contMDiffAt := eventually_nhdsSet_iff_forall.2 fun x hx =>
        ((hreg x hx).endChange hl hl' (one_mul 1) (one_mul 1)).1
      injective_mfderiv := fun x hx =>
        ((hreg x hx).endChange hl hl' (one_mul 1) (one_mul 1)).2
      mem_surface_iff := eventually_nhdsSet_iff_forall.2 fun x hx =>
        (hsurf x hx).mono fun y hy => by simpa [endChange] using hy
      mem_range_incl_iff := eventually_nhdsSet_iff_forall.2 fun x hx => (hinc x hx).mono fun y hy =>
        ⟨(abs_scale hk0 hy.1 hy.2.1).1, (abs_scale hk0 hy.1 hy.2.1).2.trans hy.2.2⟩
      apply_zero := ⟨hδ₁, hδ₀⟩
      injective_arc := fun t t' h => hui (mul_left_cancel₀ (div_pos two_pos hk0).ne'
        (sub_left_injective h))
      arc_one := fun t => by
        rw [(hf t).curve.self_of_nhds (mem_range_self t)]
        simp [endChange, axisPoint]
      mfderiv_normal := fun t => by
        have h1 : (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f (c.arc t) : E₄ →L[ℝ] E₄) (c.normal t) =
            EuclideanSpace.single 2 1 := by
          rw [← hVn t]
          exact (hf t).field.self_of_nhds (mem_range_self t)
        rw [mfderiv_endChange hl (hf t).contMDiffAt.self_of_nhds]
        refine (congrArg (fderiv ℝ (endChange l 1 1) (f (c.arc t))) h1).trans ?_
        rw [fderiv_endChange hl]
        ext i
        fin_cases i <;> simp
      bottom := fun z hz => by
        rw [e₁ z hz]
        ext i
        fin_cases i <;> simp [endChange, l]
      top := by
        have h1 : l (k 0) = 1 := by
          simp only [l]
          field_simp
          norm_num
        refine (mul_self_eq_one_iff.1 hr).imp (fun h2 z hz => ?_) fun h2 z hz => ?_ <;>
        · rw [e₀ z hz, h2]
          ext i
          fin_cases i <;> simp [endChange, h1] }⟩

end AdditionalLemmas
