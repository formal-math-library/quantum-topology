import Canon.Lemmas.AdditionalLemmas.InstantonFloer.EndFrame
import Canon.Lemmas.AdditionalLemmas.Manifold.EndChart
import Canon.Lemmas.AdditionalLemmas.Manifold.FieldAlongAxis
import Canon.Lemmas.AdditionalLemmas.Manifold.StraightFrame
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Coordinates near the discs at the ends of a cobordism

A based link has a chart in which the link is the first axis and the normal vector the second unit
vector.  The discs in the plane of the last two coordinates lie in the boundary of each cobordism of
based links from or to it.  Near such a disc there are coordinates of the cobordism in which the
surface, the arc and its normal field are straight at the end of the arc.

## Main results

* `AdditionalLemmas.exists_isEndFrame_bottom`, `AdditionalLemmas.exists_isEndFrame_top`: these coordinates.
-/

open Set Filter Topology Metric InstantonFloer
open scoped Manifold ContDiff

namespace AdditionalLemmas

variable {X₁ X₀ : BasedLink} (c : BasedLinkCobordism X₁ X₀)
  {V : ∀ x : c.W, TangentSpace (𝓡∂ (3 + 1)) x}

/-- Coordinates near a disc in an embedded part of the boundary. -/
theorem exists_isEndFrame_of_embedding {X : BasedLink} {j : X.Y → c.W}
    (hj : ContMDiff (𝓡 3) (𝓡∂ (3 + 1)) ∞ j) (hji : Function.Injective j)
    (hjb : ∀ y, (𝓡∂ (3 + 1)).IsBoundaryPoint (j y))
    (hjd : ∀ y, Function.Injective (mfderiv (𝓡 3) (𝓡∂ (3 + 1)) j y))
    (hjL : ∀ y, j y ∈ c.surface → y ∈ X.link) {t : unitInterval} (ht : c.arc t = j X.basepoint)
    (hV : ∀ᶠ y in 𝓝 (j X.basepoint), ContMDiffAt (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ (3 + 1)) c.W)) y)
    (hVn : V (j X.basepoint) = mfderiv (𝓡 3) (𝓡∂ (3 + 1)) j X.basepoint X.normal)
    {ψ : OpenPartialHomeomorph X.Y (EuclideanSpace ℝ (Fin 3))}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.Y) (hp : X.basepoint ∈ ψ.source)
    (hψ0 : ψ X.basepoint = 0) (hψL : ∀ y ∈ ψ.source, y ∈ X.link ↔ ψ y 1 = 0 ∧ ψ y 2 = 0)
    (hψn : mfderiv (𝓡 3) (𝓡 3) ψ X.basepoint X.normal = EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    {r : ℝ} (hr : 0 ≤ r) (hψr : ∀ z : ℂ, ‖z‖ ≤ r → !₂[0, z.re, z.im] ∈ ψ.target) :
    ∃ f, IsEndFrame c (fun z => j (ψ.symm !₂[0, z.re, z.im])) r f ∧
      IsFrameAt c.surface (range c.arc) V f (j X.basepoint) := by
  let d : ℂ → EuclideanSpace ℝ (Fin 3) := fun z => !₂[0, z.re, z.im]
  have hd : Continuous d := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const
    · exact Complex.continuous_re
    · exact Complex.continuous_im
  let K : Set X.Y := (fun z => ψ.symm (d z)) '' closedBall 0 r
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (ψ.continuousOn_symm.comp hd.continuousOn fun z hz => hψr z (mem_closedBall_zero_iff.1 hz))
  have hKψ : K ⊆ ψ.source := image_subset_iff.2 fun z hz =>
    ψ.map_target (hψr z (mem_closedBall_zero_iff.1 hz))
  have hpK : X.basepoint ∈ K := by
    refine ⟨0, mem_closedBall_self hr, ?_⟩
    have h0 : d 0 = 0 := by
      ext i
      fin_cases i <;> rfl
    simp only [h0]
    rw [← hψ0, ψ.left_inv hp]
  obtain ⟨φ, hφ, hxφ, hφS⟩ := c.isSmooth_arc t
  rw [ht] at hxφ
  obtain ⟨E, hE, hKE, hEj, hES, hEA⟩ := exists_endChart hj hji hjb hjd hφ hxφ
    (fun w hw => (hφS w hw).1) (fun w hw => (hφS w hw).2) (ht ▸ mem_range_self t) hψ
    (fun y hy h => (hψL y hy).1 (hjL y h)) hψ0 hK hKψ hpK
  set x := j X.basepoint
  have hx : x ∈ E.source := hKE (mem_image_of_mem _ hpK)
  have hEx : (E x).1 = 0 := by
    rw [(hEj _ hx).2, hψ0]
    ext i
    fin_cases i <;> rfl
  have hEx0 : (E x).1 0 = 0 := by rw [hEx]; rfl
  obtain ⟨v, hv, hvV⟩ := exists_contDiff_field_axis hE hx (by
    rw [hEx0, hEx]
    ext i
    simp) hV
  -- the field at the base point
  let ι : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin (3 + 1)) :=
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 1 1) +
      (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 2 1) +
        (EuclideanSpace.proj 2).smulRight (EuclideanSpace.single 3 1)
  have hι (w : EuclideanSpace ℝ (Fin 3)) : ι w = !₂[0, w 0, w 1, w 2] := by
    ext i
    fin_cases i <;> simp [ι]
  have hv0 : v 0 = EuclideanSpace.single 2 1 := by
    have h1 : HasMFDerivAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) (fun y => (E y).1) x
        (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) (fun y => (E y).1) x) :=
      ((contMDiffAt_coe_chart hE hx).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := h1.comp X.basepoint (hj.mdifferentiable (by simp) X.basepoint).hasMFDerivAt
    have h3 := ι.hasMFDerivAt.comp X.basepoint (((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
      (ψ.open_source.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 : (fun y => (E (j y)).1) =ᶠ[𝓝 X.basepoint] fun y => ι (ψ y) := by
      filter_upwards [hj.continuous.continuousAt.preimage_mem_nhds (E.open_source.mem_nhds hx)]
        with y hy
      rw [hι, (hEj y hy).2]
    have h5 := (h2.mfderiv.symm.trans (h4.mfderiv_eq.trans h3.mfderiv))
    have h6 := DFunLike.congr_fun h5 X.normal
    have h7 := hvV.self_of_nhds (by
      rw [hEx0, hEx]
      ext i
      simp)
    rw [hEx0, hVn] at h7
    refine h7.symm.trans (h6.trans ((congrArg ι hψn).trans ?_))
    ext i
    fin_cases i <;> simp [hι]
  have hA : ∀ᶠ y in 𝓝 x, y ∈ range c.arc → (E y).1 = axisPoint ((E y).1 0) := by
    filter_upwards [hES, hEA] with y h1 h2 hy
    have h3 := h1 (c.range_arc hy)
    ext i
    fin_cases i <;> simp [axisPoint, h2 hy, h3]
  obtain ⟨f, hf, hf1, hf2⟩ := exists_isFrameAt_of_chart hE hx hES hA hv hvV
    (by rw [hEx0, hv0]; simp)
  have hδ (z : ℂ) (hz : ‖z‖ ≤ r) : j (ψ.symm !₂[0, z.re, z.im]) ∈ E.source ∧
      (E (j (ψ.symm !₂[0, z.re, z.im]))).1 = !₂[0, 0, z.re, z.im] := by
    have h1 : j (ψ.symm (d z)) ∈ E.source :=
      hKE (mem_image_of_mem _ (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz)))
    have h2 := (hEj _ h1).2
    rw [ψ.right_inv (hψr z hz)] at h2
    exact ⟨h1, h2⟩
  have hδ0 (z : ℂ) (hz : ‖z‖ ≤ r) : (E (j (ψ.symm !₂[0, z.re, z.im]))).1 0 = (E x).1 0 := by
    rw [(hδ z hz).2, hEx0]
    rfl
  have hf3 := hf2 (by rw [hEx0, hv0])
  refine ⟨f, ⟨eventually_nhdsSet_iff_forall.2 ?_, eventually_nhdsSet_iff_forall.2 ?_,
    fun z hz => (hf3 _ (hδ z hz).1 (hδ0 z hz)).1.trans (hδ z hz).2,
    fun z hz => (hf1 _ (hδ z hz).1 (hδ0 z hz)).2⟩, hf⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    exact (hf1 _ (hδ z hz).1 (hδ0 z hz)).1
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    filter_upwards [(hf3 _ (hδ z hz).1 (hδ0 z hz)).2, E.open_source.mem_nhds (hδ z hz).1]
      with w h1 h2
    have h3 : w ∈ range c.incl ↔ (E w).1 0 = 0 := by
      rw [c.range_incl]
      exact isBoundaryPoint_iff_of_mem_maximalAtlas hE h2
    have h4 : 0 ≤ (E w).1 0 := (E w).2
    rw [hEx0, sub_zero, abs_of_nonneg h4, abs_le] at h1
    rw [h3]
    exact ⟨by linarith, fun h => by linarith, fun h => by linarith⟩

/-- **Coordinates near the disc at the incoming end**, straight at the beginning of the arc. -/
theorem exists_isEndFrame_bottom
    (hV : ∀ t, ∀ᶠ y in 𝓝 (c.arc t), ContMDiffAt (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ (3 + 1)) c.W)) y)
    (hVn : ∀ t, V (c.arc t) = c.normal t)
    {ψ : OpenPartialHomeomorph X₁.Y (EuclideanSpace ℝ (Fin 3))}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X₁.Y) (hp : X₁.basepoint ∈ ψ.source)
    (hψ0 : ψ X₁.basepoint = 0) (hψL : ∀ y ∈ ψ.source, y ∈ X₁.link ↔ ψ y 1 = 0 ∧ ψ y 2 = 0)
    (hψn : mfderiv (𝓡 3) (𝓡 3) ψ X₁.basepoint X₁.normal = EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    {r : ℝ} (hr : 0 ≤ r) (hψr : ∀ z : ℂ, ‖z‖ ≤ r → !₂[0, z.re, z.im] ∈ ψ.target) :
    ∃ f, IsEndFrame c (fun z => c.incl (.inl (ψ.symm !₂[0, z.re, z.im]))) r f ∧
      IsFrameAt c.surface (range c.arc) V f (c.arc 0) := by
  have h0 : c.arc 0 = c.incl (.inl X₁.basepoint) := c.arc.source
  have hd (y : X₁.Y) : mfderiv (𝓡 3) (𝓡∂ (3 + 1)) (c.incl ∘ Sum.inl) y =
      mfderiv (𝓡 3) (𝓡∂ (3 + 1)) c.incl (.inl y) := Manifold.mfderiv_comp_inl c.incl y
  have hV0 : ∀ x, x = c.arc 0 → (V x : EuclideanSpace ℝ (Fin (3 + 1))) = c.normal 0 := by
    rintro _ rfl
    exact hVn 0
  have hV1 := hV 0
  rw [h0] at hV1 ⊢
  exact exists_isEndFrame_of_embedding c (c.contMDiff.comp ContMDiff.inl)
    (c.isClosedEmbedding.injective.comp Sum.inl_injective)
    (fun y => c.range_incl.le (mem_range_self _)) (fun y => hd y ▸ c.injective_mfderiv _)
    (fun y hy => by
      have h1 := c.preimage_incl.le (show Sum.inl y ∈ c.incl ⁻¹' c.surface from hy)
      simpa using h1) h0 hV1
    ((hV0 _ h0.symm).trans (c.normal_zero.trans (congrArg (· X₁.normal) (hd X₁.basepoint)).symm))
    hψ hp hψ0 hψL hψn hr hψr

/-- **Coordinates near the disc at the outgoing end**, straight at the end of the arc. -/
theorem exists_isEndFrame_top
    (hV : ∀ t, ∀ᶠ y in 𝓝 (c.arc t), ContMDiffAt (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ (3 + 1)) c.W)) y)
    (hVn : ∀ t, V (c.arc t) = c.normal t)
    {ψ : OpenPartialHomeomorph X₀.Y (EuclideanSpace ℝ (Fin 3))}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X₀.Y) (hp : X₀.basepoint ∈ ψ.source)
    (hψ0 : ψ X₀.basepoint = 0) (hψL : ∀ y ∈ ψ.source, y ∈ X₀.link ↔ ψ y 1 = 0 ∧ ψ y 2 = 0)
    (hψn : mfderiv (𝓡 3) (𝓡 3) ψ X₀.basepoint X₀.normal = EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    {r : ℝ} (hr : 0 ≤ r) (hψr : ∀ z : ℂ, ‖z‖ ≤ r → !₂[0, z.re, z.im] ∈ ψ.target) :
    ∃ f, IsEndFrame c (fun z => c.incl (.inr (ψ.symm !₂[0, z.re, z.im]))) r f ∧
      IsFrameAt c.surface (range c.arc) V f (c.arc 1) := by
  have h0 : c.arc 1 = c.incl (.inr X₀.basepoint) := c.arc.target
  have hd (y : X₀.Y) : mfderiv (𝓡 3) (𝓡∂ (3 + 1)) (c.incl ∘ Sum.inr) y =
      mfderiv (𝓡 3) (𝓡∂ (3 + 1)) c.incl (.inr y) := Manifold.mfderiv_comp_inr c.incl y
  have hV0 : ∀ x, x = c.arc 1 → (V x : EuclideanSpace ℝ (Fin (3 + 1))) = c.normal 1 := by
    rintro _ rfl
    exact hVn 1
  have hV1 := hV 1
  rw [h0] at hV1 ⊢
  exact exists_isEndFrame_of_embedding c (c.contMDiff.comp ContMDiff.inr)
    (c.isClosedEmbedding.injective.comp Sum.inr_injective)
    (fun y => c.range_incl.le (mem_range_self _)) (fun y => hd y ▸ c.injective_mfderiv _)
    (fun y hy => by
      have h1 := c.preimage_incl.le (show Sum.inr y ∈ c.incl ⁻¹' c.surface from hy)
      simpa using h1) h0 hV1
    ((hV0 _ h0.symm).trans (c.normal_one.trans (congrArg (· X₀.normal) (hd X₀.basepoint)).symm))
    hψ hp hψ0 hψL hψn hr hψr

end AdditionalLemmas
