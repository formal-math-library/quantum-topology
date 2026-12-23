import Canon.Lemmas.AdditionalLemmas.InstantonFloer.FramedTube
import Canon.Lemmas.AdditionalLemmas.InstantonFloer.NaturalTubes
import Canon.Lemmas.AdditionalLemmas.InstantonFloer.NormalVector

/-!
# The tube along the arc of a cobordism of based links

## Main result

* `AdditionalLemmas.exists_isArcTube_of_isArcFrame`: coordinates near the arc and two discs at its ends
  give a tube along the arc that ends in the two discs.
-/

open Set Topology Filter InstantonFloer SingularInstanton AdditionalLemmas.ArcTube
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

variable {X₁ X₀ : BasedLink} {c : BasedLinkCobordism X₁ X₀} {δ₁ : ℂ → X₁.Y} {δ₀ : ℂ → X₀.Y}
  {f : c.W → EuclideanSpace ℝ (Fin (3 + 1))}

/-- **A tube along the arc.**  In the coordinates of an arc frame there is a tube along the arc
which ends in the two given discs, in every neighbourhood of the arc and the boundary. -/
theorem exists_isArcTube_of_isArcFrame {m₁ m₀ : ℝ} (hm₁ : 0 < m₁) (hm₀ : 0 < m₀)
    (hδ₁ : ContinuousOn δ₁ (Metric.closedBall 0 m₁⁻¹))
    (hδ₀ : ContinuousOn δ₀ (Metric.closedBall 0 m₀⁻¹)) (hf : IsArcFrame c δ₁ δ₀ m₁⁻¹ m₀⁻¹ f)
    {U : Set c.W} (hU : IsOpen U) (hcU : range c.arc ∪ range c.incl ⊆ U) :
    ∃ D, range D ⊆ U ∧ IsArcTube c (fun z => δ₁ (radialSqueeze m₁ z))
      (fun z => δ₀ (radialSqueeze m₀ z)) D := by
  have hr₁ : 0 ≤ m₁⁻¹ := (inv_pos.2 hm₁).le
  have hr₀ : 0 ≤ m₀⁻¹ := (inv_pos.2 hm₀).le
  have hUK : U ∈ 𝓝ˢ (arcSkeleton c δ₁ δ₀ m₁⁻¹ m₀⁻¹) := by
    refine hU.mem_nhdsSet.2 ?_
    rintro _ (h | ⟨z, -, rfl⟩ | ⟨z, -, rfl⟩)
    exacts [hcU (.inl h), hcU (.inr (mem_range_self _)), hcU (.inr (mem_range_self _))]
  obtain ⟨L, hL, D, O, hOU, hKO, h⟩ := hf.exists_tube hm₁ hm₀ hδ₁ hδ₀ hUK
  have hμ : ContDiff ℝ ∞ (width m₁ m₀ L) := by
    unfold width
    fun_prop
  have h0 := h.apply_zero hf hKO
  have hw1 : width m₁ m₀ L (-1) = m₁ := by simp [width]
  have hw0 : width m₁ m₀ L 1 = m₀ := by simp [width]
  have hn1 (z : ℂ) : ‖radialSqueeze m₁ z‖ ≤ m₁⁻¹ := (norm_radialSqueeze_lt hm₁ z).le
  have hn0 (z : ℂ) : ‖radialSqueeze m₀ z‖ ≤ m₀⁻¹ := (norm_radialSqueeze_lt hm₀ z).le
  refine ⟨D, range_subset_iff.2 fun p => hOU (h.mem p),
    { isEmbedding := h.isEmbedding hf hμ.continuous fun v hv => width_pos hm₁ hm₀ hL hv
      apply_zero := h0
      preimage_surface := fun t => ?_
      mfderiv_one := fun t => ?_
      isNormalVector := fun t z hz => ?_
      apply_bottom := fun z _ => ?_
      apply_top := ?_
      notMem_range_incl := fun t ht0 ht1 z _ hz => ?_
      isStraightTube := h.isStraightTube hf hr₁ hr₀ hμ }⟩
  · ext z
    have h1 : D (t, z) ∈ c.surface ↔ (radialSqueeze (width m₁ m₀ L (f (c.arc t) 0)) z).re = 0 ∧
        (radialSqueeze (width m₁ m₀ L (f (c.arc t) 0)) z).im = 0 := by
      rw [h.mem_surface_iff _ (h.mem _), h.apply]
      rfl
    rw [mem_preimage, h1, mem_singleton_iff]
    refine ⟨fun h2 => radialSqueeze_injective _ ((Complex.ext h2.1 h2.2).trans
      (radialSqueeze_zero _).symm), ?_⟩
    rintro rfl
    simp [radialSqueeze_zero]
  · have key (x : c.W) (hx : x = c.arc t) (u : EuclideanSpace ℝ (Fin (3 + 1)))
        (hu : (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f x u : EuclideanSpace ℝ (Fin (3 + 1))) =
          !₂[0, 0, (1 : ℂ).re, (1 : ℂ).im]) : u = c.normal t := by
      subst hx
      have h1 : (!₂[0, 0, (1 : ℂ).re, (1 : ℂ).im] : EuclideanSpace ℝ (Fin (3 + 1))) =
          EuclideanSpace.single 2 1 := by
        ext i
        fin_cases i <;> simp
      exact hf.injective_mfderiv _ (arc_mem_arcSkeleton t)
        ((hu.trans h1).trans (hf.mfderiv_normal t).symm)
    exact key _ (h0 t) _ (h.mfderiv_disc t 1)
  · let π : EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ × ℝ :=
      (EuclideanSpace.proj 2).prod (EuclideanSpace.proj 3)
    have hx := hKO (arc_mem_arcSkeleton t)
    have h1 : HasMFDerivAt (𝓡∂ (3 + 1)) 𝓘(ℝ, ℝ × ℝ) (π ∘ f) (c.arc t)
        (π.comp (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f (c.arc t))) :=
      π.hasMFDerivAt.comp _ ((h.contMDiffAt _ hx).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 (y : c.W) (hy : y ∈ O) (hyS : y ∈ c.surface) : (π ∘ f) y = 0 :=
      have h3 := (h.mem_surface_iff y hy).1 hyS
      Prod.ext h3.1 h3.2
    refine isNormalVector_of_mfderiv_ne_zero h1.mdifferentiableAt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h.isOpen.mem_nhds hx)]
        with y hyS hy
      rw [h2 y hy hyS, h2 _ hx (c.range_arc (mem_range_self t))]
    · rw [h1.mfderiv]
      have key (x : c.W) (hx : x = c.arc t) (u : EuclideanSpace ℝ (Fin (3 + 1)))
          (hu : (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f x u : EuclideanSpace ℝ (Fin (3 + 1))) =
            !₂[0, 0, z.re, z.im]) :
          π.comp (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f (c.arc t)) u = (z.re, z.im) := by
        subst hx
        exact congrArg π hu
      intro h3
      have h4 := (key _ (h0 t) _ (h.mfderiv_disc t z)).symm.trans h3
      exact hz (Complex.ext (congrArg Prod.fst h4) (congrArg Prod.snd h4))
  · refine h.injOn (h.mem _) (hKO (.inr (.inl ⟨_, by simpa using hn1 z, rfl⟩))) ?_
    rw [h.apply, hf.bottom _ (hn1 z), hf.apply_source hr₁, hw1]
  · rcases hf.top with h1 | h1
    · refine .inl fun z _ => ?_
      refine h.injOn (h.mem _) (hKO (.inr (.inr ⟨_, by simpa using hn0 z, rfl⟩))) ?_
      rw [h.apply, h1 _ (hn0 z), hf.apply_target hr₀, hw0]
    · refine .inr fun z _ => ?_
      refine h.injOn (h.mem _) (hKO (.inr (.inr ⟨_, by simpa using hn0 _, rfl⟩))) ?_
      rw [h.apply, h1 _ (hn0 _), hf.apply_target hr₀, hw0]
      simp [radialSqueeze]
  · have h1 := h.mem_range_incl_iff _ (hKO (arc_mem_arcSkeleton t))
    have h2 := (h.mem_range_incl_iff _ (h.mem (t, z))).2.2 hz
    rw [h.apply] at h2
    exact c.arc_not_mem_range_incl t ht0 ht1 (h1.2.1 h2)

end AdditionalLemmas
