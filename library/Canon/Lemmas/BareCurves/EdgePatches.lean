/-
The patches of a holomorphic surface at its boundary.
-/
import Canon.Lemmas.BareCurves.PatchImage

/-!
# Patches at the boundary

The charts of a holomorphic surface are holomorphic patches at the points of its boundary.

## Main results

* `BareCurves.exists_isPatch_of_mem_boundary`: the patches.
* `BareCurves.IsCurveOn.mono`: open parts of surfaces that are holomorphic in patches.
-/

open EuclideanHalfSpace Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {J : EndoField E X}

/-- Open parts of surfaces that are holomorphic in patches. -/
theorem IsCurveOn.mono {L : Set X} {w : S → X} {O O' : Set S} (h : IsCurveOn J L w O)
    (hO' : IsOpen O') (hs : O' ⊆ O) : IsCurveOn J L w O' := by
  refine ⟨h.contMDiffOn.mono hs, fun x hx => h.hasComplexPlaneAt x (hs hx),
    fun x hx => h.mem x (hs hx), fun x hx hxb => ?_⟩
  obtain ⟨δ, κ, h1, rfl, -, h3, h4⟩ := h.exists_isPatch x (hs hx) hxb
  have h0 : (0 : ℂ) ∈ halfBall 0 δ := ⟨le_rfl, by simpa using h1.pos⟩
  obtain ⟨δ', hδ', h5⟩ := Metric.mem_nhdsWithin_iff.1
    ((h3.continuousOn 0 h0).preimage_mem_nhdsWithin (hO'.mem_nhds hx))
  have h6 : 0 < min δ' δ := lt_min hδ' h1.pos
  have h7 : halfBall 0 (min δ' δ) = halfBall 0 δ ∩ ball 0 (min δ' δ) := by
    ext ζ
    rw [mem_inter_iff, mem_ball_iff_norm]
    exact ⟨fun h => ⟨⟨h.1, h.2.trans_le (min_le_right _ _)⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  refine ⟨min δ' δ, κ, h1.mono h6 (min_le_right _ _), rfl, fun ζ hζ => ?_,
    h3.mono (h7 ▸ inter_subset_left), ?_⟩
  · rw [h7] at hζ
    exact h5 ⟨ball_subset_ball (min_le_left _ _) hζ.2, hζ.1⟩
  · rwa [h7, mfderivWithin_inter (ball_mem_nhds 0 h6)]

variable [BorderedRiemannSurface S]

/-- **Holomorphic surfaces have patches** at the points of their boundary: the charts. -/
theorem exists_isPatch_of_mem_boundary {f : S → X} {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) {N : Set S}
    (hN : N ∈ 𝓝 p) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f)
    (hi : ∀ q ∈ N, Function.Injective (curveDeriv (E := E) f q))
    (hJ : ∀ q ∈ N, ∀ v, curveDeriv (E := E) f q (turn v) =
      structureAt J (f q) (curveDeriv f q v)) :
    ∃ δ ψ, IsPatch J f ((𝓡∂ 2).boundary S) 0 δ ψ ∧ ψ 0 = p ∧ MapsTo ψ (halfBall 0 δ) N ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ ψ (halfBall 0 δ) ∧
      Function.Injective (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) ψ (halfBall 0 δ) 0) := by
  set c := chartAt (EuclideanHalfSpace 2) p
  have hc : c ∈ atlas (EuclideanHalfSpace 2) S := chart_mem_atlas _ p
  obtain ⟨⟨x₀, y₀⟩, hz, hzp⟩ := exists_edgePoint_eq (mem_chart_source (EuclideanHalfSpace 2) p)
  obtain rfl : x₀ = 0 := by
    have h1 := (edgePoint_mem_interior_iff hc hz).not
    rw [hzp, ← (𝓡∂ 2).compl_boundary, notMem_compl_iff] at h1
    exact le_antisymm (not_lt.1 (h1.1 hp)) hz.1
  let q (ζ : ℂ) : ℝ × ℝ := (ζ.im, y₀ - ζ.re)
  let ψ (ζ : ℂ) : S := edgePoint c (q ζ)
  have hq : Continuous q := by fun_prop
  have hq0 : q 0 = (0, y₀) := by simp [q]
  obtain ⟨δ, hδ, h⟩ : ∃ δ > 0, ∀ ζ ∈ ball (0 : ℂ) δ,
      ofComplex ⟨-(q ζ).2, (q ζ).1⟩ ∈ c.target ∧ ψ ζ ∈ N := by
    refine eventually_nhds_iff_ball.1 (Eventually.and ?_ ?_)
    · refine (continuous_edge.comp hq).continuousAt.eventually (c.open_target.mem_nhds ?_)
      rw [Function.comp_apply, hq0]
      exact hz.2
    · refine (ContinuousAt.comp (f := q) (g := edgePoint c) ?_ hq.continuousAt).eventually ?_
      · exact hq0 ▸ continuousAt_edgePoint hz
      · rwa [Function.comp_apply, hq0, hzp]
  have hb {ζ : ℂ} (hζ : ζ ∈ halfBall 0 δ) : q ζ ∈ edgeDomain c ∧ ψ ζ ∈ N :=
    ⟨⟨hζ.1, (h ζ (mem_ball_iff_norm.2 hζ.2)).1⟩, (h ζ (mem_ball_iff_norm.2 hζ.2)).2⟩
  have hcm : c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S := IsManifold.subset_maximalAtlas hc
  have hqs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ q :=
    (Complex.imCLM.contDiff.prodMk (contDiff_const.sub Complex.reCLM.contDiff)).contMDiff
  have hψ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ ψ (halfBall 0 δ) :=
    (contMDiffOn_edgePoint hcm).comp hqs.contMDiffOn fun ζ hζ => (hb hζ).1
  -- the inverse
  let g (x : S) : ℂ := toComplex (c x) + y₀
  have hg {ζ : ℂ} (hζ : ζ ∈ halfBall 0 δ) : g (ψ ζ) = ζ := by
    simp only [g, ψ, toComplex_edgePoint (hb hζ).1, q]
    apply Complex.ext <;> simp
  have hgc : ContinuousOn g c.source :=
    (continuous_toComplex.comp_continuousOn c.continuousOn).add continuousOn_const
  have ho : IsOpenEmbedding fun ζ : halfBall 0 δ => ψ ζ := by
    refine .of_continuous_injective_isOpenMap (continuousOn_iff_continuous_domRestrict.1
      hψ.continuousOn) (fun ζ ζ' h => Subtype.ext ?_) fun V hV => ?_
    · rw [← hg ζ.2, ← hg ζ'.2]
      exact congrArg g h
    · obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
      convert! hgc.isOpen_inter_preimage c.open_source (hW.inter (isOpen_ball (x := 0) (ε := δ)))
      ext x
      constructor
      · rintro ⟨ζ, hζ, rfl⟩
        refine ⟨edgePoint_mem_source (hb ζ.2).1, ?_⟩
        rw [mem_preimage, hg ζ.2]
        exact ⟨hζ, mem_ball_iff_norm.2 ζ.2.2⟩
      · rintro ⟨hx, hx'⟩
        have h1 : 0 ≤ (g x).im := by simpa [g, toComplex] using (c x).2
        refine ⟨⟨g x, h1, mem_ball_iff_norm.1 hx'.2⟩, hx'.1, ?_⟩
        have h2 : (⟨-(y₀ - (g x).re), (g x).im⟩ : ℂ) = toComplex (c x) := by
          apply Complex.ext <;> simp [g]
        simp only [ψ, q, edgePoint, h2, ofComplex_toComplex, c.left_inv hx]
  -- the derivative is complex linear
  have hd (ζ : ℂ) (hζ : ζ ∈ halfBall 0 δ) (h0 : 0 < ζ.im) : ∃ a : ℂ, a ≠ 0 ∧ ∀ v : ℂ,
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) ψ ζ v = planeEquiv.symm (a * v) := by
    obtain ⟨x, y, hxy, h1⟩ := exists_mfderiv_edgePoint hc (hb hζ).1 h0
    have h2 := ((contMDiffOn_edgePoint hcm).contMDiffAt
      (edgeDomain_mem_nhds (hb hζ).1 h0)).mdifferentiableAt (by simp)
    have h3 := mfderiv_comp ζ h2 (hqs.mdifferentiable (by simp) ζ)
    have h4 : HasFDerivAt q (Complex.imCLM.prod (-Complex.reCLM)) ζ :=
      Complex.imCLM.hasFDerivAt.prodMk (Complex.reCLM.hasFDerivAt.const_sub y₀)
    refine ⟨⟨x, y⟩, fun h => hxy ?_, fun v => ?_⟩
    · rw [show x = 0 from congrArg Complex.re h, show y = 0 from congrArg Complex.im h]
      simp
    · have h5 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) q ζ v = ((v.im, -v.re) : ℝ × ℝ) := by
        rw [h4.hasMFDerivAt.mfderiv]
        rfl
      refine (DFunLike.congr_fun h3 v).trans (((congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (edgePoint c)
        (q ζ)) h5).trans (h1 (v.im, -v.re))).trans (planeEquiv.injective ?_))
      rw [planeEquiv.apply_symm_apply, edgeVector_apply, planeEquiv_apply]
      apply Complex.ext <;> simp
      ring
  have hc' {ζ : ℂ} (hζ : ζ ∈ halfBall 0 δ) (h0 : 0 < ζ.im) (v : ℂ) :
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => f (ψ ζ)) ζ v =
        curveDeriv (E := E) f (ψ ζ) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) ψ ζ v) :=
    DFunLike.congr_fun (mfderiv_comp (I' := 𝓡∂ 2) ζ (hf.mdifferentiableAt (by simp))
      ((hψ.contMDiffAt (halfBall_mem_nhds hζ h0)).mdifferentiableAt (by simp))) v
  have h0 : (0 : ℂ) ∈ halfBall 0 δ := ⟨le_rfl, by simpa using hδ⟩
  refine ⟨δ, ψ, ⟨hδ, le_rfl, ho, fun ζ hζ => ?_, hf.comp_contMDiffOn hψ, fun ζ hζ h0 => ?_,
    fun ζ hζ h0 => ?_⟩, (congrArg (edgePoint c) hq0).trans hzp, fun ζ hζ => (hb hζ).2, hψ, ?_⟩
  · rw [← (𝓡∂ 2).compl_interior, mem_compl_iff, edgePoint_mem_interior_iff hc (hb hζ).1, not_lt]
    exact ⟨fun h => le_antisymm h hζ.1, fun h => h.le⟩
  · obtain ⟨a, ha, h1⟩ := hd ζ hζ h0
    intro v v' h
    have h2 := hi _ (hb hζ).2 ((hc' hζ h0 v).symm.trans (Eq.trans h (hc' hζ h0 v')))
    have h3 := planeEquiv.symm.injective ((h1 v).symm.trans (h2.trans (h1 v')))
    exact mul_left_cancel₀ (M₀ := ℂ) ha h3
  · obtain ⟨a, ha, h1⟩ := hd ζ hζ h0
    have h2 : planeEquiv.symm (a * Complex.I) = turn (planeEquiv.symm (a * 1)) := by
      apply planeEquiv.injective
      rw [planeEquiv_turn, planeEquiv.apply_symm_apply, planeEquiv.apply_symm_apply]
      ring
    refine (hc' hζ h0 _).trans ((congrArg (curveDeriv (E := E) f (ψ ζ)) ((h1 _).trans h2)).trans
      ((hJ _ (hb hζ).2 _).trans (congrArg (structureAt J (f (ψ ζ))) ?_)))
    exact ((hc' hζ h0 _).trans (congrArg (curveDeriv (E := E) f (ψ ζ)) (h1 _))).symm
  · have h1 : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ g c.source :=
      ((planeEquiv.contDiff.contMDiff.comp (𝓡∂ 2).contMDiff).comp_contMDiffOn
        contMDiffOn_chart).add contMDiffOn_const
    have h2 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) g (ψ 0) :=
      (h1.contMDiffAt (c.open_source.mem_nhds (edgePoint_mem_source (hb h0).1))).mdifferentiableAt
        (by simp)
    have h3 := (uniqueDiffOn_halfBall 0 δ 0 h0).uniqueMDiffWithinAt
    have h4 := mfderiv_comp_mfderivWithin 0 h2 ((hψ 0 h0).mdifferentiableWithinAt (by simp)) h3
    have h5 := (mfderivWithin_congr (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (f₁ := g ∘ ψ) (f := id)
      (fun ζ hζ => hg hζ) (hg h0)).trans (mfderivWithin_id h3)
    intro v v' h
    have h6 (v : ℂ) : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g (ψ 0)
        (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) ψ (halfBall 0 δ) 0 v) = v :=
      (DFunLike.congr_fun h4 v).symm.trans (DFunLike.congr_fun h5 v)
    exact (h6 v).symm.trans ((congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g (ψ 0)) h).trans (h6 v'))

end BareCurves
