/-
Regularity of discs up to the boundary and at the ends, carried by diffeomorphisms.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Regularity
import Canon.Lemmas.FloerAnalysis.REG.DecayTransfer
import Canon.Lemmas.HeegaardFloer.ModuliTransport

/-!
# Regularity of discs under a diffeomorphism

Smoothness up to the boundary away from `±i` and exponential convergence at the ends do not
depend on the coordinates: a smooth map of manifolds carries discs with these properties to discs
with these properties.  So, where a diffeomorphism carries a path of structures to a path of
nearly symmetric structures, the discs of the first path have the regularity that those of the
second have.

## Main results

* `FloerAnalysis.IsSmoothUpToBoundary.comp`, `FloerAnalysis.HasExponentialEnds.comp`: the two
  properties pass through smooth maps.
* `FloerAnalysis.isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath`: the regularity of the
  discs of a path of analytic data.
* `FloerAnalysis.isSmoothUpToBoundary_and_hasExponentialEnds_of_intertwines`: the regularity of
  the discs of an intertwined path.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace F X'] [IsManifold 𝓘(ℝ, F) ∞ X']

/-- The composite with a disc, read on the strip, is the composite with its strip form. -/
theorem stripForm_comp (Φ : C(X, X')) (u : C(Metric.closedBall (0 : ℂ) 1, X)) :
    stripForm (Φ.comp u) = Φ ∘ stripForm u :=
  funext fun _ => MaslovTransport.diskExtension_comp Φ u _

/-- A smooth map keeps smoothness up to the boundary. -/
theorem IsSmoothUpToBoundary.comp {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    (h : IsSmoothUpToBoundary 𝓘(ℝ, E) u) {Φ : C(X, X')}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ) : IsSmoothUpToBoundary 𝓘(ℝ, F) (Φ.comp u) :=
  (hΦ.comp_contMDiffOn h).congr fun z _ => MaslovTransport.diskExtension_comp Φ u z

/-- A smooth map keeps exponential convergence with all derivatives. -/
theorem ConvergesExponentially.comp [FiniteDimensional ℝ E] {f : ℝ × ℝ → X} {x : X}
    (h : ConvergesExponentially 𝓘(ℝ, E) f x) {Φ : X → X'}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ) :
    ConvergesExponentially 𝓘(ℝ, F) (Φ ∘ f) (Φ x) := by
  obtain ⟨δ, hδ, R, hmap, hsm, hdec⟩ := h
  set φ := extChartAt 𝓘(ℝ, E) x with hφ
  set ψ := extChartAt 𝓘(ℝ, F) (Φ x) with hψ
  set W : Set E := φ.target ∩ φ.symm ⁻¹' (Φ ⁻¹' ψ.source) with hW
  have hWo : IsOpen W := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) (hΦ.continuous.isOpen_preimage _ (isOpen_extChartAt_source _))
  have hWs : ContDiffOn ℝ ∞ (ψ ∘ Φ ∘ φ.symm) W := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine contMDiffOn_extChartAt.comp
      ((hΦ.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).mono inter_subset_left) fun z hz => ?_
    show Φ (φ.symm z) ∈ (chartAt F (Φ x)).source
    rw [← extChartAt_source 𝓘(ℝ, F)]
    exact hz.2
  set U : Set E := (fun e => e + φ x) ⁻¹' W with hU
  have hUo : IsOpen U := hWo.preimage (continuous_id.add continuous_const)
  have h0 : (0 : E) ∈ U := by
    show (0 : E) + φ x ∈ W
    rw [zero_add]
    refine ⟨mem_extChartAt_target x, ?_⟩
    show Φ (φ.symm (φ x)) ∈ ψ.source
    rw [φ.left_inv (mem_extChartAt_source x)]
    exact mem_extChartAt_source _
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds h0)
  set G : E → F := fun e => (ψ ∘ Φ ∘ φ.symm) (e + φ x) with hG
  have hGs : ContDiffOn ℝ ∞ G U :=
    hWs.comp ((contDiff_id.add contDiff_const).contDiffOn) fun e he => he
  set g : ℝ × ℝ → E := fun p => φ (f p) - φ x with hg
  have hgs : ContDiffOn ℝ ∞ g (halfStrip R) := hsm.sub contDiffOn_const
  obtain ⟨C, hC⟩ := hdec 0
  have hev : ∀ᶠ t in atTop, C * Real.exp (-δ * t) < r := by
    refine Tendsto.eventually_lt_const hr ?_
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (show -δ < 0 by linarith))).const_mul C)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 hev
  set R' := max (max R R₁) 0 with hR'
  have hsub : halfStrip R' ⊆ halfStrip R :=
    prod_mono Subset.rfl (Ici_subset_Ici.2 ((le_max_left _ _).trans (le_max_left _ _)))
  have hball : MapsTo g (halfStrip R') (Metric.closedBall 0 r) := fun p hp => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hC p (hsub hp)
    rw [norm_iteratedFDerivWithin_zero] at h1
    exact h1.trans (hR₁ p.2 (((le_max_right R R₁).trans (le_max_left _ _)).trans hp.2)).le
  have hR'R : R ≤ R' := (le_max_left _ _).trans (le_max_left _ _)
  have hfact : ∀ p ∈ halfStrip R', ψ (Φ (f p)) = G (g p) := fun p hp => by
    show _ = ψ (Φ (φ.symm (φ (f p) - φ x + φ x)))
    rw [sub_add_cancel, φ.left_inv (hmap (hsub hp))]
  have hG0 : G 0 = ψ (Φ x) := by
    show ψ (Φ (φ.symm (0 + φ x))) = _
    rw [zero_add, φ.left_inv (mem_extChartAt_source x)]
  refine ⟨δ, hδ, R', fun p hp => ?_, ?_, fun n => ?_⟩
  · have h1 := (hrU (hball hp)).2
    change Φ (φ.symm (φ (f p) - φ x + φ x)) ∈ ψ.source at h1
    rwa [sub_add_cancel, φ.left_inv (hmap (hsub hp))] at h1
  · exact (hGs.comp (hgs.mono hsub) fun p hp => hrU (hball hp)).congr hfact
  · obtain ⟨D, hD⟩ := exists_comp_exp_decay (n := n) hUo hrU hGs (le_max_right _ _) hδ.le
      (hgs.mono hsub) hball (exists_exp_decay_mono hR'R hgs hdec)
    refine ⟨D, fun p hp => ?_⟩
    rw [iteratedFDerivWithin_congr (f₁ := fun q => ψ ((Φ ∘ f) q) - ψ (Φ x))
      (f := fun q => G (g q) - G 0)
      (fun q hq => show ψ (Φ (f q)) - ψ (Φ x) = G (g q) - G 0 by rw [hfact q hq, hG0]) hp n]
    exact hD p hp

/-- A smooth map keeps exponential convergence at the two ends. -/
theorem HasExponentialEnds.comp [FiniteDimensional ℝ E] {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    {x y : X} (h : HasExponentialEnds 𝓘(ℝ, E) u x y) {Φ : C(X, X')}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ) :
    HasExponentialEnds 𝓘(ℝ, F) (Φ.comp u) (Φ x) (Φ y) := by
  refine ⟨?_, ?_⟩
  · have h1 := h.1.comp hΦ
    simpa only [stripForm_comp, Function.comp_def] using h1
  · rw [stripForm_comp]
    exact h.2.comp hΦ

/-- The discs of an almost complex path of a diagram that is nearly symmetric for analytic data
are smooth up to the boundary and converge exponentially at the ends. -/
theorem isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath {D : PointedDiagram}
    (A : AnalyticData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) {x y : D.Generator}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
    (hol : IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) J u) :
    IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
      HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1 := by
  have h : Continuation.IsPathJoining (fun _ : ℝ => J) J J 0 :=
    { isPath := fun _ => hJ.1
      eq_bot := fun _ _ => rfl
      eq_top := fun _ _ => rfl
      contDiffOn := fun x₀ => (HeegaardFloer.PathCoefficients.contDiffOn_coefficients hJ.1.2
        x₀).comp contDiffOn_snd fun _ ha => ha.2 }
  exact Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A h (fun _ => hJ)
    (φ := Quot.mk _ ⟨u, hw⟩) ⟨h.isAlmostComplexFamily, hw, rfl, hol.1, hol.2⟩

/-- **Regularity through a diffeomorphism.**  Let `Φ` carry `J` to a nearly symmetric path of
analytic data of `D'` and two sets into the tori of `D'`.  Then the `J`-holomorphic discs for the
two sets are smooth up to the boundary and converge exponentially at their ends. -/
theorem isSmoothUpToBoundary_and_hasExponentialEnds_of_intertwines {D' : PointedDiagram}
    (A' : AnalyticData D')
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin D'.d → ℂ) Y]
    [IsManifold 𝓘(ℝ, Fin D'.d → ℂ) ∞ Y]
    {Φ : Y ≃ₘ^∞⟮𝓘(ℝ, Fin D'.d → ℂ), 𝓘(ℝ, Fin D'.d → ℂ)⟯ SymmetricProductSpace D'.Surface D'.d}
    {J : EndomorphismPath 𝓘(ℝ, Fin D'.d → ℂ) Y}
    {J' : EndomorphismPath 𝓘(ℝ, Fin D'.d → ℂ) (SymmetricProductSpace D'.Surface D'.d)}
    (hint : ModuliTransport.Intertwines Φ J J') (hJ' : A'.IsPath J') {Tα Tβ : Set Y}
    (hα : MapsTo Φ Tα (torus (range ∘ D'.lower))) (hβ : MapsTo Φ Tβ (torus (range ∘ D'.upper)))
    {x y : Y} (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) {u : C(Metric.closedBall (0 : ℂ) 1, Y)}
    (hw : IsWhitneyDisk Tα Tβ x y u) (hol : IsHolomorphicDisk 𝓘(ℝ, Fin D'.d → ℂ) J u) :
    IsSmoothUpToBoundary 𝓘(ℝ, Fin D'.d → ℂ) u ∧
      HasExponentialEnds 𝓘(ℝ, Fin D'.d → ℂ) u x y := by
  obtain ⟨hs, he⟩ := isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A' hJ'
    (x := ⟨Φ x, hα hx.1, hβ hx.2⟩) (y := ⟨Φ y, hα hy.1, hβ hy.2⟩)
    (u := (Φ.toHomeomorph : C(Y, SymmetricProductSpace D'.Surface D'.d)).comp u)
    ⟨fun z hz => congrArg Φ (hw.1 z hz), fun z hz => congrArg Φ (hw.2.1 z hz),
      fun z hz h => hα (hw.2.2.1 z hz h), fun z hz h => hβ (hw.2.2.2 z hz h)⟩
    (ModuliTransport.isHolomorphicDisk_comp hint hol)
  set g : C(SymmetricProductSpace D'.Surface D'.d, Y) := ⟨Φ.symm, Φ.symm.continuous⟩ with hg
  have hu : g.comp ((Φ.toHomeomorph : C(Y, SymmetricProductSpace D'.Surface D'.d)).comp u) = u :=
    ContinuousMap.ext fun z => Φ.symm_apply_apply (u z)
  have hs' := hs.comp (Φ := g) Φ.symm.contMDiff
  have he' := he.comp (Φ := g) Φ.symm.contMDiff
  rw [hu] at hs' he'
  refine ⟨hs', ?_⟩
  simpa [hg] using he'

end FloerAnalysis
