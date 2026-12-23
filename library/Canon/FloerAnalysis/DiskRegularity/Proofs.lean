/-
Proof that holomorphic disks are smooth up to the boundary and decay exponentially.
-/
import Canon.FloerAnalysis.DiskRegularity.Statements
import Canon.Lemmas.FloerAnalysis.REG.DiscAssembly
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram

/-!
# Regularity and decay of holomorphic disks

At a point of an edge of the strip a chart straightens the torus of that edge, and the edge
regularity theorem gives smoothness; at the two ends a chart straightens both tori and has a
constant form that tames the path, and the action inequality gives exponential decay.
-/

open Complex Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- For every path of nearly symmetric almost complex structures, every holomorphic disk between
two generators is smooth up to the boundary away from `±i` and converges exponentially with all
derivatives at the ends of the strip.

Route: the source (Ozsváth–Szabó p. 20) only asserts this. The charts are
`TorusChart.exists_straightening_lower`,
`TorusChart.exists_straightening_upper` and `TorusChart.exists_straightening_generator`; smoothness
at an edge is `StripChart.contMDiffWithinAt_edge`
(maximum principle, difference quotients and prolongation in place of elliptic L^p theory, a
departure from Floer's method); decay is `StripChart.convergesExponentially_end` (action
inequality at the end in place of the spectral gap of the asymptotic operator). -/
theorem holomorphicDisk_isSmooth_and_decays_proved (D : PointedDiagram) (A : AnalyticData D) :
    letI := SymmetricProductSpace.holomorphicStructure D.Surface D.d
    ∀ (J : ℝ → ∀ z : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) z),
      A.IsPath J → ∀ (x y : D.Generator)
        (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus (Set.range ∘ D.lower))
          (HeegaardFloer.torus (Set.range ∘ D.upper)) x.1 y.1)
        (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
        u ∈ HeegaardFloer.moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J
          (HeegaardFloer.torus (Set.range ∘ D.lower)) (HeegaardFloer.torus (Set.range ∘ D.upper))
          x.1 y.1 φ →
        IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
          HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1 := by
  intro J hJ x y φ u hu
  obtain ⟨hpath, hw, -, hol⟩ := hu
  refine ⟨StripDisc.isSmoothUpToBoundary_of_stripForm
    (StripChart.contMDiffOn_closedStrip hol ?_), ?_⟩
  · rintro c (rfl | rfl) t
    · have hmem := StripDisc.stripForm_mem_of_zero hw t
      obtain ⟨G, hG⟩ := TorusChart.exists_straightening_upper A.toNearlySymmetricData hJ hmem
      exact StripChart.contMDiffWithinAt_edge hpath hol hG (c := 0) (ε := 1) (Or.inl ⟨rfl, rfl⟩)
        (StripDisc.stripForm_mem_of_zero hw)
        ⟨mem_extChartAt_source _, by rw [mem_preimage, ← hG.apply_zero]; exact G.map_source hG.mem⟩
    · have hmem := StripDisc.stripForm_mem_of_one hw t
      obtain ⟨G, hG⟩ := TorusChart.exists_straightening_lower A.toNearlySymmetricData hJ hmem
      exact StripChart.contMDiffWithinAt_edge hpath hol hG (c := 1) (ε := -1) (Or.inr ⟨rfl, rfl⟩)
        (StripDisc.stripForm_mem_of_one hw)
        ⟨mem_extChartAt_source _, by rw [mem_preimage, ← hG.apply_zero]; exact G.map_source hG.mem⟩
  · have hend : ∀ (z : D.Generator) (τ : ℝ), τ * τ = 1 →
        (∀ U ∈ 𝓝 z.1, ∃ R, MapsTo (fun p => stripForm u (p.1, τ * p.2)) (halfStrip R) U) →
        ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ) (fun p => stripForm u (p.1, τ * p.2)) z.1 := by
      intro z τ hτ hlim
      obtain ⟨G, form, κ, hGa, hGb, hself, hfa, hfb, hκ, htame⟩ :=
        TorusChart.exists_straightening_generator A.toNearlySymmetricData hJ z
      refine StripChart.convergesExponentially_end hpath hol hGb hGa ?_ (fun v w => ?_) hfb hfa hκ
        htame hτ (StripDisc.stripForm_mem_of_zero hw) (StripDisc.stripForm_mem_of_one hw) hlim
      · rw [Submodule.disjoint_def]
        intro v hre him
        funext k
        exact Complex.ext (TorusChart.coordRe_eq_zero_iff.1 hre k)
          (TorusChart.coordIm_eq_zero_iff.1 him k)
      · have h := hself (v + w)
        simp only [map_add, add_apply, hself v, hself w] at h
        linarith
    refine ⟨?_, ?_⟩
    · have h := hend x (-1) (by norm_num) fun U hU => by
        simpa using StripDisc.exists_mapsTo_halfStrip_bot hw hU
      simpa using h
    · have h := hend y 1 (by norm_num) fun U hU => by
        simpa using StripDisc.exists_mapsTo_halfStrip_top hw hU
      simpa using h

end FloerAnalysis
