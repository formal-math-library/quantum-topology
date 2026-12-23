/-
Regularity and decay of the disks that solve the continuation equation.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting
import Canon.Lemmas.FloerAnalysis.REG.DiscAssembly
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram

/-!
# Continuation disks are smooth up to the edges and decay exponentially

For a family of nearly symmetric paths `K t` joining two paths, a disk of the continuation moduli
space satisfies near a point `(s, t₀)` of an edge an equation whose coefficients depend on the
point of the strip, with the condition of the edge totally real for `K t₀`; far out at either
end it satisfies the equation of one of the two paths.  So the edge and end results for disks of a
path apply.

## Main results

* `FloerAnalysis.Continuation.mfderiv_equation`: the equation on the strip.
* `FloerAnalysis.Continuation.isSmoothUpToBoundary_and_hasExponentialEnds`: smoothness up to the
  edges and exponential convergence at the ends, for the diagram.
-/

open Complex Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Continuation

open HeegaardFloer (EndomorphismPath WhitneyClass torus)

variable {D : PointedDiagram}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
  {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- The strip form of a continuation disk satisfies the equation of the path `K t` at time `t`. -/
theorem mfderiv_equation (h : IsPathJoining K J₀ J₁ T)
    (hu : u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ) {p : ℝ × ℝ}
    (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) (stripForm u) p (1, 0) +
      K p.2 p.1 (stripForm u p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) (stripForm u) p (0, 1)) = 0 := by
  obtain ⟨-, -, -, heq⟩ := (mem_discs_iff h).1 hu
  exact heq p hp

/-- **Continuation disks of a diagram are smooth up to the edges and decay exponentially.** -/
theorem isSmoothUpToBoundary_and_hasExponentialEnds (A : AnalyticData D)
    (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (hu : u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ) :
    IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
      HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1 := by
  obtain ⟨hw, -, hsm, -⟩ := (mem_discs_iff h).1 hu
  have heq := fun p hp => mfderiv_equation h hu (p := p) hp
  have hedge : ∀ (c t : ℝ), c = 0 ∨ c = 1 → ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) ∞
      (stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) (c, t) := by
    rintro c t (rfl | rfl)
    · obtain ⟨G, hG⟩ := TorusChart.exists_straightening_upper A.toNearlySymmetricData (hK t)
        (StripDisc.stripForm_mem_of_zero hw t)
      exact StripChart.contMDiffWithinAt_edge_of_family (fun t => (h.isPath t).1)
        (h.contDiffOn _) hsm heq hG (c := 0) (ε := 1) (Or.inl ⟨rfl, rfl⟩)
        (StripDisc.stripForm_mem_of_zero hw)
        ⟨mem_extChartAt_source _, by rw [mem_preimage, ← hG.apply_zero]; exact G.map_source hG.mem⟩
    · obtain ⟨G, hG⟩ := TorusChart.exists_straightening_lower A.toNearlySymmetricData (hK t)
        (StripDisc.stripForm_mem_of_one hw t)
      exact StripChart.contMDiffWithinAt_edge_of_family (fun t => (h.isPath t).1)
        (h.contDiffOn _) hsm heq hG (c := 1) (ε := -1) (Or.inr ⟨rfl, rfl⟩)
        (StripDisc.stripForm_mem_of_one hw)
        ⟨mem_extChartAt_source _, by rw [mem_preimage, ← hG.apply_zero]; exact G.map_source hG.mem⟩
  refine ⟨StripDisc.isSmoothUpToBoundary_of_stripForm ?_, ?_⟩
  · rintro ⟨s, t⟩ ⟨hs, -⟩
    rcases hs.1.eq_or_lt with h0 | h0
    · exact h0 ▸ hedge 0 t (Or.inl rfl)
    rcases hs.2.eq_or_lt with h1 | h1
    · exact h1.symm ▸ hedge 1 t (Or.inr rfl)
    exact (hsm.contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨h0, h1⟩, trivial⟩)).contMDiffWithinAt
  · have hend : ∀ (z : D.Generator)
        (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
        A.IsPath J → ∀ τ : ℝ, τ * τ = 1 → (∀ t, T ≤ τ * t → K t = J) →
        (∀ U ∈ 𝓝 z.1, ∃ R, MapsTo (fun p => stripForm u (p.1, τ * p.2)) (halfStrip R) U) →
        ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ) (fun p => stripForm u (p.1, τ * p.2)) z.1 := by
      intro z J hJ τ hτ hKJ hlim
      obtain ⟨G, form, κ, hGa, hGb, hself, hfa, hfb, hκ, htame⟩ :=
        TorusChart.exists_straightening_generator A.toNearlySymmetricData hJ z
      have hpath : HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) J :=
        hKJ (τ * T) (by rw [← mul_assoc, hτ, one_mul]) ▸ h.isPath (τ * T)
      refine StripChart.convergesExponentially_end_of_eventually (Rₑ := T) hpath hsm
        (fun p hp ht => by simpa only [hKJ p.2 ht] using heq p hp) hGb hGa ?_ (fun v w => ?_) hfb
        hfa hκ htame hτ (StripDisc.stripForm_mem_of_zero hw) (StripDisc.stripForm_mem_of_one hw)
        hlim
      · rw [Submodule.disjoint_def]
        intro v hre him
        funext k
        exact Complex.ext (TorusChart.coordRe_eq_zero_iff.1 hre k)
          (TorusChart.coordIm_eq_zero_iff.1 him k)
      · have h' := hself (v + w)
        simp only [map_add, add_apply, hself v, hself w] at h'
        linarith
    have h₀ : A.IsPath J₀ := h.eq_bot (-T) le_rfl ▸ hK (-T)
    have h₁ : A.IsPath J₁ := h.eq_top T le_rfl ▸ hK T
    refine ⟨?_, ?_⟩
    · have h' := hend x J₀ h₀ (-1) (by norm_num)
        (fun t ht => h.eq_bot t (by linarith [ht])) fun U hU => by
          simpa using StripDisc.exists_mapsTo_halfStrip_bot hw hU
      simpa using h'
    · have h' := hend y J₁ h₁ 1 (by norm_num)
        (fun t ht => h.eq_top t (by linarith [ht])) fun U hU => by
          simpa using StripDisc.exists_mapsTo_halfStrip_top hw hU
      simpa using h'

end FloerAnalysis.Continuation
