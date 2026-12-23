/-
Local integrability of products of regular factors on configurations.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.TameDomination

/-!
# Local integrability on configurations

A constant times a product of regular factors is absolutely integrable over the separated
configurations in the domain of centred coordinates: its factors are bounded on tame velocities,
so that the domination by tame bounds applies.

* `BVBFV.integrableOn_configurationIntegrand_separatedSet`: the integrability.
-/

open MeasureTheory Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {P : PolarisedManifold n} {c : Fin k → P.M} {e : Fin m → P.N}
  {s : Set (ConfigurationVector n k m)} {K : Centring P c e s} {G : GaugeData n P.M P.N}

/-- One bound serves for finitely many factors. -/
theorem exists_uniform_bound (hs : IsCompact s) (heta : IsSmoothOnTwoPoints P G.eta) (C : ℝ)
    (L : List (PointFactor n k m P.M P.N)) (hL : ∀ j ∈ L, j.IsRegular) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ j ∈ L, ∀ u ∈ separatedSet K, ∀ x : Fin j.degree → ConfigurationVector n k m,
      (∀ i, IsConfigurationTame K C u (x i)) → |chartValue K G u j x| ≤ R := by
  induction L with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons j L ih =>
    obtain ⟨R, hR0, hR⟩ := ih fun i hi => hL i (List.mem_cons_of_mem j hi)
    obtain ⟨R', hR'0, hR'⟩ := exists_chartValue_bound (K := K) (G := G) hs heta
      (hL j (List.mem_cons_self ..)) C
    refine ⟨max R R', le_max_of_le_left hR0, fun i hi u hu x hx => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact (hR' u hu x hx).trans (le_max_right _ _)
    · exact (hR i hi u hu x hx).trans (le_max_left _ _)

/-- A constant times a product of regular factors is absolutely integrable over the separated
configurations of a centring. -/
theorem integrableOn_configurationIntegrand_separatedSet (hs : IsCompact s)
    (K : Centring P c e s) (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    (L : List (PointFactor n k m P.M P.N)) (hL : ∀ j ∈ L, j.IsRegular) (ς : ℂ) :
    IntegrableOn (configurationIntegrand P.orientation P.boundaryOrientation
      (fun x y w => ς * (wedgeValue (L.map fun j => (⟨j.degree, j.value G x y⟩ :
        HomForm (ConfigurationVector n k m))) w : ℂ)) c e) (separatedSet K) := by
  have hmeas := measurableSet_separatedSet hs K
  obtain ⟨C, g, hg, hbound⟩ := exists_configurationIntegrand_bound hs K
  obtain ⟨R, hR0, hR⟩ := exists_uniform_bound (K := K) (G := G) hs heta C L hL
  obtain ⟨R', hR'0, hR'⟩ := exists_wedgeValue_bound (V := ConfigurationVector n k m) L
    PointFactor.degree R hR0 (k * (n + 1) + m * n)
  let W : ConfigurationVector n k m → ℝ := fun u =>
    wedgeValue (L.map fun j => (⟨j.degree, chartValue K G u j⟩ :
      HomForm (ConfigurationVector n k m))) (⇑(K.deriv u) ∘ ⇑(configurationBasis n k m))
  have hsub : separatedSet K ⊆ s := fun u hu => hu.1
  have hW : ∀ u ∈ separatedSet K,
      wedgeValue (L.map fun j => (⟨j.degree, j.value G (bulkPoints P c u) (boundaryPoints P e u)⟩ :
        HomForm (ConfigurationVector n k m)))
        (configurationFrame c (bulkPoints P c u) e (boundaryPoints P e u)) = W u := fun u hu => by
    rw [configurationFrame_eq]
    exact wedgeValue_map_congr L PointFactor.degree _ _ _ _
      (fun j _ x => chartValue_deriv hincl hu.1 j x) _
  have hf : ∀ u ∈ separatedSet K, configurationIntegrand P.orientation P.boundaryOrientation
      (fun x y w => ς * (wedgeValue (L.map fun j => (⟨j.degree, j.value G x y⟩ :
        HomForm (ConfigurationVector n k m))) w : ℂ)) c e u =
      ((((∏ v, (Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 (c v) (bulkPoints P c u v)) *
        ∏ b, (Manifold.chartPartition (𝓡 n) P.N).1 (e b) (boundaryPoints P e u b)) *
      configurationSign P.orientation P.boundaryOrientation c (bulkPoints P c u) e
        (boundaryPoints P e u) : ℝ) : ℂ) * (ς * (W u : ℂ)) := fun u hu => by
    rw [← hW u hu]
    rfl
  refine Integrable.mono' ((hg.const_mul R').const_mul ‖ς‖) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ hmeas
    refine (ContinuousOn.mul ?_ (ContinuousOn.mul continuousOn_const ?_)).congr hf
    · exact Complex.continuous_ofReal.comp_continuousOn ((continuousOn_weightSign K).mono hsub)
    · refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact continuousOn_wedgeValue L PointFactor.degree _
        (fun j hj => continuousOn_chartValue heta (hL j hj)) _
        (continuousOn_pi.2 fun i =>
          ((K.continuousOn_deriv.mono hsub).clm_apply continuousOn_const))
  · filter_upwards [ae_restrict_mem hmeas] with u hu
    obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue
      (L.map fun j => (⟨j.degree, chartValue K G u j⟩ : HomForm (ConfigurationVector n k m)))
      (k * (n + 1) + m * n)
    refine hbound _ u hu ς Ω R' ?_ fun x hx => ?_
    · rw [hΩ]
      exact congrArg (fun r : ℝ => ς * (r : ℂ)) (hW u hu)
    · rw [hΩ]
      exact hR' {y | IsConfigurationTame K C u y} _ (fun j hj y hy => hR j hj u hu y hy) x hx

end BVBFV
