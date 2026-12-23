/-
Late maps and frames of families of strips.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.CarriedFrame

/-!
# Late frames of families of strips

The maps and the frames of a family of strips that settles uniformly at an end tend uniformly to the
point there and to the common limit of the frames.

## Main results

* `FloerAnalysis.Orientation.exists_map_late`: the maps.
* `FloerAnalysis.Orientation.tendsto_frame_end`: the vectors of the frames.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X} {φ : WhitneyClass Tα Tβ x y}
  {σ : ℤˣ} {r : ℝ → StripRep d X}

/-- The maps of a family that settles uniformly at an end are late near the end, uniformly. -/
theorem exists_map_late (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ)
    (hu : StripRep.HasUniformEnd r z σ) (he : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).HasEnd z σ) {U : Set X}
    (hU : U ∈ 𝓝 z) : ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
      (r τ).map p ∈ U := by
  set c := extChartAt 𝓘(ℝ, Fin d → ℂ) z
  have hc : ContinuousAt c z := continuousAt_extChartAt z
  have hs : c.source ∈ 𝓝 z := extChartAt_source_mem_nhds z
  have hV : c.symm ⁻¹' U ∈ 𝓝 (c z) := (continuousAt_extChartAt_symm z).preimage_mem_nhds
    (by rwa [extChartAt_to_inv])
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨R, hR⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨R, fun τ hτ p hp hpR => ?_⟩
  obtain ⟨T, hT⟩ := exists_mem_of_hasEnd (hr τ hτ) (he τ hτ)
    (hc.preimage_mem_nhds (Metric.ball_mem_nhds (c z) (half_pos hε)))
  have e : ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * max R T) = max R T := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  obtain ⟨k₁, k₂, -⟩ := hR τ hτ p.1 hp.1 p.2 (((σ : ℤ) : ℝ) * max R T) hpR
    ((le_max_left _ _).trans_eq e.symm)
  have k₃ := hT (p.1, ((σ : ℤ) : ℝ) * max R T) ⟨hp.1, mem_univ _⟩
    ((le_max_right _ _).trans_eq e.symm)
  rw [← dist_eq_norm] at k₂
  have := hεV (Metric.mem_ball.2 ((dist_triangle _ _ _).trans_lt
    ((add_lt_add k₂ (Metric.mem_ball.1 k₃)).trans_eq (add_halves ε))))
  rwa [mem_preimage, c.left_inv k₁] at this

/-- The vectors of the frames of a family that settles uniformly at an end tend uniformly to those
of the common limit. -/
theorem tendsto_frame_end (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ)
    (hu : StripRep.HasUniformEnd r z σ) (he : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).HasEnd z σ)
    {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hl : ∀ τ ∈ Icc (0 : ℝ) 1, EndLimit ((r τ).frameInChart z) l σ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (v : Fin d → ℂ) :
    Tendsto (fun a : unitInterval × ℝ => (⟨(r a.1).map (s, a.2), (r a.1).frame (s, a.2) v⟩ :
      TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (comap (fun a : unitInterval × ℝ => ((σ : ℤ) : ℝ) * a.2) atTop) (𝓝 ⟨z, l s v⟩) := by
  set L := comap (fun a : unitInterval × ℝ => ((σ : ℤ) : ℝ) * a.2) atTop
  have hev {P : unitInterval × ℝ → Prop} (R : ℝ) (h : ∀ a, R ≤ ((σ : ℤ) : ℝ) * a.2 → P a) :
      ∀ᶠ a in L, P a :=
    eventually_comap.2 ((eventually_ge_atTop R).mono fun t ht a ha => h a (ha ▸ ht))
  have hm {U : Set X} (hU : U ∈ 𝓝 z) : ∀ᶠ a : unitInterval × ℝ in L, (r a.1).map (s, a.2) ∈ U := by
    obtain ⟨R, hR⟩ := exists_map_late hr hu he hU
    exact hev R fun a => hR a.1 a.1.2 (s, a.2) ⟨hs, mem_univ _⟩
  have hv {q : X} (hq : q ∈ (chartAt (Fin d → ℂ) z).source) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q) :
      ((trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z)
        (⟨q, w⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)).2 = chartDeriv z q w := by
    refine Eq.trans ?_ (DFunLike.congr_fun
      (TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, Fin d → ℂ)) hq) w)
    rw [Bundle.Trivialization.continuousLinearMapAt_apply, Bundle.Trivialization.linearMapAt_apply,
      if_pos (by simpa using hq)]
  refine ((trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z).tendsto_nhds_iff
    (FiberBundle.mem_trivializationAt_proj_source (x := ⟨z, l s v⟩))).2 ⟨?_, ?_⟩
  · exact fun U hU => hm hU
  · have h1 : Tendsto (fun a : unitInterval × ℝ => (r a.1).frameInChart z (s, a.2)) L
        (𝓝 (l s)) := Metric.tendsto_nhds.2 fun ε hε => by
      obtain ⟨R, hR⟩ := exists_frame_late hu hl (half_pos hε)
      refine hev R fun a ha => ?_
      rw [dist_eq_norm]
      exact (hR a.1 a.1.2 (s, a.2) ⟨hs, mem_univ _⟩ ha).trans_lt (half_lt_self hε)
    have h2 := ((ContinuousLinearMap.apply ℝ (Fin d → ℂ) v).continuous.tendsto (l s)).comp h1
    have h3 : chartDeriv (d := d) z z = ContinuousLinearMap.id ℝ (Fin d → ℂ) :=
      mfderiv_extChartAt_self
    exact (h2.congr' ((hm (chart_source_mem_nhds _ z)).mono fun a ha => (hv ha _).symm)).mono_right
      (congrArg 𝓝 ((hv (mem_chart_source _ z) _).trans (DFunLike.congr_fun h3 (l s v)))).ge

end FloerAnalysis.Orientation
