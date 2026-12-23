/-
The cut family of the circles of a pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.HS.Bands
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.ISO.BandCut

/-!
# Cuts along smoothly embedded circles

Finitely many disjoint smoothly embedded circles on a σ-compact Riemann surface have band
coordinates, and with them cut functions: they form a family of cuts.

## Main results

* `FloerAnalysis.Isotopy.exists_cutFamily_of_circles`: the family of cuts of disjoint circles.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.Isotopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [SigmaCompactSpace S]

/-- **Cuts along circles.**  Disjoint smoothly embedded circles are the cuts of a family. -/
theorem exists_cutFamily_of_circles {d : ℕ} {c : Fin d → Circle → S}
    (hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k))
    (hdis : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    ∃ F : CutFamily S (Fin d), ∀ i, F.curve i = range (c i) := by
  have hfam := Diag.isCurveFamily_of_isSmoothEmbedding hc hdis
  set γ : Fin d → ℝ → S := fun k θ => c k (Circle.exp θ) with hγ
  have hs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (γ k) := fun k =>
    (hc k).contMDiff.comp contMDiff_circleExp
  have hper : ∀ k, Periodic (γ k) (2 * Real.pi) := fun k θ => by
    simp only [hγ, Circle.periodic_exp θ]
  have hne : ∀ k s, curveVelocity (γ k) s ≠ 0 := fun k s => by
    rw [RegionIndex.curveVelocity_comp_exp (hfam.contMDiff k)]
    exact hfam.velocity_ne_zero k _
  have hinj : ∀ k s t, γ k s = γ k t → ∃ m : ℤ, s - t = m * (2 * Real.pi) := fun k s t h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hfam.injective k h)
    exact ⟨m, by linarith⟩
  have hrange : ∀ k, range (γ k) = range (c k) := fun k =>
    Circle.exp_surjective.range_comp (c k)
  obtain ⟨G, hG, hGper, hG0, hGloc, hGinj, hGsame⟩ := exists_bands hs hper hne hinj
    (fun i j hij => by
      show Disjoint (range (γ i)) (range (γ j))
      rw [hrange, hrange]; exact hdis hij)
    isClosed_empty (fun _ => disjoint_bot_right)
  have hstrip : ∀ {p : ℝ × ℝ}, p ∈ bandStrip → |p.2| < 1 := fun hp => abs_lt.2 hp.2
  have hB : IsBandSystem G :=
    { continuous := fun i => (hG i).continuous
      periodic := fun i y θ => hGper i θ y
      isOpen_image := fun i O hO hOs => isOpen_iff_mem_nhds.2 fun x ⟨p, hp, hx⟩ => by
        obtain ⟨Φ, hpΦ, heq⟩ := (hGloc i p (hstrip (hOs hp))).2
        have h := Φ.toOpenPartialHomeomorph.image_mem_nhds hpΦ
          (inter_mem (hO.mem_nhds hp) (Φ.open_source.mem_nhds hpΦ))
        rw [show Φ.toOpenPartialHomeomorph p = x from (heq hpΦ).symm.trans hx] at h
        refine mem_of_superset h ?_
        rintro _ ⟨q, ⟨hqO, hqs⟩, rfl⟩
        exact ⟨q, hqO, heq hqs⟩
      eq_of_apply_eq := fun i j p q hp hq h => by
        obtain rfl := hGsame i j p q (hstrip hp) (hstrip hq) h
        exact ⟨rfl, hGinj i p q (hstrip hp) (hstrip hq) h⟩ }
  obtain ⟨F, hF⟩ := exists_cutFamily_of_bandSystem hB
  exact ⟨F, fun i => by rw [hF.1 i, ← hrange]; simp only [hG0]⟩

end FloerAnalysis.Isotopy
