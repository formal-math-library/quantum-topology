/-
Charge structures and diffeomorphisms of the 3-sphere.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Transfer
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.TubeExteriorMap
import Canon.Lemmas.ShortProofs.SurgeryHQFT.SurgeryMapSource

/-!
# Charge structures and diffeomorphisms of the 3-sphere

An orientation-preserving diffeomorphism `Φ` of the 3-sphere carries a framed link to another one,
and a surgery map `φ` along the first to the surgery map `φ ∘ Φ⁻¹` along the second.  The Euler
structures presented by a charge are the same.

## Main results

* `Manifold3.IsChargeStructure.mapDiffeo`
-/

open scoped Manifold ContDiff
open Set Metric Manifold3.IsChargeStructure

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {k : Fin n → ℤ}
  {σ : SmoothEulerStructure (𝓡 3) M}

/-- **A charge presents the same structure on the image of the link** under an
orientation-preserving diffeomorphism of the 3-sphere. -/
theorem IsChargeStructure.mapDiffeo (h : IsChargeStructure o Tb φ k σ)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ) :
    IsChargeStructure o (Tb.mapDiffeo Φ) (φ ∘ Φ.symm) k σ := by
  obtain ⟨hs, hk, u, K, T', u₀, u₁, G, hG, ⟨l, V, hch, hlk⟩, ⟨s, hs'⟩, h0, h1, hgl, he⟩ := h
  refine ⟨hs.mapDiffeo Φ hΦ, fun j => ?_, pushField Φ u, K, T', u₀, u₁, G, hG,
    ⟨l.mapDiffeo Φ, V.mapDiffeo Φ, ?_, fun j => ?_⟩, ⟨s, fun j t a θ => ?_⟩, ?_, h1, hgl, he⟩
  · simpa only [Knot.Link.sphereLinkingNumber_mapDiffeo _ Φ hΦ] using hk j
  · have hC : ∀ c ∈ range fun i => collar Tb i 1, MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) c := by
      rintro _ ⟨i, rfl⟩ p
      show MDifferentiableAt _ _ (collar Tb i 1) p
      rw [show collar Tb i 1 = fun q => Tb i (Knot.Tube.polarMap 1 (1 / 2) q) from
        funext fun q => by
          simp only [collar, Knot.Tube.polarMap]
          ring_nf]
      exact Tb.mdifferentiableAt_comp_polarMap i _ _ p
    have h2 := hch.pushField Φ hC
    rw [show pushCharts Φ (range fun i => collar Tb i 1) =
      range fun i => collar (Tb.mapDiffeo Φ) i 1 from (range_comp _ _).symm] at h2
    rwa [Knot.Tube.exterior_mapDiffeo]
  · obtain ⟨P, hP, hP', hP''⟩ := hlk j
    exact ⟨P.mapDiffeo Φ, fun t => congrArg Φ (hP t), fun t => congrArg Φ (hP' t),
      (Knot.Link.sphereLinkingNumber_mapDiffeo _ Φ hΦ _ _).trans hP''⟩
  · refine (hs' j t a θ).trans (congrArg φ ?_)
    exact (Φ.symm_apply_apply _).symm
  · rw [Knot.Tube.exterior_mapDiffeo]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨-, -, -, -, -, -, hgs, -⟩ := hs
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3) φ y := ((contMDiffAt_subtype_iff (U := L.complement)
      (x := ⟨y, SurgeryData.exterior_subset_complement Tb hy⟩)).1 (hgs _)).mdifferentiableAt
        (by simp)
    have hd' : MDifferentiableAt (𝓡 3) (𝓡 3) (φ ∘ Φ.symm) (Φ y) :=
      MDifferentiableAt.comp _ (by rwa [Φ.symm_apply_apply]) (Φ.symm.mdifferentiable (by simp) _)
    have hφ : (φ ∘ Φ.symm) ∘ Φ = φ := funext fun z => congrArg φ (Φ.symm_apply_apply z)
    have h2 := mfderiv_comp y hd' (Φ.mdifferentiable (by simp) y)
    rw [hφ] at h2
    refine (congrArg (fun z => (u₀ (φ z) : EuclideanSpace ℝ (Fin 3)))
      (Φ.symm_apply_apply y)).trans ((h0 y hy).trans ?_)
    refine (congrArg (fun A => A (u y)) h2).trans ?_
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) (φ ∘ Φ.symm) (Φ y)) (pushField_apply Φ u y).symm

end Manifold3
