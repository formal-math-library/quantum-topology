/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Manifold.TubeDisc
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Spanning discs in the interior of a manifold with boundary

The smooth thickened disc spanned by a knot is found in a manifold of dimension three over any
model when the continuous disc lies in the interior.

Route: the interior is a manifold charted over `EuclideanSpace ℝ (Fin 3)`, to which
`Canon.Smoothing.exists_tubeDisc` applies.

## Main results

* `Skein.exists_tubeDisc_interior`: the smooth disc.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function Filter Canon.Smoothing

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]

/-- A knot with tube coordinates which bounds a continuous disc in the interior, off a closed set
and off the knot, bounds a smooth thickened disc there which leaves it along the given
parallel. -/
theorem exists_tubeDisc_interior [SecondCountableTopology M] (hE : Module.finrank ℝ E = 3)
    {Ψ : ℝ × ℂ → M}
    (hper : ∀ t w, Ψ (t + 1, w) = Ψ (t, w))
    (hΨd : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J ∞ Ψ p)
    (hΨi : ∀ (t t' : ℝ) (w w' : ℂ), ‖w‖ < 1 → ‖w'‖ < 1 → Ψ (t, w) = Ψ (t', w') →
      w = w' ∧ ∃ k : ℤ, t = t' + k)
    {n : ℝ → ℂ} (hn : ContDiff ℝ ∞ n) (hnper : Function.Periodic n 1) (hn1 : ∀ t, ‖n t‖ = 1)
    {X : Set M} (hX : IsClosed (X ∪ range fun t => Ψ (t, 0)))
    (hXside : ∀ (t : ℝ) (ζ : ℂ), ‖ζ‖ < 1 → Ψ (t, ζ * n t) ∈ X → ζ.re ≤ 0)
    {G : ℂ → M} (hG : ContinuousOn G (closedBall 0 1))
    (hGint : ∀ z ∈ closedBall (0 : ℂ) 1, J.IsInteriorPoint (G z))
    (hGrim : ∀ t, G (turnPoint t) = Ψ (t, ((1 / 2 : ℝ) : ℂ) * n t))
    (hGX : ∀ z ∈ closedBall (0 : ℂ) 1, G z ∉ X ∪ range fun t => Ψ (t, 0)) :
    ∃ (κ μ τ : ℝ) (e : ℂ × ℝ → M), 0 < κ ∧ κ ≤ 1 / 2 ∧ 0 < μ ∧ 0 < τ ∧ μ * τ ≤ κ ∧
      (∀ p ∈ ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ) τ,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) J ∞ e p) ∧
      InjOn e (ball 0 (4 / 3) ×ˢ Ioo (-τ) τ) ∧
      (∀ p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (-τ) τ, e p ∉ X ∪ range fun t => Ψ (t, 0)) ∧
      ∀ t ρ s : ℝ, 2 / 3 ≤ ρ → ρ < 4 / 3 → s ∈ Ioo (-τ) τ →
        e (ρ • turnPoint t, s) = Ψ (t, (⟨κ * (1 - ρ), μ * s⟩ : ℂ) * n t) := by
  obtain ⟨N, _, _, _, _, ι, hι, he, hr⟩ := Canon.exists_interiorManifold_of_equiv J M
    (ContinuousLinearEquiv.ofFinrankEq (by rw [hE, finrank_euclideanSpace_fin]) :
      E ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
  have : SecondCountableTopology N := he.toIsEmbedding.secondCountableTopology
  have : LocallyCompactSpace N :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  -- the tube lies in the interior
  have hΨint : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 → Ψ p ∈ range ι := fun p hp => by
    rw [hr]
    exact ((hΨd p hp).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  have : Nonempty N := ⟨(hΨint (0, 0) (by simp)).choose⟩
  have hback : ∀ {y : M}, y ∈ range ι → ι (invFun ι y) = y := fun hy => invFun_eq hy
  have hcore : ∀ t : ℝ, Ψ (t, 0) ∈ range ι := fun t => hΨint _ (by simp)
  set Ψ₀ : ℝ × ℂ → N := fun p => invFun ι (Ψ p)
  set G₀ : ℂ → N := fun z => invFun ι (G z)
  have hGr : ∀ z ∈ closedBall (0 : ℂ) 1, G z ∈ range ι := fun z hz => hr ▸ hGint z hz
  have hopen : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 → ι ∘ Ψ₀ =ᶠ[𝓝 p] Ψ := fun p hp =>
    eventually_of_mem ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp)
      fun q hq => hback (hΨint q hq)
  have hΨ₀d : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ₀ p := fun p hp =>
    (hι (Ψ₀ p)).of_comp (he.isInducing.continuousAt_iff.2
      ((hΨd p hp).contMDiffAt.continuousAt.congr (hopen p hp).symm))
      ((hΨd p hp).congr_of_eventuallyEq (hopen p hp))
  have hG₀ : ContinuousOn G₀ (closedBall 0 1) :=
    he.isInducing.continuousOn_iff.2 (hG.congr fun z hz => hback (hGr z hz))
  have hpre : ι ⁻¹' X ∪ range (fun t => Ψ₀ (t, 0)) =
      ι ⁻¹' (X ∪ range fun t => Ψ (t, 0)) := by
    rw [preimage_union]
    congr 1
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, (hback (hcore t)).symm⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, he.injective ((hback (hcore t)).trans ht)⟩
  obtain ⟨κ, μ, τ, e, hκ, hκ2, hμ, hτ, hμτ, hed, hei, heX, herim⟩ :=
    exists_tubeDisc (Ψ := Ψ₀) (n := n) (fun t w => by simp only [Ψ₀, hper])
      hΨ₀d
      (fun t t' w w' hw hw' h => hΨi t t' w w' hw hw'
        (by rw [← hback (hΨint (t, w) hw), ← hback (hΨint (t', w') hw')]; exact congrArg ι h))
      hn hnper hn1 (X := ι ⁻¹' X) (hpre ▸ hX.preimage he.continuous)
      (fun t ζ hζ h => by
        refine hXside t ζ hζ ?_
        rw [mem_preimage, hback (hΨint _ (by
          show ‖ζ * n t‖ < 1
          rw [norm_mul, hn1, mul_one]
          exact hζ))] at h
        exact h)
      (G := G₀) hG₀ (fun t => by simp only [G₀, Ψ₀, hGrim t])
      (fun z hz h => by
        rw [hpre, mem_preimage, hback (hGr z hz)] at h
        exact hGX z hz h)
  refine ⟨κ, μ, τ, ι ∘ e, hκ, hκ2, hμ, hτ, hμτ, fun p hp => ?_, he.injective.comp_injOn hei,
    fun p hp h => ?_, fun t ρ s h1 h2 hs => ?_⟩
  · exact (hed p hp).comp (K := J) (P := M) (hι (e p))
  · refine heX p hp ?_
    rw [hpre]
    exact h
  · show ι (e _) = _
    rw [herim t ρ s h1 h2 hs]
    refine hback (hΨint _ ?_)
    show ‖(⟨κ * (1 - ρ), μ * s⟩ : ℂ) * n t‖ < 1
    rw [norm_mul, hn1, mul_one]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    show |κ * (1 - ρ)| + |μ * s| < 1
    have h3 : |κ * (1 - ρ)| ≤ κ * (1 / 3) := by
      rw [abs_mul, abs_of_pos hκ]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hκ.le
    have h4 : |μ * s| ≤ κ := by
      rw [abs_mul, abs_of_pos hμ]
      exact (mul_le_mul_of_nonneg_left (abs_le.2 ⟨hs.1.le, hs.2.le⟩) hμ.le).trans hμτ
    linarith

end Skein

end
