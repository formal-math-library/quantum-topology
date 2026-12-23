/-
The tangent vectors of the gauge orbits of connections.
-/
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.ExponentialPath

/-!
# Tangent vectors of gauge orbits

For a compact group the exact variations `d_A ξ` of a connection `A` on a bundle over a surface
are the derivatives at the identity of the paths `t ↦ Φ_t^*A`, with `Φ` a smooth path of gauge
transformations: they are the tangent vectors at `A` of its gauge orbit.

## Main results

* `ChernSimons.SurfaceBundle.isExactVariation_iff_exists_path`
-/

open Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

open FurtherTheorems.ClassicalChernSimons FurtherTheorems.ChernSimonsMomentMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {P : SurfaceBundle I G}

/-- **The exact variations are the tangent vectors of the gauge orbit.** For a compact group the
variation `a` of `A` is exact exactly when it is the derivative at `t = 0` of the pullbacks
`Φ_t^*A` by a smooth path `Φ` of gauge transformations that starts at the identity. -/
theorem isExactVariation_iff_exists_path (A : P.Connection) (a : P.Variation) :
    P.IsExactVariation A a ↔ ∃ (Φ : ℝ → P.Gauge) (γ : ℝ → P.Connection),
      ContMDiff (𝓘(ℝ, ℝ).prod P.IQ) P.IQ ∞
          (fun z : ℝ × P.bundle.E => (Φ z.1).toDiffeomorph z.2) ∧
        (∀ q, (Φ 0).toDiffeomorph q = q) ∧ (∀ t, P.IsPullback (Φ t) (γ t) A) ∧
          P.HasVariation γ 0 1 a := by
  constructor
  · rintro ⟨ξ, hξ, hξg, ha⟩
    obtain ⟨Φ, γ, rfl, h⟩ := exists_isGaugePath (P := P) ⟨ξ, hξ, hξg⟩ A
    obtain ⟨d, hd, -⟩ := exists_hasVariation (isSmoothFamily_gaugePath h.1 h.2.2.2)
    have e : a = d 0 1 := Subtype.ext (funext fun q => ContinuousLinearMap.ext fun w =>
      (ha q w).trans (h.variation_eq (hd 0 1) q w).symm)
    exact ⟨Φ, γ, h.1, h.2.1, h.2.2.2, e ▸ hd 0 1⟩
  · rintro ⟨Φ, γ, hΦ, h0, hγ, ha⟩
    obtain rfl : γ 0 = A := Subtype.ext (Eq.trans (IsPullback.trans (φ := Φ 0) (ψ := gaugeRefl P)
      (χ := gaugeRefl P) (fun q => (h0 q).symm) (hγ 0) (IsPullback.refl (γ 0)))
        (Eq.symm (IsPullback.refl A)))
    exact ⟨fun q => gaugeVelocity (γ 0) Φ (0, q), (contMDiff_gaugeVelocity (γ 0) hΦ).comp
      (contMDiff_const.prodMk contMDiff_id), gaugeVelocity_smul hΦ (t := 0),
      variation_gaugePath hΦ hγ ha⟩

end ChernSimons.SurfaceBundle
