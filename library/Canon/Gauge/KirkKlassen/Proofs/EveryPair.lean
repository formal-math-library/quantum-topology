/-
The path formula of Kirk and Klassen for every meridian and longitude.
-/
import Canon.Gauge.KirkKlassen.Proofs.Path
import Canon.Lemmas.GaugeAnalysis.KnotExterior.MeridianLongitude

/-!
# The path formula of Kirk and Klassen for every pair of curves

The path formula holds for all closed curves `μ`, `λ` on the boundary of a knot exterior, with the
boundary orientation, such that `μ` bounds a disc in the tube and `μ · λ = +1`: they are homotopic
to the meridian and the reversed parallel of another tube with the same exterior.

## Main result

* `Gauge.chernSimonsInvariant_sub_eq_neg_two_integral_of_curves`
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

open Set Topology

noncomputable section

namespace Gauge

/-- **The path formula of Kirk and Klassen for every meridian and longitude.**  Let `T` be a tube of
a knot in a closed connected oriented 3-manifold `Y`, let `W` be its exterior, an oriented manifold
with boundary, and `S` the oriented boundary of `W`, outward normal first.  Let `f` and `g` be
closed curves on `S` with a common base point, such that `f` bounds a disc in the tube and the
algebraic intersection number of `f` and `g`, counted on transverse smooth curves homotopic to them,
is `+1`.  Then `Gauge.chernSimonsInvariant_sub_eq_neg_two_integral` holds for the loops `m` and `l`
of `f` and `g` in place of those of a tube.

Route: `f` and `g` are homotopic to the meridian and the reversed parallel of another tube with the
same exterior, to which the formula for tubes applies. -/
theorem chernSimonsInvariant_sub_eq_neg_two_integral_of_curves
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
    (hT : T.PreservesOrientation oY)
    {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
    [IsManifold (𝓡∂ 3) ∞ W] {oW : Manifold.Orientation (𝓡∂ 3) W} {ι : W → Y}
    (hι : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ ι) (hιe : IsEmbedding ι) (hιr : range ι = T.exterior)
    (hιo : oW.Preserves oY ι)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] {oS : Manifold.Orientation (𝓡 2) S} {j : S → W}
    (hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j) (hjo : oS.IsBoundary j oW)
    {x₀ : T.exterior} (m l : Path x₀ x₀) {f g : C(Circle, S)}
    (hm : ∀ s : unitInterval, (m s : Y) = ι (j (f (Circle.exp (2 * Real.pi * s)))))
    (hl : ∀ s : unitInterval, (l s : Y) = ι (j (g (Circle.exp (2 * Real.pi * s)))))
    {D : ℂ → Y} (hDc : ContinuousOn D (Metric.closedBall 0 1))
    (hD : MapsTo D (Metric.closedBall 0 1) T.closedTube) (hDf : ∀ z : Circle, D z = ι (j (f z)))
    (hfg : ∃ f' g' : C(Circle, S), f.Homotopic f' ∧ g.Homotopic g' ∧
      ContMDiff (𝓡 1) (𝓡 2) ∞ f' ∧ ContMDiff (𝓡 1) (𝓡 2) ∞ g' ∧
      Manifold.Transverse (𝓡 1) (𝓡 1) (𝓡 2) f' g' ∧
      Manifold.intersectionNumber Surface.circleOrientation Surface.circleOrientation oS f' g' = 1)
    (incl : C(T.exterior, Y)) (hincl : ∀ x, incl x = x) :
    (∀ σ : FundamentalGroup T.exterior x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      σ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) = 1 →
        ∃ σY : FundamentalGroup Y (incl x₀) →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
          σY.comp (FundamentalGroup.map incl x₀) = σ) ∧
    ∀ (ρ : ℝ → FundamentalGroup T.exterior x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (α β : ℝ → ℝ),
      (∀ γ, ContinuousOn (fun t => ρ t γ) (Icc 0 1)) →
      IsPiecewiseContDiffOn α 0 1 → IsPiecewiseContDiffOn β 0 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ g : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        ((g * ρ t (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) * g⁻¹ :
            Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * α t),
            Complex.exp (-(2 * Real.pi * Complex.I * α t))] ∧
        ((g * ρ t (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) * g⁻¹ :
            Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * β t),
            Complex.exp (-(2 * Real.pi * Complex.I * β t))]) →
      ρ 0 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) = 1 →
      ρ 1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) = 1 →
      ∀ (ρ₀ ρ₁ : FundamentalGroup Y (incl x₀) →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
        (c₀ c₁ : AddCircle (1 : ℝ)),
        ρ₀.comp (FundamentalGroup.map incl x₀) = ρ 0 →
        ρ₁.comp (FundamentalGroup.map incl x₀) = ρ 1 →
        IsChernSimonsInvariant oY ρ₀ c₀ → IsChernSimonsInvariant oY ρ₁ c₁ →
          c₁ - c₀ = ((-2 * ∫ t in (0 : ℝ)..1, β t * deriv α t : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨K', T', m', l', h', hx, hm', hl', hmm, hll⟩ :=
    GaugeAnalysis.KnotExterior.exists_tube_of_curves hT hι hιe hιr hιo hj hjo m l hm hl hDc hD hDf hfg
  clear hm hl hιr hD hT
  rw [Path.Homotopic.Quotient.eq.2 hmm, Path.Homotopic.Quotient.eq.2 hll]
  clear hmm hll m l
  generalize T.exterior = E at *
  subst hx
  have hx₀ : (x₀ : Y) = T' 0 (0, 1) := by simpa using hm' 0
  obtain ⟨-, h₁, -, h₂⟩ := chernSimonsInvariant_sub_eq_neg_two_integral_proved oY K' T' h' x₀ hx₀
    m' l' hm' hl' incl hincl
  exact ⟨h₁, h₂⟩

end Gauge

end
