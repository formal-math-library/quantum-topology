/-
The volume of the complement of the figure-eight knot as the growth of the invariants of its
exterior.
-/
import Canon.Bridge.Proofs.Hyperbolic.FigureEightComplement
import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Bridge.Proofs.TuraevViro.FigureEightExterior.Value
import Canon.Lemmas.Hyperbolic.TetrahedronVolume
import Canon.Hyperbolic.IdealTetrahedron

/-!
# The exterior of the figure-eight knot

For a knot of the 3-sphere isotopic to the figure-eight knot the complement is hyperbolic of volume
`2 v₃`, and this is the exponential growth rate of the Turaev–Viro invariants of its exteriors at
odd levels.

## Main results

* `Knot.isHyperbolic_and_volume_figureEight`
* `Knot.exists_invariant_figureEight`: the values and their growth.
-/

noncomputable section

open Filter
open scoped Manifold Real Topology

namespace Knot

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A knot isotopic to the figure-eight knot is hyperbolic of volume `2 v₃`. -/
theorem isHyperbolic_and_volume_figureEight (hK : K.IsotopicB figureEight.toSphere) :
    K.IsHyperbolic ∧
      Hyperbolic.volume ↥K.complement = ENNReal.ofReal (2 * Hyperbolic.v3) := by
  have him : figureEight.toPeriodOne.image = Canon.KnotExample.eightKnot.image := by
    refine Set.iUnion_congr fun i => congrArg Set.range (funext fun t => ?_)
    show figureEightCurve (2 * Real.pi * t) = Canon.KnotExample.eightCurve t
    simp only [Canon.KnotExample.eightCurve, Canon.KnotExample.eightRadius, figureEightCurve]
    ring_nf
  obtain ⟨e⟩ := _root_.Hyperbolic.nonempty_eightKnot_compl_homeomorph_orbitSpace
  have hv := Canon.UpperHalfSpace3.FigureEight.hasHyperbolicVolume_quotient.congr
    ((Homeomorph.setCongr (show figureEight.toPeriodOne.sphereImageᶜ =
      Canon.KnotExample.eightKnot.sphereImageᶜ by
        rw [Canon.Link.sphereImage, Canon.Link.sphereImage, him])).trans e).symm
  obtain ⟨h1, h2⟩ := Link.isHyperbolic_and_volume_of_toPeriodOne hK.symm hv
  refine ⟨h1, h2.trans (congrArg ENNReal.ofReal ?_)⟩
  have h : Hyperbolic.UpperHalfSpace.hyperbolicVolume Hyperbolic.v3.regularIdealTetrahedron =
      ENNReal.ofReal (3 * Hyperbolic.lobachevsky (π / 3)) :=
    Hyperbolic.TetrahedronAux.volume_tetrahedron
  rw [Hyperbolic.v3, h, ENNReal.toReal_ofReal
    (by linarith [Hyperbolic.three_mul_lobachevsky_pi_div_three_bounds.1])]
  rfl

/-- **The growth of the invariants of the exterior of the figure-eight knot.** For a knot isotopic
to the figure-eight knot the invariants at odd levels `r` have positive values `v r` common to all
triangulations of all exteriors, and `(2π/r) log v r` tends to the volume. -/
theorem exists_invariant_figureEight (hK : K.IsotopicB figureEight.toSphere) :
    ∃ v : ℕ → ℝ,
      (∀ (T : Tube K) {M : Type} [TopologicalSpace M], (M ≃ₜ T.exterior) →
        ∀ (G : TuraevViro.GluedTetrahedra M) (r : ℕ), Odd r → 3 ≤ r →
          G.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) =
            (v r : ℂ)) ∧
      (∀ r : ℕ, Odd r → 3 ≤ r → 0 < v r) ∧
      Tendsto (fun r : ℕ => 2 * π / r * Real.log (v r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
        (𝓝 (Hyperbolic.volume ↥K.complement).toReal) := by
  have hv : (Hyperbolic.volume ↥K.complement).toReal = 6 * Hyperbolic.lobachevsky (π / 3) := by
    have hb := Hyperbolic.three_mul_lobachevsky_pi_div_three_bounds.1
    rw [(isHyperbolic_and_volume_figureEight hK).2, Hyperbolic.v3,
      show Hyperbolic.UpperHalfSpace.hyperbolicVolume Hyperbolic.v3.regularIdealTetrahedron =
        ENNReal.ofReal (3 * Hyperbolic.lobachevsky (π / 3)) from
        Hyperbolic.TetrahedronAux.volume_tetrahedron,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hv]
  exact exists_invariant_figureEight_lobachevsky hK

end Knot

end
