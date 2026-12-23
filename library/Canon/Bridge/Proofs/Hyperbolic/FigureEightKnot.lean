import Canon.Bridge.Proofs.Hyperbolic.FigureEightComplement
import Canon.Bridge.Proofs.Hyperbolic.KnotClasses
import Canon.Knot.HyperbolicKnot
import Canon.Lemmas.Hyperbolic.Lobachevsky

/-!
# The figure-eight knot is hyperbolic of volume `6 Λ(π/3)`

The figure-eight knot of the 3-sphere, a link with one component, is hyperbolic, and its
hyperbolic volume is `6 Λ(π/3) = 2.0298…`.

## Main results

* `Knot.Link.isHyperbolicKnot_eightKnot`
* `Knot.Link.hyperbolicVolume_eightKnot`
-/

noncomputable section

open scoped Manifold Real

namespace Knot.Link

/-- The complement in the 3-sphere of the figure-eight knot has the hyperbolic volume
`6 Λ(π/3)`, in the sense of fundamental domains. -/
theorem hasHyperbolicVolume_eightKnot :
    Canon.HasHyperbolicVolume
      ↥(ofPeriodOne Canon.KnotExample.eightKnot (Equiv.refl (Fin 1))).toSphere.complement
      (6 * Hyperbolic.lobachevsky (π / 3)) := by
  obtain ⟨e⟩ := _root_.Hyperbolic.nonempty_eightKnot_compl_homeomorph_orbitSpace
  have hv := Canon.UpperHalfSpace3.FigureEight.hasHyperbolicVolume_quotient.congr e.symm
  rw [← toPeriodOne_ofPeriodOne Canon.KnotExample.eightKnot] at hv
  have h := hasHyperbolicVolume_toSphere_iff.2 hv
  rw [show 2 * Canon.regularIdealTetrahedronVolume = 6 * Hyperbolic.lobachevsky (π / 3) by
    rw [Canon.regularIdealTetrahedronVolume, ← mul_assoc]; norm_num; rfl] at h
  exact h

/-- The figure-eight knot in the 3-sphere is hyperbolic. -/
theorem isHyperbolicKnot_eightKnot :
    (ofPeriodOne Canon.KnotExample.eightKnot
      (Equiv.refl (Fin 1))).toSphere.IsHyperbolicKnot :=
  isHyperbolic_of_hasHyperbolicVolume hasHyperbolicVolume_eightKnot

/-- The hyperbolic volume of the figure-eight knot is `6 Λ(π/3)`, a number between `2.02986`
and `2.02992`. -/
theorem hyperbolicVolume_eightKnot :
    (ofPeriodOne Canon.KnotExample.eightKnot (Equiv.refl (Fin 1))).toSphere.hyperbolicVolume =
        ENNReal.ofReal (6 * Hyperbolic.lobachevsky (π / 3)) ∧
      2.02986 < 6 * Hyperbolic.lobachevsky (π / 3) ∧
      6 * Hyperbolic.lobachevsky (π / 3) < 2.02992 :=
  ⟨Hyperbolic.volume_eq_ofReal_of_hasHyperbolicVolume isOrientableManifold_complement
    hasHyperbolicVolume_eightKnot, Hyperbolic.six_mul_lobachevsky_pi_div_three_bounds⟩

end Knot.Link

end
