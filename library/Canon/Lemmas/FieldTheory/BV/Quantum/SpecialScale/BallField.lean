/-
Means and potentials over balls as maps of fields.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.Globalise
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.SmallParameter
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.SmoothlyMaps
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Ball

/-!
# Means and potentials of fields

On the sections of a trivial bundle on `ℝⁿ` the means and the potentials over balls are proper maps
and their own transposes.  The potentials tend to zero with the radius.

## Main results

* `BVTheory.isTransposePair_ballMean`, `BVTheory.isTransposePair_ballPotential`.
* `BVTheory.tendstoSmoothly_ballPotential`.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Metric Filter FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

variable {n : ℕ} {B : FieldBundle n (Rn n)} (hB : ∀ x, B.proj x = 1)

section

include hB

/-- The means over balls are proper and their own transposes. -/
theorem isTransposePair_ballMean (r : ℝ) :
    IsTransposePair volume (ballMean r : FieldOp B) (ballMean r : FieldOp B) := by
  refine isTransposePair_superpose (ι := fun z => -z) hB (isCompact_closedBall _ _)
    contDiff_ballDensity.continuous (contDiff_id.const_smul r) ?_
    (MeasurableEquiv.neg _).measurableEmbedding ballDensity_neg fun z => smul_neg r z
  have h := (Measure.measurePreserving_neg (volume : Measure (Rn n))).restrict_preimage
    (measurableSet_closedBall (x := 0) (ε := 1))
  rwa [show Neg.neg ⁻¹' closedBall (0 : Rn n) 1 = closedBall 0 1 by ext; simp] at h

/-- The potentials over balls are proper and their own transposes. -/
theorem isTransposePair_ballPotential (r : ℝ) :
    IsTransposePair volume (ballPotential r : FieldOp B) (ballPotential r : FieldOp B) := by
  refine (isTransposePair_superpose (ι := fun p : ℝ × Rn n => (p.1, -p.2)) hB isCompact_cylinder
    continuous_cylinderWeight (contDiff_cylinderTranslate r) ?_ ?_ (fun p => by rw [ballBump_neg])
    fun p => smul_neg _ _).const_smul _
  · have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure (Rn n)))).restrict_preimage
        (isCompact_cylinder (n := n)).measurableSet
    rwa [show Prod.map id Neg.neg ⁻¹' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Rn n) 1) =
      Icc 0 1 ×ˢ closedBall 0 1 by ext; simp] at h
  · exact ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg (Rn n))).measurableEmbedding

end

/-- **The potentials tend to zero with the radius**, with all derivatives. -/
theorem tendstoSmoothly_ballPotential {N : ℕ} {u : Rn n → Fin N → ℝ} (hu : ContDiff ℝ ∞ u)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    TendstoSmoothly (𝓡 n) (fun j => ballPotential (r j) u) 0 := by
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, Fin N → ℝ) ∞
      fun q : ℝ × Rn n => ballPotential q.1 u q.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine contMDiff_iff_contDiff.2 ((contDiff_fst.pow 2).smul (contDiff_setIntegral
      isCompact_cylinder continuous_cylinderWeight
      (f := fun p : (ℝ × Rn n) × ℝ × Rn n => u (p.1.2 + (p.1.1 * p.2.1) • p.2.2)) ?_))
    fun_prop
  have h0 : ballPotential 0 u = 0 := by simp [ballPotential]
  have h := tendstoSmoothly_pi (u := fun j => ballPotential (r j) u) (v := ballPotential 0 u)
    fun c => tendstoSmoothly_of_family (F := fun r => ballPotential r u) hF hr c
  rwa [h0] at h

end BVTheory
