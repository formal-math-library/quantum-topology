/-
One knot complex for a pair of surgeries related by an orientation-preserving homeomorphism.
-/
import Canon.DehnSurgery.Cosmetic.Proofs.BoyerLines
import Canon.KnotFloer.MappingCone.Proofs.Rational
import Canon.Lemmas.KnotFloer.HatCone.ZeroLabel
import Canon.Lemmas.KnotFloer.PlusCone.AlexanderMoments
import Canon.Lemmas.KnotFloer.PlusCone.SurgeryEuler
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.Invariance.Proofs.SpinPlusInvariance

/-!
# The complex of a pair of homeomorphic surgeries

By the rational surgery formula, for one diagram and one path, the classes of two homeomorphic
surgeries correspond with isomorphic relatively graded homology of their cones.  With the
theorem of Boyer and Lines this is all that the theorems on purely cosmetic surgeries use.

## Main results

* `FarFloer.Cosmetic.exists_pairComplex`: the complex of two homeomorphic surgeries.
* `FarFloer.Cosmetic.exists_oppositeComplex`: for slopes of opposite signs, with `V₀ = 0` and
  `v̂₀ = ĥ₀`.
-/

noncomputable section

open HeegaardFloer KnotFloer FloerAnalysis
open scoped Manifold ContDiff Polynomial
open Metric (sphere)
open FurtherProofs.RationalSurgery.FloerAnalysis FurtherProofs.RationalSurgery.HeegaardFloer
  FurtherProofs.RationalSurgery.KnotFloer

namespace FarFloer.Cosmetic

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {oM' : Manifold.Orientation (𝓡 3) M'}

/-- **The complex of two homeomorphic surgeries.**  For one complex of the knot the cones of the
classes of the two surgeries correspond, and if the slopes differ then `Δ''(1) = 0`, read as the
second moment of the complex. -/
theorem exists_pairComplex (hT : T.IsZeroFramed) {p p' q q' : ℤ} (hp : p ≠ 0) (hp' : p' ≠ 0)
    (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p')
      (fun _ => q') oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) :
    ∃ (G : Type) (C : KnotComplex G) (hC : HasFlipEquivalence C),
      GridConcordance.IsHatKnotComplex K (SurgeryFormula.knotColumn C) ∧
      SurgeryFormula.HasSphereColumn C ∧
      PlusCone.eulerMoment C 0 = 1 ∧ PlusCone.eulerMoment C 1 = 0 ∧
      (p * q' ≠ p' * q → PlusCone.eulerMoment C 2 = 0) ∧
      ∃ π : Fin p.natAbs ≃ Fin p'.natAbs, ∀ i : Fin p.natAbs,
        HasRelativelyGradedEquiv (R := ZMod 2)
          (coneHomologyDegree C hC (fun k => ((i : ℤ) + p * k) / q) 1)
          (coneHomologyDegree C hC (fun k => ((π i : ℤ) + p' * k) / q') 1) := by
  classical
  obtain ⟨N, N', hN, hN', hd⟩ := exists_closed_models hM hM' he
  have := hN.pathConnectedSpace_of_sphere
  have := hN'.pathConnectedSpace_of_sphere
  obtain ⟨D₀, z₀, hg, hK₀⟩ := SurgeryFormula.exists_isSecondBasepoint K
  obtain ⟨_, _, _, _, hknot⟩ := SurgeryFormula.exists_knotComplex_invariant
    hatComplex_equivalent_tensor_vPower_proved exists_minusComplex_invariant_proved K
  obtain ⟨-, t, ht, hcone⟩ := exists_bijective_rationalSurgery_proved K T hT p q hp hq
    (Int.isCoprime_iff_gcd_eq_one.1 (isCoprime_slope hM)) N.carrier N.orientation hN
  obtain ⟨-, t', ht', hcone'⟩ := exists_bijective_rationalSurgery_proved K T hT p' q' hp' hq'
    (Int.isCoprime_iff_gcd_eq_one.1 (isCoprime_slope hM')) N'.carrier N'.orientation hN'
  obtain ⟨J, hJ, hJ', hJc⟩ := FlavourLevels.exists_path_and D₀ (hcone D₀ z₀ hg hK₀)
    (FlavourLevels.holdsForGenericPath_and D₀ (hcone' D₀ z₀ hg hK₀)
      (hknot K (.of_eq rfl) D₀ z₀ hg hK₀))
  obtain ⟨⟨C, hC⟩, hJ⟩ := hJ
  obtain ⟨hflip, -, hpieces⟩ := hJ C hC
  obtain ⟨_, -, hpieces'⟩ := hJ'.2 C hC
  obtain ⟨-, hcolumn, hcol, -⟩ := hJc.2 C hC
  obtain ⟨h0, h1, Δ, hΔ, h2⟩ := PlusCone.eulerMoment_of_isKnotComplex hC
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨f, hf⟩ :=
    exists_equiv_isSpinPlusHomology_invariant (hN'.isRationalHomologySphere hT hp') hd
  let π : Fin p.natAbs ≃ Fin p'.natAbs :=
    (Equiv.ofBijective t ht).trans (f.trans (Equiv.ofBijective t' ht').symm)
  have hequiv : ∀ i : Fin p.natAbs, HasRelativelyGradedEquiv (R := ZMod 2)
      (coneHomologyDegree C hflip (fun k => ((i : ℤ) + p * k) / q) 1)
      (coneHomologyDegree C hflip (fun k => ((π i : ℤ) + p' * k) / q') 1) := fun i => by
    refine hf (t i) _ _ _ _ (hpieces i) ?_
    have h := hpieces' (π i)
    rwa [show t' (π i) = f (t i) from (Equiv.ofBijective t' ht').apply_symm_apply _] at h
  refine ⟨_, C, hflip, hcolumn, hcol, h0, h1, fun hne => ?_, π, hequiv⟩
  rcases Int.natAbs_eq_natAbs_iff.1 (Fin.equiv_iff_eq.1 ⟨π⟩) with h | h
  · subst h
    rw [gamma_eq_zero hM hM' hT hp (fun h => hne (by rw [h])) he hΔ, Int.cast_eq_zero] at h2
    exact h2
  · obtain rfl : p' = -p := by omega
    rw [gamma_eq_zero hM (r := -q') (hM'.neg_coefficients fun _ =>
      Or.inr ⟨(neg_neg _).symm, rfl⟩) hT hp (fun h => hne (by rw [h]; ring)) he hΔ,
      Int.cast_eq_zero] at h2
    exact h2

/-- **The complex of two homeomorphic surgeries with slopes of opposite signs.**  The moments are
those of the unknot, `V₀ = 0` and the two functionals on the hook of zero agree. -/
theorem exists_oppositeComplex (hT : T.IsZeroFramed) {P q q' : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q)
    (hq' : 1 ≤ q')
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (P : ℤ))
      (fun _ => (q : ℤ)) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => -(P : ℤ))
      (fun _ => (q' : ℤ)) oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) :
    ∃ (G : Type) (C : KnotComplex G) (hC : HasFlipEquivalence C)
      (hcol : SurgeryFormula.HasSphereColumn C),
      GridConcordance.IsHatKnotComplex K (SurgeryFormula.knotColumn C) ∧
      PlusCone.eulerMoment C 0 = 1 ∧ PlusCone.eulerMoment C 1 = 0 ∧
      PlusCone.eulerMoment C 2 = 0 ∧ PlusCone.vee C 0 = 0 ∧
      HatCone.vHat hcol 0 = HatCone.hHat hcol hC 0 ∧
      ∃ π : Fin P ≃ Fin P, ∀ i : Fin P,
        HasRelativelyGradedEquiv (R := ZMod 2)
          (coneHomologyDegree C hC (fun k => ((i : ℤ) + P * k) / q) 1)
          (coneHomologyDegree C hC (fun k => ((π i : ℤ) + -(P : ℤ) * k) / q') 1) := by
  obtain ⟨G, C, hC, hmodel, hcol, h0, h1, h2, π, hπ⟩ :=
    exists_pairComplex hT (by omega) (by omega) (by omega) (by omega) hM hM' he
  have hne : (P : ℤ) * q' ≠ -(P : ℤ) * q := by
    have : (0 : ℤ) < (P : ℤ) * q' := mul_pos (by omega) (by omega)
    have : (0 : ℤ) ≤ (P : ℤ) * q := by positivity
    rw [neg_mul]
    omega
  let π' : Fin P ≃ Fin P :=
    (finCongr (Int.natAbs_natCast P).symm).trans (π.trans (finCongr (by simp)))
  have hπ' : ∀ i : Fin P, HasRelativelyGradedEquiv (R := ZMod 2)
      (coneHomologyDegree C hC (fun k => ((i : ℤ) + P * k) / q) 1)
      (coneHomologyDegree C hC (fun k => ((π' i : ℤ) + -(P : ℤ) * k) / q') 1) := fun i =>
    hπ (finCongr (Int.natAbs_natCast P).symm i)
  obtain ⟨hV, hbot⟩ :=
    PlusCone.vee_eq_zero_and_bottom_eq_of_equiv hC hcol h0 h1 (h2 hne) hP hq hq' π' hπ'
  exact ⟨G, C, hC, hcol, hmodel, h0, h1, h2 hne, hV,
    HatCone.vHat_zero_eq_hHat_zero hcol hC (by omega) (by omega) hbot.1, π', hπ'⟩

end FarFloer.Cosmetic

end
