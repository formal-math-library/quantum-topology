/-
Cosmetic surgeries of opposite signs force τ = 0, from the surgery formula.
-/
import Canon.Bridge.Proofs.DehnSurgery.CosmeticSlopes
import Canon.Bridge.Proofs.DehnSurgery.DedekindEquality
import Canon.Bridge.Proofs.Lescop.GeneralSlope
import Canon.FloerAnalysis.ExtraBasepoints.Proofs
import Canon.FloerAnalysis.MinusComplex.Proofs
import Canon.HeegaardFloer.RelativeGrading
import Canon.KnotFloer.MappingConeHomology
import Canon.KnotFloer.Tau.Proofs.OfTriangles
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.GridConcordance.Hat.ModelConsequences
import Canon.Lemmas.KnotFloer.HatCone.KnotColumn
import Canon.Lemmas.KnotFloer.PlusCone.AlexanderMoments
import Canon.Lemmas.KnotFloer.PlusCone.SurgeryEuler
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.KnotComplexInvariance
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.KnotDiagramExists
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.SpinPlusInvariance
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold3.SurgeryRationalHomologySphere

/-!
# The theorem of Ni and Wu on `τ`, slopes of opposite signs

Let the surgeries `P / q` and `-P / q'` on a knot be related by an orientation-preserving
homeomorphism.  The theorem of Boyer and Lines gives `Δ''(1) = 0`, and the
rational surgery formula, for one diagram and one path, makes the cones of the two slopes
correspond as relatively graded modules; so the sums of the corrections agree and `τ = 0`.

The rational surgery formula is a hypothesis.  The invariance of the relatively graded `HF⁺` of
rational homology spheres, the diagram of the knot, the column of its complex as a model of the
hat complex and the agreement of `τ` with grid diagrams are proved.

## Main results

* `DehnSurgery.isTau_iff_eq_zero_of_opposite_surgeries`
* `DehnSurgery.isTau_iff_eq_zero_of_mul_neg`
-/

noncomputable section

open HeegaardFloer KnotFloer FloerAnalysis
open scoped Manifold ContDiff Polynomial

namespace DehnSurgery

open Metric (sphere)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {oM' : Manifold.Orientation (𝓡 3) M'}

variable
  (hformula : ∀ p q : ℤ, p ≠ 0 → 1 ≤ q → Int.gcd p q = 1 →
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      (o : Manifold.Orientation (𝓡 3) Y),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q)
        o →
      ∃ t : Fin p.natAbs → Manifold.VectorFieldClass (𝓡 3) Y, Function.Bijective t ∧
        ∀ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface), 0 < D.genus →
          IsSecondBasepoint K D z → HoldsForKnotComplex K D z fun C =>
            ∃ hC : HasFlipEquivalence C, ∀ i : Fin p.natAbs, IsSpinPlusHomology o (t i)
              (coneHomologyDegree C hC (fun k => ((i : ℤ) + p * k) / q) 1))

include hformula

/-- **Ni and Wu's theorem for slopes `P / q` and `-P / q'`**, from the surgery formula:
homeomorphic oriented surgeries give `τ = 0`. -/
theorem isTau_iff_eq_zero_of_opposite_surgeries
    (hT : T.IsZeroFramed) {P q q' : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (P : ℤ))
      (fun _ => (q : ℤ)) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => -(P : ℤ))
      (fun _ => (q' : ℤ)) oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) :
    ∀ n : ℤ, IsTau K n ↔ n = 0 := by
  classical
  let S : BordismB.ClosedOrientedManifold 3 :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery S T hM.2.1
    (p := fun _ => (P : ℤ)) (q := fun _ => (q : ℤ)) fun _ => hM.isCoprime_coefficients
  obtain ⟨N', hN'⟩ := Manifold3.exists_closed_isOrientedDehnSurgery S T hM'.2.1
    (p := fun _ => -(P : ℤ)) (q := fun _ => (q' : ℤ)) fun _ => hM'.isCoprime_coefficients
  have hd := hM.diffeomorphic_of_homeomorphPreserves hM' N N' hN hN' he
  have := hN.pathConnectedSpace_of_sphere
  have := hN'.pathConnectedSpace_of_sphere
  obtain ⟨D₀, z₀, hg, hK₀⟩ := SurgeryFormula.exists_isSecondBasepoint K
  obtain ⟨_, _, _, _, hknot⟩ := SurgeryFormula.exists_knotComplex_invariant
    hatComplex_equivalent_tensor_vPower_proved exists_minusComplex_invariant_proved K
  obtain ⟨t, ht, hcone⟩ := hformula P q (by omega) (by omega)
    (Int.isCoprime_iff_gcd_eq_one.1 hM.isCoprime_coefficients) N.carrier N.orientation hN
  obtain ⟨t', ht', hcone'⟩ := hformula (-P) q' (by omega) (by omega)
    (Int.isCoprime_iff_gcd_eq_one.1 hM'.isCoprime_coefficients) N'.carrier N'.orientation hN'
  obtain ⟨J, hJ, hJ', hJc⟩ := FlavourLevels.exists_path_and D₀ (hcone D₀ z₀ hg hK₀)
    (FlavourLevels.holdsForGenericPath_and D₀ (hcone' D₀ z₀ hg hK₀)
      (hknot K (.of_eq rfl) D₀ z₀ hg hK₀))
  obtain ⟨⟨C, hC⟩, hJ⟩ := hJ
  obtain ⟨hflip, hpieces⟩ := hJ C hC
  obtain ⟨_, hpieces'⟩ := hJ'.2 C hC
  obtain ⟨-, hcolumn, hcol, -⟩ := hJc.2 C hC
  obtain ⟨h0, h1, Δ, hΔ, h2⟩ := PlusCone.eulerMoment_of_isKnotComplex hC
  have hneg : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (P : ℤ))
      (fun _ => -(q' : ℤ)) oM' :=
    hM'.neg_coefficients fun _ => Or.inr ⟨(neg_neg _).symm, rfl⟩
  rw [hM.gamma_eq_zero hneg hT (by omega) (by omega) he hΔ,
    Int.cast_eq_zero] at h2
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨f, hf⟩ := exists_equiv_isSpinPlusHomology_invariant
    (hN'.isRationalHomologySphere hT (show -(P : ℤ) ≠ 0 by omega)) hd
  let π : Fin P ≃ Fin P :=
    (finCongr (Int.natAbs_natCast P).symm).trans <| (Equiv.ofBijective t ht).trans <| f.trans <|
      (Equiv.ofBijective t' ht').symm.trans (finCongr (by simp))
  have hequiv : ∀ i : Fin P, HasRelativelyGradedEquiv (R := ZMod 2)
      (coneHomologyDegree C hflip (fun n => ((i : ℤ) + P * n) / q) 1)
      (coneHomologyDegree C hflip (fun n => ((π i : ℤ) + -(P : ℤ) * n) / q') 1) := fun i => by
    refine hf (t (finCongr (Int.natAbs_natCast P).symm i)) _ _ _ _ ?_ ?_
    · simpa using hpieces (finCongr (Int.natAbs_natCast P).symm i)
    · have := hpieces' ((Equiv.ofBijective t' ht').symm
        (f (t (finCongr (Int.natAbs_natCast P).symm i))))
      rw [show t' _ = _ from (Equiv.ofBijective t' ht').apply_symm_apply _] at this
      simpa [π] using this
  obtain ⟨n, G, hG⟩ := hcolumn.1
  obtain ⟨⟨τ, hτG⟩, hτ⟩ := forall_exists_isHatTau_and_isTau_iff_of_triangles
    (fun M Δ z hM hz hv => HS.holdsForGenericPaths_triangleFacts
      (triangles_and_associativity_proved M Δ z hz hM hv).2.2) K G hG
  have hleast := (HatCone.isLeast_columnPart_iff_knotColumn C τ).2
    ((hcolumn.isHatTau_iff hG τ).1 hτG)
  obtain ⟨-, -, rfl⟩ :=
    PlusCone.tau_eq_zero_of_equiv hflip hcol h0 h1 h2 hP hq hq' π hequiv hleast
  have hzero := (hcolumn.isHatTau_iff hG 0).1 hτG
  intro m
  refine ((hτ m).trans (hcolumn.isHatTau_iff hG m)).trans ⟨fun h => IsLeast.unique h hzero, ?_⟩
  intro hm
  subst hm
  exact hzero

/-- **Ni and Wu's theorem for slopes `p / q` and `p / r` with `q r < 0`**, from the surgery
formula. -/
theorem isTau_iff_eq_zero_of_mul_neg (hT : T.IsZeroFramed) {p q r : ℤ} (hp : p ≠ 0)
    (hqr : q * r < 0)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => r) oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) : ∀ n : ℤ, IsTau K n ↔ n = 0 := by
  wlog hpos : 0 < p generalizing p q r
  · refine this (p := -p) (q := -q) (r := -r) (by omega) (by rwa [neg_mul_neg])
      (hM.neg_coefficients fun _ => Or.inr ⟨rfl, rfl⟩)
      (hM'.neg_coefficients fun _ => Or.inr ⟨rfl, rfl⟩) (by omega)
  obtain ⟨P, rfl⟩ : ∃ P : ℕ, p = P := ⟨p.toNat, by omega⟩
  rcases mul_neg_iff.1 hqr with ⟨hq, hr⟩ | ⟨hq, hr⟩
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, q = a := ⟨q.toNat, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, r = -(b : ℤ) := ⟨(-r).toNat, by omega⟩
    exact isTau_iff_eq_zero_of_opposite_surgeries hformula hT
      (by omega) (by omega) (by omega) hM
      (hM'.neg_coefficients fun _ => Or.inr ⟨rfl, (neg_neg _).symm⟩) he
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, q = -(a : ℤ) := ⟨(-q).toNat, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, r = b := ⟨r.toNat, by omega⟩
    exact isTau_iff_eq_zero_of_opposite_surgeries hformula hT
      (by omega) (by omega) (by omega) hM'
      (hM.neg_coefficients fun _ => Or.inr ⟨rfl, (neg_neg _).symm⟩)
      (he.symm_of_isInteriorPoint fun y _ => BoundarylessManifold.isInteriorPoint)

end DehnSurgery

end
