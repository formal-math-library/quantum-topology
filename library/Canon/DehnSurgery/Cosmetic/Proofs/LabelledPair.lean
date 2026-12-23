/-
One knot complex for two diffeomorphic surgeries of opposite signs, with the labels of the classes.
-/
import Canon.DehnSurgery.Cosmetic.Proofs.BoyerLines
import Canon.Lemmas.KnotFloer.HatCone.ZeroLabel
import Canon.Lemmas.KnotFloer.PlusCone.SurgeryEuler
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.Proofs.LabelledFormula
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.Invariance.Proofs.SpinPlusInvariance

/-!
# The labelled complex of two diffeomorphic surgeries

For closed models of the surgeries of slopes `P / q` and `-P / q'` and an orientation-preserving
diffeomorphism between them, the rational surgery formula with labelled classes gives one complex
of the knot in which the cones of the classes that the diffeomorphism carries to each other have
isomorphic relatively graded homology.

## Main results

* `FarFloer.Cosmetic.exists_labelledOppositeComplex`: the complex with the namings of the classes.
-/

noncomputable section

open HeegaardFloer KnotFloer FloerAnalysis Manifold3 Manifold3.TunnelFilling FloerAnalysis.Surgery
  FloerAnalysis.Diag KnotFloer.SurgeryFormula
open Set Function
open scoped Manifold ContDiff Polynomial
open Metric (sphere)
open FurtherProofs.RationalSurgery.FarFloer.Cosmetic FurtherProofs.RationalSurgery.FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.HeegaardFloer FurtherProofs.RationalSurgery.KnotFloer
  FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

namespace FarFloer.Cosmetic

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- The hypothesis on a property of namings of the classes under which it holds of the naming in
the surgery formula: it holds of `i ↦ r (c - i)` for the residues `r` of every surgery diagram. -/
def HoldsForLabellings (T : Knot.Tube K) (q : ℕ) (p : ℤ) {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (o : Manifold.Orientation (𝓡 3) Y)
    (Ξ : (Fin p.natAbs → SmoothEulerStructure (𝓡 3) Y) → Prop) : Prop :=
  ∀ (G : SurgeryGeometry T q p) (Hb : Fin (G.t + 1) → ℝ → ℝ)
    (M : Fin (G.t + 1) → ℝ × ℝ → ℝ) (R : ℝ × ℝ → ℝ) (Hw : ℝ → ℝ), G.F.IsBandLifts Hb M →
    IsGapLift T (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ G.η (M G.F.μ) R →
    IsFractionalLift G.F G.a₀ G.δ₀ q p G.ε G.b (fun j θ => G.b + turnLevel q p G.ε j θ) G.γ
      (M G.F.μ) R Hw →
    ∀ (A₁ : AnalyticData G.knotPair) (A : AnalyticData G.surgeryPair)
      (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (ι : G.S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (hc₁ : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
        (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
        (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι)
      (U₁ U₂ : Set Y) (j : G.S → Y)
      (hc : IsComplexHeegaardDiagram o (G.t + 1) 1 U₁ U₂
        (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ G.F.lower i)
        (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ shiftedFamily G.F G.φ G.γ i) (fun _ => j G.p) j),
      (∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Y,
        IsSurgeryMap (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => (q : ℤ)) o g ∧
          j = g ∘ (level G.collar ∘ G.Φ)) →
      IsSecondBasepoint K (G.knotDiagram A₁ hc₁) G.F.zPoint →
      (G.surgeryDiagram A hc).IsAdmissible →
      ∀ r : ZMod p.natAbs → SmoothEulerStructure (𝓡 3) Y, Bijective r →
        (∀ i, (G.surgeryDiagram A hc).spinGenerators (r i) =
          {x | (q : ZMod p.natAbs) * surgeryLabel p.natAbs (shiftedFamily G.F G.φ G.γ)
            (update (fun k s => M k (s, shiftHeight G.φ s)) G.F.μ Hw) x.1 = i}) →
        ∀ c : ZMod p.natAbs, Ξ fun i => r (c - (i : ℕ))

/-- **The complex of two diffeomorphic surgeries of opposite signs, with the labels of the
classes.**  The classes that the diffeomorphism carries to each other have cones with isomorphic
homology, and both namings have every property that all labellings have. -/
theorem exists_labelledOppositeComplex (hT : T.IsZeroFramed) {P q q' : ℕ} (hP : 1 ≤ P)
    (hq : 1 ≤ q) (hq' : 1 ≤ q') (N N' : BordismB.ClosedOrientedManifold 3)
    (hN : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (P : ℤ))
      (fun _ => (q : ℤ)) N.orientation)
    (hN' : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => -(P : ℤ))
      (fun _ => (q' : ℤ)) N'.orientation)
    (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N'.carrier) (hΦ : N.orientation.Preserves N'.orientation Φ)
    {Ξ : (Fin ((P : ℤ).natAbs) → SmoothEulerStructure (𝓡 3) N.carrier) → Prop}
    (hΞ : HoldsForLabellings T q (P : ℤ) N.orientation Ξ)
    {Ξ' : (Fin ((-(P : ℤ)).natAbs) → SmoothEulerStructure (𝓡 3) N'.carrier) → Prop}
    (hΞ' : HoldsForLabellings T q' (-(P : ℤ)) N'.orientation Ξ') :
    ∃ (G : Type) (C : KnotComplex G) (hC : HasFlipEquivalence C)
      (hcol : SurgeryFormula.HasSphereColumn C),
      GridConcordance.IsHatKnotComplex K (SurgeryFormula.knotColumn C) ∧
      PlusCone.eulerMoment C 0 = 1 ∧ PlusCone.eulerMoment C 1 = 0 ∧
      PlusCone.eulerMoment C 2 = 0 ∧ PlusCone.vee C 0 = 0 ∧
      HatCone.vHat hcol 0 = HatCone.hHat hcol hC 0 ∧
      ∃ (t : Fin ((P : ℤ).natAbs) → SmoothEulerStructure (𝓡 3) N.carrier)
        (t' : Fin ((-(P : ℤ)).natAbs) → SmoothEulerStructure (𝓡 3) N'.carrier)
        (π : Fin P ≃ Fin P), Bijective t ∧ Bijective t' ∧ Ξ t ∧ Ξ' t' ∧ ∀ i : Fin P,
        IsCarriedBy Φ (t (finCongr (Int.natAbs_natCast P).symm i))
            (t' (finCongr (by simp) (π i))) ∧
          HasRelativelyGradedEquiv (R := ZMod 2)
            (coneHomologyDegree C hC (fun k => ((i : ℤ) + P * k) / q) 1)
            (coneHomologyDegree C hC (fun k => ((π i : ℤ) + -(P : ℤ) * k) / q') 1) := by
  classical
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := hN.pathConnectedSpace_of_sphere
  have := hN'.pathConnectedSpace_of_sphere
  obtain ⟨t, ht, hΞt, hcone⟩ := exists_rationalSurgery_of_labels hT (by omega) hq
    (isCoprime_slope hN).symm hN hΞ
  obtain ⟨t', ht', hΞt', hcone'⟩ := exists_rationalSurgery_of_labels hT (by omega) hq'
    (isCoprime_slope hN').symm hN' hΞ'
  obtain ⟨D₀, z₀, hg, hK₀⟩ := SurgeryFormula.exists_isSecondBasepoint K
  obtain ⟨_, _, _, _, hknot⟩ := SurgeryFormula.exists_knotComplex_invariant
    hatComplex_equivalent_tensor_vPower_proved exists_minusComplex_invariant_proved K
  obtain ⟨J, hJ, hJ', hJc⟩ := FlavourLevels.exists_path_and D₀ (hcone D₀ z₀ hg hK₀)
    (FlavourLevels.holdsForGenericPath_and D₀ (hcone' D₀ z₀ hg hK₀)
      (hknot K (.of_eq rfl) D₀ z₀ hg hK₀))
  obtain ⟨⟨C, hC⟩, hJ⟩ := hJ
  obtain ⟨hflip, hpieces⟩ := hJ C hC
  obtain ⟨_, hpieces'⟩ := hJ'.2 C hC
  obtain ⟨-, hcolumn, hcol, -⟩ := hJc.2 C hC
  obtain ⟨h0, h1, Δ, hΔ, h2⟩ := PlusCone.eulerMoment_of_isKnotComplex hC
  rw [gamma_eq_zero hN (r := -(q' : ℤ)) (hN'.neg_coefficients fun _ =>
    Or.inr ⟨(neg_neg _).symm, rfl⟩) hT (by omega) (by omega)
    (e := Φ.toHomeomorph) (Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => Φ.mdifferentiable (by simp) x) fun x _ => hΦ x) hΔ, Int.cast_eq_zero] at h2
  -- the classes carried to each other
  choose f hf using exists_isCarriedBy Φ
  choose g hg using exists_isCarriedBy Φ.symm
  let F : SmoothEulerStructure (𝓡 3) N.carrier ≃ SmoothEulerStructure (𝓡 3) N'.carrier :=
    ⟨f, g, fun s => (hg (f s)).eq _ (IsCarriedBy.symm Φ (hf s)),
      fun u => (hf (g u)).eq _ (IsCarriedBy.symm Φ.symm (hg u))⟩
  let π₀ : Fin (P : ℤ).natAbs ≃ Fin (-(P : ℤ)).natAbs :=
    (Equiv.ofBijective t ht).trans (F.trans (Equiv.ofBijective t' ht').symm)
  have hπ₀ : ∀ i, t' (π₀ i) = f (t i) := fun i =>
    (Equiv.ofBijective t' ht').apply_symm_apply _
  let π : Fin P ≃ Fin P :=
    (finCongr (Int.natAbs_natCast P).symm).trans (π₀.trans (finCongr (by simp)))
  have hY' := hN'.isRationalHomologySphere hT (show -(P : ℤ) ≠ 0 by omega)
  have hequiv : ∀ i : Fin P, HasRelativelyGradedEquiv (R := ZMod 2)
      (coneHomologyDegree C hflip (fun k => ((i : ℤ) + P * k) / q) 1)
      (coneHomologyDegree C hflip (fun k => ((π i : ℤ) + -(P : ℤ) * k) / q') 1) := fun i => by
    refine hasRelativelyGradedEquiv_of_isSpinPlusHomology hY'
      (isSpinPlusHomology_of_isCarriedBy hY' hΦ (hf _)
        (hpieces (finCongr (Int.natAbs_natCast P).symm i))) ?_
    rw [← hπ₀]
    exact hpieces' _
  obtain ⟨hV, hbot⟩ :=
    PlusCone.vee_eq_zero_and_bottom_eq_of_equiv hflip hcol h0 h1 h2 hP hq hq' π hequiv
  refine ⟨_, C, hflip, hcol, hcolumn, h0, h1, h2, hV,
    HatCone.vHat_zero_eq_hHat_zero hcol hflip (by omega) (by omega) hbot.1, t, t', π, ht, ht',
    hΞt, hΞt', fun i => ⟨?_, hequiv i⟩⟩
  have h := hf (t (finCongr (Int.natAbs_natCast P).symm i))
  rw [← hπ₀] at h
  exact h

end FarFloer.Cosmetic

end
