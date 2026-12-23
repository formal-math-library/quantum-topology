/-
Density of the projective unitary representation of a positive form.
-/
import Canon.Bridge.Proofs.BHMV.SplittingFinite
import Canon.Bridge.Proofs.WRT.SO3Density.CurvePairs
import Canon.Bridge.Proofs.WRT.SO3Density.DenseImage
import Canon.Bridge.Proofs.WRT.SO3Density.TopColour
import Canon.Bridge.Proofs.WRT.SO3Form.Meridians
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.Transport

/-!
# Density for a positive form

At an odd prime index the space of a splitting is finite-dimensional, and in an orthonormal basis
of a form of the theory the implementers give a homomorphism to the projective unitary group
with dense image.

## Main results

* `WRT.HeegaardSplitting.exists_denseRange_of_form`
-/

noncomputable section

open Set Function Polynomial Matrix
open scoped Manifold ContDiff
open Skein
open WRT.LarsenWang (colourValue IsTorusPair)

namespace WRT.HeegaardSplitting

attribute [local instance 10000] ContMDiffAdd.toIsManifold chartedSpaceSelf

/-- **The projective representation of a positive form has dense image.** -/
theorem exists_denseRange_of_form {m : ℕ} (hp : (2 * m + 1).Prime) (h5 : 5 ≤ 2 * m + 1) {g : ℕ}
    (hg : 2 ≤ g) {A : ℂˣ} (hA : IsPrimitiveRoot A (2 * (2 * m + 1)))
    {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (Sg : Surface.ClosedOriented S g)
    (s : HeegaardSplitting Sg.orientation g)
    {B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (hB : IsBHMVHermitianForm s (2 * m + 1) A B) {n : ℕ}
    {b : Module.Basis (Fin n) ℂ (BHMVSpace s ℂ A)}
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) :
    ∃ φ : Surface.Mod Sg.orientation (∅ : Set S) →*
        Matrix.unitaryGroup (Fin n) ℂ ⧸ Subgroup.center (Matrix.unitaryGroup (Fin n) ℂ),
      (∀ f (U : Matrix.unitaryGroup (Fin n) ℂ),
        (∃ T, Intertwines s A f T ∧
            LinearMap.toMatrix b b T.toLinearMap = U) ↔
          (QuotientGroup.mk U : _ ⧸ Subgroup.center (Matrix.unitaryGroup (Fin n) ℂ)) =
            φ (QuotientGroup.mk f)) ∧
      DenseRange φ := by
  have : CompactSpace S := Sg.isOfType.compactSpace
  have hm : 1 ≤ m := by omega
  have hAc : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)) := IsPrimitiveRoot.coe_units_iff.2 hA
  have hM : IsMirrorForm s A B := ⟨hB.2.1, fun L L' h => s.form_adjoint hB L L' h⟩
  obtain ⟨ρ, hρ, hsurj⟩ := s.exists_surjective_algHom_skeinOperator (by omega) hAc
  obtain ⟨c, hc, htw⟩ := Sg.exists_humphriesSystem (by omega)
  choose! τ hτ using htw
  have hsm : ∀ i ∈ Surface.humphriesIndices g, Surface.IsSmoothLoop (𝓡 2) (c i) := fun i hi => by
    obtain ⟨e, he, -, -, -, hcore, -⟩ :=
      Surface.exists_band_of_isDehnTwist (hτ i hi) isOpen_univ (subset_univ _)
    rw [← hcore]
    exact isSmoothLoop_range_curve (he.parallel 0)
  have htop := adjoin_humphriesSystem_eq_top (R := ℂ) (by omega) Sg
    (HeegaardSplitting.isUnit_sq_sub_inv_sq hm hAc) hc hsm
  have hgen := Surface.DehnLickorish.closure_twists_eq_top Sg (by omega) hc hτ
  obtain ⟨φ, hφ⟩ := exists_projectiveUnitary_hom hM hb hρ hsurj
    (s.exists_implementer hρ hm hAc hc hsm htop hτ hgen)
  choose a ha using fun i hi => (hsm i hi).exists_simpleClosedCurve
  refine ⟨φ, hφ, denseRange_of_curveOperators hM hb hρ hsurj hp h5 hAc hg hc hsm htop hτ hφ
    (fun i hi j hj h => ?_) (fun i hi j hj h => ?_) ?_⟩
  · have e := isTorusPair_crossOnce hρ hm hAc hM hb (a := a i hi) (a' := a j hj)
      (by rw [ha i hi, ha j hj]; exact hc.crossOnce i hi j hj h)
      (φ := τ i) (φ' := τ j) (by rw [ha i hi]; exact hτ i hi) (by rw [ha j hj]; exact hτ j hj)
    rwa [ha i hi, ha j hj] at e
  · rcases eq_or_ne i j with rfl | hij
    · exact Commute.refl _
    refine Commute.of_map (f := (Matrix.toLpLinAlgEquiv (n := Fin n) (R := ℂ) 2))
      (Matrix.toLpLinAlgEquiv (n := Fin n) (R := ℂ) 2).injective ?_
    have e := commute_curve_of_disjoint (b := b) (ρ := ρ) (a := a i hi) (a' := a j hj)
      (by rw [ha i hi, ha j hj]; exact hc.disjoint i hi j hj hij h)
    rwa [ha i hi, ha j hj] at e
  · have h1 : 1 ∈ Surface.humphriesIndices g := by
      rw [Surface.humphriesIndices, if_pos hg, Finset.mem_range]
      omega
    obtain ⟨v, hv0, hv⟩ := exists_top_eigen (b := b) hρ hm hAc hc hsm htop hτ hgen (by omega)
      (a 1 h1) (by rw [ha 1 h1]; exact hc.isNonseparatingCurve 1 h1)
    rw [ha 1 h1] at hv
    exact ⟨1, h1, v, hv0, hv⟩

end WRT.HeegaardSplitting
