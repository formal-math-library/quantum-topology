/-
The framings that orientation data choose from are the orientations of capping planes.
-/
import Canon.FloerApplications.TaubesIsomorphism.Orientation
import Canon.Lemmas.FloerApplications.Taubes.Capping.CappingPlane
import Canon.Lemmas.FloerApplications.Taubes.Orientation.CoverPotential
import Canon.Lemmas.Supplements.DeterminantLine.ComparedOrientations
import Canon.Lemmas.Manifold3.ReebReturn

/-!
# Orientation data orient capping planes

Hutchings and Taubes orient the operators on the planes that cap the ends of a curve.  Orientation
data choose framings of operators on cylinders instead.  These are the same choices.

## Main result

* `FarFloer.Taubes.OrientationData.exists_equiv_ray_planeOperator`
-/

open EmbeddedContact Manifold3
open Supplements.DeterminantLine
open Module (Ray)
open SingularInstanton (Border relSign)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} [T2Space M] (hα : IsContactForm o α)
  (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (d : OrientationData α J)
  {C : Set M} (hC : C ∈ reebOrbits α) {m : ℕ} (hm : 0 < m) {φ : ℝ → M → M} (hφ : IsReebFlow α φ)
  {x : M} (hx : x ∈ d.start C)
include hα hn hJ hC hm hφ hx

/-- The potential of a cover, in the frame of the data. -/
theorem OrientationData.asymptoticPotential_spec :
    Ends.IsSymmetricLoop (asymptoticPotential α J (d.frame C) φ x (m * d.period C)) ∧
      IsNondegeneratePotential (asymptoticPotential α J (d.frame C) φ x (m * d.period C)) := by
  obtain ⟨γ, hγ, rfl, h1⟩ := d.isReebOrbit C hC
  obtain ⟨h2, h3, h4⟩ := d.isFrame _ hC
  obtain rfl : γ 0 = x := Option.some_injective _ (h1.symm.trans hx)
  have h5 (t : ℝ) : φ t (γ 0) = γ t := (flow_trajectory hα hφ hγ.2.1 t 0).trans (by rw [add_zero])
  obtain ⟨hS, -, h6, -⟩ := Taubes.asymptoticPotential_spec hα hn hJ hφ h2 h3
    (fun t => h4 _ ⟨t, (h5 t).symm⟩) hγ.1 ((h5 _).trans hγ.2.2.1.eq) hm
  exact ⟨hS, h6⟩

/-- **The framings that orientation data choose from are the orientations of a capping plane.**
For a cover of a closed orbit these are the framings of the operator of the end with an even number
of added unknowns and vectors of compact support.  Up to relative sign one they are the orientations
of the determinant line `det (ker D) ⊗ (det (coker D))^*` of the Cauchy-Riemann operator `D` of a
plane that caps the end. -/
theorem OrientationData.exists_equiv_ray_planeOperator :
    ∃ (k : ℤ) (B : ℂ → ℂ →L[ℝ] ℂ) (u : CylinderField),
      IsCappingPlane (asymptoticPotential α J (d.frame C) φ x (m * d.period C)) k B u ∧
      ∃ e : Quot (fun b c : {b : Border CylinderField CylinderField //
          b.IsFraming (endOperator α J (d.frame C) φ x (m * d.period C)) cylinderFields
            cylinderFields cylinderForms ∧ Even b.m ∧
          ∀ j, ∃ R : ℝ, ∀ s t : ℝ, R < |s| → b.ψ j s t = 0} =>
        relSign (endOperator α J (d.frame C) φ x (m * d.period C)) cylinderFields cylinderFields
          cylinderForms b.1 c.1 = 1) ≃ Ray ℝ (Line (isLinearMap_planeOperator B) planeTargets),
        ∀ b o, IsInducedBy (planeBorder u b.1) o ↔ e (Quot.mk _ b) = o := by
  obtain ⟨hS, hnd⟩ := d.asymptoticPotential_spec hα hn hJ hC hm hφ hx
  obtain ⟨k, u, h1⟩ := exists_isCappingPlane hS
  obtain ⟨B, hB, hR, -⟩ := h1 _ hS
  obtain ⟨b, hbm, hbn, hb, hb'⟩ :=
    exists_even_isFraming_switched hS hnd (isSymmetricLoop_complexPart hS)
  have hQ : ∀ q ∈ cylinderForms, (fun f => -q f) ∈ cylinderForms := by
    rintro _ ⟨s, t, w, rfl⟩
    exact ⟨s, t, -w, rfl⟩
  refine ⟨k, B, u, hB, hR.exists_equiv_ray (isLinearMap_planeOperator B) ?_ hQ
    (fun b hb => ⟨hb.1, fun j => ?_⟩) (b := b) ⟨hb, hbm, hb'⟩ (i := ⟨0, hbn⟩)
    ⟨(Border.isFraming_negRow_iff hQ b _).2 hb, hbm, hb'⟩⟩
  · funext s t
    simp [cylinderOperator]
  · exact planeTarget_mem hB.isPeriodicField hB.ne_zero (isPeriodicField_of_mem (hb.1.1 j))
      (hb.2.2 j)

end FarFloer.Taubes
