/-
The cylinders over closed orbits are holomorphic for every tamed structure.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Cylinder
import Canon.Lemmas.GaugeAnalysis.CompatibleStructure

/-!
# Cylinders over closed orbits

A tamed structure takes the direction of the line to the Reeb field.  So the cylinder over a closed
orbit is a holomorphic curve for each of these structures.

## Main result

* `EmbeddedContact.isTamedCurve_orbitCylinder`, `EmbeddedContact.exists_isTamedCurve_cylinder`
-/

open FarFloer.Taubes Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The cylinder over a closed orbit** is a curve for every tamed structure. -/
theorem isTamedCurve_orbitCylinder (hα : IsContactForm o α) (hX : IsTamedStructure α X) {γ : ℝ → M}
    {T : ℝ} (hγ : IsReebOrbit α γ T) : (orbitCylinder γ T).IsTamedCurve α X ∧
      (orbitCylinder γ T).image = univ ×ˢ range γ ∧
      (orbitCylinder γ T).HasEnds α (.single (range γ) 1) (.single (range γ) 1) := by
  obtain ⟨J, hJ⟩ := GaugeAnalysis.exists_isCompatibleStructure hα
  obtain ⟨hu, hi, he⟩ := isCurve_orbitCylinder hα hJ hγ
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := hu.isTamedCurve hα hJ
  refine ⟨⟨h1, h2, h3, h4, h5, fun z hz h => ?_, h7⟩, hi, he⟩
  obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
  let t : ℝ := (cylinderLog T w w).im
  let R : Space := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)
  have ht : ((orbitCylinder γ T).map (w : OnePoint ℂ)).2 = γ t :=
    congrArg Prod.snd (eventually_orbitCylinder_map hγ.1 hγ.2.2.1 hw).self_of_nhds
  have hd (h : ℂ) : curveDeriv (orbitCylinder γ T) (w : OnePoint ℂ) h =
      (T / (2 * Real.pi * w) * h).re • ((1 : ℝ), (0 : Space)) +
        (T / (2 * Real.pi * w) * h).im • ((0 : ℝ), R) := by
    refine Prod.ext ?_ ?_
    · refine (heightDeriv_orbitCylinder hγ.1 hγ.2.2.1 hw h).trans ?_
      simp
    · refine (projDeriv_orbitCylinder hγ.1 hγ.2.2.1 hγ.2.1.1 hw h).trans ?_
      simp
      rfl
  have hR : X (γ t) (1, 0) = (0, R) := Prod.ext (hX.apply_height _).1
    ((Reeb.existsUnique_isReebVector hα _).unique (hX.apply_height _).2 (hγ.2.1.2 t))
  have hR' : X (γ t) (0, R) = -(1, 0) := by rw [← hR, hX.apply_apply]
  rw [ht, hd, hd, map_add, map_smul, map_smul, hR, hR', mul_left_comm, Complex.I_mul_re,
    Complex.I_mul_im]
  module

/-- There is a curve whose image is the cylinder over a given closed orbit. -/
theorem exists_isTamedCurve_cylinder (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    {C : Set M} (hC : C ∈ reebOrbits α) :
    ∃ w : Parametrisation M, w.IsTamedCurve α X ∧ w.image = univ ×ˢ C ∧
      w.HasEnds α (.single C 1) (.single C 1) := by
  obtain ⟨γ, T, hγ, rfl⟩ := hC
  exact ⟨_, isTamedCurve_orbitCylinder hα hX hγ⟩

end EmbeddedContact
