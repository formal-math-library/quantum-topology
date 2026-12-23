import Canon.Lemmas.Checks.QuantumRep.MarkedStructure
import Canon.Lemmas.Manifold.QuotientManifold
import Canon.Lemmas.FurtherProofs.LaszloRoute.HalfPlaneFamily

/-!
# The Riemann surface of a marked complex structure

* `Checks.MarkedStructure.exists_isUniformisation`: every point of Teichmüller space is that of a
  compact Riemann surface, the quotient of the upper half-plane.
-/

open FlatConnection LaszloRoute QuantumRep.SUn UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace Checks.MarkedStructure

/-- **Every point of Teichmüller space is the marked complex structure of a closed Riemann
surface**, the quotient of the upper half-plane by its values. -/
theorem exists_isUniformisation {g : ℕ} (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace ℂ M) (_ : RiemannSurface M)
      (q : ℍ → M), CompactSpace M ∧ IsUniformisation h q := by
  have := hh.2.2.1
  obtain ⟨hfree, K, hK, hcov⟩ := isTeichmullerPoint_action hg hh
  have : IsCancelSMul h.range ℍ := isCancelSMul_iff_eq_one_of_smul_eq.2 fun a z hz =>
    Subtype.ext (hfree a a.2 z hz)
  let q : ℍ → MulAction.orbitRel.Quotient h.range ℍ := Quotient.mk _
  have hq : IsQuotientCoveringMap q h.range :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have hsm (a : h.range) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω fun z : ℍ => a • z :=
    UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.toGL a.1) (by simp)
  refine ⟨_, inferInstance, inferInstance,
    { toIsManifold := MulAction.isManifold_orbitRelQuotient hsm, toT2Space := inferInstance }, q,
    ⟨?_⟩, hq.isCoveringMap, hq.surjective,
    (MulAction.isLocalDiffeomorph_quotientMk hsm).contMDiff.mdifferentiable (by simp),
    fun z w => ?_⟩
  · convert hK.image hq.continuous
    refine (Set.eq_univ_of_forall fun y => ?_).symm
    obtain ⟨z, rfl⟩ := hq.surjective y
    obtain ⟨a, ha, hz⟩ := hcov z
    exact ⟨_, hz, hq.map_smul ⟨a, ha⟩⟩
  · rw [eq_comm, hq.apply_eq_iff_mem_orbit, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨⟨_, x, hx⟩, ha⟩ => ⟨x, hx ▸ ha⟩, fun ⟨x, hx⟩ => ⟨⟨_, x, rfl⟩, hx⟩⟩

end Checks.MarkedStructure
