import Canon.CGP.GradedStateSpace
import Canon.Lemmas.CGP.EmptySumGluing
import Canon.Lemmas.CGP.EmptyUnion
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.CGP.IdentityUnion
import Canon.Lemmas.CGP.RightUnit
import Canon.Lemmas.CGP.UnionCongr
import Canon.Lemmas.CGP.UnionUnique
import Canon.Lemmas.CGP.Union.Exists
import Canon.Lemmas.CGP.UnitBall.Witness
import Canon.Lemmas.CGP.UnitValue.PantsValue

/-!
# The graded map of an identity cylinder

Two facts about the graded vector spaces of decorated surfaces which counterexamples rest on.

## Main results

* `CGP.IsGradedStateMap.of_isMappingCylinder_refl`: the identity is the map `𝕍` of every identity
  cylinder.
* `CGP.nontrivial_stateSpace_empty_sum_sphere`: at the odd levels `r ≥ 2` the vector space of the
  empty surface beside the sphere of degree `0` is not zero.
-/

noncomputable section

namespace CGP

open scoped Manifold ContDiff
open BordismB CategoryTheory QuantumGroup.UnrolledSl2

variable {r : ℕ} [NeZero r]

/-- The identity is the map `𝕍` of an identity cylinder. -/
theorem IsGradedStateMap.of_isMappingCylinder_refl {S : DecoratedSurface r}
    {M : DecoratedCobordism S S}
    (hM : M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)) :
    IsGradedStateMap M (𝟙 (GradedStateSpace S)) := fun m => by
  obtain ⟨I₀, hI₀⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (sphere r (-m))
  refine ⟨(DecoratedCobordism.exists_isDisjointUnion M I₀).elim fun X hX => ⟨I₀, X, hI₀, hX⟩,
    fun I X hI hX => ⟨LinearMap.id, fun E _ W Y hY => ?_, fun x => rfl⟩⟩
  obtain ⟨X₀, hX₀, hglue⟩ :=
    DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right (S.sum (sphere r (-m)))
  refine (Submodule.Quotient.eq _).2 ?_
  simp only [stateKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  rintro _ _ ⟨z, hz⟩
  rw [map_sub]
  erw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]
  rw [one_smul, one_smul, sub_eq_zero]
  exact ((hz ⟨⟨E, ‹_›⟩, W⟩).2 Y ((hglue E W).isDiffeomorphic
    (hY.congr_isDisjointUnion hX (hM.isDisjointUnion_refl hI hX₀)))).symm

/-- At the odd levels `r ≥ 2` the vector space of the empty surface beside the sphere of degree
`0` is not zero. -/
theorem nontrivial_stateSpace_empty_sum_sphere (hr : Odd r) (hr2 : 2 ≤ r) :
    Nontrivial (StateSpace r ((DecoratedSurface.empty r).sum (sphere r (-0)))) := by
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      (sphere r 0).surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have h4 : ¬ 4 ∣ r := fun h =>
    Nat.not_even_iff_odd.2 hr (even_iff_two_dvd.2 (dvd_trans ⟨2, rfl⟩ h))
  obtain ⟨B, N, Z, v, hZ, hv, hv0⟩ := UnitBall.exists_isGluing_isValue_ne_zero hr hr2
  obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (DecoratedSurface.empty r)
  have hIe : IsEmpty I.toBordismB.carrier := hI.isEmpty
  have hIw : I.weight = 0 := by
    obtain ⟨ψ, -, -, -, hw⟩ := hI
    exact hw
  obtain ⟨Y, -, hY0⟩ :=
    StateSpace.exists_isDisjointUnion_mk_ne_zero_of_isEmpty hr2 h4 hZ hv hv0 hIw
  rw [neg_zero]
  exact ⟨⟨StateSpace.of Y, 0, hY0⟩⟩

end CGP
