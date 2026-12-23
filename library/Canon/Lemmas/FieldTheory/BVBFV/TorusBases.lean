/-
The residual fields of the torus in degree one have at least two coordinates.
-/
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing
import Canon.Lemmas.FieldTheory.BVBFV.TorusCohomology
import Canon.Lemmas.FieldTheory.BVBFV.WedgeIntegralLinear

/-!
# The rank of the torus in degree one

The cohomology of the torus in degree one is not zero, and its pairing with itself is alternating,
so dual bases have at least two elements there.

* `BVBFV.TorusModel.two_le_rank_one`.
-/

open Module Manifold Manifold.LocalCohomology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- The pairing of one-forms on a surface is antisymmetric. -/
theorem PolarisedManifold.wedgeIntegral_swap_one (P : PolarisedManifold 1)
    (α β : (x : P.M) → TangentSpace (𝓡∂ 2) x [⋀^Fin 1]→L[ℝ] ℝ) :
    P.wedgeIntegral α β = -P.wedgeIntegral β α := by
  have h : wedgeForms α β = wedgeForms ((-1 : ℝ) • β) α := by
    refine (wedgeForms_comm α β).trans ?_
    rw [mul_one, pow_one, wedgeForms_smul_left]
    rfl
  rw [wedgeIntegral, h, integral_wedgeForms_smul_left, neg_one_mul, wedgeIntegral]

/-- Dual bases of the torus have at least two elements in degree one. -/
theorem TorusModel.two_le_rank_one {gf : GaugeFixing torus} (c : ResidualBases gf) :
    2 ≤ c.rank 1 := by
  by_contra hr
  have : Nontrivial (torus.cohomologyA ((1 : Fin 3) : ℕ)) := nontrivial_cohomologyA_one
  have : Subsingleton (Fin (c.rank 1)) := Fin.subsingleton_iff_le_one.2 (by omega)
  obtain ⟨i⟩ : Nonempty (Fin (c.rank 1)) := (c.basisA 1).index_nonempty
  obtain ⟨Φ, hΦ⟩ := torus.exists_cohomologyPairing 1 1
  let α : torus.closedA 1 := gf.repA _ (c.basisA 1 i)
  let β : torus.closedB 1 := gf.repB _ (c.basisB 1 i)
  let α' : torus.closedB 1 := ⟨⟨α.1.1, α.1.2.1, fun y => y.elim⟩, α.2⟩
  let β' : torus.closedA 1 := ⟨⟨β.1.1, β.1.2.1, fun y => y.elim⟩, β.2⟩
  have h0 : Φ (torus.classB 1 α') (torus.classA 1 α) = 0 := by
    rw [hΦ]
    exact self_eq_neg.1 (torus.wedgeIntegral_swap_one α.1.1 α.1.1)
  have h1 : torus.classA 1 β' =
      (c.basisA 1).repr (torus.classA 1 β') i • torus.classA 1 α := by
    refine ((c.basisA 1).sum_repr (torus.classA 1 β')).symm.trans ?_
    rw [Fintype.sum_subsingleton _ i]
    exact congrArg _ (gf.classA_repA _ _).symm
  have h2 : torus.wedgeIntegral β.1.1 α.1.1 = 1 := (c.duality 1 i i).trans (if_pos rfl)
  rw [torus.wedgeIntegral_swap_one] at h2
  have h3 : torus.wedgeIntegral α.1.1 β.1.1 = 0 := by
    refine (hΦ α' β').symm.trans ?_
    rw [h1, map_smul, h0, smul_zero]
  rw [h3] at h2
  norm_num at h2

end BVBFV
