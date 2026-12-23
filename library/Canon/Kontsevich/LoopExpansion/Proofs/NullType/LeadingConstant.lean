import Canon.Bridge.Proofs.LMO.OmegaIntegral
import Canon.Lemmas.Tangle.Closure.Existence
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.KnotValue

/-!
# The term of degree zero of `ι_n` of a link with non-zero determinant

For a framed link whose linking matrix has non-zero determinant `Ω_n` begins with `|det| ^ n`, the
Århus integral beginning with `1`. As `Ω_n` is the class `[ι_n Ž]` times units, that class begins
with a number different from zero.

## Main results

* `SkeinStructure.NullType.trivalentWeight_component_zero_ne_zero`
-/

noncomputable section

open scoped Manifold ContDiff

open Jacobi Canon.FiniteType Canon.FiniteType.LMO

namespace SkeinStructure.NullType

/-- The class of a series in the truncated algebra begins with its term of degree zero. -/
theorem component_zero_truncatedEquiv_toTruncated (n : ℕ) (x : Space.Completed ℂ) :
    TruncatedTrivalentAlgebra.component ℂ n 0
        (Space.truncatedEquiv ℂ n (Space.Completed.toTruncated ℂ n x)) =
      Space.trivalentEquiv ℂ (GradedCompletion.component (Space.degreePart ℂ) 0 x) := by
  rw [Space.Completed.toTruncated_apply, Space.component_truncatedEquiv_mk ℂ n.zero_le, map_sum,
    Finset.sum_eq_single 0]
  · exact congrArg _ (Space.vertexProj_of_mem ℂ _ (GradedCompletion.component_mem 0 x))
  · intro j _ hj
    exact Space.vertexProj_of_mem_ne ℂ (by omega) (GradedCompletion.component_mem j x)
  · simp

/-- The class `[ι_n Ž]` of a framed link with non-zero linking determinant has a term of degree
zero different from zero. -/
theorem trivalentWeight_component_zero_ne_zero {n : ℕ} {A : Canon.SpatialFramedLink}
    {w : TruncatedTrivalentAlgebra ℂ n} (h : A.linkingMatrix.det ≠ 0) (hw : IsIotaValue n A w) :
    trivalentWeight ℂ (TruncatedTrivalentAlgebra.component ℂ n 0 w) ≠ 0 := by
  set L := Knot.IntFramedLink.ofPeriodOne A (Equiv.refl (Fin A.numComponents))
  obtain ⟨T, hT, hTL⟩ := TangleB.exists_isMorse_closesTo L.toLink
  obtain ⟨a, b, w', -, -, hw', hx⟩ :=
    Aarhus.isOmega_integral (F := A) (L := L) rfl (fun _ => rfl) h hT hTL n
  obtain rfl := hw'.unique hw
  intro h0
  have hval := congrArg (fun y => trivalentWeight ℂ (TruncatedTrivalentAlgebra.component ℂ n 0 y))
    hx
  simp only [TruncatedTrivalentAlgebra.trivalentWeight_component_zero_mul, h0, mul_zero, map_smul,
    component_zero_truncatedEquiv_toTruncated, Aarhus.component_zero_integral, map_one,
    trivalentWeight_one, smul_eq_mul, mul_one] at hval
  exact pow_ne_zero n (Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 h)) hval

end SkeinStructure.NullType

end
