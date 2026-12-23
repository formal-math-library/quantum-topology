/-
A weighted signed count of the points at the two ends of a bordism of dimension one.
-/
import Canon.Lemmas.Bordism.SignedCountInvariant

/-!
# A weighted signed count of points is a bordism invariant

Let `W` be a bordism between closed oriented manifolds of dimension zero, a compact oriented
manifold of dimension one, and let `g` be a locally constant function on `W` with integer
values.  The sum of the values of `g` at the points of the incoming end, each counted with its
sign, equals the corresponding sum over the outgoing end.  For `g = 1` this is the invariance of
the signed count, `BordismB.finsum_sign_eq_of_bordism`, and the proof is the same: the function
`g` gives a cochain of dimension zero which vanishes on the boundary of every chain of dimension
one, and the boundary of a fundamental cycle of `W` is a fundamental cycle of the outgoing end
minus one of the incoming end.

As in `Canon/Lemmas/Bordism/SignedCountInvariant.lean`, the sign of a point `x` of `S` is
written out, as `1` if `S.orientation.toFun x = (Manifold.Orientation.euclidean 0).toFun 0` and
`-1` otherwise.

## Main results

* `BordismB.linearCombination_apply_of_isFundamentalCycle`: the value on a fundamental cycle, in
  dimension zero, of the cochain given by a function on the points.
* `BordismB.finsum_mul_sign_eq_of_bordism`: the weighted signed counts of the two ends of a
  bordism agree.
-/

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory Simplicial Opposite Module

noncomputable section

namespace BordismB

open Classical in
/-- On a fundamental cycle of a closed oriented manifold of dimension zero, the cochain given by
a function `h` on the points takes the value `∑ h x · sign x`. -/
theorem linearCombination_apply_of_isFundamentalCycle (S : ClosedOrientedManifold 0)
    {y : singularChain S.carrier 0} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (h : S.carrier → ℤ) :
    Finsupp.linearCombination ℤ
      (fun τ : (TopCat.toSSet.obj (TopCat.of S.carrier)) _⦋0⦌ =>
        h (SingularSimplex.toMap τ (stdSimplex.vertex 0))) y =
      ∑ᶠ x : S.carrier, h x *
        if S.orientation.toFun x = (Manifold.Orientation.euclidean 0).toFun 0 then (1 : ℤ)
        else -1 := by
  have : Finite S.carrier := Manifold.finite_of_chartedSpace_euclidean_zero S.carrier
  have : Fintype S.carrier := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  simp_rw [← linearCombination_ite_of_isFundamentalCycle S hy]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_eq_single (SingularSimplex.toMap τ (stdSimplex.vertex 0))]
  · simp [mul_comm]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro hτ
    exact absurd (Finset.mem_univ _) hτ

open Classical in
/-- The two ends of a bordism `W` between closed oriented manifolds of dimension zero have the
same signed count of points weighted by a locally constant function `g` on `W`: the sum over the
points `x` of the incoming end of `g x · sign x` is the sum over the points `y` of the outgoing
end of `g y · sign y`. -/
theorem finsum_mul_sign_eq_of_bordism {M N : ClosedOrientedManifold 0} (W : BordismB M N)
    {g : W.carrier → ℤ} (hg : IsLocallyConstant g) :
    (∑ᶠ x : M.carrier, g (W.inCollar (Manifold.halfLineMk 0, x)) *
      if M.orientation.toFun x = (Manifold.Orientation.euclidean 0).toFun 0 then (1 : ℤ)
      else -1) =
    ∑ᶠ y : N.carrier, g (W.outCollar (Manifold.halfLineMk 0, y)) *
      if N.orientation.toFun y = (Manifold.Orientation.euclidean 0).toFun 0 then (1 : ℤ)
      else -1 := by
  obtain ⟨y, hy⟩ := M.exists_isFundamentalCycle
  obtain ⟨y', hy'⟩ := N.exists_isFundamentalCycle
  obtain ⟨w, -, hw⟩ := W.exists_isFundamentalCycle_boundary_eq hy hy'
  have h0 : Finsupp.linearCombination ℤ
      (fun τ : (TopCat.toSSet.obj (TopCat.of W.carrier)) _⦋0⦌ =>
        g (SingularSimplex.toMap τ (stdSimplex.vertex 0)))
      (singularChainBoundary W.carrier (0 + 1) w) = 0 :=
    linearCombination_singularChainBoundary_eq_zero_of_forall g (fun σ s t => by
      have h := connectedComponentsMk_toMap_eq σ s t
      rw [ConnectedComponents.coe_eq_coe'] at h
      exact hg.apply_eq_of_isPreconnected isPreconnected_connectedComponent h
        mem_connectedComponent) w
  rw [hw, map_sub, linearCombination_singularChainPush, linearCombination_singularChainPush]
    at h0
  have h1 := linearCombination_apply_of_isFundamentalCycle M hy fun x => g (W.inEnd x)
  have h2 := linearCombination_apply_of_isFundamentalCycle N hy' fun x => g (W.outEnd x)
  exact (h1.symm.trans (sub_eq_zero.1 h0).symm).trans h2

end BordismB
