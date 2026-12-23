/-
The faces of all Feynman graphs with their weights in the state.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace.Cancellation

/-!
# The faces of all Feynman graphs with their weights in the state

In the sum over all Feynman graphs each graph has a constant and a power of `ħ`.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.facesCancel_iff`: the faces cancel if and only if their sum over all
  Feynman graphs, with these weights, is zero.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.ResidualSpace

open _root_.BVBFV _root_.BVBFV.FeynmanGraph

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) {ι : Type}
  (V : BFLikeTheory n P.M (1 : ι → ℤ)) (p : ℕ → Prop) [DecidablePred p]

/-- `FieldTheoryResults.BVBFV.ResidualSpace.FacesCancel W V p` holds if and only if the integrals over the
faces add up to zero in the sum over all Feynman graphs, where each graph has the constant and the
power of `ħ` with which it enters the state (`FieldTheoryResults.BVBFV.ResidualSpace.graphWeight`). -/
theorem facesCancel_iff : W.FacesCancel V p ↔ ∀ (k : ℕ) (l : List (W.fields ι).Point),
    ∑ Γ : FeynmanGraph V k (boundaryWord l), hbarMonomial
      (Complex.I ^ k * (∏ b, blockConstant n (boundaryWord l b).1 (boundaryWord l b).2.length) *
        ((-1) ^ (n + 1) * Complex.I) ^ Γ.edges.length * W.bulkFaces Γ p)
      ((Γ.edges.length : ℤ) - k - ∑ b, ((boundaryWord l b).2.length : ℤ)) = 0 := by
  refine forall_congr' fun k => forall_comm.trans (forall_congr' fun l => ?_)
  set c : ℕ → ℂ := fun e => Complex.I ^ k *
    (∏ b, blockConstant n (boundaryWord l b).1 (boundaryWord l b).2.length) *
      ((-1) ^ (n + 1) * Complex.I) ^ e with hc
  set m : ℤ := ∑ b, ((boundaryWord l b).2.length : ℤ)
  have h0 (e : ℕ) : c e ≠ 0 := by
    simp [hc, Finset.prod_ne_zero_iff, blockConstant_ne_zero]
  have h1 (i : ℤ) : (∑ Γ : FeynmanGraph V k (boundaryWord l), hbarMonomial
      (c Γ.edges.length * W.bulkFaces Γ p) (Γ.edges.length - k - m)).coeff i =
      ∑ Γ : FeynmanGraph V k (boundaryWord l) with (Γ.edges.length : ℤ) - k - m = i,
        c Γ.edges.length * W.bulkFaces Γ p := by
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      QuantisationTheory.BVBFV.coeff_hbarMonomial_apply, Finset.sum_filter]
  have h2 (e : ℕ) : ∑ Γ : FeynmanGraph V k (boundaryWord l) with
      (Γ.edges.length : ℤ) - k - m = e - k - m, c Γ.edges.length * W.bulkFaces Γ p =
        c e * ∑ Γ : FeynmanGraph V k (boundaryWord l) with Γ.edges.length = e, W.bulkFaces Γ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr (Finset.filter_congr fun Γ _ => by omega) fun Γ hΓ => ?_
    rw [(Finset.mem_filter.1 hΓ).2]
  refine ⟨fun h => LaurentPolynomial.ext fun i => (h1 i).trans ?_, fun h e => ?_⟩
  · by_cases hi : ∃ e : ℕ, (e : ℤ) - k - m = i
    · obtain ⟨e, rfl⟩ := hi
      rw [h2, h, mul_zero]
      rfl
    · exact Finset.sum_eq_zero fun Γ hΓ => absurd ⟨_, (Finset.mem_filter.1 hΓ).2⟩ hi
  · refine (mul_eq_zero.1 ((h2 e).symm.trans ((h1 _).symm.trans ?_))).resolve_left (h0 e)
    rw [h]
    rfl

end FieldTheoryResults.BVBFV.ResidualSpace

end
