/-
The weights of the symmetrised integral for a structure tensor.
-/
import Canon.Aarhus.Integral
import Canon.Aarhus.Proofs.FramingLift
import Canon.Bridge.Proofs.WRT.PerturbativePSU.ClosureWeight
import Canon.Lemmas.Jacobi.TensorColours.Series
import Canon.Lemmas.Jacobi.TensorColours.Symmetrization

/-!
# The symmetrised integral and the weight series of the closed link for a structure tensor

The symmetrisation turns a functional that carries a monomial to the averaged traces of the
products of its matrices, at the polynomial of an open diagram, into the weight on the strands,
and the terms of `Ž(T)` and of the modified framed integral of the closure are pairs.  So the
series of the values of the functional on the polynomials of `σ Ž(T)` is the weight series of the
modified framed integral.

## Main results

* `Aarhus.tensorWeight_pbwEquiv`
* `Aarhus.mk_tensorPolynomial_symmetrizedIntegral_eq_modifiedIntegral`,
  `Aarhus.mk_tensorPolynomial_symmetrizedIntegral`
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ι → ι → ℂ}
  (hf : IsStructureTensor f) {J : Fin m → Type*} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
  {X : ∀ s, ι → Matrix (J s) (J s) ℂ} (hX : IsTensorFamily f X)
  (Φ : MvPolynomial (Colour m × ι) ℂ →ₗ[ℂ] ℂ)
  (hΦ : ∀ c : Colour m → List ι, Φ (∏ s, indexProd ℂ m s (c s)) =
    ∏ s, (((c s).length.factorial : ℂ)⁻¹ * ((c s).permutations.map (tensorTrace X s)).sum))

include hΦ in
/-- **The weight of a symmetrised open diagram** is the functional at its polynomial. -/
theorem tensorWeight_pbwEquiv (y : TangleSpace ℂ (colourKinds m)) :
    tensorWeight hf hX (fun _ => SiteKind.interval) (fun _ => Or.inl rfl) (pbwEquiv m y) =
      Φ (tensorPolynomial ℂ m hf y) :=
  tensorWeight_symmetrizationEquiv hf hX Φ hΦ y

include hΦ in
/-- **The series of `σ Ž(T)`** for a string link whose reduced closure is the Morse link `D`: the
weight series of the modified framed integral. -/
theorem mk_tensorPolynomial_symmetrizedIntegral_eq_modifiedIntegral (z : ℂ)
    {T : TangleB m 0} {D : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hD : D.toLink.IsMorse) (h : IsReducedClosure T D.toLink) :
    PowerSeries.mk (fun d => z ^ d * Φ (tensorPolynomial ℂ m hf
        (GradedCompletion.component _ d (symmetrizedIntegral T D.framing)))) =
      tensorSeries hf hX z (LMO.modifiedIntegral D) := by
  ext d
  rw [PowerSeries.coeff_mk, coeff_tensorSeries, symmetrizedIntegral,
    GradedCompletion.component_mk, ← tensorWeight_pbwEquiv hf hX Φ hΦ,
    LinearEquiv.apply_symm_apply,
    tensorWeight_eq_of_mem_closurePairs hf hX
      (mk_checkedStringLinkIntegral_mem_closurePairs hD h d)]
  rfl

include hΦ in
/-- The same series, when only scalars commute with the matrices of every colour: the weight series
of the final framed integral and, for every circle, that of `ν`. -/
theorem mk_tensorPolynomial_symmetrizedIntegral (hJ : ∀ i, (Fintype.card (J i) : ℂ) ≠ 0)
    (hsc : ∀ i Q, (∀ b, Commute Q (X i b)) → ∃ r : ℂ, Q = r • 1) (z : ℂ)
    {T : TangleB m 0} {D : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hD : D.toLink.IsMorse) (h : IsReducedClosure T D.toLink) :
    PowerSeries.mk (fun d => z ^ d * Φ (tensorPolynomial ℂ m hf
        (GradedCompletion.component _ d (symmetrizedIntegral T D.framing)))) =
      (∏ i, PowerSeries.C (Fintype.card (J i) : ℂ)⁻¹ *
          tensorSeries hf (hX.single i) z LMO.modifiedIntegral.nu) *
        tensorSeries hf hX z (Kontsevich.finalFramedIntegral D.toLink D.framing) := by
  rw [mk_tensorPolynomial_symmetrizedIntegral_eq_modifiedIntegral hf hX Φ hΦ z hD h,
    FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse hD,
    tensorSeries_foldr_connectedSum _ _ _ hJ hsc, ← Fin.prod_univ_def]

end Aarhus

end
