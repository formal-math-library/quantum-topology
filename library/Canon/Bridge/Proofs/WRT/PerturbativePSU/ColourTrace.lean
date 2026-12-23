/-
The series of the symmetrised integral through the framed integral of the closed link.
-/
import Canon.Aarhus.Proofs.Assembly.Closings
import Canon.Aarhus.Proofs.ReducedClosure
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.LieWeight.Hump
import Canon.Bridge.Proofs.WRT.PerturbativePSU.SymmetrizedIntegral
import Canon.Kontsevich.FramedLink
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts

/-!
# The series of `σ Ž(T)` through the framed integral of the closure

For a string link that closes to a framed link, the dimensions times the series of the weights of
the symmetrised integral are the weight series of the framed integral of the link times, for every
colour, that of the unknot with framing zero.

## Main results

* `Kontsevich.finalFramedIntegral_eq_framedLinkIntegral`
* `Aarhus.prod_card_mul_mk_tensorPolynomial_symmetrizedIntegral`
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

/-- The final framed integral of a Morse link is the framed integral of every isotopic link with
the same framings. -/
theorem finalFramedIntegral_eq_framedLinkIntegral {k : ℕ}
    {L D : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hD : D.IsMorse) (hLD : L.IsotopicB D)
    (f : Fin k → ℤ) : finalFramedIntegral D f = framedLinkIntegral ⟨L, f⟩ := by
  have hP := (framedLinkIntegral.morsePosition
    (⟨L, f⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)).2
  exact finalFramedIntegral_eq_of_isotopic_of_isMorse hD hP.2 (hLD.symm.trans hP.1) f

end Kontsevich

namespace Aarhus

open Jacobi

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ι → ι → ℂ}
  (hf : IsStructureTensor f) {J : Fin m → Type*} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
  {X : ∀ s, ι → Matrix (J s) (J s) ℂ} (hX : IsTensorFamily f X)
  (Φ : MvPolynomial (Colour m × ι) ℂ →ₗ[ℂ] ℂ)
  (hΦ : ∀ c : Colour m → List ι, Φ (∏ s, indexProd ℂ m s (c s)) =
    ∏ s, (((c s).length.factorial : ℂ)⁻¹ * ((c s).permutations.map (tensorTrace X s)).sum))

include hΦ in
/-- **The dimensions times the series of `σ Ž(T)`** are the weight series of the framed integral
of the closure times, for every colour, that of the unknot with framing zero. -/
theorem prod_card_mul_mk_tensorPolynomial_symmetrizedIntegral
    (hJ : ∀ i, (Fintype.card (J i) : ℂ) ≠ 0)
    (hsc : ∀ i Q, (∀ b, Commute Q (X i b)) → ∃ r : ℂ, Q = r • 1) (z : ℂ)
    {T : TangleB m 0} {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hT : T.IsMorse) (hTL : T.ClosesTo L.toLink) :
    (∏ i, PowerSeries.C (Fintype.card (J i) : ℂ)) *
        PowerSeries.mk (fun d => z ^ d * Φ (tensorPolynomial ℂ m hf
          (GradedCompletion.component _ d (symmetrizedIntegral T L.framing)))) =
      (∏ i, tensorSeries hf (hX.single i) z
          (Kontsevich.framedLinkIntegral ⟨_root_.Kontsevich.hump, 0⟩)) *
        tensorSeries hf hX z (Kontsevich.framedLinkIntegral L) := by
  obtain ⟨D, hD, hDm⟩ := L.toLink.exists_isotopic_isMorse
  rw [mk_tensorPolynomial_symmetrizedIntegral hf hX Φ hΦ hJ hsc z (D := ⟨D, L.framing⟩) hDm
      (isReducedClosure_of_closesTo hT (closesTo_of_isotopicB hTL hD)),
    LMO.nu_eq_finalFramedIntegral_hump,
    Kontsevich.finalFramedIntegral_eq_framedLinkIntegral Kontsevich.Invariance.isMorse_hump
      (Knot.Link.IsotopicB.refl _),
    Kontsevich.finalFramedIntegral_eq_framedLinkIntegral hDm hD, ← mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hJ i), map_one, one_mul]

end Aarhus

end
