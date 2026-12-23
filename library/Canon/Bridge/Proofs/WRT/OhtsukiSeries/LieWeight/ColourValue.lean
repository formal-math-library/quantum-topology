/-
The weight of the final framed integral for every colouring.
-/
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.LieWeight.Separation
import Canon.Kontsevich.FramedLink

/-!
# The weight of the framed integral of a link for every colouring

Sums over the colourings of the weights of the framed integrals of a link with all framings fix
the weight of the final framed integral of every Morse link isotopic to it, colour by colour.

## Main results

* `Kontsevich.colouredSeries_finalFramedIntegral_eq_of_framedLinkIntegral`
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open Jacobi ChordDiagram SlTwoTrace

variable {m J : ℕ}

/-- The final framed integral of a Morse link isotopic to a link has the weights that the framed
integrals of that link with all framings determine. -/
theorem colouredSeries_finalFramedIntegral_eq_of_framedLinkIntegral
    {K D : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hD : D.IsMorse) (hKD : K.IsotopicB D)
    {n : Fin J → ℕ} (hn : ∀ j, n j ≠ 0) (hinj : Function.Injective n)
    (f₀ : Fin m → ℤ) (B : (Fin m → Fin J) → PowerSeries ℂ)
    (h : ∀ f : Fin m → ℤ,
      ∑ κ : Fin m → Fin J, colouredSeries (isSpinFamily_spinMatrix fun i => n (κ i)) (-(1 / 2))
          (framedLinkIntegral (⟨K, f⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)) =
        ∑ κ : Fin m → Fin J,
          PowerSeries.rescale (∑ i, ((f i : ℂ) - f₀ i) * (((n (κ i) : ℂ) ^ 2 - 1) / 16))
            (PowerSeries.exp ℂ) * B κ)
    (κ : Fin m → Fin J) :
    colouredSeries (isSpinFamily_spinMatrix fun i => n (κ i)) (-(1 / 2))
      (finalFramedIntegral D f₀) = B κ := by
  refine colouredSeries_finalFramedIntegral_eq_of_forall_sum_eq D hn hinj f₀ B (fun f => ?_) κ
  rw [← h f]
  refine Finset.sum_congr rfl fun κ _ => congrArg _ ?_
  have hP := (framedLinkIntegral.morsePosition
    (⟨K, f⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)).2
  exact finalFramedIntegral_eq_of_isotopic_of_isMorse hD hP.2 (hKD.symm.trans hP.1) f

end Kontsevich

end
