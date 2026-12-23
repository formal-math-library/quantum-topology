/-
The framed Kontsevich integral of a framed knot is its unframed integral times an exponential: the
proof.
-/
import Canon.Lemmas.Kontsevich.Pushoff.FramedLimit
import Canon.Lemmas.FurtherNotions.FramedIntegral.Functionals
import Canon.FurtherNotions.FramedIntegral.Statements

/-!
# The framed Kontsevich integral and the unframed one: proof

For every small `ε > 0` the integral `Z(K, K_ε)` is `exp (w Θ / 2)` times its unframed part. The
unframed part tends to the unframed Kontsevich integral of `K`.
-/

open Filter Topology

noncomputable section

namespace ComparisonTheorems.FramedIntegral

/-- **The framed Kontsevich integral is the unframed one times an exponential.**

Route: the source takes the existence of the limit from Goryunov and then applies the deframing
operator to the limit. Here its computation with the deframing operator is made for every small
`ε > 0` (`Kontsevich.Pushoff.eventually_eq_expTheta_mul_toFramed`), so that only the unframed part
of `Z(K, K_ε)` has to converge. That it does is the source's argument on the `2 ^ m` lifts of `m`
chords, with a common bound for the integrands (`Kontsevich.Pushoff.IsArcs.tendsto_term`). -/
theorem isFramedIntegral_framedIntegral_proved
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (hK : K.toLink.IsMorse)
    (hframing : ∀ s, deriv (fun u => K.toFun 0 u 2) s = 0 → ∀ᶠ u in 𝓝 s, K.framing 0 u 2 = 0)
    {w : ℤ} (hw : K.IsSelfLinkingNumber w) :
    IsFramedIntegral K (Kontsevich.framedIntegral K.toLink fun _ => w) := fun m =>
  tendsto_term_iff.2 (Kontsevich.Pushoff.tendsto_preliminaryFramedIntegral K hK hframing hw m)

end ComparisonTheorems.FramedIntegral

end
