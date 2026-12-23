/-
The framed Kontsevich integral of a framed knot is its unframed integral times an exponential.
-/
import Canon.Knot.SelfLinking
import Canon.Kontsevich.Framed
import Canon.FurtherNotions.FramedIntegral

/-!
# The framed Kontsevich integral and the unframed one
-/

open Filter Topology

noncomputable section

namespace ComparisonTheorems.FramedIntegral

/-- Let `K` be an oriented knot in `ℝ³ = ℂ × ℝ` in Morse position with a framing that is horizontal
near the critical points of the height, and let `w` be its framing number, the linking number of `K`
with its copy `K_ε` at a small distance `ε` along the framing. Then the integral `Z(K, K_ε)`
converges in every degree for `ε → 0`, and its limit, the framed Kontsevich integral of `K`, is
`ι(Z(K)) · exp(w Θ / 2)`. Here `Z(K)` is the unframed Kontsevich integral, `ι` the section that the
deframing operator induces, which takes unframed chord diagrams to chord diagrams modulo the
four-term relations only, and `Θ` the diagram with one chord.

The text states this for every framing for which no critical level of `K` is one of `K_ε`. In this
form it is false: the round circle with its radial framing is a counterexample, by
`ComparisonTheorems.FramedIntegral.not_isFramedIntegral_framedIntegral`.

Convention: the framing is horizontal near the critical points of the height, where `K` and `K_ε` then have the same critical levels; without this the claim is false, also for different critical levels: `not_isFramedIntegral_framedIntegral` (proved). -/
theorem isFramedIntegral_framedIntegral (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.toLink.IsMorse)
    (hframing : ∀ s, deriv (fun u => K.toFun 0 u 2) s = 0 → ∀ᶠ u in 𝓝 s, K.framing 0 u 2 = 0)
    {w : ℤ} (hw : K.IsSelfLinkingNumber w) :
    IsFramedIntegral K (Kontsevich.framedIntegral K.toLink fun _ => w) :=
  sorry

end ComparisonTheorems.FramedIntegral
