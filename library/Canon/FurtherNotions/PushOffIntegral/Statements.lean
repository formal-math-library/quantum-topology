/-
The framed Kontsevich integral as a limit, and its value: statement.
-/
import Canon.Kontsevich.Framed
import Canon.Knot.Morse
import Canon.Knot.SelfLinking
import Canon.FurtherNotions.PushOffIntegral

/-!
# The framed Kontsevich integral as a limit: statement

The integrals `Z(K, K_ε)` of a framed Morse knot and its copies converge to the product of the
Kontsevich integral of the knot with the exponential of half its framing, if the framing is
horizontal to first order at the critical points of the height; and every framing can be deformed
into such a one.
-/

noncomputable section

namespace FurtherNotions

/-- **The framed Kontsevich integral is `Z(K) · exp(w Θ / 2)`.**  Let `K` be a framed oriented knot
in `ℝ³ = ℂ × ℝ`, Morse for the height, with self-linking number `w`, and let `K_ε` be its copy at the
distance `ε` along the framing.  If the framing is horizontal to first order at the critical points
of the height, then the integral `Z(K, K_ε)` converges in every degree, as `ε > 0` tends to `0`, in
the space of chord diagrams modulo the four-term relations.  The limit `Z^fr(K)` is the Kontsevich
integral `Z(K)`, lifted to this space by the deframing operator, times `exp(w Θ / 2)`.  If the
framing is not of this kind, the same curve has another framing, isotopic to the given one, for which
this holds.

The same claim for every framing for which `K` and its copies are in general position for the
height, without a deformation of the framing, is false: the round circle in a vertical
plane, framed by its radii, is a counterexample, by
`Kontsevich.PushOff.not_isFramedKontsevichIntegral_framedIntegral` in
`Canon/Lemmas/FurtherNotions/PushOffIntegral/Refutation.lean`.

Catalogue: qt-thm-w-std-bridge2-3-1-framed-integral
Convention: the framing is horizontal to first order at the critical points of the height, after a deformation of the framing if need be; for framings in general position, the claim, as we read and formalise it, fails in Lean (`Kontsevich.PushOff.not_isFramedKontsevichIntegral_framedIntegral`, proved). -/
theorem isFramedKontsevichIntegral_framedIntegral
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (hK : K.toLink.IsMorse)
    (w : ℤ) (hw : K.IsSelfLinkingNumber w) :
    ((∀ s, deriv (fun t => K.toFun 0 t 2) s = 0 →
        K.framing 0 s 2 = 0 ∧ deriv (fun t => K.framing 0 t 2) s = 0) →
      IsFramedKontsevichIntegral K (Kontsevich.framedIntegral K.toLink fun _ => w)) ∧
    ∃ K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1, K'.toLink = K.toLink ∧ K.IsotopicB K' ∧
      IsFramedKontsevichIntegral K' (Kontsevich.framedIntegral K.toLink fun _ => w) :=
  sorry

end FurtherNotions

end
