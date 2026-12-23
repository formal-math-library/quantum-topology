/-
For framed links, the universal Vassiliev–Kontsevich invariant has rational coefficients: proof.
-/
import Canon.Lemmas.Kontsevich.FramedReduced
import Canon.FurtherTheorems.LeMurakami.Statements

/-!
# Rationality for framed links: proof

* `FurtherTheorems.LeMurakami.framedLinkIntegral_isRational_proved`: the Kontsevich integral of a
  framed link has rational coefficients.
-/

open scoped Manifold

namespace FurtherTheorems.LeMurakami

/-- Proof of `FurtherTheorems.LeMurakami.framedLinkIntegral_isRational`.

Route: the published proof computes the invariant combinatorially from an associator, shows that
the value does not depend on the associator, and takes a rational one. Its ingredients are

* a rational associator exists (Drinfeld):
  `StrandChord.exists_rational_associator_of_isAssociator`, applied to the Knizhnik–Zamolodchikov
  associator, which is an associator by `StrandChord.IsAssociator.kzAssociator`;
* two associators differ by a twist with a symmetric element:
  `StrandChord.exists_symmetric_twist`;
* a twist does not change the value on a link:
  `StrandChord.map_left_braidRep_twist_of_hasCap_of_hasCup`, which gives
  `StrandChord.Plat.comb_eq`;
* a rational associator gives a rational value: `StrandChord.Plat.isRational_comb`;
* the value for the Knizhnik–Zamolodchikov associator is the analytic integral:
  `Kontsevich.Plat.tendsto_term`.

They are put together in `Kontsevich.isRational_of_isAssociator`. Departures: the combinatorial
values are formed for plat closures of braids in place of diagrams cut into elementary tangles, and
for the integral without framing; the passage to framed links is
`Kontsevich.isRational_finalFramedIntegral`. -/
theorem framedLinkIntegral_isRational_proved {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    Kontsevich.framedLinkIntegral L ∈ {Z : ChordDiagram.Space.Completed ℂ k | Z.IsRational} :=
  Kontsevich.isRational_finalFramedIntegral_of_isMorse _
    (Kontsevich.framedLinkIntegral.morsePosition L).2.2 L.framing

end FurtherTheorems.LeMurakami
