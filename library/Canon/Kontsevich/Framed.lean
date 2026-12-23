/-
The framed Kontsevich integral.
-/
import Canon.Kontsevich.Normalized
import Canon.Lemmas.ChordDiagram.Deframing

/-!
# The framed Kontsevich integral

For a framed knot the Kontsevich integral takes its values in the completed algebra of chord
diagrams modulo the four-term relations only: isolated chords are not killed, and the diagram
`Θ` with one chord records the framing. The framed integral is obtained from the unframed one:
the unframed integral is regarded as a series of framed chord diagrams by means of the section
induced by the deframing operator, and is multiplied by `exp (w Θ / 2)`, where `w` is the
self-linking number of the framing. For a link every component gets its own factor, acting on
the circle of that component by connected sum. Dividing by a power of the framed integral of the
hump gives the final framed Kontsevich integral, an invariant of framed links.

## Main definitions

* `Kontsevich.framedIntegral`: `Z^fr(L)`, for a link `L` with framing numbers `w`.
* `Kontsevich.finalFramedIntegral`: `I^fr(L)`, the framed integral divided by
  `Z^fr(H) ^ (c / 2)` on each component.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram

variable {n : ℕ}

/-- The series `exp (z Θ)` in the completed algebra of chord diagrams on a circle, where `Θ` is
the diagram with one chord: its term of degree `d` is `z ^ d / d! • Θ ^ d`. -/
def framedIntegral.expTheta (z : ℂ) : Space.Completed ℂ 1 :=
  fun d => ⟨(z ^ d / (d.factorial : ℂ)) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ d,
    Submodule.smul_mem _ _ (Space.theta_pow_mem_degree ℂ d)⟩

/-- A series of unframed chord diagrams regarded as a series of chord diagrams: the section of
the projection onto unframed chord diagrams that the deframing operator induces is applied to
every term. -/
def framedIntegral.toFramed (x : Completed ℂ n) : Space.Completed ℂ n :=
  fun d => ⟨unframedSection ℂ n (x d), unframedSection_mem_degree ℂ (x d).2⟩

/-- The framed Kontsevich integral `Z^fr(L)` of a link `L` in `ℝ³ = ℂ × ℝ` whose `i`-th component
is framed with self-linking number `w i`, in the completed space of chord diagrams modulo the
four-term relations: the Kontsevich integral `Z(L)`, regarded as a series of framed chord
diagrams, with the series `exp (w i • Θ / 2)` joined to the `i`-th circle by connected sum, for
every component `i`. Here `Θ` is the chord diagram with one chord. For a framed knot `K` this
is `Z^fr(K) = exp (w(K) Θ / 2) · Z(K)`.

For knots this is how S. Chmutov and S. Duzhin define the framed integral (*The Kontsevich
integral*, Section 3.3, p. 5): `Z^fr(K) = e^(w(K)/2 Θ) · Z(K̄)` in `Â`, where `Z(K̄)`, a series of
unframed chord diagrams, is carried into `Â` by the inclusion `ι : A′ → A` of algebras that fixes
the primitive elements. The lift by the deframing operator is this inclusion: there is exactly one
such `ι` (`Kontsevich.FramedSanity.existsUnique_inclusion`), and it gives the framed integral of
every knot (`Kontsevich.FramedSanity.framedIntegral_knot_eq_expTheta_mul_inclusion`).

The older source, the book of Chmutov, Duzhin and Mostovoy, defines `Z^fr(K)` otherwise, as a limit
of integrals whose chords join `K` to a copy of `K` pushed along the framing. It proves the formula
above and allows it as a definition (p. 262). The sources take framed knots and links in Morse
position; the formula is kept for every link, with `Z(L)` as `Kontsevich.integral` gives it.

See more: chmutov-duzhin-kontsevich-integral p.5
See more: cdm-vassiliev-book p.262
Convention: `Z^fr(K) = Z(K) · exp(w(K) Θ / 2)` is taken as the definition, as the source allows; a framing is given by self-linking numbers; `Z(L)` is lifted by the section that the deframing operator `p` induces; each component gets its own factor; defined for every link, the source's case being Morse links. -/
def framedIntegral (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (w : Fin n → ℤ) : Space.Completed ℂ n :=
  (List.finRange n).foldr
    (fun i x => Space.Completed.connectedSum i (framedIntegral.expTheta ((w i : ℂ) / 2)) x)
    (framedIntegral.toFramed (integral L))

/-- The final framed Kontsevich integral `I^fr(L)` of a link `L` in `ℝ³ = ℂ × ℝ` in Morse
position (`Knot.Link.IsMorse`) whose `i`-th component is framed with self-linking number `w i`:
the framed Kontsevich integral `Z^fr(L)` divided, on each component, by `Z^fr(H) ^ (c / 2)`,
where `H` is the hump with framing zero and `c` is the number of critical points of the height
on that component, finite and even for a Morse link, so that `c / 2` is its number of maxima.
The division on the `i`-th component is the connected sum, along the `i`-th circle, with the
inverse series; for a framed Morse knot `K` this is `I^fr(K) = Z^fr(K) / Z^fr(H) ^ (c / 2)` in
the completed algebra of chord diagrams.

The formula is formed on the link as it is given. It has the same value on isotopic Morse links
with the same framing numbers, and the invariant of a framed link in an arbitrary position is its
value on any Morse link isotopic to it (`Kontsevich.framedLinkIntegral`). For a link that is not
Morse the formula itself is kept as a default, outside the domain of the source's formula: `c`
is zero when the height has infinitely many critical points, and `c / 2` is rounded down.

See more: cdm-vassiliev-book p.261
See more: bar-natan-le-thurston-wheels p.12
See more: cdm-vassiliev-book p.263
Convention: the source takes framed Morse knots; for a link that is not Morse the formula is kept as a default (`c` zero if infinite, `c / 2` rounded down); each component is divided separately, as for tangles in the source; the inverse is `Ring.inverse`, zero without inverse, which `Z^fr(H)` has. -/
def finalFramedIntegral
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (w : Fin n → ℤ) : Space.Completed ℂ n :=
  (List.finRange n).foldr
    (fun i x => Space.Completed.connectedSum i
      (Ring.inverse (framedIntegral hump 0) ^ finalIntegral.numMaxima L i) x)
    (framedIntegral L w)

end Kontsevich

end
