/-
The two normalisations of the Kontsevich integral that are invariants of knots and links.
-/
import Canon.Kontsevich.Integral
import Canon.Lemmas.Kontsevich.HumpCurve

/-!
# The final Kontsevich integral

The Kontsevich integral of a Morse knot changes when a pair of critical points is added to the
knot: it is multiplied by the integral `Z(H)` of the hump, the unknot with two maxima. Dividing by
a power of `Z(H)` that counts the critical points gives an invariant of knots. Two normalisations
are in use: the division by `Z(H) ^ (c / 2)`, and the division by `Z(H) ^ (c / 2 - 1)`, which takes
the value one on the unknot. For links, each component is corrected separately, the power of
`Z(H)` for a component acting on the circle of that component by connected sum.

The critical points are counted, and the quotient is formed, on a Morse link. A link that is not
a Morse link is put in Morse position by an isotopy first: its invariant is the value that the
quotient takes on the Morse links isotopic to it.

## Main definitions

* `Kontsevich.hump`: the hump, an unknot with two maxima and two minima of the height.
* `Kontsevich.finalIntegral`: `I(L)`, the integral divided by `Z(H) ^ (c / 2)` on each component.
* `Kontsevich.normalizedIntegral`: `I'(L)`, the integral divided by `Z(H) ^ (c / 2 - 1)` on each
  component.

## Auxiliary definitions

* `Kontsevich.finalIntegral.ofMorse`, `Kontsevich.normalizedIntegral.ofMorse`: the two quotients,
  formed on a link as it is given.
* `Kontsevich.finalIntegral.extend`: the passage from a function of Morse links to a function of
  all links, by the Morse links of the isotopy class.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram

variable {n : ℕ}

/-- The hump `H`: an unknot in `ℝ³ = ℂ × ℝ` in Morse position, lying in the vertical plane
`Im z = 0`, on which the height has four critical points, two maxima and two minima. It is the
closed curve `s ↦ (cos s, 0, sin s + cos² s - 1/2)`: the round circle of that plane, raised by
`cos² s - 1/2`, so that the top of the circle becomes a minimum between two maxima.

See more: chmutov-duzhin-kontsevich-integral p.5
See more: cdm-vassiliev-book p.233
See more: chmutov-duzhin-kontsevich-integral p.6
See more: cdm-vassiliev-book p.233
See more: chmutov-duzhin-kontsevich-integral p.5
Convention: the sources draw the hump, which fixes it up to isotopy among the Morse knots with four critical points; the curve `s ↦ (cos s, 0, sin s + cos² s - 1/2)` is taken, and every Morse unknot with four critical points has the same Kontsevich integral. -/
def hump : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => humpCurve) (fun _ => contDiff_humpCurve)
    (fun _ => periodic_humpCurve) (fun _ => deriv_humpCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, humpCurve_injective h⟩)

/-- Half the number of critical points of the height on the `i`-th component of a link, rounded
down. On a Morse link the critical points of a component are alternately maxima and minima, so
this is the number of maxima of the height on the component. -/
def finalIntegral.numMaxima
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) : ℕ :=
  numCritical L i / 2

/-- The quotient of the Kontsevich integral `Z(L)` of a link by the powers `Z(H) ^ (c / 2)` of the
integral of the hump `H`, formed on the link as it is given: for each component, in turn, the
connected sum along its circle with the inverse of `Z(H)` to the power `c / 2`, where `c` is the
number of critical points of the height on that component. For a knot `K` this is
`Z(K) / Z(H) ^ (c / 2)` in the completed algebra of chord diagrams. -/
def finalIntegral.ofMorse
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Completed ℂ n :=
  (List.finRange n).foldr
    (fun i x =>
      Completed.connectedSum i (Ring.inverse (integral hump) ^ finalIntegral.numMaxima L i) x)
    (integral L)

/-- The quotient of the Kontsevich integral `Z(L)` of a link by the powers `Z(H) ^ (c / 2 - 1)` of
the integral of the hump `H`, formed on the link as it is given: for each component, in turn, the
connected sum along its circle with the inverse of `Z(H)` to the power `c / 2 - 1`, where `c` is
the number of critical points of the height on that component. For a knot `K` this is
`Z(K) / Z(H) ^ (c / 2 - 1)` in the completed algebra of chord diagrams. -/
def normalizedIntegral.ofMorse
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Completed ℂ n :=
  (List.finRange n).foldr
    (fun i x =>
      Completed.connectedSum i
        (Ring.inverse (integral hump) ^ (finalIntegral.numMaxima L i - 1)) x)
    (integral L)

open Classical in
/-- The value at the link `L` of a function `f` of Morse links, read on the Morse links of the
isotopy class of `L`. If `L` is a Morse link, the value is `f L`. Otherwise it is the series `x`
with `f L' = x` for every Morse link `L'` isotopic to `L`, and zero if there is no such series,
that is, if `f` takes different values on two Morse links isotopic to `L`. -/
def finalIntegral.extend
    (f : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → Completed ℂ n)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Completed ℂ n :=
  if L.IsMorse then f L
  else if h : ∃ x : Completed ℂ n,
      ∀ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        L.IsotopicB L' → L'.IsMorse → f L' = x then h.choose
  else 0

/-- The final Kontsevich integral `I(L)` of a link `L` in `ℝ³ = ℂ × ℝ`. For a Morse link it is the
Kontsevich integral `Z(L)` divided, on each component, by `Z(H) ^ (c / 2)`, where `H` is the hump
and `c` is the number of critical points of the height on that component; the division on the
`i`-th component is the connected sum, along the `i`-th circle, with the inverse power series, and
for a Morse knot `K` this is `I(K) = Z(K) / Z(H) ^ (c / 2)` in the completed algebra of chord
diagrams. For a link that is not a Morse link it is the value of this quotient in a Morse
representation: the series that is the quotient of every Morse link isotopic to `L`.

See more: cdm-vassiliev-book p.246
See more: cdm-vassiliev-book p.233
See more: chmutov-duzhin-kontsevich-integral p.6
Convention: a link that is not Morse gets zero if the Morse links isotopic to it have different quotients, which does not happen for a knot; each component of a link is divided separately; `c / 2` is rounded down; the inverse is `Ring.inverse`, zero where there is none, and `Z(H)` has one. -/
def finalIntegral (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Completed ℂ n :=
  finalIntegral.extend finalIntegral.ofMorse L

/-- The Kontsevich integral of a link `L` in `ℝ³ = ℂ × ℝ` in the normalisation that is one on the
unknot. For a Morse link it is the Kontsevich integral `Z(L)` divided, on each component, by
`Z(H) ^ (c / 2 - 1)`, where `H` is the hump and `c` is the number of critical points of the height
on that component; the division on the `i`-th component is the connected sum, along the `i`-th
circle, with the inverse power series, and for a Morse knot `K` this is
`Z(K) / Z(H) ^ (c / 2 - 1)` in the completed algebra of chord diagrams. For a link that is not a
Morse link it is the value of this quotient in a Morse representation: the series that is the
quotient of every Morse link isotopic to `L`.

See more: bar-natan-vassiliev-invariants p.26
See more: cdm-vassiliev-book p.233
See more: chmutov-duzhin-kontsevich-integral p.7
See more: chmutov-duzhin-kontsevich-integral p.7
See more: cdm-vassiliev-book p.246
See more: le-murakami-universal-vk p.13
Convention: a link that is not Morse gets zero if the Morse links isotopic to it have different quotients, which does not happen for a knot; each component of a link is divided separately; `c / 2 - 1` is in natural numbers, `c / 2` rounded down; the inverse is `Ring.inverse`, and `Z(H)` has one. -/
def normalizedIntegral
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Completed ℂ n :=
  finalIntegral.extend normalizedIntegral.ofMorse L

end Kontsevich

end
