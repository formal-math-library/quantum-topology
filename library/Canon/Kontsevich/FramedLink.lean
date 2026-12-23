/-
The Kontsevich integral of a framed oriented link.
-/
import Canon.Kontsevich.Framed
import Canon.Knot.IntFramed
import Canon.Lemmas.Knot.MorsePosition

/-!
# The Kontsevich integral `Ẑ(L)` of a framed link

Le, Murakami and Ohtsuki attach to a framed oriented link `L` with `k` components a formal series
`Ẑ(L)` of chord diagrams on `k` oriented circles. It is computed on a diagram of the link: here,
on a Morse link isotopic to it, with the framings of `L`. The integral of such a link with its
framing is not an invariant: it changes when a maximum and a minimum of the height are added to
a component. It is corrected on every component by a power of `ν`, the inverse of the integral
of an unknot with two maxima and framing zero, the exponent being the number of maxima of that
component.

## Main definitions

* `Kontsevich.framedLinkIntegral L`: the integral `Ẑ(L)` of a framed link `L` in `ℝ³`.

## Auxiliary definitions

* `Kontsevich.framedLinkIntegral.morsePosition L`: a Morse link isotopic to the link underlying
  the framed link `L`.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

/-- A Morse position of the framed link `L`: a link isotopic to the link underlying `L` on which
the height has only non-degenerate critical points. Every link has one. -/
def framedLinkIntegral.morsePosition {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    {D : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k // L.toLink.IsotopicB D ∧ D.IsMorse} :=
  ⟨L.toLink.exists_isotopic_isMorse.choose, L.toLink.exists_isotopic_isMorse.choose_spec⟩

/-- The Kontsevich integral `Ẑ(L)` of a framed oriented link `L` with `k` components in `ℝ³`: a
formal series of chord diagrams on `k` oriented circles with complex coefficients,

`Ẑ(L) = Z(D) # (ν ^ s_1 ⊗ ⋯ ⊗ ν ^ s_k)`.

Here `D` is a Morse link isotopic to the link underlying `L`, taken with the framing numbers of
`L`; `Z(D)` is its framed Kontsevich integral, `s_i` is the number of maxima of the height on the
`i`-th component of `D`, `ν = Z(U)⁻¹` is the inverse of the integral of the unknot `U` with two
maxima and framing zero, and the power `ν ^ s_i` is joined to the `i`-th circle by connected sum.
This is the final framed Kontsevich integral `Kontsevich.finalFramedIntegral` of `D` with the
framing numbers of `L`. Every Morse link isotopic to the link underlying `L` gives the same
series.

See more: le-murakami-ohtsuki p.9
Convention: the source's diagram `D` is a Morse link in `ℝ³` isotopic to `L`; its blackboard framing, that of `L`, is recorded by the integer framings of `L` (the writhes of such a diagram), from which the framed integral `Z(D)` is formed; `U` is the hump. -/
def framedLinkIntegral {k : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ChordDiagram.Space.Completed ℂ k :=
  finalFramedIntegral (framedLinkIntegral.morsePosition L).1 L.framing

end Kontsevich

end
