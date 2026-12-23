import Canon.LMO.Iota
import Canon.Jacobi.Truncation
import Canon.ChordDiagram.Completion
import Canon.Kontsevich.FramedLink
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.LinearAlgebra.Matrix.Inertia

/-!
# The invariants `Ω_n` of Le, Murakami and Ohtsuki

For a framed link `L` in `ℝ³` the framed Kontsevich integral, modified by joining the element `ν`
to every component, is a formal series `Ž(L)` of chord diagrams on the circles of `L`. The map
`ι_n` turns it into a combination of trivalent graphs, and its class modulo the graphs of degree
greater than `n`, corrected by powers of the classes of the two unknots with framings `1` and
`-1`, is the element `Ω_n(L)`, which depends only on the 3-manifold obtained by surgery on `L`.

## Main definitions

* `LMO.omega.iotaClass R n z`: the class `[ι_n(z)]` in `A(∅)/D_{>n}` of a formal series `z`.
* `LMO.modifiedIntegral.nu`: the element `ν`, the inverse of the framed integral of the hump.
* `LMO.modifiedIntegral L`: the modified framed Kontsevich integral `Ž(L)` of a framed link `L`.
* `LMO.omega.unknot ε`: the unknot with framing `ε`.
* `LMO.omega n L`: the element `Ω_n(L)` of `A(∅)/D_{>n}`.
-/

open scoped Manifold

noncomputable section

namespace LMO

open Jacobi

/-- The class `[ι_n(z)]`, in the algebra `A(∅)/D_{>n}` of trivalent graphs modulo those with more
than `2n` trivalent vertices, of the image under `ι_n` of a formal series `z` of chord diagrams on
`k` circles. The map `ι_n` sends a chord diagram with `d` chords to graphs with `2d - 2nk`
trivalent vertices, so the class is taken of the finite sum of the images of the terms of `z` of
degree at most `n(k + 1)`. -/
def omega.iotaClass (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) {k : ℕ}
    (z : ChordDiagram.Space.Completed R k) : Space.Truncated R n :=
  Space.Truncated.mk R n
    (∑ d ∈ Finset.range (n * (k + 1) + 1), iota R n k (z d))

/-- The element `ν = Z(U)⁻¹` of the completed algebra of chord diagrams on a circle: the inverse
of the framed Kontsevich integral of the hump `U`, the unknot with two maxima, with framing
zero. -/
def modifiedIntegral.nu : ChordDiagram.Space.Completed ℂ 1 :=
  Ring.inverse (Kontsevich.framedIntegral Kontsevich.hump 0)

/-- The modified framed Kontsevich integral `Ž(L) = Ẑ(L) # (ν ⊗ ⋯ ⊗ ν)` of a framed oriented link
`L` in `ℝ³`, a formal series of chord diagrams on the circles that parametrise the components of
`L`: the framed Kontsevich integral `Ẑ(L)`, with the element `ν` joined to each component by
connected sum. Here `ν = Z(U)⁻¹` is the inverse of the framed integral of the unknot `U` with two
maxima.

The integral `Ẑ(L)` is read on a Morse link isotopic to `L`, with the framing numbers of `L`, and
all these Morse links give one series. So `Ž` does not depend on the position of the link: framed
links whose underlying links are isotopic, component by component, and whose framing numbers agree
have the same `Ž`.

See more: le-murakami-ohtsuki p.10
See more: le-murakami-ohtsuki p.9
Convention: `Ẑ`, built in the source from a diagram with blackboard framing, is the final framed Kontsevich integral of a Morse link isotopic to `L` with the integer framings of `L`; `ν` is given by `Ring.inverse`, whose default zero is never taken, the integral of `U` being invertible; a link with no component has the integral itself. -/
def modifiedIntegral {k : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ChordDiagram.Space.Completed ℂ k :=
  (List.finRange k).foldr
    (fun i x => ChordDiagram.Space.Completed.connectedSum i modifiedIntegral.nu x)
    (Kontsevich.framedLinkIntegral L)

/-- The unknot with framing `ε` in `ℝ³`, drawn as the hump. -/
def omega.unknot (ε : ℤ) : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 where
  toLink := Kontsevich.hump
  framing := fun _ => ε

/-- The element `Ω_n(L)` of the algebra `A(∅)/D_{>n}` for a framed link `L` in `ℝ³`:

`Ω_n(L) = [ι_n(Ž(U₊))]^(-σ₊) · [ι_n(Ž(U₋))]^(-σ₋) · [ι_n(Ž(L))]`,

where `U₊` and `U₋` are the unknots with framings `1` and `-1`, and `σ₊` and `σ₋` are the numbers
of positive and of negative eigenvalues of the linking matrix of `L`, taken in the 3-sphere, with
the framings on the diagonal. Products, powers and inverses are those of the algebra of trivalent
graphs under disjoint union, modulo the graphs with more than `2n` trivalent vertices. In this
algebra a circle without vertices, which `ι_n` produces where an edge joins the two feet of one
chord, is equal to `-2n`: the source identifies `A(∅)/D_{>n}` with the quotient in which the
relation `O_n` (Lemma 3.4) holds. The source writes `Ω_n(M)` for this element, `M` being the
3-manifold obtained by surgery on `L`, and takes `n ≥ 1`; for `n = 0` the formula gives the unit.

See more: le-murakami-ohtsuki p.27
Convention: the source's `Ω_n(M)` is this class when surgery on `L`, a link in `ℝ³`, gives `M`; the source computes `Ž` in Morse position, here `L` may lie in any position, and `Ž(L)` is that of a Morse link isotopic to `L` with the same framings; the coefficients are complex, as the source's; `n = 0`, which the source excludes, gives `1`; terms of `Ž` beyond `n(k+1)` chords are zero in the class; a class without inverse has inverse zero, a default that the two classes `[ι_n(Ž(U±))]` never take. -/
def omega (n : ℕ) {k : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    Space.Truncated ℂ n :=
  Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot 1))) ^
      ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
    Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot (-1)))) ^
      ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia *
    omega.iotaClass ℂ n (modifiedIntegral L)

end LMO

end
