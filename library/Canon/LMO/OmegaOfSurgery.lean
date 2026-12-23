import Canon.LMO.Invariant
import Canon.Bordism.Basic
import Canon.Kirby.Surgery

/-!
# The element `Ω_n(M)` of a 3-manifold given by surgery

Le, Murakami and Ohtsuki attach to a closed oriented 3-manifold `M`, for every positive integer
`n`, an element `Ω_n(M)` of the algebra of trivalent graphs modulo those of degree greater than
`n`. It is read off a framed link on which surgery gives `M`: it is the element `Ω_n` of that
link. This file names it as an element attached to the manifold together with the chosen link.

## Main definitions

* `LMO.omegaOfSurgery n M L hL hM`: the element `Ω_n(M)` of `A(∅)/D_{>n}`, computed from a Morse
  framed link `L` on which surgery gives `M`.
-/

open scoped Manifold

noncomputable section

namespace LMO

open Jacobi

/-- The element `Ω_n(M)` of a closed oriented 3-manifold `M`, computed from a Morse framed link
`L` in `ℝ³` such that surgery on `L`, seen in the 3-sphere, gives `M`:

`Ω_n(M) = [ι_n(Ž(U₊))]^(-σ₊) · [ι_n(Ž(U₋))]^(-σ₋) · [ι_n(Ž(L))]`,

an element of the algebra `A(∅)/D_{>n}` of trivalent graphs under disjoint union, modulo the
graphs of degree greater than `n`, that is, with more than `2n` trivalent vertices. Here `Ž` is
the modified framed Kontsevich integral, `[ι_n(·)]` is the class of the image under the map
`ι_n`, `U₊` and `U₋` are the unknots with framings `1` and `-1`, and `σ₊` and `σ₋` are the numbers
of positive and of negative eigenvalues of the linking matrix of `L`. The value is that of the
chosen link `L`: the two hypotheses say for which pairs of a manifold and a link the source
writes `Ω_n(M)`, and are not used in the computation. That another link presenting `M` gives the
same element is a theorem of the source, and is not part of this definition.

See more: le-murakami-ohtsuki p.27
See more: le-murakami-ohtsuki p.27
Convention: the coefficients are complex, as in le-murakami-ohtsuki p.4, where the page says rational; `L` lies in `ℝ³` in Morse position, which every link has up to isotopy; `n = 0`, outside the source's range, gives `1`; a negative power is a power of `Ring.inverse`. -/
def omegaOfSurgery (n : ℕ) (M : BordismB.ClosedOrientedManifold 3) {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (_hL : L.toLink.IsMorse)
    (_hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation) : Space.Truncated ℂ n :=
  omega n L

end LMO

end
