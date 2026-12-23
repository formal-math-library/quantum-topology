/-
The invariant `Z₂` of Blanchet, Costantino, Geer and Patureau-Mirand: the renormalised invariant
at `r = 2`, computed with reduced Kirby colours.
-/
import Canon.CGP.ReducedKirbyColor
import Canon.CGP.SurgeryInvariant
import Canon.LinearAlgebra.Matrix.Inertia

/-!
# The invariant `Z₂` and the reduced Kirby colours

At `r = 2`, so `q = i`, the Kirby colour `Ω_α = d(α - 1) V_{α - 1} + d(α + 1) V_{α + 1}` of the
unrolled quantum group of `sl(2)` can be replaced by half of its second summand, the reduced
Kirby colour `Ω̃_α = (d(α + 1) / 2) V_{α + 1}`.  It makes sense for every `α` which is not zero
modulo `2`, integers included, and so the invariant `Z` extends at `r = 2` to all triples with a
surgery presentation whose components have non-zero colours in `ℂ/2ℤ`: for a connected manifold
`M = S³(L)` with a coloured ribbon graph `T` and a class `ω`,

`Z₂(M, T, ω) = (1 / 2) i^{-σ} F'((L_j, Ω̃_{α_j}), T)`,

where `σ` is the signature of the linking matrix of `L`.

## Main definitions

* `CGP.IsReducedValue.normalization B`: the factor `(1 / 2) i^{-σ}` of a linking matrix `B`.
* `CGP.IsReducedValue T ω z`: the number `z` is a value of `Z₂(M, T, ω)`.
-/

universe u

open CategoryTheory Set
open scoped Manifold ContDiff

noncomputable section

namespace CGP

open QuantumGroup UnrolledSl2 AlgebraicTopology Metric

/-- The normalisation factor `η δ^{-σ} = (1 / 2) i^{-σ}` of the invariant `Z` at `r = 2` for a
framed link with the linking matrix `B`, where `σ` is the signature of `B`: the number of its
positive eigenvalues minus the number of its negative eigenvalues, counted with multiplicity. -/
def IsReducedValue.normalization {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : ℂ :=
  1 / 2 * Complex.I ^ (-(B.map (Int.cast : ℤ → ℝ)).signature)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The number `z` is a value of the invariant `Z₂(M, T, ω)` of Blanchet, Costantino, Geer and
Patureau-Mirand, their normalised invariant `Z` at `r = 2`, where its parameters are `λ = 1 / 4`,
`η = 1 / 2` and `δ = i`, for a ribbon graph `T` in the oriented 3-manifold `M` coloured by weight
modules of the unrolled quantum group of `sl(2)` at `q = i` and a class `ω` of `H¹(M ∖ T; ℂ/2ℤ)`
compatible with the colours (`CGP.IsCompatible`).

Convention: a relation: no presentation, no value. The value rests on a choice of presentation and of numbers `α_j`, nonzero modulo `2` (odd integers included, as at `r = 2` in the source), harmless by the source; presentation and colouring are those of `CGP.IsPresentationColouring`; `M` carries no weight. 

In detail:

`z = (1 / 2) i^{-σ} F'((L_j, Ω̃_{α_j}), T)`

for some surgery presentation `M = S³(L)` of `(M, T)` by a framed link `L` of the 3-sphere on
whose components `ω` takes non-zero values, so that `M` is connected and closed, where every
component `L_j` is coloured by the reduced Kirby colour `Ω̃_{α_j}` of a complex number `α_j` whose
class modulo `2` is the value of `ω` on a meridian of `L_j`, `F'` is the renormalised invariant
of coloured ribbon graphs of the 3-sphere, and `σ` is the signature of the linking matrix of
`L`. For the empty graph in a closed connected `M` and `ω ≠ 0` there is exactly one value
(`CGP.isRefinedTorsion_classCharacter_eq_isReducedValue_mul_proved`), and if `ω` is not integral it
is `η λ^{b₁(M)}` times the value of the general invariant `N` at `r = 2`
(`CGP.isSurgeryValue_two_iff_of_support_eq_empty`).

In detail: `L` has a tube `Tb`, whose parallels are its framing, and surgery along it gives `M`
through the map `φ` of the 3-sphere; the ribbon diagram `Λ` of the cube is `L ∪ T` read in
`ℝ³`, with the annuli `κ j` over the components of `L`; `g` is the colouring of the ribbons of
`Λ` induced by `ω`; either `L` is not empty and `g (κ j) ≠ 0` in `ℂ/2ℤ` for every `j`, or `L` is
empty and some edge of `T` has a projective colour; `α j` is a complex number of class `g (κ j)`;
the linking matrix has the linking numbers of the parallels with their components on the
diagonal, and `σ` is the number of its positive eigenvalues minus the number of its negative
ones.

See more: standard textbooks
See more: bcgp-non-semisimple-tqft p.52 -/
def IsReducedValue (T : RibbonGraphB.InManifold (WeightModuleB 2) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (z : ℂ) :
    Prop :=
  IsCompatible 2 T w ∧
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (Λ : RibbonGraphB.Diagram
        (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB 2))
        RibbonGraphB.Boundary.empty)
      (κ : Fin n → Fin Λ.graph.ribbons)
      (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (α : Fin n → ℂ) (v : ℂ),
      IsPresentationColouring Tb φ Λ κ T w g ∧
        ((n ≠ 0 ∧ ∀ j, g (κ j) ≠ 0) ∨ (n = 0 ∧ ∃ ρ, Projective (Λ.colouring.ribbon ρ))) ∧
        (∀ j, ((α j : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ j)) ∧
        IsColouredValue 2 Λ κ (fun j => reducedKirbyColor (α j)) v ∧
        z = IsReducedValue.normalization
          (L.linkingMatrix fun j => (Tb.corePair j).sphereLinkingNumber 0 1) * v

end CGP
