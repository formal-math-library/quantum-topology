/-
The renormalised invariant `Z` of admissible triples of Blanchet, Costantino, Geer and
Patureau-Mirand.
-/
import Canon.CGP.AdmissibleTriple
import Canon.CGP.ZInvariant

/-!
# The renormalised invariant `Z` of admissible triples

The invariant `N` of Costantino, Geer and Patureau-Mirand is defined for connected admissible
triples.  Blanchet, Costantino, Geer and Patureau-Mirand renormalise it and extend it to all
admissible triples `(M, T, ω)`, where `M` may have several connected components `M₁, …, Mₙ`:

`Z(M, T, ω) = η ^ b₀(M) · λ ^ b₁(M) · ∏ᵢ N(Mᵢ, T ∩ Mᵢ, ω|Mᵢ)`,

with `b₀(M) = n`, `b₁(M)` the first Betti number, `λ = √r' / r²` and `η = 1 / (r √r')`, where
`r' = r` for odd `r` and `r' = r / 2` for even `r`.

## Main definitions

* `CGP.IsAdmissibleTripleValue T ω z`: the number `z` is a value of `Z(M, T, ω)`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology QuantumGroup.UnrolledSl2 RibbonGraphB Set

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}

/-- The number `z` is a value of the **renormalised invariant** `Z(M, T, ω)` of the admissible
triple `(M, T, ω)`: a ribbon graph `T` in the oriented 3-manifold `M`, coloured by weight
modules of the unrolled quantum group at level `r`, and a class `ω` of `H¹(M ∖ T; ℂ / 2ℤ)`.
The level `r` is not divisible by `4`, the triple is admissible (`CGP.IsAdmissible`), and

`z = η ^ b₀(M) · λ ^ b₁(M) · ∏ᵢ N(Mᵢ, T ∩ Mᵢ, ω|Mᵢ)`,

where the `Mᵢ` are the connected components of `M`, `b₀(M)` is their number, `b₁(M)` is the
first Betti number of `M`, `λ = √r' / r²` and `η = 1 / (r √r')` with `r' = r` for odd `r` and
`r' = r / 2` for even `r`.  The manifold is the union of finitely many pairwise disjoint
connected open subsets `U i`, its components; each of them, with the orientation, the part of
the graph and the restriction of the class, has a value `v i` of the invariant `N` of connected
admissible triples (`CGP.IsTripleValue`).  The manifold without points has the value `1`.

The source's `M` is closed.  Here `M` is any oriented 3-manifold, with or without boundary,
compact or not, that has finitely many components, each with a value of `N`.  Its first Betti
number, the rank of `H₁(M; ℤ)`, is a cardinal, read as a natural number in the exponent of `λ`:
as `0` when it is infinite.  For the source's closed `M` it is finite.

See more: bcgp-non-semisimple-tqft p.9
See more: bcgp-non-semisimple-tqft p.8
See more: bcgp-non-semisimple-tqft p.9
Convention: a relation, as `CGP.IsTripleValue`; a component is an open subset, a manifold by the charts of `M`, with the graph whose figure is the part of that of `T` in it; no value when `4 ∣ r`; `M` is not assumed closed, and an infinite first Betti number is read as `0` in the exponent of `λ`. -/
def IsAdmissibleTripleValue (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (z : ℂ) :
    Prop :=
  ¬ 4 ∣ r ∧ IsAdmissible r T w ∧
  ∃ (n : ℕ) (U : Fin n → TopologicalSpace.Opens X) (v : Fin n → ℂ),
    (∀ i, IsConnected (U i : Set X)) ∧
    (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
    (⋃ i, (U i : Set X)) = Set.univ ∧
    (∀ i, ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) (U i))
        (Tᵢ : InManifold (WeightModuleB r) oU)
        (wᵢ : singularCohomologyB ℤ ↥(Tᵢ.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      oU.Preserves o Subtype.val ∧
      (ManifoldFigure.map Subtype.val Tᵢ.figure).IsSame (ManifoldFigure.part T.figure (U i)) ∧
      (∃ ι : C(↥(Tᵢ.support)ᶜ, ↥(T.support)ᶜ),
        (∀ y, (ι y : X) = ((y : U i) : X)) ∧
        singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w = wᵢ) ∧
      IsTripleValue Tᵢ wᵢ (v i)) ∧
    z = eta r ^ n * lambda r ^ (bettiNumber 1 X).toNat * ∏ i, v i

end CGP
