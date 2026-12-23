/-
The invariant `Z` of closed decorated cobordisms of Blanchet, Costantino, Geer and
Patureau-Mirand.
-/
import Canon.AlgebraicTopology.BettiNumber
import Canon.CGP.DecoratedCobordism
import Canon.CGP.SurgeryInvariant

/-!
# The invariant `Z` of closed decorated cobordisms

The invariant `N` of Costantino, Geer and Patureau-Mirand is computed from a computable surgery
presentation of a compatible triple.  Blanchet, Costantino, Geer and Patureau-Mirand extend it
to all connected admissible triples, by modifying the graph along an edge with a projective
colour when the class is integral, and renormalise it to an invariant `Z` of admissible triples,
multiplicative for disjoint unions, and of closed decorated cobordisms.

## Main definitions

* `CGP.IsProjectiveModification T ω T' ω'`: the pair `(T', ω')` is a local modification of the
  pair `(T, ω)` along an edge with a projective colour.
* `CGP.IsTripleValue T ω x`: the number `x` is a value of `N(M, T, ω)`, for a connected
  admissible triple.
* `CGP.DecoratedCobordism.IsValue X z`: the number `z` is a value of `Z` on the closed decorated
  cobordism `X`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory
  MonoidalCategory Set

noncomputable section

namespace CGP

/-- The scalar `λ = √r' / r²` at level `r`, where `r' = r` for odd `r` and `r' = r / 2` for even
`r`. -/
def lambda (r : ℕ) : ℂ :=
  (Real.sqrt (if Even r then (r : ℝ) / 2 else r) : ℂ) / (r : ℂ) ^ 2

/-- The scalar `η = 1 / (r √r')` at level `r`, where `r' = r` for odd `r` and `r' = r / 2` for
even `r`. -/
def eta (r : ℕ) : ℂ :=
  1 / ((r : ℂ) * (Real.sqrt (if Even r then (r : ℝ) / 2 else r) : ℂ))

/-- The closed unit cube `[0, 1]² × [0, 1]`. -/
def cube : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ unitSquare ∧ p.2.2 ∈ Icc (0 : ℝ) 1}

variable {r : ℕ} [NeZero r] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}

/-- The pair `(T', ω')` is a **local modification** of the pair `(T, ω)` along an edge with a
projective colour, for ribbon graphs `T` and `T'` in the oriented 3-manifold `X` coloured by
weight modules of the unrolled quantum group at level `r` and classes `ω` of
`H¹(X ∖ T; ℂ / 2ℤ)` and `ω'` of `H¹(X ∖ T'; ℂ / 2ℤ)`.

There are a projective module `P`, a complex number `α` which is not an integer, a module `W`
and morphisms `f : P → V_α ⊗ W` and `g : V_α ⊗ W → P` with `g ∘ f = Id_P`, and an
orientation-preserving embedding `β` of a neighbourhood of the cube into `X`, such that

* in the image of the cube, `T` is the image of a vertical ribbon coloured by `P`, directed
  upwards;
* in the image of the cube, `T'` is the image of the graph `Γ_α` from `(P, +)` to `(P, +)`: the
  coupon coloured by `g` on top of the coupon coloured by `f`, joined by a ribbon coloured by
  `V_α` and a ribbon coloured by `W`;
* outside the image of the cube `T` and `T'` are the same graph, and `ω` and `ω'` have the same
  restriction to the complement of `T` and of the image of the cube;
* the triple `(X, T', ω')` is compatible.

By compatibility `ω'` takes on a meridian of the new edge the degree of its colour `V_α`, which
is the class of `α + r - 1` modulo `2`.  Where it describes the modification the source prints
`α` for this value; as we read it, that looks like a misprint for even `r`, where the class of `α` is not the degree of
`V_α` and so not compatible, and the value `α + r - 1` is the one of the stabilised class of
Costantino, Geer and Patureau-Mirand, whose invariant is being extended.

See more: bcgp-non-semisimple-tqft p.9
See more: bcgp-non-semisimple-tqft p.7
See more: costantino-geer-patureau-surgery-non-semisimple p.12
Convention: a relation; a neighbourhood in the edge is a cube embedded with the orientation, `Γ_α` is drawn in it; `ω'` is fixed by its restriction away from the cube and by compatibility, so it is `α + r - 1` (the degree, p.7; CGP Definition 2.6), not the printed `α`, on the meridians of the new edge. -/
def IsProjectiveModification (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (T' : InManifold (WeightModuleB r) o)
    (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) : Prop :=
  ∃ (P W : WeightModuleB r) (α : ℂ) (f : P ⟶ typicalModule r α ⊗ W)
    (g : typicalModule r α ⊗ W ⟶ P) (N : Set (ℝ × ℝ × ℝ)) (β : ℝ × ℝ × ℝ → X),
    Projective P ∧ (∀ n : ℤ, α ≠ n) ∧ f ≫ g = 𝟙 P ∧ IsOpen N ∧ cube ⊆ N ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ β N ∧ InjOn β N ∧
    (∀ p ∈ N,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o β p) ∧
    ManifoldFigure.part T.figure (β '' cube) =
      Figure.image (𝓡∂ (2 + 1)) β
        (RibbonDiagramB.figure (RibbonDiagramB.id (FreeMonoidalCategory.of (P, true)))) ∧
    ManifoldFigure.part T'.figure (β '' cube) =
      Figure.image (𝓡∂ (2 + 1)) β
        (RibbonDiagramB.figure
          ((RibbonDiagramB.coupon (FreeMonoidalCategory.of (P, true))
              ((FreeMonoidalCategory.of (typicalModule r α, true)).tensor
                (FreeMonoidalCategory.of (W, true))) f).comp
            (RibbonDiagramB.coupon _ (FreeMonoidalCategory.of (P, true)) g))) ∧
    ManifoldFigure.part T.figure (β '' cube)ᶜ = ManifoldFigure.part T'.figure (β '' cube)ᶜ ∧
    (∃ (ι : C(↥(T.support ∪ β '' cube)ᶜ, ↥(T.support)ᶜ))
        (ι' : C(↥(T.support ∪ β '' cube)ᶜ, ↥(T'.support)ᶜ)),
      (∀ y, (ι y : X) = y) ∧ (∀ y, (ι' y : X) = y) ∧
      singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w =
        singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι' w') ∧
    IsCompatible r T' w'

/-- The number `x` is a value of the invariant `N(X, T, ω)` of a connected admissible triple:
a ribbon graph `T` in the connected oriented 3-manifold `X`, coloured by weight modules of the
unrolled quantum group at level `r`, with a class `ω` of `H¹(X ∖ T; ℂ / 2ℤ)`.

Either `x` is computed from a computable surgery presentation of `(X, T, ω)`, as in the theorem
of Costantino, Geer and Patureau-Mirand (`CGP.IsSurgeryValue`); or the class `ω` is integral,
taking its values on closed curves in `ℤ / 2ℤ`, and `x` is computed from a computable surgery
presentation of a local modification `(X, T', ω')` of the triple along an edge with a
projective colour (`CGP.IsProjectiveModification`).

See more: bcgp-non-semisimple-tqft p.9
Convention: a relation: the value rests on a modification, a presentation and Kirby colours, harmless by the sources' theorem; the class is read on right-hand meridians of drawn ribbons, as in `CGP.IsCompatible`; admissibility not asked; compatibility is, through `CGP.IsSurgeryValue`; no presentation, no value. -/
def IsTripleValue (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (x : ℂ) :
    Prop :=
  IsSurgeryValue r T w x ∨
    (∀ (y : ↥(T.support)ᶜ) (γ : Path y y), ∃ n : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w =
        ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
    ∃ (T' : InManifold (WeightModuleB r) o)
      (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      IsProjectiveModification T w T' w' ∧ IsSurgeryValue r T' w' x

/-- The number `z` is a value of the invariant `Z` of Blanchet, Costantino, Geer and
Patureau-Mirand on the decorated cobordism `X`, which is meant to be closed: a decorated
cobordism between decorated surfaces without points, that is a closed oriented 3-manifold `M`
with a ribbon graph `T`, a class `ω` of `H¹(M ∖ T; ℂ / 2ℤ)` and a weight `n`.  The level `r`
is at least `2` and not divisible by `4`, and

`z = δ ^ n · η ^ b₀(M) · λ ^ b₁(M) · ∏ᵢ N(Mᵢ, T ∩ Mᵢ, ω|Mᵢ)`,

where the `Mᵢ` are the connected components of `M`, `b₀(M)` is their number, `b₁(M)` is the
first Betti number of `M`, `λ = √r' / r²` and `η = 1 / (r √r')` with `r' = r` for odd `r` and
`r' = r / 2` for even `r`, and `δ = λ Δ₊`.  The manifold of `X` is the union of finitely many
pairwise disjoint connected open subsets, its components; each component, with the orientation,
the part of the graph and minus the restriction of the class of `X`, has a value `v i` of the
invariant `N` (`CGP.IsTripleValue`).  The class is negated because a decorated cobordism reads
its class on the meridians which turn around the drawn ribbons by the left-hand rule, those of
the marked points of a decorated surface, while `CGP.IsTripleValue` reads it, as
`CGP.IsCompatible`, on those which turn by the right-hand rule.  The empty manifold with weight
`n` has the value `δ ^ n`; here `δ = λ Δ₊` is the source's `q^{-3/2} e^{-i(s+1)π/4}` for `r` not
divisible by `4`, with `s` in `{1, 2, 3}` congruent to `r` modulo `4`.

The source defines `Z` for closed decorated cobordisms and `r ≥ 2` not divisible by `4`.  Here
a decorated cobordism with a non-empty end has no value, and no decorated cobordism has a value
when `r = 1` or `r` is divisible by `4`.

See more: bcgp-non-semisimple-tqft p.9
See more: bcgp-non-semisimple-tqft p.11
Convention: a relation, as `CGP.IsTripleValue`, which reads the class on the right-hand meridians of the drawn ribbons, a decorated cobordism on the left-hand ones: hence the minus; as in the source, no value for a non-empty end, for `r < 2` or for `4 ∣ r`. -/
def DecoratedCobordism.IsValue {E E' : DecoratedSurface r} (X : DecoratedCobordism E E')
    (z : ℂ) : Prop :=
  2 ≤ r ∧ ¬ 4 ∣ r ∧
  ∃ (n : ℕ) (U : Fin n → TopologicalSpace.Opens X.toBordismB.carrier) (v : Fin n → ℂ),
    (∀ i, IsConnected (U i : Set X.toBordismB.carrier)) ∧
    (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
    (⋃ i, (U i : Set X.toBordismB.carrier)) = Set.univ ∧
    (∀ i, ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) (U i))
        (T : InManifold (WeightModuleB r) oU)
        (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      oU.Preserves X.toBordismB.orientation Subtype.val ∧
      (ManifoldFigure.map Subtype.val T.figure).IsSame (X.graph.figure.part (U i)) ∧
      (∃ ι : C(↥(T.support)ᶜ, ↥(X.graph.support)ᶜ),
        (∀ y, (ι y : X.toBordismB.carrier) = ((y : U i) : X.toBordismB.carrier)) ∧
        singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι
          (relativeCohomology.forget ℤ ↥(X.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
            X.graph.basePoints 1 X.cohomologyClass) = -w) ∧
      IsTripleValue T w (v i)) ∧
    z = (lambda r * deltaPlus r) ^ X.weight *
      (eta r ^ n * lambda r ^ (bettiNumber 1 X.toBordismB.carrier).toNat * ∏ i, v i)

end CGP
