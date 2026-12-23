import Canon.CGP.SurgeryInvariant
import Canon.RibbonGraph.EmptyBoundary

/-!
# The surgery invariant `N` of a compatible triple is well defined

Statement of the theorem of Costantino, Geer and Patureau-Mirand: the number
`F'(L ∪ T) / (Δ₊^p Δ₋^s)` computed from a computable surgery presentation `L` of a compatible
triple `(M, T, ω)`, with Kirby colours on the components of `L`, exists, depends neither on the
presentation nor on the Kirby colours, and is an invariant of the triple up to
orientation-preserving diffeomorphism.
-/

universe u

namespace CGP

open QuantumGroup UnrolledSl2 AlgebraicTopology
open scoped Manifold ContDiff

/-- Let `r ≥ 2` be an integer not divisible by `4`, `q = e^{iπ/r}`, and let `C` be the category
of weight modules of the unrolled quantum group of `sl(2)`.  Let `(M, T, ω)` be a compatible
triple: `M` is a connected, closed, oriented 3-manifold, `T` a `C`-coloured ribbon graph in `M`
and `ω` a class of `H¹(M ∖ T; ℂ/2ℤ)`, the colour of each edge of `T` having the degree that `ω`
gives to its meridian.  If `L` is a framed link of the 3-sphere that is a computable surgery
presentation of `(M, T, ω)`, the number

`N(M, T, ω) = F'(L ∪ T) / (Δ₊^p Δ₋^s)`,

where each component `L_i` is coloured by a Kirby colour of degree `g_ω(L_i)` and `(p, s)` is
the signature of the linking matrix of `L`, is well defined and is an invariant of the triple
up to orientation-preserving diffeomorphism.  The constants `Δ₋` and `Δ₊` are the factors left when
an unknot with framing `-1` or `+1`, coloured by a Kirby colour, is removed from around a strand
`V_β`, `β` not an integer: `CGP.sum_eval_circled_eq`, and `CGP.sum_kirbyColor_circled_eq_mul` for
the values of `F'`.

Precisely, `CGP.IsSurgeryValue r T ω x` says that `x` is this quotient for some computable
surgery presentation of `(M, T, ω)` and some Kirby colours of the prescribed degrees, and:

* if the link `L`, with the diagram `Λ` of `L ∪ T` and the induced colouring `g`, is a
  computable surgery presentation of `(M, T, ω)`, then `F'` has a value on `L ∪ T` for all
  Kirby colours `Ω_{α_i}` on the components of `L` with `α_i` of class `g_ω(L_i)` modulo `2`,
  and there is exactly one number `x` that is a value of `N(M, T, ω)`: the quotient exists, and
  it is the same for all computable surgery presentations and all such Kirby colours;
* if `T'` is a `C`-coloured ribbon graph in an oriented 3-manifold `M'`, `ω'` a class of
  `H¹(M' ∖ T'; ℂ/2ℤ)`, and `f : M → M'` an orientation-preserving diffeomorphism that carries `T`
  onto `T'` as coloured ribbon graphs and pulls `ω'` back to `ω`, then `N(M', T', ω')` and
  `N(M, T, ω)` have the same values;
* the constants `Δ₊` and `Δ₋` by whose powers one divides are not zero.

Catalogue: qt-thm-surgery-formula-for-n-via-the-renormalized-ribbon-invariant
First proved or stated (we believe): Costantino, Geer, Patureau-Mirand (2014), Quantum invariants of 3-manifolds via link surgery presentations and non-semi-simple categories. -/
theorem existsUnique_isSurgeryValue (r : ℕ) [NeZero r] (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    (T : RibbonGraphB.InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (hc : IsCompatible r T w) :
    (∀ {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
        (Tb : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (Λ : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary (WeightModuleB r)) ∅)
        (κ : Fin n → Fin Λ.graph.ribbons)
        (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
        IsComputablePresentation T w Tb φ Λ κ g →
        (∀ α : Fin n → ℂ, (∀ i, ((α i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ i)) →
          ∃ v : ℂ, IsKirbyColouredValue r Λ κ α v) ∧
        ∃! x : ℂ, IsSurgeryValue r T w x) ∧
      (∀ {M' : Type u} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
        [IsManifold (𝓡 3) ∞ M'] {o' : Manifold.Orientation (𝓡 3) M'}
        (T' : RibbonGraphB.InManifold (WeightModuleB r) o')
        (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
        (f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'), IsTripleDiffeomorphism f T w T' w' →
        ∀ x : ℂ, IsSurgeryValue r T' w' x ↔ IsSurgeryValue r T w x) ∧
      deltaPlus r ≠ 0 ∧ deltaMinus r ≠ 0 := sorry

end CGP
