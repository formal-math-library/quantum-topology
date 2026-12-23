/-
Admissible triples: compatible triples in which every connected component of the manifold
carries a non-integral class or an edge with a projective colour.
-/
import Canon.CGP.CompatibleTriple
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Admissible triples

Let `T` be a ribbon graph in an oriented 3-manifold `M`, coloured by weight modules of the
unrolled quantum group of `sl(2)` at `q = e^{iπ/r}`, and let `ω` be a class of
`H¹(M ∖ T; ℂ/2ℤ)` such that `(M, T, ω)` is a compatible triple.  The invariants of Costantino,
Geer and Patureau-Mirand and of Blanchet, Costantino, Geer and Patureau-Mirand are defined for
the admissible triples: those in which, on every connected component of `M`, the class `ω` is
not integral or an edge of `T` is coloured by a projective module.

## Main definitions

* `CGP.IsAdmissible r T w`: `(M, T, w)` is an admissible triple.
-/

universe u

open CategoryTheory
open scoped Manifold ContDiff

namespace CGP

open QuantumGroup UnrolledSl2 AlgebraicTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- `(M, T, w)` is an **admissible triple**, for a ribbon graph `T` in the oriented manifold `M`
coloured by weight modules of the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}` and a
class `w` of `H¹(M ∖ T; ℂ/2ℤ)`: it is a compatible triple (`CGP.IsCompatible`) and every
connected component `M_i` of `M` satisfies one of

* (a) the restriction of `w` to `M_i ∖ T` is not integral: `w` takes a value outside `ℤ/2ℤ` on
  a closed curve of `M ∖ T` that lies in `M_i`;
* (b) an edge of `T` in `M_i` is coloured by a projective object of the category of weight
  modules.

For a connected `M` this asks once that `w` be non-integral or that `T` have an edge with a
projective colour.

See more: bcgp-non-semisimple-tqft p.8
Convention: a manifold without points is admissible with its empty graph; non-integral is read on closed curves (a class is integral when it lies in Hom(H₁; ℤ/2ℤ), by universal coefficients); an edge is a ribbon or an annulus; any oriented manifold is allowed, the source's being compact of dimension 3. -/
def IsAdmissible (r : ℕ) [NeZero r] (T : RibbonGraphB.InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) : Prop :=
  IsCompatible r T w ∧ ∀ x : M,
    (∃ (y : ↥(T.support)ᶜ) (γ : Path y y), (y : M) ∈ connectedComponent x ∧
      ∀ n : ℤ, singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w ≠
        ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
    ∃ z ∈ T.strands, z.1 ∈ connectedComponent x ∧ Projective z.2.2.2

end CGP
