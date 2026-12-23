/-
The Vassiliev filtration of the free module on the isotopy classes of links.
-/
import Canon.Knot.FiniteType

/-!
# The Vassiliev filtration

Let `R` be a commutative ring.  The formal `R`-linear combinations of the isotopy classes of
links with `n` components in a manifold `M` form a free `R`-module.  A singular link with `d`
double points gives an element of it: every double point is replaced by the difference of its
two resolutions, which leaves an alternating sum of `2 ^ d` links.  These elements span the
`d`-th term of the Vassiliev filtration, a decreasing chain of submodules that starts with the
whole module.  The linear maps that vanish on the term `d + 1` are the Vassiliev invariants of
order at most `d`.

## Main definitions

* `Knot.vassilievFiltration R I M n d`: the submodule `F_d` of the free `R`-module on the
  isotopy classes of links with `n` components in `M`.
-/

open scoped Manifold

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The `d`-th term `F_d` of the Vassiliev filtration of the free `R`-module on the set of
isotopy classes of links with `n` components in the manifold `M`: the submodule spanned by the
elements `∑ ε, (-1) ^ (number of entries false of ε) • [T ε]`, for all singular links `K` in `M`
with `n` components and exactly `d` double points and all complete resolutions `T` of `K`
(`Knot.MarkedSingularLink.IsUnsignedResolution`), where `[T ε]` is the basis element of the isotopy
class of the link `T ε`.  Such an element is the singular link `K` with every double point
replaced by the difference of its two resolutions, expanded linearly.

See more: ohtsuki-problems-invariants p.26
See more: ohtsuki-problems-invariants p.26
Convention: links are parametrised (so oriented), up to smooth isotopy; the source is the case `n = 1`, `M` the 3-sphere, and `M` may be any charted space; swapping the two resolutions of a double point changes the sign of a generator, not the span, so no positive side is fixed. -/
noncomputable def vassilievFiltration (R : Type*) [CommRing R] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (n d : ℕ) :
    Submodule R (Quot (Link.IsotopicB (I := I) (M := M) (n := n)) →₀ R) :=
  Submodule.span R {x | ∃ (K : MarkedSingularLink I M n d) (T : (Fin d → Bool) → Link I M n),
    K.IsUnsignedResolution T ∧
      x = ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        Finsupp.single (Quot.mk _ (T ε)) (1 : R)}

end Knot
