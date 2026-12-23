/-
The Vassiliev–Goussarov skein modules of a manifold.
-/
import Canon.Knot.VassilievFiltration

/-!
# The Vassiliev–Goussarov skein modules

Let `R` be a commutative ring and `M` a manifold.  The free `R`-module on the isotopy classes of
links with `n` components in `M` is filtered by the submodules `C_m` spanned by the singular
links with `m` double points (`Knot.vassilievFiltration`).  The quotient by `C_{k + 1}` is the
`k`-th Vassiliev–Goussarov skein module of `M`; its linear maps to a module are the Vassiliev
invariants of order at most `k`.

## Main definitions

* `Knot.VassilievGoussarovSkeinModule R I M n k`: the module `W_k(M; R)`.

## Auxiliary definitions

* `Knot.VassilievGoussarovSkeinModule.mk`: the quotient map onto `W_k(M; R)`.
-/

open scoped Manifold

noncomputable section

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

set_option backward.inferInstanceAs.wrap false in
/-- The `k`-th Vassiliev–Goussarov skein module `W_k(M; R)` of the manifold `M` over the
commutative ring `R`: the quotient of the free `R`-module on the set of isotopy classes of links
with `n` components in `M` by its submodule `C_{k + 1}`, the term `k + 1` of the
Vassiliev–Goussarov filtration (`Knot.vassilievFiltration`).  The term `C_m` is spanned by the
singular links with exactly `m` double points, each read as the signed sum of the `2 ^ m` links
that resolve its double points.

See more: ohtsuki-problems-invariants p.81
See more: ohtsuki-problems-invariants p.82
See more: ohtsuki-problems-invariants p.81
Convention: links are parametrised (so oriented), up to smooth isotopy; the source's knots are the case `n = 1`, and `M` may be any charted space (source: a 3-manifold); `C_m` does not depend on which resolution of a double point is called positive, so no side is fixed. -/
def VassilievGoussarovSkeinModule (R : Type*) [CommRing R] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (n k : ℕ) : Type _ :=
  (Quot (Link.IsotopicB (I := I) (M := M) (n := n)) →₀ R) ⧸ vassilievFiltration R I M n (k + 1)
deriving AddCommGroup, Module R

/-- The quotient map onto the Vassiliev–Goussarov skein module `W_k(M; R)`: it takes a formal
linear combination of isotopy classes of links to its class. -/
def VassilievGoussarovSkeinModule.mk {R : Type*} [CommRing R]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n k : ℕ} :
    (Quot (Link.IsotopicB (I := I) (M := M) (n := n)) →₀ R) →ₗ[R]
      VassilievGoussarovSkeinModule R I M n k :=
  Submodule.mkQ _

end Knot

end
