/-
The third skein module of an oriented 3-manifold, with its classes of links.
-/
import Canon.Homfly.SkeinModule

/-!
# The third skein module `S₃(M)`

The third skein module of an oriented 3-manifold `M` is the HOMFLYPT skein module of `M`: a
module over `ℤ[v, v⁻¹, z, z⁻¹]` with one generator for each isotopy class of oriented links of
`M`, the empty link among them, and with the relations `v⁻¹ L₊ - v L₋ = z L₀` for the skein
triples of `M` and `v⁻¹ ∅ - v ∅ = z T₁` for the trivial knots `T₁` of `M`.

## Main definitions

* `Homfly.thirdSkeinModule o`: the module, for the orientation `o` of `M`.
* `Homfly.thirdSkeinModule.mk o K`: the class of the oriented link `K`.

## Implementation notes

The module is the quotient `Homfly.SkeinModule.Over` at the ring `ℤ[v, v⁻¹, z, z⁻¹]`, the unit
`Homfly.laurentV` and the variable `z`; it is the same object of `ModuleCat` as
`Homfly.SkeinModule o`, which the tests state.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Homfly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The third skein module `S₃(M)` of the oriented 3-manifold `M`, with the orientation `o`, also
called its HOMFLYPT skein module.  Let `R` be the ring `ℤ[v, v⁻¹, z, z⁻¹]`.  The module is the
quotient of the free `R`-module on the set of isotopy classes of oriented links of `M`, in which
the empty link has a class, by the submodule spanned by the elements `v⁻¹ L₊ - v L₋ - z L₀`, one
for each skein triple `(L₊, L₋, L₀)` of oriented links of `M`, and by the elements
`v⁻¹ ∅ - v ∅ - z T₁`, one for each trivial knot `T₁` of `M`.

See more: przytycki-skein-modules-handbook p.11
See more: przytycki-skein-modules-handbook p.12
See more: ohtsuki-problems-invariants p.75
See more: przytycki-skein-modules-handbook p.11
Convention: `M` is any oriented smooth manifold, the source's case being dimension three; in other dimensions there are no coordinate balls, hence no relations; the ring is Laurent polynomials in `z` over those in `v` over `ℤ`; one empty-link relation per trivial knot; the module is an object of `ModuleCat`. -/
def thirdSkeinModule (o : Manifold.Orientation I M) :
    ModuleCat (LaurentPolynomial (LaurentPolynomial ℤ)) :=
  ModuleCat.of (LaurentPolynomial (LaurentPolynomial ℤ))
    (SkeinModule.Over o (LaurentPolynomial (LaurentPolynomial ℤ)) laurentV (LaurentPolynomial.T 1))

/-- The class in the third skein module of `M` of an oriented link of `M`, with any number of
components. -/
def thirdSkeinModule.mk (o : Manifold.Orientation I M) {n : ℕ} (K : Knot.Link I M n) :
    thirdSkeinModule o :=
  SkeinModule.Over.mk o (LaurentPolynomial (LaurentPolynomial ℤ)) laurentV (LaurentPolynomial.T 1) K

end Homfly
