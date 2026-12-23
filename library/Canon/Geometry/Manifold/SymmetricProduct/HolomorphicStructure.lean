/-
The holomorphic structure of the symmetric product that a complex structure of the surface
induces.
-/
import Canon.Lemmas.SymmetricProduct.Holomorphic

/-!
# The holomorphic structure `Sym^d(j)`

A complex structure `j` on a surface `S` gives one on its `d`-fold symmetric product: the one
for which the quotient map from the `d`-fold product is holomorphic.  Such a structure consists of
charts with values in `ℂ^d`, of the law that their changes are holomorphic, and of the law that the
quotient map is.  The library's charts of `SymmetricProductSpace S d` give it.  Statements that
speak of holomorphic curves or of Riemannian metrics on the symmetric product name it through this
file.

## Main definitions

* `SymmetricProductSpace.HolomorphicStructure S d`: the holomorphic structures of `Sym^d(S)` for
  which the quotient map from the product is holomorphic.
* `SymmetricProductSpace.holomorphicStructure S d`: the holomorphic structure `Sym^d(j)`.
-/

open scoped Manifold ContDiff

universe u

namespace SymmetricProductSpace

/-- A *holomorphic structure* on the symmetric product `Sym^d(S)` of a Riemann surface `S` for which
the quotient map is holomorphic: charts with values in `ℂ^d` which cover `Sym^d(S)`, with
holomorphic changes of charts, such that the quotient map from the `d`-fold product of `S`, with its
product structure, is holomorphic.

See more: ozsvath-szabo-holomorphic-disks p.8
Convention: the surface is any Riemann surface and `d` is any number, not only the genus; a structure is given by an atlas, which need not be maximal. -/
class HolomorphicStructure (S : Type u) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    (d : ℕ) extends ChartedSpace (Fin d → ℂ) (SymmetricProductSpace S d),
    IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d) where
  /-- The quotient map from the product is holomorphic. -/
  mdifferentiable_mk : MDifferentiable (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
    (mk : (Fin d → S) → SymmetricProductSpace S d)

/-- The *holomorphic structure* `Sym^d(j)` of the symmetric product `Sym^d(S)` of a Riemann
surface `S` with complex structure `j`, and with it the smooth structure of `Sym^d(S)`: the
complex manifold structure of dimension `d` for which the quotient map from the `d`-fold product
is holomorphic.  Its atlas has a chart for every holomorphic chart `φ` of `S`, which sends an
unordered tuple of points of the domain of `φ` to the lower coefficients of the monic polynomial
whose roots are their images under `φ`.

See more: ozsvath-szabo-holomorphic-disks p.8
Convention: the surface is any nonempty Riemann surface and `d` is any number, not only the genus; the structure is given by its atlas, with the coefficients of polynomials as coordinates, and is the instance on the symmetric product. -/
@[reducible] noncomputable def holomorphicStructure (S : Type u) [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] (d : ℕ) : HolomorphicStructure S d where
  mdifferentiable_mk := mdifferentiable_mk

end SymmetricProductSpace
