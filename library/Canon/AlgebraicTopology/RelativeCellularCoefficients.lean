import Canon.AlgebraicTopology.RelativeCellularChain
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.Additive

/-!
# Cellular homology of a CW pair with coefficients

For a CW complex `X`, a subcomplex `A` and a module `π` over a commutative ring `R`, the relative
cellular chain complex with coefficients in `π` is `C_*(X, A) ⊗ π`, and its homology is the
homology `H_q(X, A; π)` of the pair with coefficients in `π`.  Both are functors of `π`: a linear
map `f : π ⟶ ρ` induces the chain map `id ⊗ f` and the maps `H_q(X, A; π) ⟶ H_q(X, A; ρ)`.

## Main definitions

* `Topology.CWComplex.Subcomplex.relativeCellularChainComplexWithCoefficients R A`: the functor
  `π ↦ C_*(X, A) ⊗ π`.
* `Topology.CWComplex.Subcomplex.relativeCellularHomologyWithCoefficients R A q`: the functor
  `π ↦ H_q(X, A; π)`.
-/

open CategoryTheory Limits MonoidalCategory

universe u

noncomputable section

namespace Topology.CWComplex.Subcomplex

variable (R : Type u) [CommRing R] {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X}
  [CWComplex C] (A : Subcomplex C)

/-- The relative cellular chain complex of a CW pair with coefficients, as a functor of the
coefficient module.  It sends an `R`-module `π` to the complex `C_*(X, A) ⊗ π`, whose term in
degree `q` is `C_q(X, A) ⊗_R π` and whose differential is `∂ ⊗ id`, and a linear map
`f : π ⟶ ρ` to the chain map `id ⊗ f`. -/
def relativeCellularChainComplexWithCoefficients :
    ModuleCat.{u} R ⥤ ChainComplex (ModuleCat.{u} R) ℕ where
  obj π := ((tensorRight π).mapHomologicalComplex _).obj (relativeCellularChainComplex R A)
  map f := (NatTrans.mapHomologicalComplex ((tensoringRight _).map f) _).app
    (relativeCellularChainComplex R A)
  map_id π := by
    rw [CategoryTheory.Functor.map_id, NatTrans.mapHomologicalComplex_id]
    rfl
  map_comp f g := by
    rw [CategoryTheory.Functor.map_comp, NatTrans.mapHomologicalComplex_comp]
    rfl

/-- The **homology of a CW pair with coefficients**, as a functor of the coefficient module.
For a CW complex `X` (a subset `C` of a Hausdorff space with Mathlib's CW structure), a
subcomplex `A`, a commutative ring `R` and a natural number `q`, the functor sends an
`R`-module `π` to `H_q(X, A; π)`, the homology in degree `q` of the complex `C_*(X, A) ⊗ π`
with the differential `∂ ⊗ id`, where `C_*(X, A) = C_*(X) / C_*(A)` is the relative cellular
chain complex over `R`; it sends a linear map `f : π ⟶ ρ` to the map
`H_q(X, A; π) ⟶ H_q(X, A; ρ)` induced by the chain map `id ⊗ f`.

Convention: the coefficients are a module over any commutative ring `R`, and the cellular chains
are taken over `R`; abelian groups are the case `R = ℤ`. The degree `q` is a natural number; in
negative degrees the groups vanish. The ring, the module and the space lie in one universe.

See more: standard textbooks -/
def relativeCellularHomologyWithCoefficients (q : ℕ) : ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  relativeCellularChainComplexWithCoefficients R A ⋙ HomologicalComplex.homologyFunctor _ _ q

end Topology.CWComplex.Subcomplex
