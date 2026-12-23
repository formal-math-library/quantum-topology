/-
The dual of a finite free Hopf algebra, as an object of the category of Hopf algebras.
-/
import Canon.Hopf.DualHopfAlgebra
import Mathlib.Algebra.Category.HopfAlgCat.Basic

/-!
# The dual Hopf algebra

Let `H` be a Hopf algebra over a commutative ring `R` which is finite and free as an
`R`-module, for instance a finite-dimensional Hopf algebra over a field. Its linear dual `H*`
is again a Hopf algebra: every structure map of `H*` is the transpose of a structure map of `H`.

* `Hopf.dualHopfAlgebra R H`: the dual Hopf algebra `H*`, as an object of Mathlib's category
  `HopfAlgCat R` of Hopf algebras over `R`. Its underlying type is `Hopf.Dual R H`.

The underlying module of `Hopf.dualHopfAlgebra R H` is again finite and free.
-/

namespace Hopf

variable (R H : Type*) [CommRing R] [Semiring H] [HopfAlgebra R H] [Module.Free R H]
  [Module.Finite R H]

/-- The *dual Hopf algebra* `H*` of a Hopf algebra `H` which is finite and free as a module over
the commutative ring `R`, as an object of the category of Hopf algebras over `R`.

Its elements are the linear forms on `H`, the elements of `Hopf.Dual R H`, and its structure
maps are the transposes of those of `H`:
* the product is the transpose of the coproduct of `H`: `(f * g) x = ∑ f x₁ * g x₂` for
  `Δ x = ∑ x₁ ⊗ x₂`;
* the unit is the counit of `H`;
* the coproduct is `Hopf.Dual.comul R H`, the transpose of the product of `H`:
  `Δ f = ∑ f₁ ⊗ f₂` with `f (x * y) = ∑ f₁ x * f₂ y`;
* the counit is `Hopf.Dual.counit R H`, the transpose `f ↦ f 1` of the unit of `H`;
* the antipode is `Hopf.Dual.antipode R H`, the transpose `f ↦ f ∘ S` of the antipode of `H`.

See more: egno-tensor-categories p.110
See more: egno-tensor-categories p.111
Convention: `H* ⊗ H*` is paired with `H ⊗ H` by `⟨f ⊗ g, x ⊗ y⟩ = f x * g y`, first factor with first factor; the finite-dimensional Hopf algebra over a field of the source is any Hopf algebra that is finite and free as a module over a commutative ring. -/
noncomputable def dualHopfAlgebra : HopfAlgCat R :=
  HopfAlgCat.of R (Dual R H)

instance dualHopfAlgebra.instFree : Module.Free R (dualHopfAlgebra R H) := by
  unfold dualHopfAlgebra
  infer_instance

instance dualHopfAlgebra.instFinite : Module.Finite R (dualHopfAlgebra R H) := by
  unfold dualHopfAlgebra
  infer_instance

end Hopf
