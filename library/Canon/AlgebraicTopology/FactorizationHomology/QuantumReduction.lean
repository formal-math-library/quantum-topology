import Canon.RingTheory.HopfAlgebra.BraidedDual
import Canon.CategoryTheory.Monoidal.AlgebraObject.Braided
import Canon.CategoryTheory.Monoidal.Module.TwistedBimodule
import Canon.Geometry.Manifold.Topological.EmbeddingCategory
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Untwisted
import Mathlib.Algebra.Category.HopfAlgCat.Basic
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations

noncomputable section

open TensorProduct Coalgebra MvPolynomial

namespace HopfAlgebra

variable {k H H' A : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring H'] [Algebra k H']
  [Ring A] [Algebra k A]

/-- A quantum moment map `μ : H' → A` (GJS, Def. 3.7): an `H`-linear algebra map with
`μ(x) a = (x₍₁₎ . a) μ(x₍₂₎)`, `δ x = x₍₁₎ ⊗ x₍₂₎`, for the coaction `δ` and action `ρ'` on `H'` and
the action `ρ` on `A`. The source asks more: `ρ` and `ρ'` make `A` and `H'` module algebras and `δ`
makes `H'` a comodule algebra. Here `ρ` and `ρ'` are any bilinear maps and `δ` need not respect the
product of `H'`. `FurtherTheory.IsQuantumMomentMap` is the notion with these conditions, under which
the two agree; use it instead. Neither is the notion for a braided tensor category, which is
`CategoryTheory.BraidedCategory.CoendAlgebra.IsQuantumMomentMap`.
Not claimed: BZBJ's weaker notion (any algebra map `F_A → A` in `A`).
See more: ganev-jordan-safronov, Definition 3.7, p. 23.
Catalogue: qt-def-quantum-moment-map-2. -/
structure QuantumMomentMap (δ : LeftComodule k H H') (ρ' : H →ₗ[k] H' →ₗ[k] H')
    (ρ : H →ₗ[k] A →ₗ[k] A) where
  /-- The algebra map `μ : H' → A`. -/
  toAlgHom : H' →ₐ[k] A
  /-- `μ` is `H`-linear. -/
  map_smul (h : H) (x : H') : toAlgHom (ρ' h x) = ρ h (toAlgHom x)
  /-- The quantum moment map equation `μ(x) a = (x₍₁₎ . a) μ(x₍₂₎)`. -/
  mul_eq (x : H') (a : A) : toAlgHom x * a =
    TensorProduct.lift ((LinearMap.mul k A).compl₁₂ (ρ.flip a) toAlgHom.toLinearMap) (δ.coact x)

end HopfAlgebra
