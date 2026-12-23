import Canon.Algebra.Homology.ChainComplex.Basic
import Canon.Algebra.Homology.Kunneth
import Mathlib.Algebra.Homology.Additive

open CategoryTheory MonoidalCategory

universe u

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*}

/-- The functor `C_* ↦ C_* ⊗ M` on chain complexes of `R`-modules: `(C ⊗ M)_n = C_n ⊗_R M`,
with differential `∂ ⊗ Id`, `(∂ ⊗ Id)(Σ cᵢ ⊗ mᵢ) = Σ (∂cᵢ) ⊗ mᵢ`, and `f ⊗ Id` on a chain map
`f`. It is covariant in `C_*`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.3.
See more: May, A Concise Course in Algebraic Topology, Ch. 12 §3.
Catalogue: ht-con-chain-complex-with-coefficients. -/
noncomputable def withCoefficientsFunctor (c : ComplexShape ι) (M : ModuleCat.{u} R) :
    HomologicalComplex (ModuleCat.{u} R) c ⥤ HomologicalComplex (ModuleCat.{u} R) c :=
  (tensorRight M).mapHomologicalComplex c

/-- The chain complex `C_* ⊗ M` with coefficients in an `R`-module `M`:
`(C ⊗ M)_n = C_n ⊗_R M` with differential `∂ ⊗ Id`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.3.
See more: May, A Concise Course in Algebraic Topology, Ch. 12 §3.
Catalogue: ht-con-chain-complex-with-coefficients. -/
noncomputable def withCoefficients {c : ComplexShape ι} (X : HomologicalComplex (ModuleCat.{u} R) c)
    (M : ModuleCat.{u} R) : HomologicalComplex (ModuleCat.{u} R) c :=
  (withCoefficientsFunctor c M).obj X

/-- The homology `H_i(C_*; M)` of a chain complex `C_*` with coefficients in an `R`-module `M`:
the homology of `C_* ⊗ M`, `ker(∂ ⊗ Id) / im(∂ ⊗ Id)`. The definition tensors the complex with
`M` (`X.withCoefficients M`) and takes its homology in degree `i`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.16.
See more: May, A Concise Course in Algebraic Topology, Ch. 12 §3.
See more: May, A Concise Course in Algebraic Topology, §12.3, unnumbered, prose (p. 92).
Catalogue: ht-def-homology-with-coefficients. -/
noncomputable def homologyWithCoefficients {c : ComplexShape ι}
    (X : HomologicalComplex (ModuleCat.{u} R) c) (M : ModuleCat.{u} R) (i : ι) : ModuleCat.{u} R :=
  (X.withCoefficients M).homology i

end HomologicalComplex

namespace ChainComplex

variable {R : Type u} [CommRing R] (X : ChainComplex (ModuleCat.{u} R) ℤ) (M : ModuleCat.{u} R)

/-- The cohomology `H^n(C_*; M)` of a chain complex `C_*` with coefficients in an `R`-module `M`:
`ker δ / im δ` in degree `n` of the cochain complex `Hom_R(C_*, M)`, with `δ` dual to `∂`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.18.
See more: May, A Concise Course in Algebraic Topology, Ch. 17 §3.
See more: Friedl, Algebraic Topology I–VI, §73.3, first definition; Frigerio–Moraschini, Gromov's
theory of multicomplexes, arXiv:1808.07307.
See more: May, A Concise Course in Algebraic Topology, §3, unnumbered (p. 133).
Catalogue: ht-def-cohomology-with-coefficients. -/
noncomputable def cohomologyWithCoefficients (n : ℤ) : ModuleCat.{u} R :=
  (X.homCochainComplex M).homology n

/-- The `n`-cocycles of `C_*` with coefficients in `M`: the cochains `f ∈ Hom_R(C_n, M)` with
`δ f = 0`, i.e. `f ∘ ∂_{n+1} = 0`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.20.
See more: Friedl, Algebraic Topology I–VI, §73.3 and §73.4.
Catalogue: ht-def-cocycle-and-coboundary. -/
noncomputable def cocycleSubmodule (n : ℤ) : Submodule R (X.X n →ₗ[R] M) :=
  (X.homCochainComplex M).cycleSubmodule n

/-- The `n`-coboundaries of `C_*` with coefficients in `M`: the cochains in `Hom_R(C_n, M)` of
the form `δ g` for `g ∈ Hom_R(C_{n-1}, M)`, i.e. `±g ∘ ∂_n`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.20.
See more: Friedl, Algebraic Topology I–VI, §73.3 and §73.4.
Catalogue: ht-def-cocycle-and-coboundary. -/
noncomputable def coboundarySubmodule (n : ℤ) : Submodule R (X.X n →ₗ[R] M) :=
  (X.homCochainComplex M).boundarySubmodule n

end ChainComplex
