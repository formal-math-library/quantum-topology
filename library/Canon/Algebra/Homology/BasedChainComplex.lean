import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.LinearAlgebra.Basis.Defs

universe u

/-- A based chain complex over `R`: a `ℤ`-graded chain complex of right `R`-modules with an ordered
basis of each `C_n`, of rank nonzero in finitely many degrees (so bounded, free and finite).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §11.3.
See more: Lück, A Basic Introduction to Surgery Theory, §2.2, after Definition 2.6 (finite, based
free).
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.349.
See more: Lück, A Basic Introduction to Surgery Theory, §2.2, after Definition 2.6 (finite, based free)
Convention: right `R`-modules, as `Rᵐᵒᵖ`-modules; bases indexed by `Fin (rank n)`.
Catalogue: ht-def-bounded-based-free-projective-finite-acyclic-chain-complexes. -/
structure BasedChainComplex (R : Type u) [Ring R] where
  /-- The underlying complex. -/ complex : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ
  /-- The rank of `C_n`. -/ rank : ℤ → ℕ
  /-- Boundedness: finitely many nonzero ranks. -/ finite_support : (Function.support rank).Finite
  /-- The ordered basis of `C_n`. -/ basis : ∀ n, Module.Basis (Fin (rank n)) Rᵐᵒᵖ (complex.X n)
