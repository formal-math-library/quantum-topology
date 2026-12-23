/-
Preliminaries for spectra built out of Grassmannians.
-/
import Canon.AlgebraicTopology.LoopSpace.Basic
import Canon.Topology.Constructions.SmashProduct
import Canon.Topology.Homotopy.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Instances.Matrix

/-!
# Functoriality of homotopy groups, and Grassmannians via projection matrices

## Contents

* `ContinuousMap.homotopyGroupMap` sends homotopy classes of generalized loops along a
  continuous map.
* `SequentialPrespectrum.grassmannian` models a Grassmannian by identifying each subspace with
  the orthogonal projection onto it.
* `SequentialPrespectrum.blockExtend` enlarges a square matrix by one diagonal entry.
-/

open Topology.Homotopy

universe u

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] in
/-- Postcomposition with a continuous map `g`, as a function on homotopy groups. A generalized
loop based at `s` becomes one based at `g s`, and homotopic loops stay homotopic. -/
def ContinuousMap.homotopyGroupMap
    (g : C(S, T)) (n : ℕ) (s : S) :
    HomotopyGroup (Fin n) S s →
      HomotopyGroup (Fin n) T (g s) :=
  Quotient.map'
    (s₁ := GenLoop.Homotopic.setoid _ s)
    (s₂ := GenLoop.Homotopic.setoid _ (g s))
    (fun γ => ⟨g.comp γ.val, fun p hp => by
      change (⇑g) (γ.val p) = _
      exact congrArg (⇑g) (γ.property p hp)⟩)
    (fun _ _ hom => hom.map fun H => H.compContinuousMap g)

namespace SequentialPrespectrum

open Matrix

variable (F : Type) [RCLike F] in
/-- The Grassmannian of `r`-dimensional subspaces of `Fᵐ`, each subspace being represented by its
orthogonal projection: a Hermitian idempotent matrix of rank `r`. -/
def grassmannian (r m : ℕ) :
    Set (Matrix (Fin m) (Fin m) F) :=
  {Q | Q.IsHermitian ∧ Q * Q = Q ∧ Q.rank = r}

variable {R : Type} [Zero R] {m : ℕ} in
/-- Enlarge the square matrix `Q` by a final row and column, which vanish except for the entry `a`
on the diagonal. -/
def blockExtend
    (Q : Matrix (Fin m) (Fin m) R) (a : R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  submatrix (fromBlocks Q 0 0 (Matrix.of fun _ _ => a))
    finSumFinEquiv.symm finSumFinEquiv.symm

end SequentialPrespectrum
