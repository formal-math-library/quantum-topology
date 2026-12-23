import Canon.AlgebraicTopology.SingularHomology.UniversalCoefficient
import Canon.Topology.CWComplex.Classical.Finite
import Canon.Topology.CWComplex.Classical.TopologicalGraph
import Canon.AlgebraicTopology.Manifold.Orientation
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Trace


universe u

noncomputable section

open CategoryTheory

namespace Topology.CWComplex

variable {X : Type*} [TopologicalSpace X] (C : Set X) [CWComplex C]

@[nolint unusedArguments]
def eulerChar [RelCWComplex.Finite C] : ℤ :=
  ∑ᶠ n : ℕ, (-1) ^ n * (Nat.card (cell C n) : ℤ)

@[nolint unusedArguments]
def graphEulerChar [IsGraph C] [RelCWComplex.Finite C] : ℤ :=
  Nat.card (cell C 0) - (Nat.card (cell C 1) : ℤ)

end Topology.CWComplex

namespace TopCat

def integralHomologyEulerChar (X : TopCat.{u}) : ℤ :=
  ∑ᶠ q : ℕ, (-1) ^ q * (Module.finrank ℤ ((singularHomology (ULift.{u} ℤ) q).obj X) : ℤ)

def fieldEulerChar (k : Type u) [Field k] (X : TopCat.{u}) : ℤ :=
  HomologicalComplex.homologyEulerChar ((singularChainComplex k).obj X)

def HasFieldEulerChar (k : Type u) [Field k] (X : TopCat.{u}) : Prop :=
  (∀ n, Module.Finite k (((singularChainComplex k).obj X).homology n)) ∧
    {n | Nontrivial (((singularChainComplex k).obj X).homology n)}.Finite

def cohomologyEulerChar (A : Type u) [Field A] (K : TopCat.{u}) : ℤ :=
  HomologicalComplex.homologyEulerChar (K.normalizedSingularCochainComplex A (ModuleCat.of A A))

end TopCat

namespace AddMonoidHom

def trace {A : Type*} [AddCommGroup A] (φ : A →+ A) : ℤ :=
  LinearMap.trace ℤ (A ⧸ (AddCommGroup.torsion A).toIntSubmodule)
    ((AddCommGroup.torsion A).toIntSubmodule.mapQ (AddCommGroup.torsion A).toIntSubmodule
      φ.toIntLinearMap fun _ hx ↦ AddCommGroup.le_comap_torsion φ hx)

end AddMonoidHom

namespace TopCat

def lefschetzNumber {X : TopCat.{u}} (f : X ⟶ X) : ℤ :=
  ∑ᶠ n : ℕ, (-1) ^ n * ((singularHomology (ULift.{u} ℤ) n).map f).hom.toAddMonoidHom.trace

end TopCat
