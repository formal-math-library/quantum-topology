import Canon.AlgebraicGeometry.Curve.Basic
import Canon.FieldTheory.Transcendence.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Sheaves.Presheaf

universe u v

open Order

namespace AlgebraicGeometry

namespace Scheme

variable (X : Scheme.{u})

def PrimeDivisor : Type u := {z : X // coheight z = 1}

abbrev WeilDivisor : Type u := X.PrimeDivisor →₀ ℤ

variable {X}

open scoped Classical in
noncomputable def WeilDivisor.toCycle : X.WeilDivisor →+ AlgebraicCycle X ℤ :=
  Finsupp.liftAddHom fun Z ↦ zmultiplesHom _ (Function.locallyFinsuppWithin.single Z.1 1)

variable (X) in
noncomputable def principalWeilDivisors [IsIntegral X] [IsLocallyNoetherian X] :
    AddSubgroup X.WeilDivisor :=
  X.principalDivisors.comap WeilDivisor.toCycle

variable (X) in
abbrev DivisorClassGroup [IsIntegral X] [IsLocallyNoetherian X] : Type u :=
  X.WeilDivisor ⧸ X.principalWeilDivisors

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] in
noncomputable def WeilDivisor.degree : X.WeilDivisor →+ ℤ :=
  Finsupp.liftAddHom fun Z ↦ zmultiplesHom ℤ ((X ↘ Spec (.of k)).residueDegree Z.1 : ℤ)

end Scheme

abbrev _root_.Algebra.IsFunctionFieldInOneVariable (k : Type u) (K : Type v) [Field k] [Field K]
    [Algebra k K] : Prop :=
  Algebra.IsFunctionFieldOfTrdeg k K 1

end AlgebraicGeometry
