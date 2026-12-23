import Canon.AlgebraicGeometry.Variety.Descent
import Canon.AlgebraicGeometry.Curve.Correspondence
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic


universe u v

open CategoryTheory

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

class IsAlgebraicCurve (f : X ⟶ Spec (.of k)) : Prop extends IsPrevariety f, IsSeparated f where
  irreducibleSpace : IrreducibleSpace X
  dimension_eq_one : letI := irreducibleSpace; Scheme.dimension f = 1

class IsCompleteCurve (f : X ⟶ Spec (.of k)) : Prop extends IsAlgebraicCurve f,
    UniversallyClosed f

namespace Scheme

def LinearlyEquivalent (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    (D D' : AlgebraicCycle X ℤ) : Prop :=
  D - D' ∈ X.principalDivisors

end Scheme

variable (k) in
structure PlaneModel (K : Type v) [Field K] [Algebra k K] where
  f : K
  g : K
  Φ : MvPolynomial (Fin 2) k
  irreducible : Irreducible Φ
  aeval_eq_zero : MvPolynomial.aeval ![f, g] Φ = 0
  adjoin_eq_top : IntermediateField.adjoin k {f, g} = ⊤
  trdeg_eq_one : Algebra.trdeg k K = 1

namespace PlaneModel

variable {K : Type v} [Field K] [Algebra k K]

noncomputable def curve (P : PlaneModel k K) : Scheme.{u} :=
  Spec (.of (MvPolynomial (Fin 2) k ⧸ Ideal.span {P.Φ}))

end PlaneModel

end AlgebraicGeometry
