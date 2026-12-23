import Canon.FieldTheory.Transcendence.Basic
import Canon.AlgebraicGeometry.Variety.RationalMap
import Canon.AlgebraicGeometry.Variety.Descent
import Canon.AlgebraicGeometry.Morphisms.Smooth
import Canon.AlgebraicGeometry.Scheme.ExtendScalars


universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace Scheme

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

variable {X Y W : Scheme.{u}}

def Hom.IsGenericallyGalois [IrreducibleSpace X] [IrreducibleSpace Y] (φ : Y ⟶ X) : Prop :=
  φ (genericPoint Y) = genericPoint X ∧
    letI := (φ.residueFieldMap (genericPoint Y)).hom.toAlgebra
    IsGalois (X.residueField (φ (genericPoint Y))) (Y.residueField (genericPoint Y))

noncomputable def RationalMap.degree [IrreducibleSpace X] (φ : X ⤏ Y) [φ.IsDominant] : ℕ :=
  φ.fromFunctionField.residueDegree (IsLocalRing.closedPoint X.functionField)

def Hom.IsEffectiveCartierPreimage (f : W ⟶ X) (P : X) : Prop :=
  ∀ w : W, f w = P → ∃ t ∈ nonZeroDivisors (W.presheaf.stalk w),
    Ideal.map (f.stalkMap w).hom (IsLocalRing.maximalIdeal (X.presheaf.stalk (f w))) =
      Ideal.span {t}

structure BlowUp (X : Scheme.{u}) (P : X) where
  Y : Scheme.{u}
  π : Y ⟶ X
  isClosed_point : IsClosed ({P} : Set X)
  isEffectiveCartierPreimage : π.IsEffectiveCartierPreimage P
  universal : ∀ {W : Scheme.{u}} (f : W ⟶ X), f.IsEffectiveCartierPreimage P →
    ∃! g : W ⟶ Y, g ≫ π = f

end Scheme

end AlgebraicGeometry
