import Canon.AlgebraicGeometry.FarguesFontaine.Construction

universe u

open TensorProduct WittVector

namespace FarguesFontaine

variable {A : Type u} [CommRing A]

variable (O : Type u) [CommRing O]

section Ramified

variable (p : ℕ) [Fact p.Prime] (k₀ : Type) [Field k₀] [Fintype k₀] (O : Type) [CommRing O]
  [Algebra (WittVector p k₀) O] (π : O) (R : Type) [CommRing R] [Algebra k₀ R]

attribute [local instance] WittVector.algebraOfAlgebra

structure TiltingMap (ϖ : R) {A : Type} [CommRing A] [Fact ¬IsUnit (p : A)]
    [IsAdicComplete (Ideal.span {(p : A)}) A] (j : RamifiedWittVector p k₀ O π R →+* A)
    (i : PowerSeries R →+* PreTilt A p) where
  toContinuousMap :
    C(SpaLocus (Ideal.span {PowerSeries.X, PowerSeries.C ϖ}) (PowerSeries.C ϖ),
      YOverOE p k₀ O π R ϖ)
  exists_lift : ∀ x, ∃ z : ValuativeRel A,
    (@ValuativeRel.IsContinuous _ _ (Ideal.span {(p : A)}).adicTopology z ∧ ∀ a, z.vle a 1) ∧
      (toContinuousMap x).1 = z.comap j ∧
        ∀ a b, x.1.vle a b ↔ z.vle (PreTilt.untilt (i a)) (PreTilt.untilt (i b))

end Ramified

end FarguesFontaine
