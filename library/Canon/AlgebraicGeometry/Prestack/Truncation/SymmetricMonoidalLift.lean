import Canon.AlgebraicGeometry.Prestack.Truncation

universe w u

open CategoryTheory Opposite Topology

namespace AlgebraicGeometry

namespace AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ)

/-- A choice, for every prestack `Y`, of a symmetric monoidal structure on `QCoh(Y)` whose
tensor product is the pointwise `F₁ ⊗ F₂ = diag_Y^*(F₁ ⊠ F₂)` and whose unit is `O_Y`.
Only the tensor product and the unit are pinned down. The associator, unitors and braiding are any
that `SSet.MonoidalData` and its `SymmetricData` allow: no further field ties them to `Q` (ours).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §3.2.1.
Catalogue: rt-con-lift-qcoh-commutative-algebra-valued-functor-prestacks. -/
structure SymmetricMonoidalLift where
  /-- The monoidal structure of `QCoh(Y)`. -/
  monoidal (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : (Q.qcoh Y).MonoidalData
  /-- The symmetry of `QCoh(Y)`. -/
  symmetric (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : (monoidal Y).SymmetricData
  /-- The tensor product is the pointwise one, `F₁ ⊗ F₂ = diag_Y^*(F₁ ⊠ F₂)`. -/
  tensor_eq (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : (monoidal Y).tensor = Q.tensor Y
  /-- The unit is the structure sheaf `O_Y`. -/
  unit_eq (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : (monoidal Y).unit = Q.unit Y

end AffineQCoh

end AlgebraicGeometry
