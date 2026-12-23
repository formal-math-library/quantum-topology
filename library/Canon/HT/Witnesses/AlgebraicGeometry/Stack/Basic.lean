import Canon.AlgebraicGeometry.Stack.Basic
import Canon.AlgebraicGeometry.Stack.Basic.Sanity
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.Rat

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.StackSanity

namespace HT.Witnesses.AlgebraicGeometry.Stack.Basic

/-- `Spec ℤ`, the base scheme of the witnesses. -/
noncomputable abbrev specZ : Scheme.{0} := Spec (CommRingCat.of ℤ)

/-- `Spec ℤ` as a stack over itself, presented by the identity `Spec ℤ → Spec ℤ`. -/
noncomputable def specZPresentation : (pointStack specZ).Presentation :=
  pointStackPresentation specZ

/-- `Spec ℤ`, as a stack over itself, is an fpqc-algebraic stack (Goerss, Def. 2.29). -/
theorem specZ_isFpqcAlgebraicStack : (pointStack specZ).IsFpqcAlgebraicStack :=
  pointStack_isFpqcAlgebraicStack specZ

/-- The affine `Spec ℤ` is rigidified by the identity: `Spec ℤ ×_M Spec ℤ = Spec ℤ` is affine. -/
noncomputable def specZRigidification : (pointStack specZ).Rigidification :=
  pointStackRigidification specZ

/-- The structure morphism `Spec ℚ → Spec ℤ`, induced by `ℤ → ℚ`. -/
noncomputable def specQToSpecZ : Spec (CommRingCat.of ℚ) ⟶ specZ :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom ℚ))

/-- The generic point of `Spec ℤ` as a field point `Spec ℚ → Spec ℤ` of the stack `Spec ℤ`. -/
noncomputable def specZGenericFieldPoint : (pointStack specZ).FieldPoint :=
  FieldPoint.mk ℚ specQToSpecZ (pointStackPt _)

/-- The open `D(2) = Spec ℤ[1/2] ⊆ Spec ℤ`. -/
noncomputable def basicOpenTwo : specZ.Opens :=
  PrimeSpectrum.basicOpen (2 : ℤ)

/-- The open substack `Spec ℤ[1/2]` of the stack `Spec ℤ`: `U_t = s⁻¹ D(2)` over
`s : Spec R → Spec ℤ`. -/
noncomputable def specZOpenSubstack : (pointStack specZ).OpenSubstack :=
  openSubstackOf basicOpenTwo

/-- The closed substack `(Spec (ZMod 4))_red = Spec 𝔽₂` of the stack `Spec (ZMod 4)`, cut out by
the nonzero nilradical `(2)` of `ZMod 4`. -/
noncomputable def zmod4NilSubstack :
    (pointStack (Spec (CommRingCat.of (ZMod 4)))).ClosedSubstack :=
  nilSubstack (CommRingCat.of (ZMod 4))

end HT.Witnesses.AlgebraicGeometry.Stack.Basic

