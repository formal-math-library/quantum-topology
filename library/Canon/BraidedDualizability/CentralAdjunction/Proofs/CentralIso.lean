import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorCategory
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Identity
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Isomorphisms of central structures

Two central structures on one tensor category are isomorphic when their two central functors are
isomorphic as monoidal functors to the centre. A central algebra returns from its translation
between `PrTensor.CentralAlg` and `Canon.CentralAlgebra` only up to such an isomorphism.
-/

open CategoryTheory MonoidalCategory

namespace BraidedDualizability

universe u

variable {k : Type u} [Field k] {A B : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {T : Canon.TensorCat.{u, u, u + 1} k}

/-- An isomorphism of central structures on one tensor category: monoidal isomorphisms of the
two central functors to the centre. -/
structure CentralStructureIso
    (s t : Canon.CentralStructure k A.carrier B.carrier T.carrier) where
  /-- The isomorphism on the first category. -/
  leftIso : s.left ≅ t.left
  /-- The isomorphism on the first category is monoidal. -/
  leftIso_isMonoidal : NatTrans.IsMonoidal leftIso.hom
  /-- The isomorphism on the second category. -/
  rightIso : s.right ≅ t.right
  /-- The isomorphism on the second category is monoidal. -/
  rightIso_isMonoidal : NatTrans.IsMonoidal rightIso.hom

namespace CentralStructureIso

variable {s t : Canon.CentralStructure k A.carrier B.carrier T.carrier}

/-- The isomorphism on the first category is a monoidal natural transformation. -/
instance isMonoidal_leftIso_hom (e : CentralStructureIso s t) :
    NatTrans.IsMonoidal e.leftIso.hom :=
  e.leftIso_isMonoidal

/-- The isomorphism on the second category is a monoidal natural transformation. -/
instance isMonoidal_rightIso_hom (e : CentralStructureIso s t) :
    NatTrans.IsMonoidal e.rightIso.hom :=
  e.rightIso_isMonoidal

/-- An isomorphism of central structures can be reversed. -/
noncomputable def symm (e : CentralStructureIso s t) : CentralStructureIso t s where
  leftIso := e.leftIso.symm
  leftIso_isMonoidal := by dsimp; infer_instance
  rightIso := e.rightIso.symm
  rightIso_isMonoidal := by dsimp; infer_instance

end CentralStructureIso

end BraidedDualizability
