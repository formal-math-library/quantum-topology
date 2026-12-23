/-
The fully extended framed theory of a fusion category.
-/
import Canon.Bordism.Higher.PointEvaluation
import Canon.HigherFusion.GappedBoundary.Fus

/-!
# Turaev–Viro theories

A Turaev–Viro theory is a fully extended 3-framed theory with codomain `Fus`. By the cobordism
hypothesis a fusion category `Φ`, an object of `Fus`, has one with value `Φ` on the positively
framed point, unique up to equivalence. In a 3-category `C` whose fully dualizable part contains
`Fus` the composite of this theory with the inclusion is singled out by that value, so it is
recognised here by it.

What this rests on is proved in the library: `Fus` has duals
(`HigherFusion.isFullyDualizableCategory_fusGamma`), every fusion category has a theory in `C`
(`HigherFusion.FusEmbedding.exists_isObjValue_evalPoint`), and its theories are the composites of
those with codomain `Fus`
(`HigherFusion.FusEmbedding.isTuraevViroTheory_iff_exists_equivalent_theoryIn`).

## Main definitions

* `HigherFusion.HasValueAtPoint Named a T`: the value of `T` at the point is named by `a`.
* `HigherFusion.FusEmbedding.IsTuraevViroTheory E Φ T`: `T` is the Turaev–Viro theory of `Φ`,
  seen in a 3-category that contains `Fus`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
  TensorCat

noncomputable section

namespace HigherFusion

/-- For a way `Named` of naming objects of `C` by labels, the value of the framed theory `T` at
the positively framed point is named by `a`. -/
def HasValueAtPoint {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {α : Type*}
    (Named : α → (C.obj (1 : ℕ)).Obj → Prop) (a : α)
    (T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj) : Prop :=
  Named a ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T)

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The framed theory `T` with values in `C` is the Turaev–Viro theory of `Φ` seen in `C`: a fully
extended theory on the 3-framed bordisms whose value on the positively framed point is the image
of `Φ` under the inclusions of `Fus` in the fully dualizable part and of the part in `C`. By the
cobordism hypothesis these are exactly the theories equivalent to the composite with the inclusion
of a theory with codomain `Fus` and value `Φ` at the point. The embedding `E` is the inclusion of
`Fus` that comes with `C`, and only its value at `Φ` matters.

Convention: as on p.9, read in a C whose fd part contains Fus, not in Fus: T comes from a theory to Fus of value Φ iff its value is Φ's image (cobordism hypothesis); a property, as one is unique only up to equivalence; values up to equivalence, so Φ up to Morita; Φ finite tensor, forced fusion.

See more: freed-teleman-gapped-boundary-3d p.4
See more: freed-teleman-gapped-boundary-3d p.9
See more: freed-teleman-gapped-boundary-3d p.3 -/
def IsTuraevViroTheory (E : FusEmbedding C) (Φ : FinTensorCat.{0, 0, 1} ℂ)
    (T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj) : Prop :=
  HasValueAtPoint E.IsObjValue Φ T

end FusEmbedding

end HigherFusion
