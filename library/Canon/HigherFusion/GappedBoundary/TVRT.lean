/-
Turaev–Viro theories.
-/
import Canon.Bordism.Higher.Framed
import Canon.HigherCat.MonoidalFun
import Canon.HigherFusion.GappedBoundary.Fus

/-!
# Turaev–Viro theories

A Turaev–Viro theory is a fully extended framed theory of dimension three whose target is `Fus`.

## Main definitions

* `HigherFusion.TVRT.FramedTheory F`: the framed theories with values in a full sub-3-category.
* `HigherFusion.TVRT.TuraevViroTheory E`: the framed theories with values in `Fus`.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

namespace HigherFusion.TVRT

/-- The fully extended framed theories of dimension three with values in a full sub-3-category `B`
of `D`, read in its model: the symmetric monoidal functors to it from the framed bordisms of
dimensions zero to three. -/
abbrev FramedTheory {B D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (F : FullEmbedding B D) :
    Type :=
  (symmMonoidalFun (PBordFrGamma 3 3) F.model).Obj

/-- A *Turaev–Viro theory*: a symmetric monoidal functor from the framed bordisms of dimensions
zero to three to `Fus`. Every fusion category is the value at the framed point of exactly one such
theory, up to equivalence (`FieldTheoryResults.TVRT.exists_turaevViroTheory_forall_iff`).

See more: freed-teleman-gapped-boundary-3d p.4
See more: freed-teleman-gapped-boundary-3d p.6
Convention: `Fus` is read in the model that an embedding `E` carries, a symmetric monoidal 3-category levelwise equivalent to it; a theory is a point of the space of symmetric monoidal functors. -/
abbrev TuraevViroTheory {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C) :
    Type :=
  FramedTheory E.embedding

end HigherFusion.TVRT

end
