import Canon.CategoryTheory.Basic
import Canon.CategoryTheory.Limits.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.CategoryTheory.Yoneda

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

open Opposite

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- A pointwise right Kan extension in Riehl's sense: `(F', α)` is a right Kan extension of
`F` along `L`, and every representable functor `E(e, -) = coyoneda.obj (op e) : E ⥤ Type v₃`
preserves right Kan extensions of `F` along `L` (equivalently, since right Kan extensions are
unique up to isomorphism, preserves this one). Local smallness of `E`, Riehl's hypothesis, is
carried by the typing of `coyoneda`.
Original citation: Riehl, Categorical Homotopy Theory, §1.3.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Proposition 2.1.7; Riehl, Homotopical
categories, arXiv:1904.00886, Remark 4.1.3.
Catalogue: ht-def-pointwise-kan-extension. -/
structure IsRepresentablyPointwiseRightKanExtension (F' : D ⥤ E) {L : C ⥤ D} {F : C ⥤ E}
    (α : L ⋙ F' ⟶ F) : Prop where
  /-- The pair `(F', α)` is a right Kan extension of `F` along `L`. -/
  isRightKanExtension : F'.IsRightKanExtension α
  /-- Every representable `E(e, -)` preserves the right Kan extension of `F` along `L`. -/
  preserves (e : E) : (coyoneda.obj (op e)).PreservesRightKanExtension F L

/-- A pointwise left Kan extension in Riehl's sense, defined by duality: `(F', α)` with
`α : F ⟶ L ⋙ F'` is pointwise when the corresponding pair `(F'.op, α.op)` with
`α.op : L.op ⋙ F'.op ⟶ F.op` is a pointwise right Kan extension of `F.op` along `L.op`; that
is, `(F', α)` corresponds to a right Kan extension in `Eᵒᵖ` preserved by every `Eᵒᵖ(op e, -)`,
the representables `E(-, e)` of `E`.
Original citation: Riehl, Categorical Homotopy Theory, §1.3.
See more: Riehl, Homotopical categories, arXiv:1904.00886, Remark 4.1.3.
Catalogue: ht-def-pointwise-kan-extension-2. -/
def IsRepresentablyPointwiseLeftKanExtension (F' : D ⥤ E) {L : C ⥤ D} {F : C ⥤ E}
    (α : F ⟶ L ⋙ F') : Prop :=
  IsRepresentablyPointwiseRightKanExtension (L := L.op) (F := F.op) F'.op (NatTrans.op α)

end CategoryTheory.Functor
