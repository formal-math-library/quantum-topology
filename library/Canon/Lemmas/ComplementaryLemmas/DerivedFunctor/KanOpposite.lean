import Mathlib.CategoryTheory.Functor.KanExtension.Basic

/-!
# Kan extensions of opposite functors

Right Kan extensions of a functor are left Kan extensions of the opposite functor.

## Main results

* `ComplementaryLemmas.DerivedFunctor.hasRightKanExtension_of_op`
* `ComplementaryLemmas.DerivedFunctor.isLeftKanExtension_op`
-/

open CategoryTheory Functor

namespace ComplementaryLemmas.DerivedFunctor

variable {C D H : Type*} [Category* C] [Category* D] [Category* H]

/-- If the opposite functor has a left Kan extension, the functor has a right Kan extension. -/
theorem hasRightKanExtension_of_op (L : C ⥤ D) (F : C ⥤ H) [L.op.HasLeftKanExtension F.op] :
    L.HasRightKanExtension F := by
  let E := L.op.leftKanExtension F.op
  let β : F.op ⟶ L.op ⋙ E := L.op.leftKanExtensionUnit F.op
  let α : L ⋙ E.unop ⟶ F := NatTrans.unop β
  have : E.unop.IsRightKanExtension α := ⟨⟨Limits.IsTerminal.ofUniqueHom
    (fun G ↦ CostructuredArrow.homMk
      (NatTrans.unop (E.descOfIsLeftKanExtension β G.left.op (NatTrans.op G.hom))) (by
        ext X
        exact congrArg Quiver.Hom.unop
          (E.descOfIsLeftKanExtension_fac_app β G.left.op (NatTrans.op G.hom) (.op X))))
      fun G f ↦ by
        ext : 1
        refine congrArg NatTrans.unop (E.hom_ext_of_isLeftKanExtension β (NatTrans.op f.left)
          (E.descOfIsLeftKanExtension β G.left.op (NatTrans.op G.hom)) ?_)
        rw [descOfIsLeftKanExtension_fac]
        exact congrArg NatTrans.op (CostructuredArrow.w f)⟩⟩
  exact HasRightKanExtension.mk E.unop α

/-- The opposite of a right Kan extension is a left Kan extension. -/
theorem isLeftKanExtension_op {L : C ⥤ D} {F : C ⥤ H} (E : D ⥤ H) (α : L ⋙ E ⟶ F)
    [E.IsRightKanExtension α] :
    E.op.IsLeftKanExtension (L := L.op) (F := F.op) (NatTrans.op α) :=
  ⟨⟨Limits.IsInitial.ofUniqueHom
    (fun G ↦ StructuredArrow.homMk
      (NatTrans.op (E.liftOfIsRightKanExtension α G.right.unop (NatTrans.unop G.hom))) (by
        ext X
        exact congrArg Quiver.Hom.op
          (E.liftOfIsRightKanExtension_fac_app α G.right.unop (NatTrans.unop G.hom) X.unop)))
      fun G f ↦ by
        ext : 1
        refine congrArg NatTrans.op (E.hom_ext_of_isRightKanExtension α (NatTrans.unop f.right)
          (E.liftOfIsRightKanExtension α G.right.unop (NatTrans.unop G.hom)) ?_)
        rw [liftOfIsRightKanExtension_fac]
        exact congrArg NatTrans.unop (StructuredArrow.w f)⟩⟩

end ComplementaryLemmas.DerivedFunctor
