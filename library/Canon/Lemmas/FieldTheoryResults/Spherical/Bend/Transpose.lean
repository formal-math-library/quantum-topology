/-
The transpose of a right module category.
-/
import Canon.Lemmas.TensorCat.Dual.MonoidalOppositeCat
import Canon.Lemmas.TensorCat.Dual.VectAction
import Canon.Lemmas.TensorCat.Dual.VectBimodule
import Canon.Lemmas.TensorCat.Dual.VectTensoring
import Canon.TensorCat.TC.Cells
import Canon.TensorCat.TC.Vect
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# The transpose of a right module category

A bimodule category from vector spaces to `C` is a right `C`-module category, hence a left module
category over `Cᵐᵒᵖ`: as such it is a bimodule category from `Cᵐᵒᵖ` to vector spaces,
`FieldTheoryResults.Spherical.transpose`.
-/

namespace FieldTheoryResults.Spherical

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- The left action of `Cᵐᵒᵖ` on a right `C`-module category is right exact in each variable. -/
theorem isRightExactBilinear_oppositeAction (M : FinBimodCat k (FinTensorCat.vect k) C) :
    letI : MonoidalLeftAction C.mop.carrier M.carrier :=
      MonoidalLeftAction.monoidalOppositeLeftAction C.carrier M.carrier
    IsRightExactBilinear k (MonoidalLeftAction.curriedAction C.mop.carrier M.carrier) := by
  let : MonoidalLeftAction C.mop.carrier M.carrier :=
    MonoidalLeftAction.monoidalOppositeLeftAction C.carrier M.carrier
  let := mopPreadditiveStructure C.carrier
  let := mopLinearStructure C.carrier k
  refine ⟨fun a => IsRightExactLinear.of_iso
      (F := (MonoidalRightAction.curriedAction C.carrier M.carrier).obj a.unmop)
      (NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      (M.rightAction_bilinear.1 _),
    fun m => IsRightExactLinear.of_iso
      (F := unmopFunctor C.carrier ⋙
        (MonoidalRightAction.curriedAction C.carrier M.carrier).flip.obj m)
      (NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      ((isRightExactLinear_unmopFunctor C.carrier).comp (M.rightAction_bilinear.2 _))⟩

/-- The transpose of a right `C`-module category: the same category, from `Cᵐᵒᵖ` to vector
spaces, `d ⊙ₗ m` being `m ⊙ᵣ d`. -/
noncomputable def transpose (M : FinBimodCat k (FinTensorCat.vect k) C) :
    FinBimodCat k C.mop (FinTensorCat.vect k) :=
  let h := IsFiniteAbelian.exists_vectTensoring k M.carrier
  letI : MonoidalRightAction (FGModuleCat.{w} k) M.carrier :=
    vectRightActionOfTensoring h.choose_spec.1 (fun m => h.choose_spec.2.some.app m)
      (fun f => h.choose_spec.2.some.hom.naturality f)
  letI : MonoidalLeftAction C.mop.carrier M.carrier :=
    MonoidalLeftAction.monoidalOppositeLeftAction C.carrier M.carrier
  { carrier := M.carrier
    leftAction := MonoidalLeftAction.monoidalOppositeLeftAction C.carrier M.carrier
    rightAction := vectRightActionOfTensoring h.choose_spec.1
      (fun m => h.choose_spec.2.some.app m) (fun f => h.choose_spec.2.some.hom.naturality f)
    bimodule := vectBimoduleCategoryRight
      (fun a => (isRightExactBilinear_oppositeAction M).1 a)
      (isRightExactBilinear_vectRightActionOfTensoring h.choose_spec.1
        (fun m => h.choose_spec.2.some.app m) (fun f => h.choose_spec.2.some.hom.naturality f))
    isFiniteAbelian := M.isFiniteAbelian
    leftAction_bilinear := isRightExactBilinear_oppositeAction M
    rightAction_bilinear := isRightExactBilinear_vectRightActionOfTensoring h.choose_spec.1
      (fun m => h.choose_spec.2.some.app m) (fun f => h.choose_spec.2.some.hom.naturality f) }

end FieldTheoryResults.Spherical
