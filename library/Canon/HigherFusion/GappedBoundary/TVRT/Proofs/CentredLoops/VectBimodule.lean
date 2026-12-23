import Canon.Lemmas.TensorCat.Dual.VectAction
import Canon.Lemmas.TensorCat.Dual.VectBimodule
import Canon.Lemmas.TensorCat.Dual.VectTensoring
import Canon.TensorCat.TC.Vect
import Canon.TensorCat.TC.Cells

/-!
# Finite linear categories as bimodule categories over the vector spaces

## Main definitions

* `FurtherNotions.CentredLoops.vectBimodule k M`: the bimodule category.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w

noncomputable section

namespace FurtherNotions.CentredLoops

variable (k : Type w) [Field k] (M : Type (w + 1)) [Category.{w} M] [Preadditive M] [Linear k M]
  [IsFiniteAbelian k M]

/-- A finite linear category, with the finite-dimensional vector spaces acting on both sides. -/
def vectBimodule : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k) :=
  let h := IsFiniteAbelian.exists_vectTensoring k M
  let p := h.choose_spec.2.some
  let hl := isRightExactBilinear_vectLeftActionOfTensoring h.choose_spec.1 (fun m => p.app m)
    fun f => p.hom.naturality f
  let hr := isRightExactBilinear_vectRightActionOfTensoring h.choose_spec.1 (fun m => p.app m)
    fun f => p.hom.naturality f
  letI : MonoidalLeftAction (FinTensorCat.vect k).carrier M :=
    vectLeftActionOfTensoring h.choose_spec.1 (fun m => p.app m) fun f => p.hom.naturality f
  letI : MonoidalRightAction (FGModuleCat.{w} k) M :=
    vectRightActionOfTensoring h.choose_spec.1 (fun m => p.app m) fun f => p.hom.naturality f
  { carrier := M
    leftAction := vectLeftActionOfTensoring h.choose_spec.1 (fun m => p.app m)
      fun f => p.hom.naturality f
    rightAction := vectRightActionOfTensoring h.choose_spec.1 (fun m => p.app m)
      fun f => p.hom.naturality f
    bimodule := vectBimoduleCategoryRight (fun a => hl.1 a) hr
    isFiniteAbelian := inferInstance
    leftAction_bilinear := hl
    rightAction_bilinear := hr }

end FurtherNotions.CentredLoops
