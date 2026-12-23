import Canon.Lemmas.ComparisonTheorems.TCPresentation.TensorAlgebra.Values
import Canon.TensorCat.TC.Presentation.TensorAlgebra

/-!
# The actions of a finite bimodule category as a bimodule

## Main results

* `ComparisonTheorems.TCPresentation.bimoduleAlgebra_actions`: the actions of the bimodule are those of
  the bimodule category, with their associators.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction Simplicial

namespace ComparisonTheorems.TCPresentation

open InfinityCat Published2.DuskinNerve TensorCat

attribute [local instance] preadditiveCollageHom linearCollageHom

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, w, w + 1} k}

/-- **The bimodule of a finite bimodule category.**  Over the ordinals `0, 0, 1` and `0, 1, 1` the
map from `[1]` to the ends of `[2]` gives the left and the right action of `M`.  Over every ordinal
the two ways to multiply three objects are compared by the associator of the collage, that is by the
associators of `C`, `D` and `M`. -/
theorem bimoduleAlgebra_actions (M : FinBimodCat k C D) :
    (∀ (x : C.carrier) (m : M.carrier), ((Diagram.homEquiv.symm (bimoduleAlgebra M).toHom).map
      (ordinalEdge (SimplexCategory.σ (0 : Fin 2)) (SimplexCategory.δ 1))).functor.obj
        (fun t : Fin 2 => match t with | 0 => x | 1 => m) (0 : Fin 1) = x ⊙ₗ m) ∧
    (∀ (m : M.carrier) (y : D.carrier), ((Diagram.homEquiv.symm (bimoduleAlgebra M).toHom).map
      (ordinalEdge (SimplexCategory.σ (1 : Fin 2)) (SimplexCategory.δ 1))).functor.obj
        (fun t : Fin 2 => match t with | 0 => m | 1 => y) (0 : Fin 1) = m ⊙ᵣ y) ∧
    ∀ (φ : ⦋3⦌ ⟶ ⦋1⦌) (c : Str ((![false, true] : Fin 2 → collage M) ∘ φ.toOrderHom)),
      ((Diagram.homEquiv.symm (bimoduleAlgebra M).toHom).comp (ordinalTriangle φ
        (SimplexCategory.δ 2) (SimplexCategory.δ 1))).hom.natTrans.app c (0 : Fin 1) ≍
          (Bicategory.associator (c (0 : Fin 3)) (c (1 : Fin 3)) (c (2 : Fin 3))).inv := by
  have hM := hasRightExactComposition_collage M
  exact ⟨fun x m => Functor.congr_obj (hM.cells_map_two (SimplexCategory.σ (0 : Fin 2))) _,
    fun m y => Functor.congr_obj (hM.cells_map_two (SimplexCategory.σ (1 : Fin 2))) _,
    hM.cells_comp_associator⟩

end ComparisonTheorems.TCPresentation
