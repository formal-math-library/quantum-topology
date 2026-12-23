import Canon.Lemmas.ComparisonTheorems.TCPresentation.TensorAlgebra.Values
import Canon.TensorCat.TC.Presentation.TensorAlgebra

/-!
# The product of a finite tensor category as an algebra

## Main results

* `ComparisonTheorems.TCPresentation.tensorAlgebra_product`: the product of the algebra is the tensor
  product of the category, with its unit object and its associator.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial

namespace ComparisonTheorems.TCPresentation

open InfinityCat Published2.DuskinNerve TensorCat

attribute [local instance] preadditiveCollageHom linearCollageHom

variable {k : Type w} [Field k]

/-- **The algebra of a finite tensor category.**  The map from `[1]` to the ends of `[2]` gives the
tensor product, the map from `[1]` to `[0]` the unit object, and the two ways to multiply three
objects are compared by the associator. -/
theorem tensorAlgebra_product (C : FinTensorCat.{w, w, w + 1} k) :
    (∀ c : Fin 2 → C.carrier, ((Diagram.homEquiv.symm (tensorAlgebra C).toHom).map (ordinalEdge
      (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) (SimplexCategory.δ 1))).functor.obj c (0 : Fin 1) =
        c 0 ⊗ c 1) ∧
    (∀ c : Fin 0 → C.carrier, ((Diagram.homEquiv.symm (tensorAlgebra C).toHom).map (ordinalEdge
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).functor.obj c (0 : Fin 1) = 𝟙_ C.carrier) ∧
    ∀ c : Fin 3 → C.carrier, ((Diagram.homEquiv.symm (tensorAlgebra C).toHom).comp (ordinalTriangle
      (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0) (SimplexCategory.δ 2)
        (SimplexCategory.δ 1))).hom.natTrans.app c (0 : Fin 1) ≍ (α_ (c 0) (c 1) (c 2)).inv := by
  have hC := hasRightExactComposition_single C
  refine ⟨fun c => Functor.congr_obj (hC.cells_map_two (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)) c,
    fun c => ?_, hC.cells_comp_associator _⟩
  have h := Functor.congr_obj (hC.cells_map_functor (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) c
  refine (congrFun h (0 : Fin 1)).trans ?_
  exact congrArg (fun u => (FreeBicategory.lift (Str.toPrefunctor (E := collage (.regular C))
    (a := fun _ => false) c)).map u) (Chain.word_self (n := 0) le_rfl)

end ComparisonTheorems.TCPresentation
