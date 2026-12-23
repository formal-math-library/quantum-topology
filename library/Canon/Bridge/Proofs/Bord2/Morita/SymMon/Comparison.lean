/-
The comparisons of tensor products and units under opposite algebras.
-/
import Canon.Bridge.Proofs.Bord2.Morita.SymMon.OppositeSquares
import Canon.Lemmas.Morita.SymmetricNames

/-!
# Opposite algebras and tensor products

The isomorphisms `Aᵐᵒᵖ ⊗ Bᵐᵒᵖ ≃ (A ⊗ B)ᵐᵒᵖ` and `k ≃ kᵐᵒᵖ` give adjoint equivalences of bimodules,
and the identity of `M ⊗ N` is semilinear along the first; its squares regroup names.

## Main definitions

* `Canon.Bridge.opTensorComparison`, `Canon.Bridge.opTensorSquare`: the comparison of tensor
  products with its squares.
* `Canon.Bridge.opUnitComparison`: the comparison of units.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

open _root_.Morita.Alg2 (Names NameMap NameIso companion transportUnit transportCounit squareIso
  squareIso_hom_tmul_one tensorHom)

variable {k : Type u} [CommRing k] {A A' B B' : Alg2 k}

/-- The identity of the tensor product of two bimodules is a map of bimodules from the tensor
product of the opposites to the opposite of the tensor product, along `opTensorEquiv`. -/
theorem opTensor_isHom (f : A ⟶ A') (g : B ⟶ B') :
    _root_.Morita.Bimodule.IsHom (tensorHom (opBim f) (opBim g)).str
      ((opBim (Alg2.tensorBimodule f g)).str.restrict (opTensorEquiv A B).toAlgHom
        (AlgHom.op (opTensorEquiv A' B').toAlgHom))
      (opElt (Alg2.tensorBimodule f g)).toLinearMap :=
  _root_.Morita.Bimodule.isHom_of_tmul (fun _ _ => TensorProduct.ext' fun _ _ => rfl)
    fun _ _ => TensorProduct.ext' fun _ _ => rfl

/-- The adjoint equivalence of a companion and the companion of the inverse. -/
@[reducible]
def companionEquivalence {X Y : _root_.Morita.Alg2.{u} k} (e : X.carrier ≃ₐ[k] Y.carrier) :
    X ≌ Y where
  hom := companion e
  inv := companion e.symm
  unit := transportUnit e
  counit := transportCounit e
  left_triangle := by
    refine Iso.ext ?_
    show leftZigzag (transportUnit e).hom (transportCounit e).hom =
      (λ_ (companion e)).hom ≫ (ρ_ (companion e)).inv
    delta leftZigzag
    exact _root_.Morita.Alg2.ext_marked _ _

/-- The comparison of tensor products. -/
@[reducible]
def opTensorComparison (A B : Alg2 k) :
    (_root_.Morita.Alg2.tensor k).obj (opAlg A, opAlg B) ≌ opAlg (Alg2.tensorAlg A B) :=
  companionEquivalence (opTensorEquiv A B)

/-- The square of the comparison of tensor products at two bimodules. -/
def opTensorSquare (f : A ⟶ A') (g : B ⟶ B') :
    (_root_.Morita.Alg2.tensor k).map (opBim f ×ₘ opBim g) ≫ companion (opTensorEquiv A' B') ≅
      companion (opTensorEquiv A B) ≫ opBim (Alg2.tensorBimodule f g) :=
  squareIso (opTensor_isHom f g)

instance nameIsoOpTensorSquare (f : A ⟶ A') (g : B ⟶ B') [Names (opBim f)] [Names (opBim g)] :
    NameIso (opTensorSquare f g) where
  map :=
    { toFun := fun x => (PUnit.unit, x.1)
      invFun := fun y => (y.2, PUnit.unit) }
  map_gen _ := squareIso_hom_tmul_one (opTensor_isHom f g) rfl

/-- The isomorphism `k ≃ kᵐᵒᵖ`, between the units. -/
def opUnitEquiv (k : Type u) [CommRing k] :
    (_root_.Morita.Alg2.of k k).carrier ≃ₐ[k] (opAlg (Alg2.unitAlg k)).carrier :=
  AlgEquiv.toOpposite k k

/-- The comparison of units. -/
@[reducible]
def opUnitComparison (k : Type u) [CommRing k] :
    _root_.Morita.Alg2.of k k ≌ opAlg (Alg2.unitAlg k) :=
  companionEquivalence (opUnitEquiv k)

end Canon.Bridge
