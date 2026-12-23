import Canon.CobordismGeneral.Algebras.Proofs.Objects
import Canon.CobordismGeneral.Algebras.Proofs.SeparableStrings
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.TensorCat.TC.Presentation

/-!
# The unit and the tensor product of objects of algebras

In the nerve of the families of chains, and in everything that receives a map from it, an object
with algebra `k` is a unit and an object whose algebra is the tensor product over `k` of two
others is their monoidal product.

## Main results

* `CobordismGeneral.Algebras.isUnitObj_algPoint`: the object of `k` is a unit.
* `CobordismGeneral.Algebras.isTensorObj_algPoint`: the object of `A ⊗[k] B` is the monoidal
  product of those of `A` and `B`.
* `CobordismGeneral.Algebras.isUnitObj_of_algEquiv`: the unit.
* `CobordismGeneral.Algebras.isTensorObj_of_algEquiv`: the tensor product.
-/

open CategoryTheory Simplicial Opposite Morita HigherCat HigherCat.NUpleSimplicialSpace
open scoped TensorProduct Cardinal

namespace CobordismGeneral.Algebras

variable {k : Type} [Field k]

/-- The label of `⟨1⟩` has no preimage in `⟨0⟩`. -/
theorem preimage_unitHom_single (g : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)) :
    Labels.preimage g.hom.toFun g.hom.map_point (Labels.single (0 : Fin 1)) = Labels.empty 0 := by
  refine Labels.ext fun (i : Fin 1) => ?_
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  exact ⟨fun h => Fin.succ_ne_zero _ (h.symm.trans g.hom.map_point), False.elim⟩

/-- The fold of `⟨2⟩` pulls the label of `⟨1⟩` back to the disjoint union of the two labels. -/
theorem isPartition_preimage_fold :
    Labels.IsPartition
      (Labels.preimage (SegalGamma.segalMorphism 2 0).hom.toFun
        (SegalGamma.segalMorphism 2 0).hom.map_point (Labels.single (0 : Fin 1)))
      (Labels.preimage (SegalGamma.segalMorphism 2 1).hom.toFun
        (SegalGamma.segalMorphism 2 1).hom.map_point (Labels.single (0 : Fin 1)))
      (Labels.preimage TensorCat.foldMorphism.hom.toFun
        TensorCat.foldMorphism.hom.map_point (Labels.single (0 : Fin 1))) := by
  rw [Labels.preimage_segalMorphism, Labels.preimage_segalMorphism]
  refine ⟨fun i => ?_, fun (i : Fin 3) => ?_⟩
  · change ¬ ((i : Fin 3) = (0 : Fin 2).succ ∧ (i : Fin 3) = (1 : Fin 2).succ)
    exact fun h => absurd (h.1.symm.trans h.2) (by decide)
  · change ((if i = 0 then 0 else 1 : Fin 2) = (0 : Fin 1).succ) ↔
      (i = (0 : Fin 2).succ ∨ i = (1 : Fin 2).succ)
    fin_cases i <;> decide

/-- An object with algebra `k` is a unit object of every symmetric monoidal functor that receives
a map from the nerve of the families. -/
theorem isUnitObj_of_algEquiv {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (i : gammaDoubleNerve (familyFunctor k) ⟶ B) (hB : IsSymmetricMonoidal B)
    (E : Family k 0 0) {X : Family k 1 0}
    (e : ((X.chain (Labels.single 0)).vertexAlg 0).carrier ≃ₐ[k] k) :
    TensorCat.IsUnitObj B (m := (1 : ℕ))
      (objMap (i.app (1 : ℕ))
        (doubleNervePoint ((familyFunctor k).obj (1 : ℕ)) X)) := by
  let g := SegalGamma.unitHom (1 : ℕ)
  refine ⟨hB, objMap (i.app (0 : ℕ)) (doubleNervePoint ((familyFunctor k).obj (0 : ℕ)) E), ?_⟩
  have h : objMap (B.map g)
      (objMap (i.app (0 : ℕ)) (doubleNervePoint ((familyFunctor k).obj (0 : ℕ)) E)) =
      objMap (i.app (1 : ℕ)) (doubleNervePoint ((familyFunctor k).obj (1 : ℕ))
        ((((familyFunctor k).map g).app (op ⦋0⦌)).toFunctor.obj E)) :=
    (congrArg (fun t => objMap t (doubleNervePoint ((familyFunctor k).obj (0 : ℕ)) E))
      (i.naturality g).symm).trans
      (congrArg (objMap (i.app (1 : ℕ))) (doubleNerveFunctor_map_doubleNervePoint _ _))
  rw [h]
  refine isEquivalentObj_objMap _ (isEquivalentObj_doubleNervePoint_of_iso _ ?_)
  refine Family.isoOfAlgEquiv (k := k) ?_
  change ((E.chain (Labels.preimage g.hom.toFun g.hom.map_point _)).vertexAlg 0).carrier ≃ₐ[k] _
  rw [preimage_unitHom_single g]
  exact (E.emptyVertexEquiv 0).symm.trans e.symm

/-- An object whose algebra is the tensor product of the algebras of two others is their monoidal
product in everything that receives a map from the nerve of the families, as soon as some family
over two labels has algebras isomorphic to theirs. -/
theorem isTensorObj_of_algEquiv {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (i : gammaDoubleNerve (familyFunctor k) ⟶ B) (P : Family k 2 0) {X Y Z : Family k 1 0}
    (eX : ((P.chain (Labels.single 0)).vertexAlg 0).carrier ≃ₐ[k]
      ((X.chain (Labels.single 0)).vertexAlg 0).carrier)
    (eY : ((P.chain (Labels.single 1)).vertexAlg 0).carrier ≃ₐ[k]
      ((Y.chain (Labels.single 0)).vertexAlg 0).carrier)
    (eZ : ((Z.chain (Labels.single 0)).vertexAlg 0).carrier ≃ₐ[k]
      ((X.chain (Labels.single 0)).vertexAlg 0).carrier ⊗[k]
        ((Y.chain (Labels.single 0)).vertexAlg 0).carrier) :
    TensorCat.IsTensorObj B
      (objMap (i.app (1 : ℕ)) (doubleNervePoint ((familyFunctor k).obj (1 : ℕ)) X))
      (objMap (i.app (1 : ℕ)) (doubleNervePoint ((familyFunctor k).obj (1 : ℕ)) Y))
      (objMap (i.app (1 : ℕ)) (doubleNervePoint ((familyFunctor k).obj (1 : ℕ)) Z)) := by
  refine ⟨objMap (i.app (2 : ℕ)) (doubleNervePoint ((familyFunctor k).obj (2 : ℕ)) P), ?_⟩
  have h : ∀ g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
      objMap (B.map g)
          (objMap (i.app (2 : ℕ)) (doubleNervePoint ((familyFunctor k).obj (2 : ℕ)) P)) =
        objMap (i.app (1 : ℕ)) (doubleNervePoint ((familyFunctor k).obj (1 : ℕ))
          ((((familyFunctor k).map g).app (op ⦋0⦌)).toFunctor.obj P)) := fun g =>
    (congrArg (fun t => objMap t (doubleNervePoint ((familyFunctor k).obj (2 : ℕ)) P))
      (i.naturality g).symm).trans
      (congrArg (objMap (i.app (1 : ℕ))) (doubleNerveFunctor_map_doubleNervePoint _ _))
  have key : ∀ (g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) (W : Family k 1 0),
      (((P.chain (Labels.preimage g.hom.toFun g.hom.map_point (Labels.single 0))).vertexAlg
        0).carrier ≃ₐ[k] ((W.chain (Labels.single 0)).vertexAlg 0).carrier) →
      IsEquivalentObj (B.obj (1 : ℕ))
        (objMap (B.map g)
          (objMap (i.app (2 : ℕ)) (doubleNervePoint ((familyFunctor k).obj (2 : ℕ)) P)))
        (objMap (i.app (1 : ℕ)) (doubleNervePoint ((familyFunctor k).obj (1 : ℕ)) W)) :=
    fun g W e => (h g).symm ▸ isEquivalentObj_objMap _
      (isEquivalentObj_doubleNervePoint_of_iso _ (Family.isoOfAlgEquiv (k := k) e))
  have hfold := isPartition_preimage_fold
  simp only [Labels.preimage_segalMorphism] at hfold
  refine ⟨key _ X ?_, key _ Y ?_, key _ Z ?_⟩
  · rw [Labels.preimage_segalMorphism]
    exact eX
  · rw [Labels.preimage_segalMorphism]
    exact eY
  · exact (P.mulVertexEquiv hfold 0).symm.trans
      ((Algebra.TensorProduct.congr eX eY).trans eZ.symm)

/-- The object of the ground field is a unit in every symmetric monoidal functor that receives a
map from the model. -/
theorem isUnitObj_algPoint {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (i : gammaDoubleNerve (familyFunctor k) ⟶ B) (hB : IsSymmetricMonoidal B) :
    TensorCat.IsUnitObj B (m := (1 : ℕ)) (objMap (i.app (1 : ℕ)) (algPoint ⟨k⟩)) :=
  isUnitObj_of_algEquiv i hB (familyOfChains fun b : Fin 0 => b.elim0)
    (objFamilyEquiv ⟨k⟩ rank_self_le_aleph0).symm

/-- The object of `A ⊗[k] B` is the monoidal product of the objects of `A` and `B` in every
functor that receives a map from the model. -/
theorem isTensorObj_algPoint {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (i : gammaDoubleNerve (familyFunctor k) ⟶ C) (A B : Alg2.{0} k)
    (hA : Module.rank k A.carrier ≤ ℵ₀) (hB : Module.rank k B.carrier ≤ ℵ₀) :
    TensorCat.IsTensorObj C (objMap (i.app (1 : ℕ)) (algPoint A))
      (objMap (i.app (1 : ℕ)) (algPoint B))
      (objMap (i.app (1 : ℕ)) (algPoint ⟨A.carrier ⊗[k] B.carrier⟩)) := by
  let f (A : Alg2.{0} k) (F : Family k 2 0) (b : Fin 2)
      (e : F.chain (Labels.single b) ≅ objChain A) :
      ((F.chain (Labels.single b)).vertexAlg 0).carrier ≃ₐ[k] (objFamily A).objAlg.carrier :=
    Chain.Hom.vertexEquiv
      (e.hom ≫ (familyOfChainsSingle (fun _ : Fin 1 => objChain A) 0).inv) 0
  let P := familyOfChains ![objChain A, objChain B]
  refine isTensorObj_of_algEquiv i P (f A P 0 (familyOfChainsSingle _ 0))
    (f B P 1 (familyOfChainsSingle _ 1)) ?_
  exact (objFamilyEquiv ⟨A.carrier ⊗[k] B.carrier⟩
      (rank_tensorProduct_le_aleph0 hA hB)).symm.trans
    (Algebra.TensorProduct.congr (objFamilyEquiv A hA) (objFamilyEquiv B hB))

end CobordismGeneral.Algebras
