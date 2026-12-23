/-
Multiples along chains of endomorphisms.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.ChainSegal
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.Vertical

/-!
# Multiples along chains of endomorphisms

A chain of two endomorphisms is a witness of composition, so in a chain of endomorphisms of a
2-morphism the composite edge of a product is a product when the other edge is fixed.

* `HigherFusion.chainWitness`: the witness, with its three sides.
* `HigherFusion.isUnitMultiple_chainEdge`: composites of products are products.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)}

/-- A chain of two endomorphisms as a composition witness. -/
def chainWitness (x : X.Obj) : endChainSpace X x ⦋2⦌ ⟶ X.compSpace x x x :=
  hoPullbackFunctor.map (𝟙 _) (𝟙 _) (lift (Pi.π _ 0) (lift (Pi.π _ 1) (Pi.π _ 2)))
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_
        (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
        simp [chainVertices])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_
        (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
        simp)

/-- The first side of the witness of a chain is its edge. -/
theorem chainWitness_compFirst (x : X.Obj) :
    chainWitness x ≫ X.compFirst x x x = chainEdge x (SimplexCategory.δ (2 : Fin 3)) := by
  unfold chainWitness chainEdge endChainsMap endChainsOneToHom NUpleSimplicialSpace.compFirst
    NUpleSimplicialSpace.compSpace
  refine (hoPullbackFunctor.map_comp (𝟙 _) (𝟙 _) _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  refine hoPullbackFunctor.map_congr _ _ ?_ (Category.comp_id _).symm ?_
  · simp [SimplicialObject.δ]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp <;> rfl

/-- The second side of the witness of a chain is its edge. -/
theorem chainWitness_compSecond (x : X.Obj) :
    chainWitness x ≫ X.compSecond x x x = chainEdge x (SimplexCategory.δ (0 : Fin 3)) := by
  unfold chainWitness chainEdge endChainsMap endChainsOneToHom NUpleSimplicialSpace.compSecond
    NUpleSimplicialSpace.compSpace
  refine (hoPullbackFunctor.map_comp (𝟙 _) (𝟙 _) _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  refine hoPullbackFunctor.map_congr _ _ ?_ (Category.comp_id _).symm ?_
  · simp [SimplicialObject.δ]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp <;> rfl

/-- The composite side of the witness of a chain is its edge. -/
theorem chainWitness_compComposite (x : X.Obj) :
    chainWitness x ≫ X.compComposite x x x = chainEdge x (SimplexCategory.δ (1 : Fin 3)) := by
  unfold chainWitness chainEdge endChainsMap endChainsOneToHom NUpleSimplicialSpace.compComposite
    NUpleSimplicialSpace.compSpace
  refine (hoPullbackFunctor.map_comp (𝟙 _) (𝟙 _) _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  refine hoPullbackFunctor.map_congr _ _ ?_ (Category.comp_id _).symm ?_
  · simp [SimplicialObject.δ]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp <;> rfl

section Scalars

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y : (C.obj (1 : ℕ)).Obj}
  {f : ((C.obj (1 : ℕ)).homSpace x y).Obj}

/-- Composition with a fixed 2-morphism takes products to products, for witnesses given by a
map. -/
theorem isUnitMultiple_compComposite_map (hC : IsSymmetricMonoidalComplete C)
    {Z : NUpleSimplicialSpace.{0} 1} {f' f'' : ((C.obj (1 : ℕ)).homSpace x y).Obj}
    (W : Z ⟶ ((C.obj (1 : ℕ)).homSpace x y).compSpace f f' f'')
    {p : Z ⟶ ((C.obj (1 : ℕ)).homSpace x y).homSpace f f'}
    {q : Z ⟶ ((C.obj (1 : ℕ)).homSpace x y).homSpace f' f''}
    {r : Z ⟶ ((C.obj (1 : ℕ)).homSpace x y).homSpace f f''}
    (hp : W ≫ ((C.obj (1 : ℕ)).homSpace x y).compFirst f f' f'' = p)
    (hq : W ≫ ((C.obj (1 : ℕ)).homSpace x y).compSecond f f' f'' = q)
    (hr : W ≫ ((C.obj (1 : ℕ)).homSpace x y).compComposite f f' f'' = r)
    {T T' : hoCat Z} (t t' : T ⟶ T')
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a) :
    ((hoCat.map q).map t = (hoCat.map q).map t' →
      IsUnitMultiple φ ((hoCat.map p).map t) ((hoCat.map p).map t') →
        IsUnitMultiple φ ((hoCat.map r).map t) ((hoCat.map r).map t')) ∧
    ((hoCat.map p).map t = (hoCat.map p).map t' →
      IsUnitMultiple φ ((hoCat.map q).map t) ((hoCat.map q).map t') →
        IsUnitMultiple φ ((hoCat.map r).map t) ((hoCat.map r).map t')) := by
  subst hp hq hr
  rw [hoCat.map_comp, hoCat.map_comp, hoCat.map_comp]
  exact isUnitMultiple_compComposite hC ((hoCat.map W).map t) ((hoCat.map W).map t') φ

/-- Composition with a fixed endomorphism on either side takes products to products. -/
theorem isUnitMultiple_chainEdge (hC : IsSymmetricMonoidalComplete C)
    {T T' : hoCat (endChainSpace ((C.obj (1 : ℕ)).homSpace x y) f ⦋2⦌)} (t t' : T ⟶ T')
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a) :
    ((hoCat.map (chainEdge f (SimplexCategory.δ (0 : Fin 3)))).map t =
        (hoCat.map (chainEdge f (SimplexCategory.δ (0 : Fin 3)))).map t' →
      IsUnitMultiple φ ((hoCat.map (chainEdge f (SimplexCategory.δ (2 : Fin 3)))).map t)
          ((hoCat.map (chainEdge f (SimplexCategory.δ (2 : Fin 3)))).map t') →
        IsUnitMultiple φ ((hoCat.map (chainEdge f (SimplexCategory.δ (1 : Fin 3)))).map t)
          ((hoCat.map (chainEdge f (SimplexCategory.δ (1 : Fin 3)))).map t')) ∧
    ((hoCat.map (chainEdge f (SimplexCategory.δ (2 : Fin 3)))).map t =
        (hoCat.map (chainEdge f (SimplexCategory.δ (2 : Fin 3)))).map t' →
      IsUnitMultiple φ ((hoCat.map (chainEdge f (SimplexCategory.δ (0 : Fin 3)))).map t)
          ((hoCat.map (chainEdge f (SimplexCategory.δ (0 : Fin 3)))).map t') →
        IsUnitMultiple φ ((hoCat.map (chainEdge f (SimplexCategory.δ (1 : Fin 3)))).map t)
          ((hoCat.map (chainEdge f (SimplexCategory.δ (1 : Fin 3)))).map t')) := by
  have key := @isUnitMultiple_compComposite_map _ _ _ f hC _ f f (chainWitness f) _ _ _
    (chainWitness_compFirst f) (chainWitness_compSecond f) (chainWitness_compComposite f)
    T T' t t' _ φ
  dsimp only [Nat.reduceAdd] at key ⊢
  exact key

end Scalars

end HigherFusion

end
