import Canon.Bordism.Higher.BoundaryTheory.Sanity
import Canon.CobordismLurie.FunctorMaps
import Canon.HigherCat.LaxArrow
import Canon.HigherCat.MonoidalFun.Sanity

/-!
# Tests for composition of symmetric monoidal functors on either side

* They are the precomposition of functors that boundary theories use and, at every shape, the
  postcomposition of coherent transformations, hence on objects the composite of a functor with
  a transformation that lax arrows use.
* Both maps are functorial and commute with each other.
* The functor of a transformation goes to the functor of the composite.
* At every object and at every cell of any shape, the value after composition on the target side is
  the image of the old value, and after composition on the source side it is the old value at the
  image.
* Composition on the source side comes first and on the target side last: for the swap and a
  projection of pairs, which do not commute, the two give different values.
* For commutative monoids, composition with doubling sends the identity to doubling, on either
  side, so neither map is the identity or constant at the unit.
-/

namespace CobordismLurie.FunctorMapsSanity

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

universe u

variable {n : ℕ} {A A' A'' C C' C'' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- Composition on the source side is the precomposition of functors of boundary theories. -/
theorem funPrecomp_eq_precomp (k : A ⟶ A') : funPrecomp k C = symmMonoidalFun.precomp k C := rfl

/-- On objects composition on the target side is the composite of a functor with a
transformation of targets. -/
theorem objMap_funPostcomp (i : C ⟶ C') (Z : (symmMonoidalFun A C).Obj) :
    objMap (funPostcomp A i) Z = symmMonoidalFun.postcompObj i Z := rfl

/-- At every shape `K` composition on the target side is postcomposition of coherent
transformations. -/
theorem funPostcomp_app (i : C ⟶ C') (K : (Fin n → SimplexCategory)ᵒᵖ) :
    (funPostcomp A i).app K = coherentNat.postcomp _ (Functor.uncurry.map i) := rfl

/-- Composition with the identity of the source does nothing. -/
theorem funPrecomp_id : funPrecomp (𝟙 A) C = 𝟙 _ :=
  HigherBord.BoundaryTheorySanity.precomp_id A C

/-- Composition on the source side is contravariantly functorial. -/
theorem funPrecomp_comp (k : A ⟶ A') (k' : A' ⟶ A'') :
    funPrecomp (k ≫ k') C = funPrecomp k' C ≫ funPrecomp k C :=
  HigherBord.BoundaryTheorySanity.precomp_comp k k' C

/-- Composition with the identity of the target does nothing. -/
theorem funPostcomp_id : funPostcomp A (𝟙 C) = 𝟙 _ := by
  ext K : 2
  change coherentNat.postcomp _ (Functor.uncurry.map (𝟙 C)) = 𝟙 _
  rw [CategoryTheory.Functor.map_id, coherentNat.postcomp_id]

/-- Composition on the target side is functorial. -/
theorem funPostcomp_comp (i : C ⟶ C') (i' : C' ⟶ C'') :
    funPostcomp A (i ≫ i') = funPostcomp A i ≫ funPostcomp A i' := by
  ext K : 2
  change coherentNat.postcomp _ (Functor.uncurry.map (i ≫ i')) =
    coherentNat.postcomp _ (Functor.uncurry.map i) ≫
      coherentNat.postcomp _ (Functor.uncurry.map i')
  rw [CategoryTheory.Functor.map_comp, coherentNat.postcomp_comp]

/-- Composition on one side commutes with composition on the other. -/
theorem funPrecomp_funPostcomp (k : A ⟶ A') (i : C ⟶ C') :
    funPostcomp A' i ≫ funPrecomp k C' = funPrecomp k C ≫ funPostcomp A i := by
  ext K : 2
  exact coherentNat.precomp_postcomp (Functor.uncurry.map k ▷ _) (Functor.uncurry.map i)

/-- The functor of a transformation is restricted to the functor of the composite. -/
theorem objMap_funPrecomp_ofNatTrans (k : A ⟶ A') (G : A' ⟶ C) :
    objMap (funPrecomp k C) (symmMonoidalFun.ofNatTrans G) =
      symmMonoidalFun.ofNatTrans (k ≫ G) :=
  HigherBord.BoundaryTheorySanity.objMap_precomp_ofNatTrans k G

/-- The functor of a transformation is carried to the functor of the composite. -/
theorem objMap_funPostcomp_ofNatTrans (G : A ⟶ C) (i : C ⟶ C') :
    objMap (funPostcomp A i) (symmMonoidalFun.ofNatTrans G) =
      symmMonoidalFun.ofNatTrans (G ≫ i) := by
  rw [objMap_funPostcomp]
  refine (coherentNat.postcomp_ofNatTrans _ _).trans ?_
  unfold symmMonoidalFun.ofNatTrans
  congr 1

/-- At every shape `K` the value of a composed cell at `p` is the image of the old value. -/
theorem component_eval_funPostcomp (i : C ⟶ C') (p : (A.obj (1 : ℕ)).Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    (funPostcomp A i).app K ≫ coherentNat.component (symmMonoidalFun.eval C' p) K =
      coherentNat.component (symmMonoidalFun.eval C p) K ≫ (i.app (1 : ℕ)).app K := rfl

/-- At every shape `K` the value of a restricted cell at `p` is the old value at the image. -/
theorem component_eval_funPrecomp (k : A ⟶ A') (p : (A.obj (1 : ℕ)).Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    (funPrecomp k C).app K ≫ coherentNat.component (symmMonoidalFun.eval C p) K =
      coherentNat.component (symmMonoidalFun.eval C (objMap (k.app (1 : ℕ)) p)) K := by
  have hv : (((Functor.uncurry.map k ▷ (CategoryTheory.Prod.snd SegalGamma
        (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj K.unop)).app
          (((1 : ℕ), K) : SegalGamma × _)).app (op ⦋0⦌)) (symmMonoidalFun.evalVertex A p K) =
      symmMonoidalFun.evalVertex A' (objMap (k.app (1 : ℕ)) p) K :=
    Prod.ext (congrArg (fun g => g.app _ p) ((k.app (1 : ℕ)).naturality (toZero K.unop).op)) rfl
  ext q Z
  exact congrArg (fun v => (Z.1 0 ((ComposableArrows.mk₀ K) ⋙
      Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin n → SimplexCategory)ᵒᵖ)).app q
      ⟨v, (SSet.const (X := SSet.stdSimplex.obj q.unop) (SSet.stdSimplex.obj₀Equiv.symm 0)).app q
        (SSet.stdSimplex.objEquiv.symm (𝟙 q.unop)), SSet.stdSimplex.objEquiv.symm (𝟙 q.unop)⟩)
    (congrArg (fun g => g.app q (SSet.stdSimplex.objEquiv.symm (𝟙 q.unop)))
      ((SSet.const_comp (X := SSet.stdSimplex.obj q.unop) _ _).trans (congrArg SSet.const hv)))

/-- At a cell `p` of any shape, not only a degenerate one, the value after composition on the
target side is the image of the old value. -/
theorem evalAt_funPostcomp (i : C ⟶ C') (k : (Fin n → SimplexCategory)ᵒᵖ)
    (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌) :
    (funPostcomp A i).app (op (zeroIndex n)) ≫ symmMonoidalFun.evalAt C' k p =
      symmMonoidalFun.evalAt C k p ≫ (i.app (1 : ℕ)).app k :=
  MonoidalFunSanity.postcomp_evalAt i k p

/-- At a cell `p` of any shape, not only a degenerate one, the value after composition on the
source side is the old value at the image of `p`. -/
theorem evalAt_funPrecomp (k : A ⟶ A') (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : ((A.obj (1 : ℕ)).obj K) _⦋0⦌) :
    (funPrecomp k C).app (op (zeroIndex n)) ≫ symmMonoidalFun.evalAt C K p =
      symmMonoidalFun.evalAt C K (((k.app (1 : ℕ)).app K).app (op ⦋0⦌) p) :=
  MonoidalFunSanity.precomp_evalAt k K p

/-- Composition with doubling on the target side sends the identity of a commutative monoid to
doubling. -/
theorem funPostcomp_double (n a : ℕ) :
    gammaConst.toElement ((symmMonoidalFun.evalObj ((gammaConst n).obj (AddCommMonCat.of ℕ))
        (gammaConst.ofElement n (op (zeroIndex n)) a)).app (op ⦋0⦌)
      (objMap (funPostcomp _ ((gammaConst n).map (AddCommMonCat.ofHom (AddMonoidHom.id ℕ + .id ℕ))))
        (symmMonoidalFun.ofNatTrans (𝟙 ((gammaConst n).obj (AddCommMonCat.of ℕ)))))) = a + a := by
  rw [objMap_funPostcomp_ofNatTrans]
  exact congrArg gammaConst.toElement (MonoidalFunSanity.evalObj_ofNatTrans _ _)

/-- Composition with doubling on the source side sends the identity of a commutative monoid to
doubling. -/
theorem funPrecomp_double (n a : ℕ) :
    gammaConst.toElement ((symmMonoidalFun.evalObj ((gammaConst n).obj (AddCommMonCat.of ℕ))
        (gammaConst.ofElement n (op (zeroIndex n)) a)).app (op ⦋0⦌)
      (objMap (funPrecomp ((gammaConst n).map (AddCommMonCat.ofHom (AddMonoidHom.id ℕ + .id ℕ))) _)
        (symmMonoidalFun.ofNatTrans (𝟙 ((gammaConst n).obj (AddCommMonCat.of ℕ)))))) = a + a := by
  rw [objMap_funPrecomp_ofNatTrans]
  exact congrArg gammaConst.toElement (MonoidalFunSanity.evalObj_ofNatTrans _ _)

/-- Composition on the source side comes first: the swap of two summands followed by the
projection to the first keeps the second coordinate. -/
theorem funPrecomp_swap_fst (n a b : ℕ) :
    gammaConst.toElement ((symmMonoidalFun.evalObj ((gammaConst n).obj
        (AddCommMonCat.of (ℕ × ℕ))) (gammaConst.ofElement n (op (zeroIndex n)) (a, b))).app (op ⦋0⦌)
      (objMap
        (funPrecomp ((gammaConst n).map (AddCommMonCat.ofHom ((AddMonoidHom.snd ℕ ℕ).prod
          (AddMonoidHom.fst ℕ ℕ)))) _)
        (symmMonoidalFun.ofNatTrans ((gammaConst n).map
          (AddCommMonCat.ofHom ((AddMonoidHom.fst ℕ ℕ).prod (0 : ℕ × ℕ →+ ℕ))))))) = (b, 0) := by
  rw [objMap_funPrecomp_ofNatTrans]
  exact congrArg gammaConst.toElement (MonoidalFunSanity.evalObj_ofNatTrans _ _)

/-- Composition on the target side comes last: the projection to the first summand followed by
the swap moves the first coordinate to the second place. -/
theorem funPostcomp_fst_swap (n a b : ℕ) :
    gammaConst.toElement ((symmMonoidalFun.evalObj ((gammaConst n).obj
        (AddCommMonCat.of (ℕ × ℕ))) (gammaConst.ofElement n (op (zeroIndex n)) (a, b))).app (op ⦋0⦌)
      (objMap
        (funPostcomp _ ((gammaConst n).map (AddCommMonCat.ofHom ((AddMonoidHom.snd ℕ ℕ).prod
          (AddMonoidHom.fst ℕ ℕ)))))
        (symmMonoidalFun.ofNatTrans ((gammaConst n).map
          (AddCommMonCat.ofHom ((AddMonoidHom.fst ℕ ℕ).prod (0 : ℕ × ℕ →+ ℕ))))))) = (0, a) := by
  rw [objMap_funPostcomp_ofNatTrans]
  exact congrArg gammaConst.toElement (MonoidalFunSanity.evalObj_ofNatTrans _ _)

end CobordismLurie.FunctorMapsSanity
