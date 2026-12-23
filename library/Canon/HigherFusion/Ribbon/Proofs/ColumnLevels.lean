import Canon.HigherFusion.Ribbon.Proofs.ProductsAtVertices
import Canon.HigherFusion.Ribbon.Proofs.TangleColumn
import Canon.Tangle.FramedRibbon

/-!
# The columns of tangles in the two horizontal directions

The columns of the space of tangles form a simplicial object of simplicial spaces in each of the
two horizontal directions.  An isomorphism between the words at the three faces of a vertex that
commutes with the classes between all places of all simplices is a product at vertices for the
level data of tangles, and likewise for units.

## Main definitions

* `HigherFusion.Ribbon.tensorLevels`, `HigherFusion.Ribbon.stackLevels`: the two directions.
* `HigherFusion.Ribbon.firstSelect`, `HigherFusion.Ribbon.secondSelect`: their operators.
* `HigherFusion.Ribbon.tensorProductOfPlaces`, `stackProductOfPlaces`, `tensorUnitOfPlaces`,
  `stackUnitOfPlaces`: products and units from naturality at places.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion.Ribbon

variable {a a' b b' n : SimplexCategory} {l : ℕ}

/-- The columns with a fixed number of intervals in the second direction. -/
def tensorLevels (b : SimplexCategory) : SimplicialObject (SimplicialObject SSet.{0}) :=
  firstDirection OrientedTang b ⋙
    (Functor.whiskeringLeft _ _ _).obj (sliceFunctor 0 (zeroIndex 1)).op

/-- The columns with a fixed number of intervals in the first direction. -/
def stackLevels (a : SimplexCategory) : SimplicialObject (SimplicialObject SSet.{0}) :=
  secondDirection OrientedTang a ⋙
    (Functor.whiskeringLeft _ _ _).obj (sliceFunctor 0 (zeroIndex 1)).op

/-- The selection of intervals of an operator of the first direction. -/
abbrev firstSelect (g : a' ⟶ a) (b n : SimplexCategory) :
    ∀ i : Fin 3, Fin (columnLevel a' b n i + 1) →o Fin (columnLevel a b n i + 1) := fun i =>
  (((consFunctor 2).map ((g, 𝟙 _) :
    (a', (consFunctor 1).obj (b, (sliceFunctor 0 (zeroIndex 1)).obj n)) ⟶
      (a, (consFunctor 1).obj (b, (sliceFunctor 0 (zeroIndex 1)).obj n)))) i).toOrderHom

/-- The selection of intervals of an operator of the second direction. -/
abbrev secondSelect (g : b' ⟶ b) (a n : SimplexCategory) :
    ∀ i : Fin 3, Fin (columnLevel a b' n i + 1) →o Fin (columnLevel a b n i + 1) := fun i =>
  (((consFunctor 2).map ((𝟙 a, (consFunctor 1).map ((g, 𝟙 _) :
    (b', (sliceFunctor 0 (zeroIndex 1)).obj n) ⟶ (b, (sliceFunctor 0 (zeroIndex 1)).obj n))) :
    (a, (consFunctor 1).obj (b', (sliceFunctor 0 (zeroIndex 1)).obj n)) ⟶
      (a, (consFunctor 1).obj (b, (sliceFunctor 0 (zeroIndex 1)).obj n)))) i).toOrderHom

/-- The level data of tangles on the level `1` of the first direction. -/
abbrev tensorData : LevelData ((tensorLevels ⦋1⦌) _⦋1⦌) TangleB.FT :=
  tangleLevelData ⦋1⦌ ⦋1⦌

/-- The level data of tangles on the level `1` of the second direction. -/
abbrev stackData : LevelData ((stackLevels ⦋1⦌) _⦋1⦌) TangleB.FT :=
  tangleLevelData ⦋1⦌ ⦋1⦌

/-- The face of a vertex in the first direction. -/
abbrev tensorFace (k : Fin 3) (x : OrientedTangSimplex (columnLevel ⦋2⦌ ⦋1⦌ ⦋0⦌) 0) :
    OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌) 0 :=
  x.reindex (firstSelect (SimplexCategory.δ k) ⦋1⦌ ⦋0⦌)

/-- The face of a vertex in the second direction. -/
abbrev stackFace (k : Fin 3) (x : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋2⦌ ⦋0⦌) 0) :
    OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌) 0 :=
  x.reindex (secondSelect (SimplexCategory.δ k) ⦋1⦌ ⦋0⦌)

/-- The degenerate vertex in the first direction. -/
abbrev tensorDegen (x : OrientedTangSimplex (columnLevel ⦋0⦌ ⦋1⦌ ⦋0⦌) 0) :
    OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌) 0 :=
  x.reindex (firstSelect (SimplexCategory.σ (0 : Fin 1)) ⦋1⦌ ⦋0⦌)

/-- The degenerate vertex in the second direction. -/
abbrev stackDegen (x : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋0⦌ ⦋0⦌) 0) :
    OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌) 0 :=
  x.reindex (secondSelect (SimplexCategory.σ (0 : Fin 1)) ⦋1⦌ ⦋0⦌)

/-- **The tensor product at vertices** from naturality at places. -/
def tensorProductOfPlaces (ψ : ∀ x, endWord (tensorFace 2 x) ⊗ endWord (tensorFace 0 x) ≅
      endWord (tensorFace 1 x))
    (h : ∀ {n : SimplexCategory} {l : ℕ} (σ : OrientedTangSimplex (columnLevel ⦋2⦌ ⦋1⦌ n) l)
      {v w : Fin (l + 1)} {i j : Fin (n.len + 1)} {x y}
      {f : ∀ k, endWord (tensorFace k x) ⟶ endWord (tensorFace k y)},
      placeVertex σ v i = x → placeVertex σ w j = y →
      (∀ k, IsPlaceHom (σ.reindex (firstSelect (SimplexCategory.δ k) ⦋1⦌ n)) v w i j
        (tensorFace k x) (tensorFace k y) (f k)) →
      (f 2 ⊗ₘ f 0) ≫ (ψ y).hom = (ψ x).hom ≫ f 1) :
    VertexProduct tensorData where
  iso := ψ
  arrow_natural a := h a
    (f := fun k => arrowValue tensorData (P := tensorLevels ⦋1⦌) (faceOp k) a)
    (placeVertex_arrow a).1 (placeVertex_arrow a).2 fun k => isPlaceHom_arrowHom _
      (edgeSource_map ((tensorLevels ⦋1⦌).map (faceOp k)) a)
      (edgeTarget_map ((tensorLevels ⦋1⦌).map (faceOp k)) a)
  edge_natural g := h g.edge
    (f := fun k => edgeValue tensorData (P := tensorLevels ⦋1⦌) (faceOp k) g)
    (placeVertex_edge g).1 (placeVertex_edge g).2 fun k =>
      isPlaceHom_edgeIso (g.map (((tensorLevels ⦋1⦌).map (faceOp k)).app (op ⦋0⦌)))

/-- **The product of stacking at vertices** from naturality at places. -/
def stackProductOfPlaces (ψ : ∀ x, endWord (stackFace 2 x) ⊗ endWord (stackFace 0 x) ≅
      endWord (stackFace 1 x))
    (h : ∀ {n : SimplexCategory} {l : ℕ} (σ : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋2⦌ n) l)
      {v w : Fin (l + 1)} {i j : Fin (n.len + 1)} {x y}
      {f : ∀ k, endWord (stackFace k x) ⟶ endWord (stackFace k y)},
      placeVertex σ v i = x → placeVertex σ w j = y →
      (∀ k, IsPlaceHom (σ.reindex (secondSelect (SimplexCategory.δ k) ⦋1⦌ n)) v w i j
        (stackFace k x) (stackFace k y) (f k)) →
      (f 2 ⊗ₘ f 0) ≫ (ψ y).hom = (ψ x).hom ≫ f 1) :
    VertexProduct stackData where
  iso := ψ
  arrow_natural a := h a
    (f := fun k => arrowValue stackData (P := stackLevels ⦋1⦌) (faceOp k) a)
    (placeVertex_arrow a).1 (placeVertex_arrow a).2 fun k => isPlaceHom_arrowHom _
      (edgeSource_map ((stackLevels ⦋1⦌).map (faceOp k)) a)
      (edgeTarget_map ((stackLevels ⦋1⦌).map (faceOp k)) a)
  edge_natural g := h g.edge
    (f := fun k => edgeValue stackData (P := stackLevels ⦋1⦌) (faceOp k) g)
    (placeVertex_edge g).1 (placeVertex_edge g).2 fun k =>
      isPlaceHom_edgeIso (g.map (((stackLevels ⦋1⦌).map (faceOp k)).app (op ⦋0⦌)))

/-- **The unit of the tensor product at vertices** from naturality at places. -/
def tensorUnitOfPlaces (η : ∀ x, 𝟙_ TangleB.FT ≅ endWord (tensorDegen x))
    (h : ∀ {n : SimplexCategory} {l : ℕ} (σ : OrientedTangSimplex (columnLevel ⦋0⦌ ⦋1⦌ n) l)
      {v w : Fin (l + 1)} {i j : Fin (n.len + 1)} {x y}
      {f : endWord (tensorDegen x) ⟶ endWord (tensorDegen y)},
      placeVertex σ v i = x → placeVertex σ w j = y →
      IsPlaceHom (σ.reindex (firstSelect (SimplexCategory.σ (0 : Fin 1)) ⦋1⦌ n)) v w i j
        (tensorDegen x) (tensorDegen y) f →
      (η x).hom ≫ f = (η y).hom) :
    VertexUnit tensorData where
  iso := η
  arrow_natural a := h a (placeVertex_arrow a).1 (placeVertex_arrow a).2
    (isPlaceHom_arrowHom _
      (edgeSource_map ((tensorLevels ⦋1⦌).map (degenOp 0)) a)
      (edgeTarget_map ((tensorLevels ⦋1⦌).map (degenOp 0)) a))
  edge_natural g := h g.edge (placeVertex_edge g).1 (placeVertex_edge g).2 (isPlaceHom_edgeIso
    (g.map (((tensorLevels ⦋1⦌).map (degenOp 0)).app (op ⦋0⦌))))

/-- **The unit of stacking at vertices** from naturality at places. -/
def stackUnitOfPlaces (η : ∀ x, 𝟙_ TangleB.FT ≅ endWord (stackDegen x))
    (h : ∀ {n : SimplexCategory} {l : ℕ} (σ : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋0⦌ n) l)
      {v w : Fin (l + 1)} {i j : Fin (n.len + 1)} {x y}
      {f : endWord (stackDegen x) ⟶ endWord (stackDegen y)},
      placeVertex σ v i = x → placeVertex σ w j = y →
      IsPlaceHom (σ.reindex (secondSelect (SimplexCategory.σ (0 : Fin 1)) ⦋1⦌ n)) v w i j
        (stackDegen x) (stackDegen y) f →
      (η x).hom ≫ f = (η y).hom) :
    VertexUnit stackData where
  iso := η
  arrow_natural a := h a (placeVertex_arrow a).1 (placeVertex_arrow a).2
    (isPlaceHom_arrowHom _
      (edgeSource_map ((stackLevels ⦋1⦌).map (degenOp 0)) a)
      (edgeTarget_map ((stackLevels ⦋1⦌).map (degenOp 0)) a))
  edge_natural g := h g.edge (placeVertex_edge g).1 (placeVertex_edge g).2 (isPlaceHom_edgeIso
    (g.map (((stackLevels ⦋1⦌).map (degenOp 0)).app (op ⦋0⦌))))

end HigherFusion.Ribbon

end
