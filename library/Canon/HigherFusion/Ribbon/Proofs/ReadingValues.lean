import Canon.HigherFusion.Ribbon.Proofs.LevelVertices
import Canon.HigherFusion.Ribbon.Proofs.ReadingMap

/-!
# The values of the map to the grid delooping

At a vertex of a multi-index the map to the grid delooping is, position by position, the reading
of the objects that the vertex selects, and at an edge it is the reading of the morphisms of the
paths that the edge selects.

## Main results

* `HigherFusion.readingMap_obj`: the value at a vertex.
* `HigherFusion.readingMap_hom`: the value at an edge.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat SSet

noncomputable section

namespace HigherFusion

variable {Y : NUpleSimplicialSpace.{0} (2 + 1)}

/-- The operators of the last entry after the identities select the composite. -/
theorem map_levelOperator_comp (k : Fin 3 → SimplexCategory) {c c' : SimplexCategory}
    (φ : c' ⟶ c) (θ : c ⟶ k 2) :
    Y.map (levelOperator k θ).op ≫
        ((firstDirection Y (k 1)).obj (op (k 0))).zeroSlice.map φ.op =
      Y.map (levelOperator k (φ ≫ θ)).op := by
  rw [← map_comp_levelOperator k φ θ]
  exact (Y.map_comp (levelOperator k θ).op _).symm

/-- The vertex selected at a position. -/
theorem map_const_levelOperator_apply (k : Fin 3 → SimplexCategory) (t : Fin ((k 2).len + 1))
    {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op k)).obj n) :
    (((firstDirection Y (k 1)).obj (op (k 0))).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ (k 2) t).op).app n
      ((Y.map (levelOperator k (𝟙 (k 2))).op).app n y) =
      (Y.map (levelOperator k (SimplexCategory.const ⦋0⦌ (k 2) t)).op).app n y :=
  (congrArg (fun u => u.app n y)
    (map_levelOperator_comp k (SimplexCategory.const ⦋0⦌ (k 2) t) (𝟙 (k 2)))).trans
    (congrArg (fun θ => (Y.map (levelOperator k θ).op).app n y) (Category.comp_id _))

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]
  {G : BraidedTruncation Y ⥤ E} (A : AlongComparisons G) (hY : IsNFoldSegal Y)
  (hc : IsJConnected 1 Y)

/-- **The value at a vertex.** -/
theorem readingMap_obj (k : Fin 3 → SimplexCategory) (y : (Y.obj (op k)) _⦋0⦌)
    (t : Fin ((k 2).len + 1)) :
    ((ComposableArrows.left (C := Core (Fin ((k 2).len + 1) ⥤ Grid E (k 0) (k 1)))
        (((readingMap A hY hc).app (op k)).app (op ⦋0⦌) y))).of.obj t =
      (levelReading (k 0) (k 1) A (A.isAssociator_stackIso hY hc)).obj (levelVertex Y k t y) := by
  refine congrArg (fun w => (levelReading (k 0) (k 1) A (A.isAssociator_stackIso hY hc)).obj
    (hoCat.mk (Ribbon.objAt (Y := (firstDirection Y (k 1)).obj (op (k 0))) w))) ?_
  refine Eq.trans ?_ (map_const_levelOperator_apply k t y)
  exact congrArg (((firstDirection Y (k 1)).obj (op (k 0))).zeroSlice.map
    (SimplexCategory.const ⦋0⦌ (k 2) t).op |>.app (op ⦋0⦌)) (InfinityCat.vertexOf_zero_self _)

/-- **The value at an edge.** -/
theorem readingMap_hom (k : Fin 3 → SimplexCategory) {x y : (Y.obj (op k)) _⦋0⦌}
    (g : Edge x y) (t : Fin ((k 2).len + 1)) :
    HEq ((ComposableArrows.hom (C := Core (Fin ((k 2).len + 1) ⥤ Grid E (k 0) (k 1)))
        (((readingMap A hY hc).app (op k)).app (op ⦋1⦌) g.edge)).iso.hom.app t)
      ((levelReading (k 0) (k 1) A (A.isAssociator_stackIso hY hc)).map
        (Ribbon.pathAt (Y := (firstDirection Y (k 1)).obj (op (k 0)))
          (g.map (Y.map (levelOperator k (SimplexCategory.const ⦋0⦌ (k 2) t)).op)))) := by
  let Z := (firstDirection Y (k 1)).obj (op (k 0))
  let L := levelReading (k 0) (k 1) A (A.isAssociator_stackIso hY hc)
  let s := Z.zeroSlice.map (SimplexCategory.const ⦋0⦌ (k 2) t).op
  let u := Y.map (levelOperator k (𝟙 (k 2))).op
  let v := Y.map (levelOperator k (SimplexCategory.const ⦋0⦌ (k 2) t)).op
  have key : ∀ {a b : (Z.zeroSlice _⦋0⦌) _⦋0⦌} (e : Edge a b) {a' b' : (Z.zeroSlice _⦋0⦌) _⦋0⦌}
      (e' : Edge a' b'), a = a' → b = b' → e.edge = e'.edge →
      HEq (L.map (Ribbon.pathAt e)) (L.map (Ribbon.pathAt e')) := by
    intro a b e a' b' e' ha hb h
    subst ha hb
    obtain rfl : e = e' := Edge.ext h
    rfl
  have hv : ∀ i : Fin 2,
      (Y.obj (op k)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op g.edge = ![x, y] i := fun i => by
    fin_cases i
    · exact (congrArg (fun f => (Y.obj (op k)).map (Quiver.Hom.op f) g.edge)
        SimplexCategory.δ_one_eq_const).symm.trans g.src_eq
    · exact (congrArg (fun f => (Y.obj (op k)).map (Quiver.Hom.op f) g.edge)
        SimplexCategory.δ_zero_eq_const).symm.trans g.tgt_eq
  have hs : ∀ i : Fin 2, s.app (op ⦋0⦌) (InfinityCat.vertexOf (u.app (op ⦋1⦌) g.edge) i) =
      v.app (op ⦋0⦌) (![x, y] i) := fun i =>
    (congrArg (s.app (op ⦋0⦌)) ((NatTrans.naturality_apply u _ g.edge).symm.trans
      (congrArg (u.app (op ⦋0⦌)) (hv i)))).trans (map_const_levelOperator_apply k t _)
  refine key (Ribbon.LevelData.edgeAt (X := Z.zeroSlice) (n := op (k 2))
    (InfinityCat.edgeOf (A := Z.zeroSlice.obj (op (k 2))) (u.app (op ⦋1⦌) g.edge) 0 1
      (Fin.zero_le 1)) t) _ (hs 0) (hs 1) ?_
  refine (Edge.map_edge _ _).trans (Eq.trans ?_ (Edge.map_edge g v).symm)
  refine Eq.trans ?_ (map_const_levelOperator_apply k t g.edge)
  refine congrArg (s.app (op ⦋1⦌)) ?_
  change (Z.zeroSlice.obj (op (k 2))).map (SimplexCategory.mkOfLe (n := 1) 0 1 (Fin.zero_le 1)).op
    (u.app (op ⦋1⦌) g.edge) = _
  rw [show SimplexCategory.mkOfLe (n := 1) 0 1 (Fin.zero_le 1) = 𝟙 _ from
    SimplexCategory.Hom.ext_one_left _ _, op_id]
  exact congrArg (fun f => f (u.app (op ⦋1⦌) g.edge))
    ((Z.zeroSlice.obj (op (k 2))).map_id (op ⦋1⦌))

end HigherFusion

end
