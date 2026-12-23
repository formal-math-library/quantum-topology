import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.FoldArrows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingCells

/-!
# Images of chains, squares and paths of cells

Maps of finite pointed sets and of the indices send the chains, squares and paths of points to
those of the images of the points, and the map of the ground diagram sends chains to chains.

## Main results

* `HigherCat.Bridge.map_chainObj`, `HigherCat.Bridge.map_groundObj`,
  `HigherCat.Bridge.groundMap_groundObj`
* `HigherCat.Bridge.arrow_squareHom`, `HigherCat.Bridge.arrow_map_squareHom`,
  `HigherCat.Bridge.arrow_groundMap_groundPath`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open Canon (bindingShape bindingMap)
open GammaFibred

variable (S : Canon.SymmetricMonoidalQuasicategory.{u})
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 2))
  {q q' : SegalGamma} {a a' : ℕ}

/-- The image of a point under maps of finite pointed sets and of the indices. -/
noncomputable abbrev imagePoint {b b' : ℕ} (f : q ⟶ q') (g : bindingShape a' b' ⟶ bindingShape a b)
    (s : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a b))) _⦋0⦌) :
    ((S.moritaGamma 2).obj (toCanonGamma.obj q', op (bindingShape a' b'))) _⦋0⦌ :=
  ((S.moritaGamma 2).map (Prod.mkHom (toCanonGamma.map f) g.op)).app _ s

/-- The identification of cells at one index is natural. -/
theorem toCells_map_first (f : q ⟶ q') (θ : ⦋a'⦌ ⟶ ⦋a⦌) (b : ℕ)
    (w : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a b))) _⦋0⦌) :
    (((((moritaCells S 2 1).map f).app (op ⦋a⦌)) ≫
        ((moritaCells S 2 1).obj q').map θ.op).app (op ⦋b⦌)).app (op ⦋0⦌)
        ((toCells S q a b).app (op ⦋0⦌) w) =
      (toCells S q' a' b).app (op ⦋0⦌) (imagePoint S f (bindingMap θ (𝟙 _)) w) := by
  have h := toCells_map_apply S f θ (𝟙 ⦋b⦌) w
  simpa using h

/-- The image of a chain is the chain of the image. -/
theorem map_chainObj (f : q ⟶ q') (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (s : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))) _⦋0⦌) :
    ((hoFunctor (isSegalDiagram_bindingCells S hgood)).map
        ((f, θ.op) : (q, op ⦋a⦌) ⟶ (q', op ⦋a'⦌))).toFunctor.obj (chainObj S hgood q a s) =
      chainObj S hgood q' a' (imagePoint S f (bindingMap θ (𝟙 _)) s) :=
  congrArg HoPoint.mk (toCells_map_first S f θ 0 s)

/-- The image of a ground chain is the ground chain of the image. -/
theorem map_groundObj (f : q ⟶ q') (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (s : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))) _⦋0⦌) :
    ((hoFunctor (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood))).map
        ((f, θ.op) : (q, op ⦋a⦌) ⟶ (q', op ⦋a'⦌))).toFunctor.obj (groundObj S hgood q a s) =
      groundObj S hgood q' a' (imagePoint S f (bindingMap θ (𝟙 _)) s) :=
  congrArg HoPoint.mk (toCells_map_first S f θ 0 s)

/-- The map of the ground diagram sends ground chains to chains. -/
theorem groundMap_groundObj
    (s : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))) _⦋0⦌) :
    ((hoFunctorMap (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood))
        (isSegalDiagram_bindingCells S hgood) (groundMap _)).app (q, op ⦋a⦌)).toFunctor.obj
        (groundObj S hgood q a s) = chainObj S hgood q a s :=
  congrArg HoPoint.mk (constMap_app_zero_apply _ _)

/-- The arrow of a square is that of its cell. -/
theorem arrow_squareHom
    (w : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 1))) _⦋0⦌)
    {s t : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))) _⦋0⦌}
    (h₁ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 1)) w = s)
    (h₀ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 0)) w = t) :
    HoPoint.arrow (squareHom S hgood w h₁ h₀) =
      HoArrow.ofEdge ((toCells S q a 1).app (op ⦋0⦌) w) :=
  HoPoint.arrow_edgeHom _ _ _

/-- The image of the arrow of a square is that of the image of the point. -/
theorem arrow_map_squareHom (f : q ⟶ q') (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (w : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 1))) _⦋0⦌)
    {s t : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))) _⦋0⦌}
    (h₁ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 1)) w = s)
    (h₀ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 0)) w = t) :
    HoPoint.arrow (((hoFunctor (isSegalDiagram_bindingCells S hgood)).map
        ((f, θ.op) : (q, op ⦋a⦌) ⟶ (q', op ⦋a'⦌))).toFunctor.map
          (squareHom S hgood w h₁ h₀)) =
      HoArrow.ofEdge ((toCells S q' a' 1).app (op ⦋0⦌) (imagePoint S f (bindingMap θ (𝟙 _)) w)) := by
  refine (arrow_hoFunctor_map _ _ _).trans ?_
  refine (congrArg (HoArrow.map _) (arrow_squareHom S hgood w h₁ h₀)).trans ?_
  exact (HoArrow.map_ofEdge _ _).trans (congrArg HoArrow.ofEdge (toCells_map_first S f θ 1 w))

/-- The arrow of a ground path, in the cells, is the arrow of the path of cells. -/
theorem arrow_groundMap_groundPath
    {s t : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))) _⦋0⦌}
    (γ : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))) _⦋1⦌)
    (h₁ : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))).δ 1 γ = s)
    (h₀ : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))).δ 0 γ = t) :
    HoPoint.arrow (((hoFunctorMap (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood))
        (isSegalDiagram_bindingCells S hgood) (groundMap _)).app (q, op ⦋a⦌)).toFunctor.map
          (groundPath S hgood γ h₁ h₀)) =
      (pathArrow (SSet.yonedaEquiv.symm γ ≫ toCells S q a 0)).map
        (constMap (((moritaCells S 2 1).obj q).obj (op ⦋a⦌))) :=
  (HoPoint.arrow_map _ _).trans (congrArg (HoArrow.map _) (arrow_groundPath S hgood γ h₁ h₀))

end HigherCat.Bridge
