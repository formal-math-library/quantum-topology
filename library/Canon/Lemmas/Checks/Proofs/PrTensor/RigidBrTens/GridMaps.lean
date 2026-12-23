import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Points

/-!
# Maps of diagrams of strings of grids

A map of diagrams of strings of grids induces a map of their replaced grids, which carries the
points of constant vertices to the points of their images.

## Main definitions and results

* `Canon.GammaSpace.classifyMap`: the map of classifications along a direction.
* `GridDiagram.replacedGridsMap`: the map of the replaced grids.
* `GridDiagram.replacedGridsMap_constantPointMap`: it carries points to points.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace Canon.GammaSpace

open MultiSimplicialSpace

variable {n : ℕ} {A B : GammaSpace.{w} n}

/-- The map of classifications along a direction given by a map of diagrams. -/
noncomputable def classifyMap (i : Fin n) (F : A ⟶ B) : classify i A ⟶ classify i B :=
  Functor.uncurry.map (Functor.whiskerRight (Functor.curry.map F) (classifyFunctor i))

variable {i : Fin n} {T T' : SegalGamma × (MultiSimplex n)ᵒᵖ ⥤ Type w}

/-- The simplex of an element along a direction is natural. -/
theorem directionSimplex_comp (f : T ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ A)
    (f' : T' ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ B) (t : T ⟶ T') (F : A ⟶ B)
    (h : f ≫ F = Functor.whiskerRight t _ ≫ f') (γ : SegalGamma) (k : MultiSimplex n)
    (x : T.obj (γ, op k)) :
    directionSimplex (i := i) f γ k x ≫
        (directionVerticesMap i ((Functor.curry.map F).app γ)).app (op k) =
      directionSimplex f' γ k (t.app (γ, op k) x) := by
  refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
  have e : (F.app (γ, op k)).app (op ⦋0⦌) ((f.app (γ, op k)).app (op ⦋0⦌) x) =
      (f'.app (γ, op k)).app (op ⦋0⦌) (t.app (γ, op k) x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h (γ, op k)) (op ⦋0⦌)) x
  refine Eq.trans ?_ (congrArg (((B.level γ.card).map (directionSelf i k).op).app (op ⦋0⦌)) e)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (((Functor.curry.map F).app γ).naturality (directionSelf i k).op) (op ⦋0⦌)) _

/-- The point of an element is its simplex along the direction. -/
theorem val_discreteLift (f : T ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ A)
    (hT : HasConstantObjects i T) (γ : SegalGamma) (k : MultiSimplex n) (x : T.obj (γ, op k)) :
    (((discreteLift f hT).app (γ, op k)).app (op ⦋0⦌) x).1 =
      ihomVertex (directionSimplex f γ k x) :=
  congrArg Subtype.val (ofVertices_app_zero (X := (classify i A).obj (γ, op k)) _ x)

/-- The points of a classification are natural. -/
theorem discreteLift_classifyMap {f : T ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ A}
    {f' : T' ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ B} (hT : HasConstantObjects i T)
    (hT' : HasConstantObjects i T') (t : T ⟶ T') (F : A ⟶ B)
    (h : f ≫ F = Functor.whiskerRight t _ ≫ f') :
    discreteLift f hT ≫ classifyMap i F = Functor.whiskerRight t _ ≫ discreteLift f' hT' := by
  refine NatTrans.ext (funext fun ⟨γ, ⟨k⟩⟩ ↦ hom_ext_of_discreteSSet fun x ↦ Subtype.ext ?_)
  refine Eq.trans ?_ (val_discreteLift f' hT' γ k (t.app (γ, op k) x)).symm
  refine Eq.trans (congrArg (((ihom (SSet.stdSimplex.obj (k i))).map
    ((directionVerticesMap i ((Functor.curry.map F).app γ)).app (op k))).app (op ⦋0⦌))
      (val_discreteLift f hT γ k x)) ?_
  exact (ihom_map_app_ihomVertex _ _).trans
    (congrArg ihomVertex (directionSimplex_comp f f' t F h γ k x))

/-- Elements constant along a direction have images constant along it. -/
theorem IsConstantAlong.app {γ : SegalGamma} {k : MultiSimplex n} {x : T.obj (γ, op k)}
    (h : IsConstantAlong T i x) (t : T ⟶ T') : IsConstantAlong T' i (t.app (γ, op k) x) := by
  intro k' φ hk'
  obtain ⟨y, hy⟩ := h φ hk'
  refine ⟨t.app (γ, op (zeroAbove i k')) y, ?_⟩
  refine (NatTrans.naturality_apply t _ y).symm.trans ((congrArg _ hy).trans ?_)
  exact NatTrans.naturality_apply t _ x

/-- The map of the elements constant along given directions. -/
def constantPartMap (t : T ⟶ T') (s : Set (Fin n)) : constantPart T s ⟶ constantPart T' s where
  app p := ↾fun x ↦ ⟨t.app p x.1, fun i hi ↦ (x.2 i hi).app t⟩
  naturality _ _ u :=
    ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (NatTrans.naturality_apply t u x.1)

end Canon.GammaSpace

namespace BraidedDualizability.BrTensModel.GridDiagram

open Canon Canon.GammaSpace

variable {G H : GridDiagram.{w}} (α : G ⟶ H)

/-- The map of the spaces of strings of grids. -/
def stringSpaceMap : G.stringSpace ⟶ H.stringSpace :=
  Functor.whiskerLeft stringIndex (Functor.whiskerRight (NatTrans.prod α (𝟙 _)) Universe.coreNerve)

/-- The map of the replaced grids. -/
noncomputable def replacedGridsMap : G.replacedGrids ⟶ H.replacedGrids :=
  InjectiveReplacement.map (classifyMap 2 (InjectiveReplacement.map (stringSpaceMap α)))

/-- The map of the vertices constant along the lengths of strings. -/
def constantPointsMap : G.constantPoints ⟶ H.constantPoints :=
  Functor.whiskerRight (constantPartMap (Functor.whiskerRight (stringSpaceMap α) _) {2})
    (Functor.const SimplexCategoryᵒᵖ)

/-- Constant vertices go to constant vertices. -/
theorem constantInclusion_stringSpaceMap :
    constantInclusion G.stringSpace {2} ≫ stringSpaceMap α =
      constantPointsMap α ≫ constantInclusion H.stringSpace {2} := by
  refine NatTrans.ext (funext fun p ↦ hom_ext_of_discreteSSet fun x ↦ ?_)
  refine Eq.trans (congrArg (((stringSpaceMap α).app p).app (op ⦋0⦌))
    (constantInclusion_app _ _ p x)) ?_
  exact (constantInclusion_app H.stringSpace {2} p
    (((constantPointsMap α).app p).app (op ⦋0⦌) x)).symm

/-- The points of the replaced grids are natural. -/
theorem constantPointMap_replacedGridsMap :
    G.constantPointMap ≫ replacedGridsMap α = constantPointsMap α ≫ H.constantPointMap := by
  have h : (constantInclusion G.stringSpace {2} ≫ InjectiveReplacement.unit G.stringSpace) ≫
      InjectiveReplacement.map (stringSpaceMap α) = constantPointsMap α ≫
        constantInclusion H.stringSpace {2} ≫ InjectiveReplacement.unit H.stringSpace := by
    rw [Category.assoc, InjectiveReplacement.unit_map, ← Category.assoc,
      constantInclusion_stringSpaceMap, Category.assoc]
  have e : G.classifiedPointMap ≫ classifyMap 2 (InjectiveReplacement.map (stringSpaceMap α)) =
      constantPointsMap α ≫ H.classifiedPointMap :=
    discreteLift_classifyMap _ _ _ _ h
  exact (Category.assoc _ _ _).trans ((congrArg (G.classifiedPointMap ≫ ·)
    (InjectiveReplacement.unit_map _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ InjectiveReplacement.unit H.gridSpace) e).trans (Category.assoc _ _ _))))

/-- A commutative square of maps of diagrams of spaces, on simplices. -/
theorem app_app_eq_of_comp_eq {J : Type*} [Category J] {A B C D : J ⥤ SSet.{w}} {f : A ⟶ B}
    {g : B ⟶ D} {f' : A ⟶ C} {g' : C ⟶ D} (h : f ≫ g = f' ≫ g') (j : J) (d : SimplexCategoryᵒᵖ)
    (x : (A.obj j).obj d) :
    (g.app j).app d ((f.app j).app d x) = (g'.app j).app d ((f'.app j).app d x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h j) d) x

/-- The point of a constant vertex goes to the point of the image of the vertex. -/
theorem replacedGridsMap_constantPointMap {γ : Canon.SegalGamma} {k : MultiSimplex 4}
    (x : (constantPart (vertexDiagram G.stringSpace) {2}).obj (γ, op k))
    (y : (constantPart (vertexDiagram H.stringSpace) {2}).obj (γ, op k))
    (h : ((stringSpaceMap α).app (γ, op k)).app (op ⦋0⦌) x.1 = y.1) :
    ((replacedGridsMap α).app (γ, op k)).app (op ⦋0⦌)
        ((G.constantPointMap.app (γ, op k)).app (op ⦋0⦌) x) =
      (H.constantPointMap.app (γ, op k)).app (op ⦋0⦌) y := by
  obtain rfl : (constantPartMap (Functor.whiskerRight (stringSpaceMap α) _) {2}).app (γ, op k) x =
      y := Subtype.ext h
  exact app_app_eq_of_comp_eq (constantPointMap_replacedGridsMap α) (γ, op k) (op ⦋0⦌) x

end BraidedDualizability.BrTensModel.GridDiagram
