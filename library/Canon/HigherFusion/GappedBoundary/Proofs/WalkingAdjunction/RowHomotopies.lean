import Canon.HigherFusion.Condensation.Proofs.Presheaves.Enrichment
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.AdjunctionOver
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.StrictTriangles
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power

/-!
# Homotopies over the base from simplices of morphisms

For a family over a base with two indices, a simplex of dimension `a` of morphisms is a map over
the base out of the product with the simplex `Δ[a]` in the second index.  So edges and triangles
presenting an adjunction of the enriched category give an adjunction over the base.

## Main definitions

* `HigherFusion.rowHomotopy`: the homotopy of a simplex of morphisms.
* `HigherFusion.rowEvaluation`: the value of simplices of morphisms at a point of a column.
* `HigherFusion.StrictAdjunction.toAdjunctionOver`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift toUnit)

namespace HigherFusion

open Canon HigherCat HigherFusion.Condensation

variable {B : MultiSimplicialSpace.{0} 2} {ι : Type} {P : ι → Over B}

/-- A member of a family, at an object of its enriched category. -/
abbrev memberOf (x : FamilyOver P) : Over B :=
  P x

/-- The shape of the simplices of morphisms of a dimension, at degree zero. -/
abbrev rowShape (a : SimplexCategory) : MultiSimplicialSpace.{0} 2 :=
  (levelShape.{0} 1).obj (constIndex.obj a, ⦋0⦌)

/-- A map of simplices, on the shapes. -/
abbrev rowShapeMap {a a' : SimplexCategory} (θ : a ⟶ a') : rowShape a ⟶ rowShape a' :=
  (levelShape.{0} 1).map (X := (constIndex.obj a, ⦋0⦌)) (Y := (constIndex.obj a', ⦋0⦌))
    (constIndex.map θ, 𝟙 _)

/-- A simplex in the second index, as a point of the shape. -/
def cylinderIndex {a : SimplexCategory} {K : MultiSimplex 2}
    (s : ((innerIndex 1).obj K) 0 ⟶ a) : K ⟶ (zeroFirst 1).obj (constIndex.obj a) :=
  Fin.cases (SimplexCategory.const (K 0) ⦋0⦌ 0) fun j =>
    eqToHom (congrArg (fun i : Fin 1 => K i.succ) (Subsingleton.elim j 0)) ≫ s

theorem degreeZero_ext {m : SimplexCategoryᵒᵖ} (u v : (Δ[0] : SSet.{0}).obj m) : u = v :=
  SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The simplex in the second index, in the shape. -/
def cylinderShape (a : SimplexCategory) :
    innerCylinder (SSet.stdSimplex.obj a) ⟶ rowShape a where
  app c :=
    { app := fun m => ↾fun s => (⟨(cylinderIndex (SSet.stdSimplex.objEquiv s)).op⟩,
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0))
      naturality := fun m m' ψ => by
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        exact Prod.ext rfl (degreeZero_ext _ _) }
  naturality c c' φ := by
    refine SSet.hom_ext fun m => ?_
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    refine Prod.ext (ULift.ext _ _ (Quiver.Hom.unop_inj ?_)) rfl
    refine funext fun j => ?_
    induction j using Fin.cases with
    | zero => exact SimplexCategory.isTerminalZero.hom_ext _ _
    | succ j =>
      obtain rfl := Subsingleton.elim j 0
      rfl

theorem cylinderShape_naturality {a a' : SimplexCategory} (θ : a ⟶ a') :
    cylinderShape a ≫ rowShapeMap θ =
      innerCylinderMap (SSet.stdSimplex.map θ) ≫ cylinderShape a' := by
  refine NatTrans.ext (funext fun c => ?_)
  refine SSet.hom_ext fun m => ?_
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  refine Prod.ext (ULift.ext _ _ (Quiver.Hom.unop_inj ?_)) (degreeZero_ext _ _)
  refine funext fun j => ?_
  induction j using Fin.cases with
  | zero => exact SimplexCategory.isTerminalZero.hom_ext _ _
  | succ j =>
    obtain rfl := Subsingleton.elim j 0
    rfl

/-- The point of the shape of dimension zero. -/
def shapeVertex : 𝟙_ (MultiSimplicialSpace.{0} 2) ⟶ rowShape ⦋0⦌ :=
  innerPoint (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ cylinderShape ⦋0⦌

/-- The shape of dimension zero is the point. -/
theorem rowShape_zero_hom_ext {T : MultiSimplicialSpace.{0} 2} (f g : T ⟶ rowShape ⦋0⦌) :
    f = g := by
  refine NatTrans.ext (funext fun c => ?_)
  refine SSet.hom_ext fun m => ?_
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  refine Prod.ext (ULift.ext _ _ (Quiver.Hom.unop_inj ?_)) (degreeZero_ext _ _)
  refine funext fun j => ?_
  induction j using Fin.cases with
  | zero => exact SimplexCategory.isTerminalZero.hom_ext _ _
  | succ j => exact SimplexCategory.isTerminalZero.hom_ext _ _

theorem innerPoint_map {K L : SSet.{0}} (x : K _⦋0⦌) (g : K ⟶ L) :
    innerPoint x ≫ innerCylinderMap g = innerPoint (g.app _ x) :=
  NatTrans.ext (funext fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    NatTrans.naturality_apply g _ _)

theorem innerSection_map (X : MultiSimplicialSpace.{0} 2) {K L : SSet.{0}} (x : K _⦋0⦌)
    (g : K ⟶ L) : innerSection X x ≫ X ◁ innerCylinderMap g = innerSection X (g.app _ x) := by
  rw [innerSection, CartesianMonoidalCategory.lift_whiskerLeft, Category.assoc, innerPoint_map,
    innerSection]

section Rows

variable {x y z : FamilyOver P}

/-- A simplex of morphisms, as a map out of the product with its shape. -/
def rowUnderlying {a : SimplexCategory} (f : ((homRow x y).obj (op a)) _⦋0⦌) :
    (memberOf x).left ⊗ rowShape a ⟶ (memberOf y).left :=
  f.1

theorem rowUnderlying_w {a : SimplexCategory} (f : ((homRow x y).obj (op a)) _⦋0⦌) :
    rowUnderlying f ≫ (memberOf y).hom = fst _ _ ≫ (memberOf x).hom :=
  f.2

theorem rowUnderlying_map {a a' : SimplexCategory} (θ : a ⟶ a')
    (f : ((homRow x y).obj (op a')) _⦋0⦌) :
    rowUnderlying (((homRow x y).map θ.op).app _ f) =
      (memberOf x).left ◁ rowShapeMap θ ≫ rowUnderlying f :=
  rfl

theorem rowUnderlying_rowCompAt {a : SimplexCategory} (f : ((homRow x y).obj (op a)) _⦋0⦌)
    (g : ((homRow y z).obj (op a)) _⦋0⦌) :
    rowUnderlying (rowCompAt a (op ⦋0⦌) f g) =
      lift (rowUnderlying f) (snd _ _) ≫ rowUnderlying g :=
  rfl

/-- The homotopy of a simplex of morphisms. -/
def rowHomotopy {a : SimplexCategory} (f : ((homRow x y).obj (op a)) _⦋0⦌) :
    (memberOf x).left ⊗ innerCylinder (SSet.stdSimplex.obj a) ⟶ (memberOf y).left :=
  (memberOf x).left ◁ cylinderShape a ≫ rowUnderlying f

theorem rowHomotopy_w {a : SimplexCategory} (f : ((homRow x y).obj (op a)) _⦋0⦌) :
    rowHomotopy f ≫ (memberOf y).hom = fst _ _ ≫ (memberOf x).hom := by
  rw [rowHomotopy, Category.assoc, rowUnderlying_w, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

theorem rowHomotopy_map {a a' : SimplexCategory} (θ : a ⟶ a')
    (f : ((homRow x y).obj (op a')) _⦋0⦌) :
    rowHomotopy (((homRow x y).map θ.op).app _ f) =
      (memberOf x).left ◁ innerCylinderMap (SSet.stdSimplex.map θ) ≫ rowHomotopy f := by
  rw [rowHomotopy, rowHomotopy, rowUnderlying_map, ← whiskerLeft_comp_assoc,
    cylinderShape_naturality, whiskerLeft_comp_assoc]

/-- A morphism as a map over the base. -/
def rowMap (g : ((homRow x y) _⦋0⦌) _⦋0⦌) : memberOf x ⟶ memberOf y :=
  Over.homMk (lift (𝟙 _) (toUnit _ ≫ shapeVertex) ≫ rowUnderlying g) (by
    rw [Category.assoc, rowUnderlying_w, CartesianMonoidalCategory.lift_fst_assoc,
      Category.id_comp])

theorem fst_rowMap (g : ((homRow x y) _⦋0⦌) _⦋0⦌) :
    fst (memberOf x).left (rowShape ⦋0⦌) ≫ (rowMap g).left = rowUnderlying g := by
  change fst _ _ ≫ lift (𝟙 _) (toUnit _ ≫ shapeVertex) ≫ rowUnderlying g = _
  rw [← Category.assoc]
  refine (congrArg (· ≫ rowUnderlying g) ?_).trans (Category.id_comp _)
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (rowShape_zero_hom_ext _ _)

theorem rowHomotopy_rowConst (a : SimplexCategory) (g : ((homRow x y) _⦋0⦌) _⦋0⦌) :
    rowHomotopy (rowConst a g) = fst _ _ ≫ (rowMap g).left := by
  rw [rowConst, rowHomotopy_map, rowHomotopy, ← fst_rowMap g,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc]

theorem innerSection_rowHomotopy (g : ((homRow x y) _⦋0⦌) _⦋0⦌)
    (v : (SSet.stdSimplex.obj.{0} ⦋0⦌) _⦋0⦌) :
    innerSection (memberOf x).left v ≫ rowHomotopy g = (rowMap g).left := by
  rw [rowHomotopy, ← fst_rowMap g, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
    innerSection, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

theorem innerSection_rowHomotopy_edge (e : ((homRow x y) _⦋1⦌) _⦋0⦌) (i : Fin 2) :
    innerSection (memberOf x).left
        ((SSet.stdSimplex.{0}.δ i).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ rowHomotopy e =
      (rowMap (((homRow x y).δ i).app _ e)).left := by
  rw [← innerSection_rowHomotopy _ (SSet.stdSimplex.obj₀Equiv.symm 0), SimplicialObject.δ_def,
    rowHomotopy_map, ← Category.assoc, innerSection_map]
  rfl

theorem rowHomotopy_rowCompAt {a : SimplexCategory} (f : ((homRow x y).obj (op a)) _⦋0⦌)
    (g : ((homRow y z).obj (op a)) _⦋0⦌) :
    rowHomotopy (rowCompAt a (op ⦋0⦌) f g) =
      lift (rowHomotopy f) (snd _ _) ≫ rowHomotopy g := by
  rw [rowHomotopy, rowHomotopy, rowHomotopy, rowUnderlying_rowCompAt, ← Category.assoc,
    ← Category.assoc _ _ (rowUnderlying g)]
  refine congrArg (· ≫ rowUnderlying g) ?_
  ext1 <;> simp

theorem rowHomotopy_comp_rowConst {a : SimplexCategory} (f : ((homRow x y).obj (op a)) _⦋0⦌)
    (g : ((homRow y z) _⦋0⦌) _⦋0⦌) :
    rowHomotopy (rowCompAt a (op ⦋0⦌) f (rowConst a g)) = rowHomotopy f ≫ (rowMap g).left := by
  rw [rowHomotopy_rowCompAt, rowHomotopy_rowConst, CartesianMonoidalCategory.lift_fst_assoc]

theorem rowHomotopy_rowConst_comp {a : SimplexCategory} (g : ((homRow x y) _⦋0⦌) _⦋0⦌)
    (f : ((homRow y z).obj (op a)) _⦋0⦌) :
    rowHomotopy (rowCompAt a (op ⦋0⦌) (rowConst a g) f) =
      (rowMap g).left ▷ _ ≫ rowHomotopy f := by
  rw [rowHomotopy_rowCompAt, rowHomotopy_rowConst]
  refine congrArg (· ≫ rowHomotopy f) ?_
  ext1 <;> simp

theorem rowMap_rowCompAt (f : ((homRow x y) _⦋0⦌) _⦋0⦌) (g : ((homRow y z) _⦋0⦌) _⦋0⦌) :
    rowMap (rowCompAt ⦋0⦌ (op ⦋0⦌) f g) = rowMap f ≫ rowMap g := by
  refine Over.OverMorphism.ext ?_
  change lift (𝟙 _) (toUnit _ ≫ shapeVertex) ≫ rowUnderlying _ = _
  rw [rowUnderlying_rowCompAt, ← fst_rowMap f, ← fst_rowMap g,
    CartesianMonoidalCategory.lift_fst_assoc, Category.assoc,
    CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  rfl

theorem rowMap_rowId (x : FamilyOver P) :
    rowMap (((rowId x).app (op ⦋0⦌)).app (op ⦋0⦌) PUnit.unit) = 𝟙 (memberOf x) :=
  Over.OverMorphism.ext (CartesianMonoidalCategory.lift_fst _ _)

/-- The index of a column, in the shape. -/
def columnShape (c b : SimplexCategory) :
    (columnIndex c).obj b ⟶ (zeroFirst 1).obj (constIndex.obj b) :=
  cylinderIndex (𝟙 b)

theorem columnShape_naturality (c : SimplexCategory) {b b' : SimplexCategory} (θ : b ⟶ b') :
    (columnIndex c).map θ ≫ columnShape c b' =
      columnShape c b ≫ (zeroFirst 1).map (constIndex.map θ) := by
  refine funext fun j => ?_
  induction j using Fin.cases with
  | zero => exact SimplexCategory.isTerminalZero.hom_ext _ _
  | succ j =>
    obtain rfl := Subsingleton.elim j 0
    exact (congrArg (θ ≫ ·) (Category.id_comp _)).trans
      ((Category.comp_id θ).trans ((congrArg (· ≫ θ) (Category.id_comp _)).trans
        (Category.id_comp θ)).symm)

/-- The value of the simplices of morphisms at a point of a column. -/
def rowEvaluation (c : SimplexCategory) (p : ((innerColumn (memberOf x).left c) _⦋0⦌) _⦋0⦌) :
    homRow x y ⟶ innerColumn (memberOf y).left c where
  app k :=
    { app := fun l => ↾fun f => (f.1.app (op ((columnIndex c).obj k.unop))).app l
        (((innerColumn (memberOf x).left c).map (SimplexCategory.const k.unop ⦋0⦌ 0).op).app l
          (((innerColumn (memberOf x).left c) _⦋0⦌).map (SimplexCategory.const l.unop ⦋0⦌ 0).op p),
          (⟨(columnShape c k.unop).op⟩, SSet.stdSimplex.objEquiv.symm (𝟙 _)))
      naturality := fun l l' ψ => ConcreteCategory.hom_ext _ _ fun f => by
        refine Eq.trans ?_ (NatTrans.naturality_apply (f.1.app _) ψ _)
        refine congrArg ((f.1.app _).app l') (Prod.ext ?_ (Prod.ext (ULift.ext _ _
          (Quiver.Hom.unop_inj ((congrArg (_ ≫ ·) ((zeroFirst 1).map_id _)).trans
            (Category.comp_id _)))) ?_))
        · refine Eq.trans ?_ (NatTrans.naturality_apply ((innerColumn (memberOf x).left c).map
            (SimplexCategory.const k.unop ⦋0⦌ 0).op) ψ _)
          refine congrArg (((innerColumn (memberOf x).left c).map _).app l') ?_
          exact (congrArg (fun u => ((innerColumn (memberOf x).left c) _⦋0⦌).map u p)
            (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))).trans
              (Functor.map_comp_apply ((innerColumn (memberOf x).left c) _⦋0⦌)
                (SimplexCategory.const l.unop ⦋0⦌ 0).op ψ p)
        · exact SSet.stdSimplex.objEquiv.injective
            ((Category.id_comp ψ.unop).trans (Category.comp_id ψ.unop).symm) }
  naturality k k' φ := by
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun f => ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (NatTrans.congr_app (f.1.naturality ((columnIndex c).map φ.unop).op) l) _)
    refine congrArg ((f.1.app _).app l) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app ((innerColumn (memberOf x).left c).map_comp
          (SimplexCategory.const k.unop ⦋0⦌ 0).op φ) l) _).symm.trans
        (congrArg (fun u => (((innerColumn (memberOf x).left c).map u).app l) _)
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))) |>.symm
    · exact ULift.ext _ _ (Quiver.Hom.unop_inj (columnShape_naturality c φ.unop).symm)
    · exact SSet.stdSimplex.objEquiv.injective (Category.comp_id (𝟙 l.unop))

theorem innerEdge_rowHomotopy (e : ((homRow x y) _⦋1⦌) _⦋0⦌) (c : SimplexCategory)
    (p : ((innerColumn (memberOf x).left c) _⦋0⦌) _⦋0⦌) :
    innerEdge (rowHomotopy e) c p = ((rowEvaluation c p).app (op ⦋1⦌)).app (op ⦋0⦌) e := by
  refine congrArg ((e.1.app _).app (op ⦋0⦌)) (Prod.ext ?_ (Prod.ext rfl (degreeZero_ext _ _)))
  rw [SimplicialObject.σ_def]
  exact congrArg₂ (fun u v => ((innerColumn (memberOf x).left c).map u).app (op ⦋0⦌) v)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
    ((ConcreteCategory.congr_hom (((innerColumn (memberOf x).left c) _⦋0⦌).map_id _) p).symm.trans
      (congrArg (fun u => ((innerColumn (memberOf x).left c) _⦋0⦌).map u p)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))))

/-- An invertible edge of morphisms is an invertible homotopy. -/
theorem isInvertibleHomotopy_rowHomotopy {e : ((homRow x y) _⦋1⦌) _⦋0⦌}
    (h : Canon.SimplicialSpace.IsInvertibleEdge (homRow x y) e) :
    IsInvertibleHomotopy (rowHomotopy e) :=
  fun c p => innerEdge_rowHomotopy e c p ▸ h.map (rowEvaluation c p)

theorem edgeSource_eq_δ (e : ((homRow x y) _⦋1⦌) _⦋0⦌) :
    edgeSource (homRow x y) e = ((homRow x y).δ 1).app _ e :=
  congrArg (fun θ => ((homRow x y).map (Quiver.Hom.op θ)).app (op ⦋0⦌) e)
    (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by decide)

theorem edgeTarget_eq_δ (e : ((homRow x y) _⦋1⦌) _⦋0⦌) :
    edgeTarget (homRow x y) e = ((homRow x y).δ 0).app _ e :=
  congrArg (fun θ => ((homRow x y).map (Quiver.Hom.op θ)).app (op ⦋0⦌) e)
    (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 by decide)

/-- An edge of morphisms as a transformation. -/
def rowTrans (e : ((homRow x y) _⦋1⦌) _⦋0⦌) {F G : memberOf x ⟶ memberOf y}
    (hs : rowMap (edgeSource (homRow x y) e) = F) (ht : rowMap (edgeTarget (homRow x y) e) = G) :
    TransOver F G where
  app := rowHomotopy e
  app_w := rowHomotopy_w e
  app_src := by
    refine (congrArg (fun v => innerSection (memberOf x).left v ≫ rowHomotopy e) ?_).trans
      ((innerSection_rowHomotopy_edge e 1).trans (congrArg Over.Hom.left
        ((congrArg rowMap (edgeSource_eq_δ e).symm).trans hs)))
    decide
  app_tgt := by
    refine (congrArg (fun v => innerSection (memberOf x).left v ≫ rowHomotopy e) ?_).trans
      ((innerSection_rowHomotopy_edge e 0).trans (congrArg Over.Hom.left
        ((congrArg rowMap (edgeTarget_eq_δ e).symm).trans ht)))
    decide

end Rows

/-- **An adjunction of the enriched category with exact sides is an adjunction over the base.** -/
def StrictAdjunction.toAdjunctionOver {a b : FamilyOver P} {l : ((homRow a b) _⦋0⦌) _⦋0⦌}
    {r : ((homRow b a) _⦋0⦌) _⦋0⦌} (S : StrictAdjunction l r) :
    AdjunctionOver (memberOf a) (memberOf b) where
  left := rowMap l
  right := rowMap r
  unit := rowTrans S.unit ((congrArg rowMap S.unit_src).trans (rowMap_rowId a))
    ((congrArg rowMap S.unit_tgt).trans (rowMap_rowCompAt l r))
  counit := rowTrans S.counit ((congrArg rowMap S.counit_src).trans (rowMap_rowCompAt r l))
    ((congrArg rowMap S.counit_tgt).trans (rowMap_rowId b))
  triangle₁ := rowHomotopy S.triangle₁
  triangle₁_w := rowHomotopy_w _
  triangle₁_first := (rowHomotopy_map _ _).symm.trans
    ((congrArg rowHomotopy S.triangle₁_first).trans (rowHomotopy_comp_rowConst S.unit l))
  triangle₁_second := (rowHomotopy_map _ _).symm.trans
    ((congrArg rowHomotopy S.triangle₁_second).trans (rowHomotopy_rowConst_comp l S.counit))
  triangle₁_isInvertible := (rowHomotopy_map _ _) ▸
    isInvertibleHomotopy_rowHomotopy S.triangle₁_isInvertible
  triangle₂ := rowHomotopy S.triangle₂
  triangle₂_w := rowHomotopy_w _
  triangle₂_first := (rowHomotopy_map _ _).symm.trans
    ((congrArg rowHomotopy S.triangle₂_first).trans (rowHomotopy_rowConst_comp r S.unit))
  triangle₂_second := (rowHomotopy_map _ _).symm.trans
    ((congrArg rowHomotopy S.triangle₂_second).trans (rowHomotopy_comp_rowConst S.counit r))
  triangle₂_isInvertible := (rowHomotopy_map _ _) ▸
    isInvertibleHomotopy_rowHomotopy S.triangle₂_isInvertible

end HigherFusion
