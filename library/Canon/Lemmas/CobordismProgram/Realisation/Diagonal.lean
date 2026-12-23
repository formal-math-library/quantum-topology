import Canon.CobordismProgram.Realisation
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Diagonals of diagrams of simplicial sets

For a functor `δ : Δ ⥤ M` a presheaf of simplicial sets on `M` has a diagonal, whose `q`-simplices
are the `q`-simplices of its value at `δ q`.  The diagonal has a right adjoint: it sends `W` to
`k ↦ W ^ (M(δ -, k))`.  For `M` the category of multi-indices and the diagonal `δ` the diagonal is
the realisation of n-uple simplicial spaces.

## Main definitions

* `CobordismProgram.diagonalAlong δ`: the diagonals; `CobordismProgram.realisation n` is a case.
* `CobordismProgram.diagonalAlongOver δ E`: the diagonal in the second of two variables.
* `CobordismProgram.sing δ W`, `CobordismProgram.singOver δ H`: the right adjoints.
* `CobordismProgram.diagonalEquiv`, `CobordismProgram.diagonalOverEquiv`: the adjunctions.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open HigherCat (NUpleSimplicialSpace)

namespace CobordismProgram

variable {M : Type} [SmallCategory M] (δ : SimplexCategory ⥤ M)

/-- The diagonal along `δ` of a presheaf of simplicial sets: its `q`-simplices are the
`q`-simplices of the value at `δ q`. -/
def diagonalAlong : (Mᵒᵖ ⥤ SSet.{0}) ⥤ SSet.{0} where
  obj X :=
    { obj := fun q => (X.obj (δ.op.obj q)).obj q
      map := fun {q q'} f => (X.obj (δ.op.obj q)).map f ≫ (X.map (δ.op.map f)).app q'
      map_id := fun q => by simp
      map_comp := fun {q q' q''} f g => by
        simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
        rw [NatTrans.naturality_assoc] }
  map φ :=
    { app := fun q => (φ.app (δ.op.obj q)).app q
      naturality := fun q q' f => by
        dsimp only
        rw [Category.assoc, ← NatTrans.comp_app, φ.naturality, NatTrans.comp_app,
          NatTrans.naturality_assoc] }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (E : Type) [SmallCategory E]

/-- The diagonal along `δ` in the second variable of a diagram of two variables. -/
def diagonalAlongOver : (E × Mᵒᵖ ⥤ SSet.{0}) ⥤ (E ⥤ SSet.{0}) :=
  Functor.curry ⋙ (Functor.whiskeringRight E _ _).obj (diagonalAlong δ)

/-- The simplicial set of maps from the image of `δ` to an object `k`. -/
def shape : M ⥤ SSet.{0} :=
  uliftYoneda.{0} ⋙ (Functor.whiskeringLeft _ _ _).obj δ.op

/-- A simplex of `shape δ`, as an arrow. -/
abbrev shapeEquiv {k : M} {q : SimplexCategoryᵒᵖ} :
    ((shape δ).obj k).obj q ≃ (δ.obj q.unop ⟶ k) :=
  Equiv.ulift

variable {E}

/-- The right adjoint of the diagonal: `k ↦ W ^ (M(δ -, k))`. -/
noncomputable def sing (W : SSet.{0}) : Mᵒᵖ ⥤ SSet.{0} :=
  (shape δ).op ⋙ MonoidalClosed.internalHom.flip.obj W

/-- The right adjoint in two variables. -/
noncomputable def singOver (H : E ⥤ SSet.{0}) : E × Mᵒᵖ ⥤ SSet.{0} :=
  CategoryTheory.Prod.swap _ _ ⋙
    Functor.uncurry.obj ((shape δ).op ⋙ MonoidalClosed.internalHom ⋙
      (Functor.whiskeringLeft _ _ _).obj H)

variable {δ}

/-- The maps of a map into `sing δ W`, as maps out of products with shapes, are dinatural. -/
theorem uncurry_app_map {X : Mᵒᵖ ⥤ SSet.{0}} {W : SSet.{0}} (u : X ⟶ sing δ W) {k k' : Mᵒᵖ}
    (f : k ⟶ k') :
    (shape δ).obj k'.unop ◁ X.map f ≫ uncurry (u.app k') =
      (shape δ).map f.unop ▷ X.obj k ≫ uncurry (u.app k) := by
  exact ((uncurry_natural_left (X.map f) (u.app k')).symm.trans
    (congrArg uncurry (u.naturality f))).trans (uncurry_pre_app W (u.app k) ((shape δ).map f.unop))

/-- A map into `sing δ W` gives a map out of the diagonal. -/
noncomputable def ofSing {X : Mᵒᵖ ⥤ SSet.{0}} {W : SSet.{0}} (u : X ⟶ sing δ W) :
    (diagonalAlong δ).obj X ⟶ W where
  app q := ↾fun x => (uncurry (u.app (op (δ.obj q.unop)))).app q
    ((⟨𝟙 _⟩, x) : ((shape δ).obj (δ.obj q.unop) ⊗ X.obj (op (δ.obj q.unop))).obj q)
  naturality q q' g := by
    ext x
    have h := congrArg (fun φ => φ.app q'
      ((⟨𝟙 _⟩, (X.obj (op (δ.obj q.unop))).map g x) :
        ((shape δ).obj (δ.obj q'.unop) ⊗ X.obj (op (δ.obj q.unop))).obj q'))
      (uncurry_app_map u (δ.map g.unop).op)
    refine Eq.trans (Eq.trans ?_ h) ?_
    · rfl
    · refine Eq.trans ?_ (NatTrans.naturality_apply (uncurry (u.app (op (δ.obj q.unop)))) g
        ((⟨𝟙 _⟩, x) : ((shape δ).obj (δ.obj q.unop) ⊗ X.obj (op (δ.obj q.unop))).obj q))
      refine congrArg ((uncurry (u.app (op (δ.obj q.unop)))).app q') (Prod.ext ?_ rfl)
      exact Equiv.ulift.injective ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- A map out of the diagonal, evaluated on a product with a shape. -/
def toSingAt {X : Mᵒᵖ ⥤ SSet.{0}} {W : SSet.{0}} (v : (diagonalAlong δ).obj X ⟶ W) (k : Mᵒᵖ) :
    (shape δ).obj k.unop ⊗ X.obj k ⟶ W where
  app q := ↾fun sx => v.app q ((X.map (shapeEquiv δ sx.1).op).app q sx.2)
  naturality q q' g := by
    ext ⟨s, x⟩
    refine Eq.trans ?_ (NatTrans.naturality_apply v g ((X.map (shapeEquiv δ s).op).app q x))
    refine congrArg (v.app q') ?_
    change (X.map (δ.map g.unop ≫ shapeEquiv δ s).op).app q' ((X.obj k).map g x) =
      (X.map (δ.map g.unop).op).app q' ((X.obj _).map g ((X.map (shapeEquiv δ s).op).app q x))
    rw [op_comp, X.map_comp]
    exact congrArg ((X.map (δ.map g.unop).op).app q')
      (NatTrans.naturality_apply (X.map (shapeEquiv δ s).op) g x)

/-- A map out of the diagonal gives a map into `sing δ W`. -/
noncomputable def toSing {X : Mᵒᵖ ⥤ SSet.{0}} {W : SSet.{0}}
    (v : (diagonalAlong δ).obj X ⟶ W) : X ⟶ sing δ W where
  app k := curry (toSingAt v k)
  naturality k k' f := by
    refine uncurry_injective ?_
    refine (uncurry_natural_left (X.map f) (curry (toSingAt v k'))).trans ?_
    refine Eq.trans ?_ (uncurry_pre_app W (curry (toSingAt v k)) ((shape δ).map f.unop)).symm
    rw [uncurry_curry, uncurry_curry]
    ext q ⟨s, x⟩
    refine congrArg (v.app q) ?_
    exact (congrArg (fun φ => φ.app q x) (X.map_comp f (shapeEquiv δ s).op)).symm

/-- The diagonal is left adjoint to `sing δ`. -/
noncomputable def diagonalEquiv (X : Mᵒᵖ ⥤ SSet.{0}) (W : SSet.{0}) :
    (X ⟶ sing δ W) ≃ ((diagonalAlong δ).obj X ⟶ W) where
  toFun := ofSing
  invFun := toSing
  left_inv u := by
    refine NatTrans.ext (funext fun k => uncurry_injective ?_)
    refine (uncurry_curry _).trans ?_
    ext q ⟨s, x⟩
    refine (congrArg (fun φ => φ.app q
      ((⟨𝟙 _⟩, x) : ((shape δ).obj (δ.obj q.unop) ⊗ X.obj k).obj q))
      (uncurry_app_map u (shapeEquiv δ s).op)).trans ?_
    exact congrArg (fun t => (uncurry (u.app k)).app q (t, x))
      (Equiv.ulift.injective (Category.id_comp _))
  right_inv v := by
    ext q x
    refine (congrArg (fun φ => φ.app q
      ((⟨𝟙 _⟩, x) : ((shape δ).obj (δ.obj q.unop) ⊗ X.obj (op (δ.obj q.unop))).obj q))
      (uncurry_curry (toSingAt v (op (δ.obj q.unop))))).trans ?_
    exact congrArg (v.app q) (congrArg (fun φ => φ.app q x) (X.map_id (op (δ.obj q.unop))))

/-- The adjunction is natural in the source. -/
theorem diagonalEquiv_comp {X X' : Mᵒᵖ ⥤ SSet.{0}} {W : SSet.{0}} (α : X' ⟶ X)
    (u : X ⟶ sing δ W) :
    diagonalEquiv X' W (α ≫ u) = (diagonalAlong δ).map α ≫ diagonalEquiv X W u := by
  ext q x
  refine (congrArg (fun φ => φ.app q
    ((⟨𝟙 _⟩, x) : ((shape δ).obj (δ.obj q.unop) ⊗ X'.obj (op (δ.obj q.unop))).obj q))
    (uncurry_natural_left (α.app _) (u.app _))).trans ?_
  refine congrArg (fun y => (uncurry (u.app (op (δ.obj q.unop)))).app q (⟨𝟙 _⟩, y)) ?_
  change (α.app _).app q x = (α.app (op (δ.obj q.unop))).app q _
  rfl

/-- The adjunction is natural in the target. -/
theorem diagonalEquiv_comp_map {X : Mᵒᵖ ⥤ SSet.{0}} {W W' : SSet.{0}} (u : X ⟶ sing δ W)
    (p : W ⟶ W') :
    diagonalEquiv X W' (u ≫ Functor.whiskerLeft (shape δ).op
        (MonoidalClosed.internalHom.flip.map p)) = diagonalEquiv X W u ≫ p := by
  ext q x
  exact congrArg (fun φ => φ.app q
    ((⟨𝟙 _⟩, x) : ((shape δ).obj (δ.obj q.unop) ⊗ X.obj (op (δ.obj q.unop))).obj q))
    (uncurry_natural_right (u.app _) p)

/-- The map of a right adjoint in two variables in the second variable. -/
theorem singOver_map_sectR (H : E ⥤ SSet.{0}) (e : E) {k k' : Mᵒᵖ} (f : k ⟶ k') :
    (singOver δ H).map ((Prod.sectR e Mᵒᵖ).map f) = (sing δ (H.obj e)).map f := by
  change (MonoidalClosed.internalHom.map ((shape δ).map f.unop).op).app (H.obj e) ≫
    (ihom ((shape δ).obj k'.unop)).map (H.map (𝟙 e)) = _
  rw [H.map_id, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- A map into `singOver δ H` at an object of the first variable. -/
def sliceToSing {F : E × Mᵒᵖ ⥤ SSet.{0}} {H : E ⥤ SSet.{0}} (u : F ⟶ singOver δ H) (e : E) :
    (Functor.curry.obj F).obj e ⟶ sing δ (H.obj e) where
  app k := u.app (e, k)
  naturality _ _ f :=
    (u.naturality ((Prod.sectR e Mᵒᵖ).map f)).trans (congrArg _ (singOver_map_sectR H e f))

/-- The diagonal in two variables is left adjoint to `singOver δ`. -/
noncomputable def diagonalOverEquiv (F : E × Mᵒᵖ ⥤ SSet.{0}) (H : E ⥤ SSet.{0}) :
    (F ⟶ singOver δ H) ≃ ((diagonalAlongOver δ E).obj F ⟶ H) where
  toFun u :=
    { app := fun e => diagonalEquiv _ _ (sliceToSing u e)
      naturality := fun e e' g => by
        refine ((diagonalEquiv_comp ((Functor.curry.obj F).map g) (sliceToSing u e')).symm.trans
          ?_).trans (diagonalEquiv_comp_map (sliceToSing u e) (H.map g))
        refine congrArg _ (NatTrans.ext (funext fun k => ?_))
        refine (u.naturality (X := (e, k)) (Y := (e', k)) ((Prod.sectL E k).map g)).trans ?_
        refine congrArg (fun φ => u.app (e, k) ≫ φ) ?_
        change (MonoidalClosed.internalHom.map ((shape δ).map (𝟙 k.unop)).op).app (H.obj e) ≫
          (ihom ((shape δ).obj k.unop)).map (H.map g) = _
        rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
        exact Category.id_comp _ }
  invFun v :=
    { app := fun ek => ((diagonalEquiv _ _).symm (v.app ek.1)).app ek.2
      naturality := fun ek ek' fg => by
        obtain ⟨e, k⟩ := ek
        obtain ⟨e', k'⟩ := ek'
        obtain ⟨g, f⟩ := fg
        refine uncurry_injective ((uncurry_natural_left _ _).trans ?_)
        refine Eq.trans ?_ ((uncurry_natural_right
          (((diagonalEquiv _ _).symm (v.app e)).app k ≫
            (MonoidalClosed.pre ((shape δ).map f.unop)).app (H.obj e)) (H.map g)).symm.trans
          (congrArg uncurry (Category.assoc _ _ _)))
        refine Eq.trans ?_ (congrArg (· ≫ H.map g) (uncurry_pre_app (H.obj e)
          (((diagonalEquiv _ _).symm (v.app e)).app k) ((shape δ).map f.unop)).symm)
        refine Eq.trans (congrArg (_ ≫ ·) (uncurry_curry (toSingAt (v.app e') k'))) ?_
        refine Eq.trans ?_ (congrArg (fun t => (_ ≫ t) ≫ H.map g)
          (uncurry_curry (toSingAt (v.app e) k)).symm)
        ext q ⟨s, x⟩
        refine Eq.trans ?_ (congrArg (fun φ => φ.app q
          ((F.map ((𝟙 e, (f.unop.op ≫ (shapeEquiv δ s).op)) :
            (e, k) ⟶ (e, op (δ.obj q.unop)))).app q x)) (v.naturality g))
        refine congrArg ((v.app e').app q) ?_
        refine (congrArg (fun φ => φ.app q x) (F.map_comp ((g, f) : (e, k) ⟶ (e', k'))
          ((𝟙 e', (shapeEquiv δ s).op) : (e', k') ⟶ (e', op (δ.obj q.unop))))).symm.trans ?_
        refine Eq.trans ?_ (congrArg (fun φ => φ.app q x) (F.map_comp
          ((𝟙 e, f ≫ (shapeEquiv δ s).op) : (e, k) ⟶ (e, op (δ.obj q.unop)))
          ((g, 𝟙 _) : (e, op (δ.obj q.unop)) ⟶ (e', op (δ.obj q.unop)))))
        exact congrArg (fun a : (e, k) ⟶ (e', op (δ.obj q.unop)) => (F.map a).app q x)
          (Prod.ext ((Category.comp_id g).trans (Category.id_comp g).symm)
            (Category.comp_id _).symm) }
  left_inv u := NatTrans.ext (funext fun ek =>
    congrArg (fun φ => φ.app ek.2) ((diagonalEquiv _ _).symm_apply_apply (sliceToSing u ek.1)))
  right_inv v := by
    refine NatTrans.ext (funext fun e => ?_)
    refine Eq.trans (congrArg (diagonalEquiv _ _) ?_)
      ((diagonalEquiv _ _).apply_symm_apply (v.app e))
    rfl

/-- The adjunction in two variables is natural in the source. -/
theorem diagonalOverEquiv_comp {F F' : E × Mᵒᵖ ⥤ SSet.{0}} {H : E ⥤ SSet.{0}} (α : F' ⟶ F)
    (u : F ⟶ singOver δ H) :
    diagonalOverEquiv F' H (α ≫ u) = (diagonalAlongOver δ E).map α ≫ diagonalOverEquiv F H u :=
  NatTrans.ext (funext fun e =>
    diagonalEquiv_comp ((Functor.curry.map α).app e) (sliceToSing u e))

end CobordismProgram
