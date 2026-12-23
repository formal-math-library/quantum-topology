/-
The map from the classification diagram of a relative category to the classifying diagram of a
quasicategory.
-/
import Canon.AlgebraicTopology.SimplicialSpace.Rezk.Classification
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.HomologyTheories.Proofs.Currying.Invertible
import Canon.InfinityCat.ClassifyingDiagram

/-!
# The classification diagram of a relative category and the classifying diagram

A map from the nerve of a category `D` to a quasicategory `E` that inverts the arrows of a class
`W` gives a map from the classification diagram of `(D, W)` to the classifying diagram of `E`.
On the chains with constant transformations it is the map itself, and a map of simplicial spaces
into the classifying diagram of a quasicategory has an underlying map of simplicial sets on these
chains, its values on diagonal simplices.

## Main definitions

* `InfinityCat.evalChain W m`: evaluation of chains of `W`-transformations.
* `InfinityCat.classificationMap W g hg`: the map of simplicial spaces.
* `InfinityCat.rowZero A`, `InfinityCat.constantRow`, `InfinityCat.classifyingRow`: the simplices of
  a simplicial set as a discrete simplicial space, and its maps to the two diagrams.
* `InfinityCat.diagonalValue`: the diagonal value of a simplex of the classifying diagram.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

variable {D : Type u} [SmallCategory D] (W : MorphismProperty D) [W.IsMultiplicative]
  {E V : SSet.{u}}

/-- Evaluation of a chain of transformations of chains at the vertices of the simplex. -/
def evalChain (m : SimplexCategoryᵒᵖ) :
    SSet.stdSimplex.{u}.obj m.unop ⊗ W.nerveClassificationDiagram.obj m ⟶ nerve D where
  app l := ↾fun p ↦
    ((SimplexCategory.toCat.map (stdSimplex.objEquiv p.1)).toFunctor.prod'
      (p.2 ⋙ wideSubcategoryInclusion _)) ⋙ evaluationUncurried _ _
  naturality l l' θ := by
    ext p
    rfl

/-- Evaluation commutes with the maps of simplices. -/
theorem whiskerRight_evalChain {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') :
    SSet.stdSimplex.map θ.unop ▷ W.nerveClassificationDiagram.obj m ≫ evalChain W m =
      SSet.stdSimplex.obj m'.unop ◁ W.nerveClassificationDiagram.map θ ≫ evalChain W m' := by
  ext l p
  rfl

variable {W}

/-- A map from the nerve of `D` that inverts `W` sends the chains of `W`-transformations into the
core. -/
theorem range_curry_evalChain_le [Quasicategory V] {g : nerve D ⟶ V}
    (hg : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f →
      IsInvertibleEdge (Edge.mk' (g.app _ (ComposableArrows.mk₁ f))))
    (m : SimplexCategoryᵒᵖ) :
    Subcomplex.range (curry (evalChain W m ≫ g)) ≤
      core ((ihom (SSet.stdSimplex.{u}.obj m.unop)).obj V) := by
  rintro l _ ⟨τ, rfl⟩ e
  rw [isInvertibleEdge_iff_isEquivalenceEdge, isEquivalenceEdge_iff_evalVertex]
  intro k
  rw [← isInvertibleEdge_iff_isEquivalenceEdge, ← NatTrans.naturality_apply]
  obtain ⟨τ', hτ'⟩ : ∃ τ', (W.nerveClassificationDiagram.obj m).map e.op τ = τ' := ⟨_, rfl⟩
  erw [hτ']
  let i : Fin (m.unop.len + 1) := stdSimplex.obj₀Equiv k
  refine isInvertibleEdge_of_edge_eq ?_
    (hg ((τ'.map' 0 1).hom.app i) ((τ'.map' 0 1).property i))
  have hk : ((SSet.const (X := W.nerveClassificationDiagram.obj m) k).app (op ⦋1⦌) τ') =
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ m.unop i) := by
    apply stdSimplex.objEquiv.injective
    ext j : 3
    rfl
  refine Eq.symm ?_
  show ((curry (evalChain W m ≫ g)) ≫ Canon.evalVertex k V).app _ τ' = _
  rw [Canon.comp_evalVertex, uncurry_curry]
  show g.app _ ((evalChain W m).app _ ((SSet.const k).app (op ⦋1⦌) τ', τ')) = _
  rw [hk]
  refine congrArg (g.app _) (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (· ≫ (τ'.map' 0 1).hom.app i) ((τ'.obj 0).obj.map_id i)).trans
    (Category.id_comp _)

/-- Currying the evaluation of chains commutes with the maps of simplices. -/
theorem map_comp_curry_evalChain (g : nerve D ⟶ V) {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') :
    W.nerveClassificationDiagram.map θ ≫ curry (evalChain W m' ≫ g) =
      curry (evalChain W m ≫ g) ≫ (MonoidalClosed.pre (SSet.stdSimplex.map θ.unop)).app V := by
  refine uncurry_injective ?_
  rw [uncurry_natural_left, uncurry_curry, uncurry_pre_app, uncurry_curry,
    ← Category.assoc, ← Category.assoc, whiskerRight_evalChain W θ]

/-- The map of simplicial spaces given by a map from the nerve of `D` that inverts `W`. -/
def classificationMap [Quasicategory V] (g : nerve D ⟶ V)
    (hg : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f →
      IsInvertibleEdge (Edge.mk' (g.app _ (ComposableArrows.mk₁ f)))) :
    W.nerveClassificationDiagram ⟶ classifyingDiagram V where
  app m := Subcomplex.lift (curry (evalChain W m ≫ g)) (range_curry_evalChain_le hg m)
  naturality _ _ θ := (cancel_mono (core _).ι).1
    ((Category.assoc _ _ _).trans ((map_comp_curry_evalChain g θ).trans
      (Category.assoc _ _ _).symm))

/-- The simplices of a simplicial set, as a simplicial space that is discrete in each degree. -/
def rowZero (A : SSet.{u}) : SimplicialObject SSet.{u} :=
  A ⋙ Functor.const SimplexCategoryᵒᵖ

variable (W) in
/-- The chains of `D` as chains of transformations that are constant. -/
def constantRow : rowZero (nerve D) ⟶ W.nerveClassificationDiagram where
  app m :=
    { app := fun l ↦ ↾fun σ ↦ (Functor.const (Fin (l.unop.len + 1))).obj
        (⟨σ⟩ : WideSubcategory (W.functorCategory (Fin (m.unop.len + 1))))
      naturality := fun l l' θ ↦ by
        ext σ
        rfl }
  naturality m m' θ := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦ ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The simplices of a simplicial set as vertices of the spaces of maps out of the simplices. -/
def rowEval (A : SSet.{u}) (m : SimplexCategoryᵒᵖ) :
    SSet.stdSimplex.{u}.obj m.unop ⊗ (rowZero A).obj m ⟶ A where
  app _ := ↾fun p ↦ A.map (stdSimplex.objEquiv p.1).op p.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun p ↦
    Functor.map_comp_apply A (stdSimplex.objEquiv p.1).op θ p.2

/-- Those vertices lie in the core. -/
theorem range_curry_rowEval_le (A : SSet.{u}) (m : SimplexCategoryᵒᵖ) :
    Subcomplex.range (curry (rowEval A m)) ≤
      core ((ihom (SSet.stdSimplex.{u}.obj m.unop)).obj A) := by
  rintro l _ ⟨a, rfl⟩ e
  rw [← NatTrans.naturality_apply]
  refine isInvertibleEdge_of_edge_eq ?_
    (isInvertibleEdge_id ((curry (rowEval A m)).app (op ⦋0⦌) a))
  exact (NatTrans.naturality_apply (curry (rowEval A m)) (SimplexCategory.σ (n := 0) 0).op a).symm

/-- The vertices given by simplices commute with the maps of simplices. -/
theorem map_comp_curry_rowEval (A : SSet.{u}) {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') :
    (rowZero A).map θ ≫ curry (rowEval A m') =
      curry (rowEval A m) ≫ (MonoidalClosed.pre (SSet.stdSimplex.map θ.unop)).app A := by
  refine uncurry_injective ?_
  rw [uncurry_natural_left, uncurry_curry, uncurry_pre_app, uncurry_curry]
  ext l p
  exact (Functor.map_comp_apply A θ (stdSimplex.objEquiv p.1).op p.2).symm

/-- The simplices of a simplicial set as vertices of its classifying diagram. -/
def classifyingRow (A : SSet.{u}) : rowZero A ⟶ classifyingDiagram A where
  app m := Subcomplex.lift (curry (rowEval A m)) (range_curry_rowEval_le A m)
  naturality _ _ θ := (cancel_mono (core _).ι).1
    ((Category.assoc _ _ _).trans ((map_comp_curry_rowEval A θ).trans
      (Category.assoc _ _ _).symm))

/-- The discrete simplicial space is functorial. -/
def rowZeroMap {A B : SSet.{u}} (φ : A ⟶ B) : rowZero A ⟶ rowZero B :=
  Functor.whiskerRight φ _

/-- The vertices given by simplices are natural. -/
theorem classifyingRow_naturality {A B : SSet.{u}} (φ : A ⟶ B) :
    classifyingRow A ≫ classifyingDiagramMap φ = rowZeroMap φ ≫ classifyingRow B := by
  refine NatTrans.ext (funext fun m ↦ ?_)
  refine (cancel_mono (core ((ihom (SSet.stdSimplex.{u}.obj m.unop)).obj B)).ι).1 ?_
  show curry (rowEval A m) ≫ (ihom (SSet.stdSimplex.{u}.obj m.unop)).map φ =
    (rowZeroMap φ).app m ≫ curry (rowEval B m)
  rw [← curry_natural_right, ← curry_natural_left]
  refine congrArg curry ?_
  ext l p
  exact NatTrans.naturality_apply φ _ p.2

/-- On constant transformations the map of simplicial spaces is the map itself. -/
theorem constantRow_classificationMap [Quasicategory V] (g : nerve D ⟶ V)
    (hg : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f →
      IsInvertibleEdge (Edge.mk' (g.app _ (ComposableArrows.mk₁ f)))) :
    constantRow W ≫ classificationMap g hg = rowZeroMap g ≫ classifyingRow V := by
  refine NatTrans.ext (funext fun m ↦ ?_)
  refine (cancel_mono (core ((ihom (SSet.stdSimplex.{u}.obj m.unop)).obj V)).ι).1 ?_
  show (constantRow W).app m ≫ curry (evalChain W m ≫ g) =
    (rowZeroMap g).app m ≫ curry (rowEval V m)
  rw [← curry_natural_left, ← curry_natural_left]
  refine congrArg curry ?_
  ext l p
  refine Eq.trans ?_ (NatTrans.naturality_apply g (stdSimplex.objEquiv p.1).op p.2)
  refine congrArg (g.app l) (CategoryTheory.Functor.ext (fun i ↦ rfl) fun i j f ↦ ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Category.comp_id _

/-- Evaluation of maps out of a simplex. -/
def evalSimplex (l : SimplexCategory) (V : SSet.{u}) :
    SSet.stdSimplex.{u}.obj l ⊗ (ihom (SSet.stdSimplex.{u}.obj l)).obj V ⟶ V :=
  uncurry (𝟙 _)

/-- A simplex of a simplicial set beside the identity of the simplex. -/
def idSimplex (l : SimplexCategoryᵒᵖ) {B : SSet.{u}} (b : B.obj l) :
    (SSet.stdSimplex.{u}.obj l.unop ⊗ B).obj l :=
  ((SSet.stdSimplex.objEquiv (n := l.unop)).symm (𝟙 _), b)

/-- The value of a simplex of the classifying diagram at the identity of the simplex. -/
def diagonalValue (l : SimplexCategoryᵒᵖ) (x : ((classifyingDiagram V).obj l).obj l) : V.obj l :=
  (evalSimplex l.unop V).app l
    (idSimplex l (B := (ihom (SSet.stdSimplex.{u}.obj l.unop)).obj V) x.1)

/-- A square of maps out of products, at a simplex. -/
theorem app_pair_eq {A B H H' Z : SSet.{u}} (f : A ⟶ B) (p : H' ⟶ H) (v : A ⊗ H ⟶ Z)
    (v' : B ⊗ H' ⟶ Z) (h : A ◁ p ≫ v = f ▷ H' ≫ v') {m : SimplexCategoryᵒᵖ}
    (t : A.obj m) (y : H'.obj m) : v.app m (t, p.app m y) = v'.app m (f.app m t, y) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h m) ((t, y) : A.obj m × H'.obj m)

/-- Evaluation after restriction along a map of simplices. -/
theorem evalSimplex_pre_stdSimplex {a b : SimplexCategory} (f : a ⟶ b) {m : SimplexCategoryᵒᵖ}
    (t : (SSet.stdSimplex.{u}.obj a).obj m)
    (y : ((ihom (SSet.stdSimplex.{u}.obj b)).obj V).obj m) :
    (evalSimplex a V).app m (t, ((pre (SSet.stdSimplex.{u}.map f)).app V).app m y) =
      (evalSimplex b V).app m ((SSet.stdSimplex.{u}.map f).app m t, y) := by
  refine app_pair_eq _ _ _ _ ?_ t y
  rw [evalSimplex, ← uncurry_natural_left, Category.comp_id, evalSimplex, ← uncurry_pre_app,
    Category.id_comp]

/-- Diagonal values commute with the simplicial operators. -/
theorem diagonalValue_map {l l' : SimplexCategoryᵒᵖ} (θ : l ⟶ l')
    (x : ((classifyingDiagram V).obj l).obj l) :
    diagonalValue l' (((classifyingDiagram V).map θ).app l'
      (((classifyingDiagram V).obj l).map θ x)) = V.map θ (diagonalValue l x) := by
  refine (evalSimplex_pre_stdSimplex θ.unop ((SSet.stdSimplex.objEquiv (n := l'.unop)).symm (𝟙 _))
    (((ihom (SSet.stdSimplex.{u}.obj l.unop)).obj V).map θ x.1)).trans ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply (evalSimplex l.unop V) θ
    (idSimplex l (B := (ihom (SSet.stdSimplex.{u}.obj l.unop)).obj V) x.1))
  refine congrArg ((evalSimplex l.unop V).app l') (Prod.ext ?_ rfl)
  apply stdSimplex.objEquiv.injective
  ext j : 3
  rfl

/-- Diagonal values are natural in the quasicategory. -/
theorem diagonalValue_classifyingDiagramMap {V' : SSet.{u}} (φ : V ⟶ V') (l : SimplexCategoryᵒᵖ)
    (x : ((classifyingDiagram V).obj l).obj l) :
    diagonalValue l (((classifyingDiagramMap φ).app l).app l x) =
      φ.app l (diagonalValue l x) := by
  have h : SSet.stdSimplex.{u}.obj l.unop ◁ (ihom (SSet.stdSimplex.{u}.obj l.unop)).map φ ≫
      evalSimplex l.unop V' = evalSimplex l.unop V ≫ φ := by
    rw [evalSimplex, ← uncurry_natural_left, Category.comp_id, evalSimplex, ← uncurry_natural_right,
      Category.id_comp]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h l)
    (idSimplex l (B := (ihom (SSet.stdSimplex.{u}.obj l.unop)).obj V) x.1)

/-- The diagonal value of a simplex as a vertex is the simplex. -/
theorem diagonalValue_classifyingRow (l : SimplexCategoryᵒᵖ) (a : V.obj l) :
    diagonalValue l (((classifyingRow V).app l).app l a) = a := by
  have h : SSet.stdSimplex.{u}.obj l.unop ◁ curry (rowEval V l) ≫ evalSimplex l.unop V =
      rowEval V l := by
    rw [evalSimplex, ← uncurry_natural_left, Category.comp_id, uncurry_curry]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h l)
    (idSimplex l (B := (rowZero V).obj l) a)).trans ?_
  show V.map (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (𝟙 l.unop))).op a = a
  rw [Equiv.apply_symm_apply]
  exact V.map_id_apply _ a

end InfinityCat
