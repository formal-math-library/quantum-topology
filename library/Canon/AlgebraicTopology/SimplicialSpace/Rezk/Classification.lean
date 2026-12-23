import Canon.AlgebraicTopology.SimplicialSpace.Rezk.Completion
import Canon.AlgebraicTopology.Quasicategory.Model.RelativeCategory
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Widesubcategory

universe v u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory HomotopicalAlgebra
open MonoidalClosed.FunctorCategory

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C) [W.IsMultiplicative]

/-- The objectwise weak equivalences `we(C^J)` between functors `J ⥤ C` form a subcategory.
See more: Rezk, A model for the homotopy theory of homotopy theory, §3.3, unnumbered.
Catalogue: ht-def-weak-equivalences-between-functors-we-c-d. -/
instance functorCategory_isMultiplicative (J : Type*) [Category* J] :
    (W.functorCategory J).IsMultiplicative where
  id_mem F j := W.id_mem (F.obj j)
  comp_mem f g hf hg j := W.comp_mem (f.app j) (g.app j) (hf j) (hg j)

/-- Restriction `we(C^K) ⥤ we(C^J)` along `G : J ⥤ K`, `F ↦ G ⋙ F`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §3.3, unnumbered.
Catalogue: ht-con-classification-diagram. -/
def functorCategoryRestriction {J K : Type*} [Category* J] [Category* K] (G : J ⥤ K) :
    WideSubcategory (W.functorCategory K) ⥤ WideSubcategory (W.functorCategory J) where
  obj F := ⟨G ⋙ F.obj⟩
  map f := ⟨Functor.whiskerLeft G f.hom, fun j => f.property (G.obj j)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `N(C, W)_m = nerve(we(C^{[m]}))`: `k`-simplices are `[m] × [k] ⟶ C`, vertical arrows in `W`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §3.3, unnumbered.
Catalogue: ht-con-classification-diagram. -/
def nerveClassificationDiagram : SimplicialObject SSet.{max u v} where
  obj m := nerve (WideSubcategory (W.functorCategory (Fin (m.unop.len + 1))))
  map θ := nerveMap (W.functorCategoryRestriction (SimplexCategory.toCat.map θ.unop).toFunctor)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {I : Type (max u v)} [Category.{max u v} I]

/-- Evaluation along `σ : [m] ⟶ I`: `we((C^I)^{[m]}) ⥤ we(C^{[m]})`, `F ↦ (i ↦ F(i)(σ i))`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §8.9, equation (8.10).
Catalogue: ht-con-comparison-map-f-between-the-classification-diagram-of-a-dia. -/
def classificationEvaluationFunctor {m : ℕ} (σ : ComposableArrows I m) :
    WideSubcategory ((W.functorCategory I).functorCategory (Fin (m + 1))) ⥤
      WideSubcategory (W.functorCategory (Fin (m + 1))) where
  obj F := ⟨(𝟭 _).prod' σ ⋙ Functor.uncurry.obj F.obj⟩
  map f := ⟨Functor.whiskerLeft _ (Functor.uncurry.map f.hom), fun i => f.property i (σ.obj i)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (I) in
/-- Evaluation `discnerve I × N(C^I) ⟶ N(C, W)`, `(σ, F) ↦ (i ↦ F(i)(σ i))`; transpose of (3.11).
See more: Rezk, A model for the homotopy theory of homotopy theory, §8.9, equation (8.10).
Catalogue: ht-con-comparison-map-f-between-the-classification-diagram-of-a-dia. -/
noncomputable def classificationEvaluation :
    discreteNerve.obj (Cat.of I) ⊗ (W.functorCategory I).nerveClassificationDiagram ⟶
      W.nerveClassificationDiagram where
  app m :=
    { app k := TypeCat.ofHom fun (p : ((discreteNerve.obj (Cat.of I)).obj m).obj k ×
          ((W.functorCategory I).nerveClassificationDiagram.obj m).obj k) =>
        ((W.classificationEvaluationFunctor (I := I) (m := m.unop.len) p.1).mapComposableArrows
          k.unop.len).obj p.2
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

end CategoryTheory.MorphismProperty

namespace CategoryTheory

/-- The classifying diagram `N C = N(C, iso C)`: `(N C)_m = nerve(iso(C^{[m]}))`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §3.5, unnumbered.
Catalogue: ht-con-classifying-diagram-of-a-category. -/
def classifyingDiagram (C : Type u) [Category.{v} C] : SimplicialObject SSet.{max u v} :=
  (MorphismProperty.isomorphisms C).nerveClassificationDiagram

/-- For a groupoid `C`, the constant diagrams `X ↦ const X : C ⥤ iso(C^{[m]})`, the functor whose
nerve is level `m` of `nerve C ⟶ N C`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §3.5, unnumbered.
Catalogue: ht-con-classifying-diagram-of-a-category. -/
def classifyingDiagramConstFunctor (C : Type u) [Groupoid.{v} C] (m : ℕ) :
    C ⥤ WideSubcategory ((MorphismProperty.isomorphisms C).functorCategory (Fin (m + 1))) where
  obj X := ⟨(Functor.const (Fin (m + 1))).obj X⟩
  map f := ⟨(Functor.const (Fin (m + 1))).map f, fun _ => (inferInstance : IsIso f)⟩

/-- For a groupoid `C`, the natural map `nerve C ⟶ N C` from the constant simplicial space: at
level `m` the nerve of the constant diagrams `X ↦ const X : [m] ⥤ C`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §3.5, unnumbered.
Catalogue: ht-con-classifying-diagram-of-a-category. -/
def constNerveToClassifyingDiagram (C : Type u) [Groupoid.{u} C] :
    (Functor.const SimplexCategoryᵒᵖ).obj (nerve C) ⟶ classifyingDiagram C where
  app m := nerveMap (classifyingDiagramConstFunctor C m.unop.len)
  naturality _ _ _ := rfl

/-- A functorial Reedy fibrant replacement: natural Reedy weak equivalences `X ⟶ R X`, `R X`
Reedy fibrant.
See more: Rezk, A model for the homotopy theory of homotopy theory, §8, unnumbered.
Catalogue: ht-con-functorial-reedy-fibrant-replacement-n-f-m-of-the-classifica. -/
structure SimplicialObject.FunctorialReedyFibrantReplacement where
  /-- The replacement functor `X ↦ R X`. -/
  functor : SimplicialObject SSet.{u} ⥤ SimplicialObject SSet.{u}
  /-- The natural map `X ⟶ R X`. -/
  ι : 𝟭 _ ⟶ functor
  /-- Each `X ⟶ R X` is a Reedy weak equivalence. -/
  reedyWeakEquivalence (X : SimplicialObject SSet.{u}) :
    SimplicialObject.reedyWeakEquivalences (ι.app X)
  /-- Each `R X` is Reedy fibrant. -/
  reedyFibrant (X : SimplicialObject SSet.{u}) : (functor.obj X).IsReedyFibrantSpace

namespace SimplicialCategory

variable {M : Type u} [Category.{v} M] [SimplicialCategory M]

section NotationPlumbing

/-- Every vertex of a simplex of the identity `eId : 𝟙_ ⟶ map_M(X, X)` is the vertex `𝟙 X`.
See more: Rezk, A model for the homotopy theory of homotopy theory, Proposition 8.7,
unnumbered clause.
Catalogue: ht-def-homotopy-automorphisms-haut-of-an-object-in-a-model-category. -/
lemma sHom_map_const_eId_app (X : M) {k : SimplexCategory} (σ : (𝟙_ SSet.{v}).obj (op k))
    (i : Fin (k.len + 1)) :
    (sHom X X).map (SimplexCategory.const ⦋0⦌ k i).op ((eId SSet X).app (op k) σ) =
      homEquiv' X X (𝟙 X) := by
  rw [← NatTrans.naturality_apply]
  simp only [homEquiv', Equiv.trans_apply, eHomEquiv_id, SSet.unitHomEquiv]
  rfl

/-- The enriched composition commutes with the simplicial operators.
See more: Rezk, A model for the homotopy theory of homotopy theory, Proposition 8.7,
unnumbered clause.
Catalogue: ht-def-homotopy-automorphisms-haut-of-an-object-in-a-model-category. -/
lemma sHomComp_app_map {X Y Z : M} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (a : (sHom X Y).obj k) (b : (sHom Y Z).obj k) :
    (sHom X Z).map θ ((sHomComp X Y Z).app k (a, b)) =
      (sHomComp X Y Z).app k' ((sHom X Y).map θ a, (sHom Y Z).map θ b) :=
  (NatTrans.naturality_apply (sHomComp X Y Z) θ
    (show (sHom X Y ⊗ sHom Y Z).obj k from (a, b))).symm

/-- On vertices the enriched composition is the composition of `M`.
See more: Rezk, A model for the homotopy theory of homotopy theory, Proposition 8.7,
unnumbered clause.
Catalogue: ht-def-homotopy-automorphisms-haut-of-an-object-in-a-model-category. -/
lemma sHomComp_app_homEquiv' {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (sHomComp X Y Z).app (op ⦋0⦌) (homEquiv' X Y f, homEquiv' Y Z g) = homEquiv' X Z (f ≫ g) := by
  simp only [homEquiv', Equiv.trans_apply, eHomEquiv_comp, SSet.unitHomEquiv]
  rfl

end NotationPlumbing

end SimplicialCategory

end CategoryTheory

namespace HomotopicalAlgebra

variable {M : Type u} [Category.{v} M] [CategoryWithWeakEquivalences M]

/-- `haut X ⊆ map_M(X, X)`: the simplices all of whose vertices are weak equivalences `X ⟶ X`.
See more: Rezk, A model for the homotopy theory of homotopy theory, Proposition 8.7,
unnumbered clause.
See more: Rezk, A model for the homotopy theory of homotopy theory, §1.2, unnumbered.
Catalogue: ht-def-homotopy-automorphisms-haut-of-an-object-in-a-model-category. -/
def haut [SimplicialCategory M] (X : M) : (SimplicialCategory.sHom X X).Subcomplex where
  obj k := {σ | ∀ i : Fin (k.unop.len + 1), weakEquivalences M
    ((SimplicialCategory.homEquiv' X X).symm
      ((SimplicialCategory.sHom X X).map (SimplexCategory.const ⦋0⦌ k.unop i).op σ))}
  map {k k'} θ σ hσ i := by
    simp only [Set.mem_ofPred_eq] at hσ ⊢
    rw [← Functor.map_comp_apply, ← θ.op_unop, ← op_comp, SimplexCategory.const_comp]
    exact hσ _

/-- The simplicial monoid `haut X`: unit the identity vertex `eId`, multiplication the enriched
composition `map_M(X, X) ⊗ map_M(X, X) ⟶ map_M(X, X)` restricted to `haut X`.
See more: Rezk, A model for the homotopy theory of homotopy theory, Proposition 8.7,
unnumbered clause.
See more: Rezk, A model for the homotopy theory of homotopy theory, §1.2, unnumbered.
Catalogue: ht-def-homotopy-automorphisms-haut-of-an-object-in-a-model-category. -/
instance hautMonObj [SimplicialCategory M] [(weakEquivalences M).IsMultiplicative] (X : M) :
    MonObj (haut X).toSSet where
  one := SSet.Subcomplex.lift (eId SSet X) (by
    rintro k _ ⟨σ, rfl⟩ i
    rw [SimplicialCategory.sHom_map_const_eId_app, Equiv.symm_apply_apply]
    exact (weakEquivalences M).id_mem X)
  mul := SSet.Subcomplex.lift (((haut X).ι ⊗ₘ (haut X).ι) ≫ SimplicialCategory.sHomComp X X X) (by
    rintro k _ ⟨⟨a, b⟩, rfl⟩ i
    obtain ⟨f, hf⟩ := (SimplicialCategory.homEquiv' X X).surjective
      ((SimplicialCategory.sHom X X).map (SimplexCategory.const ⦋0⦌ k.unop i).op a.1)
    obtain ⟨g, hg⟩ := (SimplicialCategory.homEquiv' X X).surjective
      ((SimplicialCategory.sHom X X).map (SimplexCategory.const ⦋0⦌ k.unop i).op b.1)
    have ha := a.2 i
    have hb := b.2 i
    change weakEquivalences M ((SimplicialCategory.homEquiv' X X).symm _) at ha hb
    rw [← hf, Equiv.symm_apply_apply] at ha
    rw [← hg, Equiv.symm_apply_apply] at hb
    change weakEquivalences M ((SimplicialCategory.homEquiv' X X).symm
      ((SimplicialCategory.sHom X X).map _ ((SimplicialCategory.sHomComp X X X).app k (a.1, b.1))))
    rw [SimplicialCategory.sHomComp_app_map, ← hf, ← hg, SimplicialCategory.sHomComp_app_homEquiv',
      Equiv.symm_apply_apply]
    exact (weakEquivalences M).comp_mem f g ha hb)
  one_mul := by
    rw [← cancel_mono (haut X).ι]
    ext k ⟨u, a⟩
    obtain rfl : u = PUnit.unit := rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet X X) k) a.1
  mul_one := by
    rw [← cancel_mono (haut X).ι]
    ext k ⟨a, u⟩
    obtain rfl : u = PUnit.unit := rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet X X) k) a.1
  mul_assoc := by
    rw [← cancel_mono (haut X).ι]
    ext k ⟨⟨a, b⟩, c⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (e_assoc SSet X X X X) k)
      (show (SimplicialCategory.sHom X X ⊗ SimplicialCategory.sHom X X ⊗
        SimplicialCategory.sHom X X).obj k from (a.1, b.1, c.1))

variable (M) [(weakEquivalences M).IsMultiplicative]

/-- The classification space `class M = nerve(we M)`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §8.6, unnumbered.
See more: Rezk, A model for the homotopy theory of homotopy theory, §1.2, unnumbered.
Catalogue: ht-def-classification-space-of-a-model-category. -/
def classificationSpace : SSet.{max u v} :=
  nerve (WideSubcategory (weakEquivalences M))

/-- The classification diagram `N(M) = N(M, we M)` of a model category.
See more: Rezk, A model for the homotopy theory of homotopy theory, §8, unnumbered.
Catalogue: ht-not-classification-diagram-of-a-model-category. -/
def classificationDiagram : SimplicialObject SSet.{max u v} :=
  (weakEquivalences M).nerveClassificationDiagram

variable {M}

/-- `sc X`: the path component of `class M` containing the vertex `X`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §8.6, unnumbered.
Catalogue: ht-def-component-of-the-classification-space-containing-an-object. -/
def classificationSpaceComponent (X : M) : (classificationSpace M).Subcomplex :=
  SSet.Subcomplex.ofComponents {SSet.π₀.mk (nerveEquiv.symm ⟨X⟩)}

variable (M) in
/-- `N^f(M) = R(N(M))`, the functorial Reedy fibrant replacement `R` applied to the
classification diagram `N(M)`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §8, unnumbered.
Catalogue: ht-con-functorial-reedy-fibrant-replacement-n-f-m-of-the-classifica. -/
def fibrantClassificationDiagram
    (R : SimplicialObject.FunctorialReedyFibrantReplacement.{max u v}) :
    SimplicialObject SSet.{max u v} :=
  R.functor.obj (classificationDiagram M)

variable {I : Type (max u v)} [Category.{max u v} I]

/-- `f : N(M^I) ≈ N(M)^{discnerve I} ⟶ N^f(M)^{discnerve I}` of (8.10) (objectwise `we(M^I)`).
See more: Rezk, A model for the homotopy theory of homotopy theory, §8.9, equation (8.10).
Catalogue: ht-con-comparison-map-f-between-the-classification-diagram-of-a-dia. -/
noncomputable def classificationComparison
    (R : SimplicialObject.FunctorialReedyFibrantReplacement.{max u v}) :
    ((weakEquivalences M).functorCategory I).nerveClassificationDiagram ⟶
      (ihom (discreteNerve.obj (Cat.of I))).obj
        (R.functor.obj (weakEquivalences M).nerveClassificationDiagram) :=
  MonoidalClosed.curry ((weakEquivalences M).classificationEvaluation I ≫ R.ι.app _)

end HomotopicalAlgebra

namespace HomotopicalAlgebra

variable {M : Type u} [Category.{v} M] [ModelCategory M]

/-- The latching map `X^{i+1} ⊔_{X^i} Y^i ⟶ Y^{i+1}` of `f : X ⟶ Y` in `M^[n]`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §8.6, unnumbered.
Catalogue: ht-con-reedy-type-model-structure-on-the-arrow-composable-chain-cat. -/
noncomputable def composableLatchingMap {n : ℕ} {X Y : ComposableArrows M n} (f : X ⟶ Y) (i : ℕ)
    (hi : i < n) : pushout (X.map' i (i + 1) (by omega) (by omega)) (f.app ⟨i, by omega⟩) ⟶
      Y.obj ⟨i + 1, by omega⟩ :=
  pushout.desc (f.app _) (Y.map' i (i + 1) (by omega) (by omega)) (f.naturality _)

/-- Cofibrations of `M^[n]`: `f^0` and every latching map `X^{i+1} ⊔_{X^i} Y^i ⟶ Y^{i+1}`.
See more: Rezk, A model for the homotopy theory of homotopy theory, §8.6, unnumbered.
Catalogue: ht-con-reedy-type-model-structure-on-the-arrow-composable-chain-cat. -/
def composableCofibrations (n : ℕ) : MorphismProperty (ComposableArrows M n) := fun _ _ f =>
  cofibrations M (f.app 0) ∧ ∀ (i : ℕ) (hi : i < n), cofibrations M (composableLatchingMap f i hi)

variable (M) in
/-- `M^[n]` as (latching cofibrations, objectwise weak equivalences, objectwise fibrations).
See more: Rezk, A model for the homotopy theory of homotopy theory, §8.6, unnumbered.
Catalogue: ht-con-reedy-type-model-structure-on-the-arrow-composable-chain-cat. -/
def composableModelStructure (n : ℕ) : MorphismProperty (ComposableArrows M n) ×
    MorphismProperty (ComposableArrows M n) × MorphismProperty (ComposableArrows M n) :=
  (composableCofibrations n, (weakEquivalences M).functorCategory _,
    (fibrations M).functorCategory _)

end HomotopicalAlgebra
