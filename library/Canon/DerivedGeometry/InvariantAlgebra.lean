import Canon.DerivedGeometry.PresheafAlgebra
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ValuesPresheaf

/-!
# Algebras of invariants of animated algebras

An invariant of spaces with values in sets that respects products turns an animated algebra into
a commutative algebra, carried by the invariant of the space at one variable.

## Main definitions

* `DerivedGeometry.invariantAlgebra hP`: the map from animated algebras to the nerve of the
  category of commutative algebras.
* `DerivedGeometry.invariantAlgebraHom`: its dependence on the invariant.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The map to spaces on chains of polynomial algebras in an interval that a simplex of animated
algebras is. -/
def simplexValues {n : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj n) :
    FunctorNerve.smallNerve.{u} (Fin (n.unop.len + 1) × (PolynomialAlgebraCat k)ᵒᵖ) ⟶
      SSet.infinityCategoryOfSpaces.{u} :=
  FunctorNerve.splitMap (PolynomialAlgebraCat k)ᵒᵖ n.unop.len ≫
    uncurry (yonedaEquiv.symm σ.1)

/-- The values of a face or degeneracy are the restricted values. -/
theorem simplexValues_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (σ : (animatedAlgebras k).obj n) :
    simplexValues ((animatedAlgebras k).map θ σ) =
      FunctorNerve.smallNerveMap ((SimplexCategory.toCat.map θ.unop).toFunctor.prod (𝟭 _)) ≫
        simplexValues σ := by
  have h : uncurry (yonedaEquiv.symm
      (((ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u}).map θ σ.1)) =
      (opIndex (PolynomialAlgebraCat k) ◁ SSet.stdSimplex.map θ.unop) ≫
        uncurry (yonedaEquiv.symm σ.1) := by
    rw [← uncurry_natural_left]
    refine congrArg uncurry (SSet.yonedaEquiv.injective ?_)
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
    rfl
  refine ((congrArg (FunctorNerve.splitMap (PolynomialAlgebraCat k)ᵒᵖ m.unop.len ≫ ·) h).trans
    (Category.assoc _ _ _).symm).trans ?_
  exact (congrArg (· ≫ _) (FunctorNerve.splitMap_whiskerLeft _ θ.unop)).trans (Category.assoc _ _ _)

variable {P : Kan.{u} ⥤ Type u} (hP : IsProductInvariant P)

/-- The chain of presheaves of values of an invariant along a simplex of animated algebras. -/
def valuesChain {n : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj n) :
    ComposableArrows ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) n.unop.len :=
  Functor.curry.obj (valuesFunctor hP.constant (simplexValues σ))

/-- The chain of a face or degeneracy is the restricted chain. -/
theorem valuesChain_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (σ : (animatedAlgebras k).obj n) :
    valuesChain hP ((animatedAlgebras k).map θ σ) =
      (valuesChain hP σ).whiskerLeft (SimplexCategory.toCat.map θ.unop).toFunctor := by
  unfold valuesChain valuesFunctor
  rw [simplexValues_map]
  refine (congrArg (fun r => Functor.curry.obj (FunctorNerve.functorOfMap r))
    (Category.assoc _ _ _)).trans ?_
  exact (congrArg Functor.curry.obj (FunctorNerve.functorOfMap_comp _ _)).trans rfl

/-- The chain of a vertex is the presheaf of values of the vertex. -/
theorem valuesChain_vertex (v : (animatedAlgebras k) _⦋0⦌) :
    (valuesChain hP v).obj (0 : Fin 1) = valuesFunctor hP.constant (homOfVertex v.1) := by
  have h0 : FunctorNerve.smallNerveMap (CategoryTheory.Prod.sectR (0 : Fin 1)
        (PolynomialAlgebraCat k)ᵒᵖ) ≫ FunctorNerve.splitMap (PolynomialAlgebraCat k)ᵒᵖ 0 =
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rfl
  have h2 : FunctorNerve.smallNerveMap (CategoryTheory.Prod.sectR (0 : Fin 1)
        (PolynomialAlgebraCat k)ᵒᵖ) ≫ simplexValues v = homOfVertex v.1 := by
    rw [simplexValues, homOfVertex]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h0))
  unfold valuesFunctor
  rw [← h2]
  refine Eq.trans ?_ (congrArg FunctorNerve.functorOfMap (Category.assoc _ _ _).symm)
  exact (FunctorNerve.functorOfMap_comp (CategoryTheory.Prod.sectR (0 : Fin 1)
    (PolynomialAlgebraCat k)ᵒᵖ) (simplexValues v ≫ invariantMap hP.constant)).symm

/-- Every presheaf in a chain of values preserves products. -/
theorem isProductPreserving_valuesChain {n : SimplexCategoryᵒᵖ}
    (σ : (animatedAlgebras k).obj n) (i : Fin (n.unop.len + 1)) :
    AlgebraPresheaf.IsProductPreserving k ((valuesChain hP σ).obj i) := by
  have e : (valuesChain hP σ).obj i = valuesFunctor hP.constant (homOfVertex
      ((animatedAlgebras k).map (SimplexCategory.const ⦋0⦌ n.unop i).op σ).1) := by
    refine Eq.trans ?_ (valuesChain_vertex hP
      ((animatedAlgebras k).map (SimplexCategory.const ⦋0⦌ n.unop i).op σ))
    exact congrArg (fun c : ComposableArrows _ 0 => c.obj (0 : Fin 1))
      (valuesChain_map hP (SimplexCategory.const ⦋0⦌ n.unop i).op σ).symm
  rw [e]
  exact hP.isProductPreserving (σ.2 (SimplexCategory.const ⦋0⦌ n.unop i))

/-- The chain of product-preserving presheaves of values along a simplex. -/
def modelChain {n : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj n) :
    ComposableArrows (AlgebraPresheaf.IsProductPreserving k).FullSubcategory n.unop.len :=
  ObjectProperty.lift _ (valuesChain hP σ) (isProductPreserving_valuesChain hP σ)

theorem lift_congr {J : Type} [Category.{0} J]
    {F G : J ⥤ (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u} (h : F = G)
    (hF : ∀ a, AlgebraPresheaf.IsProductPreserving k (F.obj a))
    (hG : ∀ a, AlgebraPresheaf.IsProductPreserving k (G.obj a)) :
    ObjectProperty.lift _ F hF = ObjectProperty.lift _ G hG := by
  subst h
  rfl

theorem modelChain_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (σ : (animatedAlgebras k).obj n) :
    modelChain hP ((animatedAlgebras k).map θ σ) =
      (modelChain hP σ).whiskerLeft (SimplexCategory.toCat.map θ.unop).toFunctor :=
  lift_congr (valuesChain_map hP θ σ) _ _

/-- The algebra of an invariant, as a map from animated algebras to the nerve of the category of
commutative algebras: its underlying set at a vertex is the invariant of the space at one
variable, and the polynomials act as operations. -/
def invariantAlgebra : animatedAlgebras k ⟶ nerve (CommAlgCat.{u} k) where
  app _ := ↾fun σ => modelChain hP σ ⋙ AlgebraPresheaf.toAlgebra k
  naturality n m θ := by
    ext σ
    exact congrArg (fun c => c ⋙ AlgebraPresheaf.toAlgebra k) (modelChain_map hP θ σ)

variable {Q : Kan.{u} ⥤ Type u} (hQ : IsProductInvariant Q)

/-- A natural map of invariants gives natural maps of the chains of algebras. -/
def invariantAlgebraHom (η : P ⟶ Q) {n : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj n) :
    (modelChain hP σ ⋙ AlgebraPresheaf.toAlgebra k) ⟶
      (modelChain hQ σ ⋙ AlgebraPresheaf.toAlgebra k) :=
  Functor.whiskerRight
    (((ObjectProperty.fullyFaithfulι (AlgebraPresheaf.IsProductPreserving k)).whiskeringRight
        (Fin (n.unop.len + 1))).preimage (X := modelChain hP σ) (Y := modelChain hQ σ)
      (Functor.curry.map (valuesHom hP.constant hQ.constant η (simplexValues σ))))
    (AlgebraPresheaf.toAlgebra k)

end DerivedGeometry

end
