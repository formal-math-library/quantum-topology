import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ComponentsPresheaf
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.NerveFullSubcategory
import Canon.Lemmas.InfinityCat.SpacesComponentsAdjunction

/-!
# The embedding of commutative algebras in animated algebras has a left adjoint

Connected components of the values give a functor from animated algebras to product-preserving
presheaves of sets on polynomial algebras, that is, to commutative algebras; it is left adjoint
to the embedding of commutative algebras as discrete animated algebras.

## Main results

* `DerivedGeometry.nonempty_adjunction_ofAlgebraFunctor`: the adjunction.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The index of animated algebras. -/
abbrev algebraIndex : SSet.{u + 1} :=
  FunctorNerve.smallNerve.{u} (PolynomialAlgebraCat k)ᵒᵖ

/-- The functors to spaces on polynomial algebras. -/
abbrev presheafQCat : SSet.QCat.{u + 1} :=
  funQCat (algebraIndex k) spacesQCat.{u}

/-- The vertices of animated algebras. -/
abbrev animatedVertices : Set ((presheafQCat k).obj _⦋0⦌) :=
  {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)}

/-- The functor of the vertex of the nerve of functors at a vertex of maps. -/
theorem functorOfMap_homOfVertex
    (σ : ((ihom (algebraIndex k)).obj (nerve (Type u) : SSet.{u + 1})) _⦋0⦌) :
    FunctorNerve.mapOfFunctor (nerveEquiv
      ((FunctorNerve.toFunctorNerve (PolynomialAlgebraCat k)ᵒᵖ (Type u)).app _ σ)) =
        SSet.homOfVertex σ := by
  conv_rhs => rw [← show
      (FunctorNerve.ofFunctorNerve (PolynomialAlgebraCat k)ᵒᵖ (Type u)).app _
        ((FunctorNerve.toFunctorNerve (PolynomialAlgebraCat k)ᵒᵖ (Type u)).app _ σ) = σ from
    congrArg (fun φ => φ.app (op ⦋0⦌) σ) FunctorNerve.toFunctorNerve_ofFunctorNerve]
  refine Eq.trans ?_ (homOfVertex_curry (FunctorNerve.evalNerve _ (Type u)) _).symm
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CategoryTheory.Functor.hext (fun i => rfl) fun i j f => heq_of_eq ?_
  let y : ComposableArrows ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) 0 :=
    (FunctorNerve.toFunctorNerve (PolynomialAlgebraCat k)ᵒᵖ (Type u)).app _ σ
  let z : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) d.unop.len := x
  change (y.obj 0).map (AsSmall.down.map (z.map f)) =
    (y.map (𝟙 (0 : Fin 1))).app (AsSmall.down.obj (z.obj i)) ≫
      (y.obj 0).map (AsSmall.down.map (z.map f))
  rw [y.map_id]
  exact (Category.id_comp _).symm

/-- Components of the values, as a functor to the category of presheaves of sets. -/
def componentsValues :
    presheafQCat k ⟶ nerveQCat ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) :=
  funQCatMap (algebraIndex k) componentsQCat ≫
    ObjectProperty.homMk (FunctorNerve.toFunctorNerve (PolynomialAlgebraCat k)ᵒᵖ (Type u))

/-- Discrete values, from the category of presheaves of sets. -/
def discreteValues :
    nerveQCat ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) ⟶ presheafQCat k :=
  (ObjectProperty.homMk (FunctorNerve.ofFunctorNerve (PolynomialAlgebraCat k)ᵒᵖ (Type u)) :
      nerveQCat ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) ⟶
        funQCat (algebraIndex k) (nerveQCat (Type u))) ≫
    funQCatMap (algebraIndex k) discreteQCat

/-- The value of components of values at a vertex is the presheaf of components. -/
theorem componentsValues_vertex (v : (presheafQCat k).obj _⦋0⦌) :
    nerveEquiv ((componentsValues k).hom.app _ v) = componentsPresheaf (SSet.homOfVertex v) := by
  refine (FunctorNerve.functorOfMap_mapOfFunctor _).symm.trans
    (congrArg FunctorNerve.functorOfMap ?_)
  exact (functorOfMap_homOfVertex k _).trans (homOfVertex_map componentsMap v)

/-- The value of discrete values at a vertex. -/
theorem discreteValues_vertex
    (x : (nerve ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) : SSet.{u + 1}) _⦋0⦌) :
    SSet.homOfVertex ((discreteValues k).hom.app _ x) =
      FunctorNerve.mapOfFunctor (nerveEquiv x) ≫ discreteMap := by
  refine (homOfVertex_map discreteMap _).trans (congrArg (· ≫ discreteMap) ?_)
  refine (functorOfMap_homOfVertex k _).symm.trans (congrArg (fun y => FunctorNerve.mapOfFunctor
    (nerveEquiv y)) ?_)
  exact congrArg (fun φ => φ.app (op ⦋0⦌) x) FunctorNerve.ofFunctorNerve_toFunctorNerve

/-- Components of values are left adjoint to discrete values. -/
theorem nonempty_adjunction_values :
    Nonempty (InfinityCat.Adjunction (componentsValues k) (discreteValues k)) :=
  InfinityCat.Adjunction.nonempty_comp (componentsAdjunction.funQCat (algebraIndex k))
    (InfinityCat.Adjunction.ofIso _ _ FunctorNerve.toFunctorNerve_ofFunctorNerve
      FunctorNerve.ofFunctorNerve_toFunctorNerve)

/-- An adjunction of functors gives one of the nerves. -/
theorem nonempty_adjunction_nerveQCatMap {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) :
    Nonempty (InfinityCat.Adjunction (nerveQCatMap F) (nerveQCatMap G)) :=
  ⟨{ unit := nerveHomotopy a.unit
     counit := nerveHomotopy a.counit
     ι₀_unit := ι₀_nerveHomotopy _
     ι₁_unit := ι₁_nerveHomotopy _
     ι₀_counit := ι₀_nerveHomotopy _
     ι₁_counit := ι₁_nerveHomotopy _
     left_triangle := (exists_prisms_of_adjunction a).1
     right_triangle := (exists_prisms_of_adjunction a).2 }⟩

/-- The quasicategory of animated algebras. -/
abbrev animatedQCat : SSet.QCat.{u + 1} :=
  fullQCat (presheafQCat k) (animatedVertices k)

/-- Commutative algebras as animated algebras, as a functor of quasicategories. -/
def ofAlgebraQCat : nerveQCat (CommAlgCat.{u} k) ⟶ animatedQCat k :=
  ObjectProperty.homMk (animatedAlgebras.ofAlgebraFunctor k)

/-- The discrete animated algebras of algebras are the discrete values of their presheaves of
points. -/
theorem ofAlgebraFunctor_ι :
    animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.ι k =
      nerveMap (AlgebraPresheaf.points k) ≫ (discreteValues k).hom := by
  change curry (algebraPointsMap k) = nerveMap (AlgebraPresheaf.points k) ≫
    curry (FunctorNerve.evalNerve (PolynomialAlgebraCat k)ᵒᵖ (Type u)) ≫
      (ihom (algebraIndex k)).map discreteMap
  rw [← curry_natural_right, ← curry_natural_left]
  refine congrArg curry (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_))
  refine congrArg CoherentNerve.ofOrderFunctor ?_
  exact CategoryTheory.Functor.hext (fun i => rfl) fun i j f => heq_of_eq rfl

/-- The full subcategory of product-preserving presheaves of sets, from the full simplicial
subset of the nerve of all presheaves. -/
abbrev toProductPreserving :
    fullQCat (nerveQCat ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u))
        (nerveVertices (AlgebraPresheaf.IsProductPreserving k)) ⟶
      nerveQCat (AlgebraPresheaf.IsProductPreserving k).FullSubcategory :=
  ObjectProperty.homMk (fullToNerve _)

/-- The full simplicial subset of the nerve of all presheaves, from the full subcategory of
product-preserving presheaves of sets. -/
abbrev ofProductPreserving :
    nerveQCat (AlgebraPresheaf.IsProductPreserving k).FullSubcategory ⟶
      fullQCat (nerveQCat ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u))
        (nerveVertices (AlgebraPresheaf.IsProductPreserving k)) :=
  ObjectProperty.homMk (nerveToFull _)

/-- Components of the values of an animated algebra form a product-preserving presheaf. -/
theorem componentsValues_mem (v : (presheafQCat k).obj _⦋0⦌) (hv : v ∈ animatedVertices k) :
    (componentsValues k).hom.app _ v ∈
      nerveVertices (AlgebraPresheaf.IsProductPreserving k) := by
  change AlgebraPresheaf.IsProductPreserving k (nerveEquiv _)
  exact (componentsValues_vertex k v).symm ▸ isProductPreserving_componentsPresheaf k _ hv

/-- Components of the values of animated algebras, as product-preserving presheaves of sets. -/
def componentsModel :
    animatedQCat k ⟶ nerveQCat (AlgebraPresheaf.IsProductPreserving k).FullSubcategory :=
  fullQCatMap (componentsValues k) (componentsValues_mem k) ≫ toProductPreserving k

/-- A functor from a full subcategory to the nerve of a full subcategory, on a part of the
source. -/
theorem lift_comp_lift_fullToNerve {C : SSet.QCat.{u + 1}} {D : Type (u + 1)} [Category.{u} D]
    {P : Set (C.obj _⦋0⦌)} {Q : ObjectProperty D} {F : C ⟶ nerveQCat D}
    (hF : ∀ x ∈ P, F.hom.app _ x ∈ nerveVertices Q) {X : SSet.{u + 1}}
    (α : X ⟶ (InfinityCat.fullSubcomplex C.obj P : SSet.{u + 1}))
    {A : (InfinityCat.fullSubcomplex C.obj P : SSet.{u + 1}).Subcomplex}
    (hα : Subcomplex.range α ≤ A)
    (h : Subcomplex.range (A.ι ≫ (InfinityCat.fullSubcomplex C.obj P).ι ≫ F.hom) ≤
      InfinityCat.fullSubcomplex (nerve D) (nerveVertices Q)) :
    Subcomplex.lift α hα ≫ Subcomplex.lift
        (A.ι ≫ (InfinityCat.fullSubcomplex C.obj P).ι ≫ F.hom) h ≫ fullToNerve Q =
      α ≫ (fullQCatMap F hF).hom ≫ fullToNerve Q :=
  rfl

/-- Components of values followed by a left adjoint of the presheaves of points are left adjoint
to the embedding of commutative algebras as discrete animated algebras. -/
theorem nonempty_adjunction_ofAlgebraFunctor
    {T : (AlgebraPresheaf.IsProductPreserving k).FullSubcategory ⥤ CommAlgCat.{u} k}
    (adj : T ⊣ AlgebraPresheaf.toPresheaves k) :
    Nonempty (InfinityCat.Adjunction (componentsModel k ≫ nerveQCatMap T) (ofAlgebraQCat k)) := by
  obtain ⟨a⟩ := nonempty_adjunction_values k
  have hG : ∀ x ∈ nerveVertices (AlgebraPresheaf.IsProductPreserving k),
      (discreteValues k).hom.app _ x ∈ animatedVertices k := fun x hx => by
    change IsProductPreservingAlgebra k (SSet.homOfVertex _)
    exact (discreteValues_vertex k x).symm ▸ isProductPreservingAlgebra_discrete k hx
  obtain ⟨b⟩ := InfinityCat.Adjunction.nonempty_comp (a.restrict (componentsValues_mem k) hG)
    (InfinityCat.Adjunction.ofIso
      (toProductPreserving k) (ofProductPreserving k)
      (fullToNerve_nerveToFull _) (nerveToFull_fullToNerve _))
  obtain ⟨c⟩ := nonempty_adjunction_nerveQCatMap adj
  have hR : nerveQCatMap (AlgebraPresheaf.toPresheaves k) ≫ ofProductPreserving k ≫
      fullQCatMap (discreteValues k) hG = ofAlgebraQCat k := by
    apply ObjectProperty.hom_ext
    refine (cancel_mono
      (InfinityCat.fullSubcomplex (presheafQCat k).obj (animatedVertices k)).ι).1 ?_
    refine Eq.trans ?_ (ofAlgebraFunctor_ι k).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (fullQCatMap_ι (discreteValues k) hG)))).trans ?_)
    rfl
  exact hR ▸ InfinityCat.Adjunction.nonempty_comp b c

end DerivedGeometry

end
