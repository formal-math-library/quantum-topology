import Canon.Lemmas.DerivedGeometry.AnimatedDG.PiZeroAdjunction
import Canon.Lemmas.DerivedGeometry.RanContractible.ResolutionComponents

/-!
# The components of the animated algebra of a resolution

On the nerve of the category of semifree algebras `π₀` of the associated animated algebras is the
nerve of the functor carried by the components of the spaces of points; on the resolutions of
ordinary algebras this functor is the inclusion of algebras.

## Main definitions and results

* `DerivedGeometry.RanContractible.semifreePiZero`: the functor.
* `DerivedGeometry.RanContractible.ofNerve_piZero`: `π₀` on the nerve of semifree algebras.
* `DerivedGeometry.RanContractible.resolutionPiZeroIso`: `π₀` of the resolutions.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.RanContractible

variable (k : Type u) [CommRing k]

variable {k} in
/-- The map of spaces of points of a map of semifree algebras. -/
private def pointsMap {X Y : (semifreeAlgebras k).Obj} (φ : X ⟶ Y)
    (a : (PolynomialAlgebraCat k)ᵒᵖ) : (cyclePoints X.1).obj a ⟶ (cyclePoints Y.1).obj a :=
  ObjectProperty.homMk
    { app := fun l => ↾fun g => (CommDGAlgCat.degreeZeroCycles.map (φ.1.app l)).hom.comp g
      naturality := fun {l l'} θ => by
        apply ConcreteCategory.hom_ext
        intro g
        refine AlgHom.ext fun r => ?_
        exact congrArg (fun h : (tensorForms X.1).obj l ⟶ (tensorForms Y.1).obj l' =>
          (CommDGAlgCat.degreeZeroCycles.map h).hom
            ((show a.unop.Ring →ₐ[k] (cycleAlgebra X.1).obj l from g) r)) (φ.1.naturality θ) }

/-- A functor respects a composite that is given by name. -/
private theorem map_eq_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {X Y Z : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : h = f ≫ g) : F.map h = F.map f ≫ F.map g :=
  e ▸ F.map_comp f g

variable {k} in
private theorem pointsMap_naturality {X Y : (semifreeAlgebras k).Obj} (φ : X ⟶ Y)
    {a b : (PolynomialAlgebraCat k)ᵒᵖ} (f : a ⟶ b) :
    (cyclePoints X.1).map f ≫ pointsMap φ b = pointsMap φ a ≫ (cyclePoints Y.1).map f :=
  rfl

variable {k} in
private theorem pointsMap_comp {X Y Z : (semifreeAlgebras k).Obj} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (a : (PolynomialAlgebraCat k)ᵒᵖ) : pointsMap (φ ≫ ψ) a = pointsMap φ a ≫ pointsMap ψ a :=
  rfl

variable {k} in
private theorem pointsMap_id (X : (semifreeAlgebras k).Obj) (a : (PolynomialAlgebraCat k)ᵒᵖ) :
    pointsMap (𝟙 X) a = 𝟙 _ :=
  rfl

/-- The components of the spaces of points of a semifree algebra, as a functor. -/
def componentsPoints :
    (semifreeAlgebras k).Obj ⥤ (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u where
  obj X := cyclePoints X.1 ⋙ componentsFunctor
  map {X Y} φ :=
    { app := fun a => componentsFunctor.map (pointsMap φ a)
      naturality := fun a b f => (componentsFunctor.map_comp _ _).symm.trans
        (map_eq_comp componentsFunctor (pointsMap_naturality φ f)) }
  map_id X := NatTrans.ext (funext fun a =>
    (congrArg componentsFunctor.map (pointsMap_id X a)).trans (componentsFunctor.map_id _))
  map_comp φ ψ := NatTrans.ext (funext fun a =>
    map_eq_comp componentsFunctor (pointsMap_comp φ ψ a))

/-- The components of the points of a semifree algebra preserve finite products. -/
theorem isProductPreserving_componentsPoints (X : (semifreeAlgebras k).Obj) :
    AlgebraPresheaf.IsProductPreserving k ((componentsPoints k).obj X) := by
  have h : componentsPresheaf (spacesOfFunctor (cyclePoints X.1)) =
      (componentsPoints k).obj X := by
    refine CategoryTheory.Functor.hext (fun a => rfl) fun a b f => heq_of_eq ?_
    obtain ⟨g, rfl⟩ : ∃ g : b.unop ⟶ a.unop, g.op = f := ⟨f.unop, rfl⟩
    rw [componentsPresheaf_map, spaceMap_spacesOfFunctor]
    rfl
  exact h ▸ isProductPreserving_componentsPresheaf k _
    ⟨takesToPoint_cyclePoints _, takesToProduct_cyclePoints _⟩

/-- The algebra carried by the components of the points of a semifree algebra. -/
def semifreePiZero : (semifreeAlgebras k).Obj ⥤ CommAlgCat.{u} k :=
  (AlgebraPresheaf.IsProductPreserving k).lift (componentsPoints k)
    (isProductPreserving_componentsPoints k) ⋙ AlgebraPresheaf.toAlgebra k

/-- A simplex of the nerve of functors that a map to the maps between nerves gives. -/
private theorem comp_toFunctorNerve_app {A : Type} [Category.{u} A] {D : Type (u + 1)}
    [Category.{u} D] {X Y : SSet.{u + 1}} (α : X ⟶ Y)
    (θ : Y ⟶ (ihom (FunctorNerve.smallNerve.{u} A)).obj (nerve D)) (d : SimplexCategoryᵒᵖ)
    (x : X.obj d) : (α ≫ θ ≫ FunctorNerve.toFunctorNerve A D).app d x =
      Functor.curry.obj (FunctorNerve.functorOfMap (FunctorNerve.splitMap A d.unop.len ≫
        FunctorNerve.simplexMap (m := d.unop.len) (θ.app d (α.app d x)))) :=
  rfl

/-- On the nerve of semifree algebras, components of values are components of points. -/
theorem ofNerve_componentsValues :
    CoherentNerve.ofNerve (semifreeAlgebras k).Obj ≫ DerivedGeometry.toPresheaves k ≫
      (componentsValues k).hom = nerveMap (componentsPoints k) := by
  let θ := DerivedGeometry.toPresheaves k ≫ (ihom (algebraIndex k)).map componentsMap
  refine (congrArg (CoherentNerve.ofNerve (semifreeAlgebras k).Obj ≫ ·)
    (Category.assoc (DerivedGeometry.toPresheaves k) ((ihom (algebraIndex k)).map componentsMap)
      (FunctorNerve.toFunctorNerve _ _)).symm).trans ?_
  ext d x
  let y := (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app d x
  have hσ : FunctorNerve.simplexMap (m := d.unop.len) (θ.app d y) =
      (algebraIndex k ◁ yonedaEquiv.symm y) ≫ pairing k ≫ componentsMap :=
    (congrArg uncurry ((SSet.yonedaEquiv_symm_comp y θ).symm.trans
        (congrArg (yonedaEquiv.symm y ≫ ·)
          (curry_natural_right (pairing k) componentsMap).symm))).trans
      ((uncurry_natural_left _ _).trans (congrArg (_ ≫ ·) (uncurry_curry _)))
  refine (comp_toFunctorNerve_app (CoherentNerve.ofNerve (semifreeAlgebras k).Obj) θ d x).trans
    ((congrArg (fun P => Functor.curry.obj (FunctorNerve.functorOfMap
      (FunctorNerve.splitMap (PolynomialAlgebraCat k)ᵒᵖ d.unop.len ≫ P))) hσ).trans ?_)
  refine Eq.trans ?_ (Functor.curry_obj_uncurry_obj
    ((x : ComposableArrows _ _) ⋙ componentsPoints k))
  refine congrArg Functor.curry.obj (Eq.trans ?_ (FunctorNerve.functorOfMap_mapOfFunctor _))
  refine congrArg FunctorNerve.functorOfMap ?_
  refine NatTrans.ext (funext fun e => ConcreteCategory.hom_ext _ _ fun z => ?_)
  refine CategoryTheory.Functor.hext (fun i => rfl) fun i j f => heq_of_eq ?_
  apply ConcreteCategory.hom_ext
  intro c
  induction c using SSet.π₀.rec with | mk g => rfl

/-- The nerve of a composite. -/
private theorem nerveMap_comp {C D E : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    [Category.{u} E] (F : C ⥤ D) (G : D ⥤ E) :
    (nerveMap F : (nerve C : SSet.{u + 1}) ⟶ _) ≫ nerveMap G = nerveMap (F ⋙ G) :=
  rfl

/-- A map to the nerve of a full subcategory that lies over the nerve of a functor is the nerve of
the functor to the full subcategory. -/
private theorem comp_lift_fullQCatMap {B : SSet.{u + 1}} {C : SSet.QCat.{u + 1}}
    {D E : Type (u + 1)} [Category.{u} D] [Category.{u} E] {P : Set (C.obj _⦋0⦌)}
    {Q : ObjectProperty D} {F : C ⟶ nerveQCat D} (hF : ∀ x ∈ P, F.hom.app _ x ∈ nerveVertices Q)
    (α : (nerve E : SSet.{u + 1}) ⟶ B) (β : B ⟶ C.obj)
    (hβ : Subcomplex.range β ≤ InfinityCat.fullSubcomplex C.obj P) {G : E ⥤ D}
    (hG : ∀ X, Q (G.obj X)) (h : α ≫ β ≫ F.hom = nerveMap G) :
    α ≫ Subcomplex.lift β hβ ≫ (fullQCatMap F hF).hom ≫ fullToNerve Q =
      nerveMap (Q.lift G hG) := by
  have key {ψ : (nerve E : SSet.{u + 1}) ⟶ nerve D} (e : ψ = nerveMap G)
      (hψ : ∀ x : (nerve E : SSet.{u + 1}) _⦋0⦌, Q (nerveEquiv (ψ.app _ x))) :
      toNerveFull Q ψ hψ = nerveMap (Q.lift G hG) := by
    subst e
    rfl
  exact key h fun x => h ▸ hG (nerveEquiv x)

/-- **`π₀` on the nerve of semifree algebras.** -/
theorem ofNerve_piZero :
    CoherentNerve.ofNerve (semifreeAlgebras k).Obj ≫ toAnimated k ≫
      animatedAlgebras.piZero k = nerveMap (semifreePiZero k) := by
  have h : CoherentNerve.ofNerve (semifreeAlgebras k).Obj ≫ toAnimated k ≫
      (componentsModel k).hom = nerveMap ((AlgebraPresheaf.IsProductPreserving k).lift
        (componentsPoints k) (isProductPreserving_componentsPoints k)) :=
    comp_lift_fullQCatMap (componentsValues_mem k) _ (DerivedGeometry.toPresheaves k) _
      (isProductPreserving_componentsPoints k) (ofNerve_componentsValues k)
  rw [piZero_eq]
  exact congrArg (· ≫ nerveMap (AlgebraPresheaf.toAlgebra k)) h

variable {k} [Algebra ℚ k]

/-- The value map is natural in the algebra, on components. -/
theorem componentsValue_resolutionHom {A B : Algebras k} (f : A ⟶ B)
    (a : (PolynomialAlgebraCat k)ᵒᵖ) (c : ((componentsPoints k).obj (resolutionObj A)).obj a) :
    componentsValue (augmentation B) a.unop
        (((componentsPoints k).map (resolutionHom f)).app a c) =
      f.hom.hom.comp (componentsValue (augmentation A) a.unop c) := by
  induction c using SSet.π₀.rec with
  | mk g =>
    exact pointsValue_postcomp (augmentation A) (augmentation B) _ f.hom
      (augmentation_naturality f) a.unop g

/-- The components of the points of the resolution are the points of the algebra. -/
def componentsPointsIso (A : Algebras k) :
    (componentsPoints k).obj ((resolution k).obj A) ≅ (AlgebraPresheaf.points k).obj A.obj :=
  NatIso.ofComponents
    (fun a => Equiv.toIso (Equiv.ofBijective (componentsValue (augmentation A) a.unop)
      (bijective_componentsValue (augmentation A) (resolutionObj A).2 (surjective_augmentation A)
        (augmentation_exists_primitive A) a.unop)))
    fun f => ConcreteCategory.hom_ext _ _ fun c =>
      componentsValue_precomp (augmentation A) f c

variable (k) in
/-- **`π₀` of the resolutions** is the inclusion of algebras, naturally. -/
def resolutionPiZeroIso :
    resolution k ⋙ semifreePiZero k ≅ ObjectProperty.ι _ :=
  Functor.isoWhiskerRight
    (NatIso.ofComponents
      (fun A => (AlgebraPresheaf.IsProductPreserving k).isoMk (componentsPointsIso A))
      fun {A B} f => by
        apply ObjectProperty.hom_ext
        ext a c
        exact componentsValue_resolutionHom f a c :
      resolution k ⋙ (AlgebraPresheaf.IsProductPreserving k).lift (componentsPoints k)
          (isProductPreserving_componentsPoints k) ≅
        ObjectProperty.ι _ ⋙ AlgebraPresheaf.toPresheaves k)
    (AlgebraPresheaf.toAlgebra k) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (AlgebraPresheaf.toAlgebraPointsIso k) ≪≫ Functor.rightUnitor _

variable (k) in
/-- `π₀` on the resolution points is the nerve of a functor that is isomorphic to the inclusion of
algebras by `resolutionPiZeroIso`. -/
theorem resolutionPoints_piZero :
    resolutionPoints k ≫ toAnimated k ≫ animatedAlgebras.piZero k =
      nerveMap (resolution k ⋙ semifreePiZero k) :=
  (Category.assoc (nerveMap (resolution k)) (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
    (toAnimated k ≫ animatedAlgebras.piZero k)).trans
      ((congrArg (nerveMap (resolution k) ≫ ·) (ofNerve_piZero k)).trans
        (nerveMap_comp (resolution k) (semifreePiZero k)))

end DerivedGeometry.RanContractible

end
