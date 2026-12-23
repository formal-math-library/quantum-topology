import Canon.Lemmas.DerivedGeometry.EtaleLift.PointsInvertible
import Canon.Lemmas.DerivedGeometry.EtaleLift.PointsNerve
import Canon.Lemmas.DerivedGeometry.EtaleLift.SplitDerivation
import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.StrictArrows

/-!
# All commutative dg algebras, with maps with forms

The construction of the infinity-category of semifree algebras makes sense for every commutative
dg algebra: a simplex of maps from `A` to `B` is a family of maps `A ⊗ Ω(Δⁿ) ⟶ B ⊗ Ω(Δⁿ)` that
fixes the forms.  The functor of points still gives a map to animated algebras, which extends
`toAnimated`.  Over a `ℚ`-algebra it inverts the maps of connective algebras bijective on homology,
so strict diagrams of connective algebras and their resolutions give equivalent diagrams of
animated algebras.

## Main definitions and results

* `DerivedGeometry.formsNerve k`: the coherent nerve of all algebras.
* `DerivedGeometry.formsToAnimated k`: the map to animated algebras.
* `DerivedGeometry.semifreeToFormsNerve_formsToAnimated`: it extends `toAnimated`.
* `DerivedGeometry.strictDiagram D`: the diagram of animated algebras of a strict diagram.
* `DerivedGeometry.areNaturallyEquivalent_strictDiagram`: invariance under natural maps bijective
  on homology.
* `DerivedGeometry.areNaturallyEquivalent_resolvedDiagram`: the comparison with resolutions.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SimplicialCategory InfinityCat.FunctorNerve

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The simplicial category of all commutative dg algebras, with maps that fix the forms. -/
def formsAlgebras : InfinityCat.SimplicialSubcategory
    (SimplicialObject (CommDGAlgCat.{u} k)) (CommDGAlgCat.{u} k) where
  obj R := tensorForms R
  hom R S := mapsUnderForms R S
  id_mem _ _ _ := Category.comp_id _
  comp_mem {R S T d a b} ha hb n θ := by
    show _ ≫ a.app n θ ≫ b.app n θ = _
    rw [← Category.assoc, ha n θ]
    exact hb n θ

/-- The objects of the simplicial category of all algebras. -/
abbrev FormsObj : Type (u + 1) :=
  (formsAlgebras k).Obj

/-- The coherent nerve of all commutative dg algebras. -/
abbrev formsNerve : SSet.{u + 1} :=
  SimplicialNerve (FormsObj k)

/-- The algebras and their maps, inside the simplicial category. -/
def toFormsObj : CommDGAlgCat.{u} k ⥤ FormsObj k where
  obj R := R
  map f := ⟨tensorFormsHom f, fun d _ => formsIncl_tensorFormsHom f d⟩
  map_id R := Subtype.ext (tensorFormsHom_id R)
  map_comp f g := Subtype.ext (tensorFormsHom_comp f g)

/-- The functor of points of all algebras. -/
def formsPoints : FormsObj k ⥤ ((PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}) where
  obj X := cyclePoints X
  map {X Y} f :=
    { app := fun a => pointsHom f.1 (𝟙 a)
      naturality := fun a b g => by rfl }
  map_id X := by rfl
  map_comp f g := by rfl

variable {k} in
/-- On a map of algebras it is the map of points. -/
theorem formsPoints_map_toFormsObj {R S : CommDGAlgCat.{u} k} (f : R ⟶ S) :
    (formsPoints k).map ((toFormsObj k).map f) = cyclePointsMap f := by
  rfl

/-- The simplicial functor on a thickened order given by a simplex of algebras and a chain of
polynomial algebras. -/
def formsPairingFunctor {J : Type u} [LinearOrder J]
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) (FormsObj k))
    (x : J ⥤ (PolynomialAlgebraCat k)ᵒᵖ) :
    EnrichedFunctor SSet.{u} (SimplicialThickening J) InfinityCat.Kan.{u} where
  obj i := (cyclePoints (S.obj i)).obj (x.obj i.as)
  map i j :=
    { app := fun d => ↾fun (σ : ComposableArrows (i ⟶ j) d.unop.len) =>
        pointsMap ((S.map i j).app d σ).1
          (x.map (homOfLE (SimplicialThickening.Path.le (σ.obj 0))))
      naturality := fun d d' g => by
        ext σ
        have h := NatTrans.naturality_apply (S.map i j) g σ
        show pointsMap ((S.map i j).app d' ((i ⟶[SSet] j).map g σ)).1 _ = _
        rw [h]
        rfl }
  map_id i := by
    apply (SSet.unitHomEquiv _).injective
    show pointsMap ((S.map i i).app (op ⦋0⦌) ((eId SSet i).app (op ⦋0⦌) PUnit.unit)).1 _ = _
    have h := congrArg (fun t => (SSet.unitHomEquiv _ t)) (S.map_id i)
    refine Eq.trans (congrArg₂ (fun φ f => pointsMap φ f) (congrArg Subtype.val h)
      (show x.map (homOfLE le_rfl) = 𝟙 (x.obj i.as) from x.map_id _)) ?_
    rfl
  map_comp i j l := by
    ext d ⟨σ, τ⟩
    have hij : i.as ≤ j.as := SimplicialThickening.Path.le (σ.obj 0)
    have hjl : j.as ≤ l.as := SimplicialThickening.Path.le (τ.obj 0)
    show pointsMap ((S.map i l).app d ((eComp SSet i j l).app d (σ, τ))).1
      (x.map (homOfLE (hij.trans hjl))) = (sHomComp _ _ _).app d
        (pointsMap ((S.map i j).app d σ).1 (x.map (homOfLE hij)),
          pointsMap ((S.map j l).app d τ).1 (x.map (homOfLE hjl)))
    have h := ConcreteCategory.congr_hom (congr_app (S.map_comp i j l) d)
      ((σ, τ) : ((i ⟶[SSet] j) ⊗ (j ⟶[SSet] l) : SSet.{u}).obj d)
    have hx : x.map (homOfLE (hij.trans hjl)) = x.map (homOfLE hij) ≫ x.map (homOfLE hjl) := by
      rw [← x.map_comp]; rfl
    refine Eq.trans (congrArg₂ (fun φ f => pointsMap φ f) (congrArg Subtype.val h) hx) ?_
    rfl

/-- The pairing of a simplex of algebras and a chain of polynomial algebras. -/
def formsPairing :
    opIndex (PolynomialAlgebraCat k) ⊗ formsNerve k ⟶ SSet.infinityCategoryOfSpaces.{u} where
  app d := ↾fun (y : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) d.unop.len ×
      EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
        (FormsObj k)) =>
    formsPairingFunctor k y.2 (CoherentNerve.down.{u} _ ⋙ y.1 ⋙ AsSmall.down)
  naturality d d' g := by
    ext ⟨x, S⟩
    exact EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => (Category.comp_id _).trans rfl)

/-- The functor of points, into all functors on polynomial algebras. -/
def formsToPresheaves :
    formsNerve k ⟶ (ihom (opIndex (PolynomialAlgebraCat k))).obj
      SSet.infinityCategoryOfSpaces.{u} :=
  curry (formsPairing k)

/-- On chains of maps it is the strict functor of points. -/
theorem ofNerve_formsToPresheaves :
    CoherentNerve.ofNerve (FormsObj k) ≫ formsToPresheaves k =
      nerveMap (formsPoints k) ≫ kanPresheaves (PolynomialAlgebraCat k) := by
  rw [kanPresheaves, ofFunctorNerve, ← curry_natural_right, ← curry_natural_left]
  refine (curry_natural_left _ (formsPairing k)).symm.trans ?_
  refine congrArg curry (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_))
  refine EnrichedFunctor.ext _ (fun i => rfl) (fun i j => (Category.comp_id _).trans ?_)
  ext l σ
  rfl

variable {k} in
/-- The functor of points takes an algebra to a product preserving functor. -/
theorem formsToPresheaves_vertex (v : (formsNerve k) _⦋0⦌) :
    (formsToPresheaves k).app _ v = SSet.diagramVertex (spacesOfFunctor (cyclePoints
      ((v : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) (FormsObj k)).obj
        ⟨⟨0⟩⟩))) := by
  obtain ⟨R, rfl⟩ : ∃ R, (CoherentNerve.ofNerve (FormsObj k)).app (op ⦋0⦌) (ComposableArrows.mk₀ R) = v :=
    ⟨_, (CoherentNerve.eq_ofNerve_zero v).symm⟩
  rw [← kanPresheaves_vertex]
  refine (congrArg (fun F => F.app (op ⦋0⦌) (ComposableArrows.mk₀ R))
    (ofNerve_formsToPresheaves k)).trans ?_
  refine congrArg ((kanPresheaves _).app (op ⦋0⦌)) ?_
  exact ComposableArrows.ext₀ rfl

/-- The map from all algebras to animated algebras by the functor of points. -/
def formsToAnimated : formsNerve k ⟶ animatedAlgebras k :=
  SSet.Subcomplex.lift (formsToPresheaves k) (by
    rintro d _ ⟨y, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    show IsProductPreservingAlgebra k _
    rw [formsToPresheaves_vertex, SSet.homOfVertex_diagramVertex_eq]
    exact ⟨takesToPoint_cyclePoints _, takesToProduct_cyclePoints _⟩)

/-- Semifree algebras among all algebras. -/
def semifreeToForms : EnrichedFunctor SSet.{u} (semifreeAlgebras k).Obj (FormsObj k) where
  obj R := R.1
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := (Category.comp_id _).trans
    ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm

/-- The map of coherent nerves of semifree algebras into all algebras. -/
def semifreeToFormsNerve : DGAlgebra k ⟶ formsNerve k where
  app _ := ↾fun T => EnrichedFunctor.comp SSet T (semifreeToForms k)
  naturality _ _ _ := rfl

/-- The map to animated algebras extends `toAnimated`. -/
theorem semifreeToFormsNerve_formsToAnimated :
    semifreeToFormsNerve k ≫ formsToAnimated k = toAnimated k := by
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (SSet.Subcomplex.ι _))
  rw [← cancel_mono (animatedAlgebras.ι k), Category.assoc]
  refine Eq.trans (congrArg (semifreeToFormsNerve k ≫ ·) (SSet.Subcomplex.lift_ι _ _))
    (Eq.trans ?_ (SSet.Subcomplex.lift_ι _ _).symm)
  refine (curry_natural_left _ _).symm.trans (congrArg curry ?_)
  ext d ⟨x, S⟩
  refine EnrichedFunctor.ext _ (fun i => rfl) (fun i j => (Category.comp_id _).trans ?_)
  ext l σ
  rfl

section Diagrams

variable {k} {J : Type} [SmallCategory J]

attribute [local instance] uliftCategory

/-- The shape, with objects and arrows in the universes of the algebras. -/
abbrev FormsShape (J : Type) : Type (u + 1) :=
  ULiftHom.{u} (ULift.{u + 1} J)

/-- The chains of the shape, in those universes. -/
def shapeChains (J : Type) [SmallCategory J] :
    nerve (AsSmall.{u + 1} J) ⟶ nerve (FormsShape.{u} J) where
  app d := ↾fun x => ((x : ComposableArrows (AsSmall.{u + 1} J) d.unop.len) ⋙ AsSmall.down ⋙
    ULift.upFunctor ⋙ ULiftHom.up :)
  naturality _ _ _ := rfl

/-- A strict diagram of algebras, on the shape in those universes. -/
abbrev downDiagram (D : J ⥤ CommDGAlgCat.{u} k) : FormsShape.{u} J ⥤ FormsObj k :=
  ULiftHom.down ⋙ ULift.downFunctor ⋙ D ⋙ toFormsObj k

/-- The diagram of animated algebras of a strict diagram of algebras. -/
def strictDiagram (D : J ⥤ CommDGAlgCat.{u} k) :
    nerve (AsSmall.{u + 1} J) ⟶ animatedAlgebras k :=
  CoherentNerve.liftedDiagram.{u, u + 1} (D ⋙ toFormsObj k) ≫ formsToAnimated k

/-- The values of the diagram are the animated algebras of the algebras. -/
theorem strictDiagram_app (D : J ⥤ CommDGAlgCat.{u} k) (j : J) :
    (strictDiagram D).app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj j)) =
      (formsToAnimated k).app _ ((CoherentNerve.ofNerve (FormsObj k)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ ((toFormsObj k).obj (D.obj j)))) :=
  congrArg (fun v => (formsToAnimated k).app _ ((CoherentNerve.ofNerve _).app _ v))
    (ComposableArrows.ext₀ rfl)

/-- A strict diagram is the diagram of its functors of points. -/
theorem strictDiagram_ι (D : J ⥤ CommDGAlgCat.{u} k) :
    strictDiagram D ≫ animatedAlgebras.ι k =
      shapeChains J ≫ nerveMap (downDiagram D ⋙ formsPoints k) ≫
        kanPresheaves (PolynomialAlgebraCat k) := by
  have h : CoherentNerve.liftedDiagram.{u, u + 1} (D ⋙ toFormsObj k) =
      shapeChains J ≫ nerveMap (downDiagram D) ≫ CoherentNerve.ofNerve (FormsObj k) :=
    rfl
  rw [strictDiagram, h, Category.assoc, Category.assoc, Category.assoc]
  refine (congrArg (_ ≫ _ ≫ _ ≫ ·) (SSet.Subcomplex.lift_ι _ _)).trans ?_
  rw [ofNerve_formsToPresheaves]
  rfl

/-- The resolutions of a diagram of algebras. -/
def resolvedShapeAlgebras [Algebra ℚ k] (D : J ⥤ CommDGAlgCat.{u} k) : J ⥤ CommDGAlgCat.{u} k where
  obj j := semifreeResolution (D.obj j)
  map f := resolutionMap (D.map f)
  map_id j := (congrArg resolutionMap (D.map_id j)).trans (resolutionMap_id _)
  map_comp f g := (congrArg resolutionMap (D.map_comp f g)).trans (resolutionMap_comp _ _)

/-- The resolved diagram is the strict diagram of the resolutions. -/
theorem resolvedDiagram_eq_strictDiagram [Algebra ℚ k] (D : J ⥤ CommDGAlgCat.{u} k) :
    resolvedDiagram D = strictDiagram (resolvedShapeAlgebras D) := by
  refine Eq.trans (congrArg (CoherentNerve.liftedDiagram.{u, u + 1} (resolvedFunctor D) ≫ ·)
    (semifreeToFormsNerve_formsToAnimated k).symm) ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ formsToAnimated k) ?_)
  ext d x
  refine EnrichedFunctor.ext _ (fun i => rfl) (fun i j => (Category.comp_id _).trans ?_)
  rfl

end Diagrams

section Invertible

attribute [local instance] uliftCategory

variable {k} [Algebra ℚ k]

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces in
/-- A map of connective algebras bijective on homology has an invertible map of functors of
points. -/
theorem IsHomologyBijective.isInvertibleEdge_cyclePointsMap {A B : CommDGAlgCat.{u} k}
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (hB : ∀ i < 0, B.obj.deg i = ⊥) {f : A ⟶ B}
    (hf : IsHomologyBijective f) :
    ((ihom (opIndex (PolynomialAlgebraCat k))).obj
        SSet.infinityCategoryOfSpaces.{u}).IsInvertibleEdge
      ((kanPresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (cyclePointsMap f))) := by
  let cls := InfinityCat.nerveClasses (kanPresheaves (PolynomialAlgebraCat k))
  have iso_iff : ∀ {F G : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}} (η : F ⟶ G),
      ((ihom (opIndex (PolynomialAlgebraCat k))).obj
        SSet.infinityCategoryOfSpaces.{u}).IsInvertibleEdge
          ((kanPresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌) (ComposableArrows.mk₁ η)) ↔
        IsIso (cls.map η) := fun η =>
    SSet.isInvertibleEdge_iff_isIso_homMk ((nerve.edgeMk η).map (kanPresheaves _))
  have hconn : ∀ {C : CommDGAlgCat.{u} k}, (∀ i < 0, C.obj.deg i = ⊥) →
      IsHomologyBijective (resolutionProj C) ∧
        IsIso (cls.map (cyclePointsMap (resolutionProj C))) := fun {C} hC =>
    have hs := surjective_resolutionProj C fun i hi a ha => (Submodule.mem_bot k).1 (hC i hi ▸ ha)
    ⟨isHomologyBijective_of_surjective _ hs (resolutionProj_exists_primitive C),
      (iso_iff _).1 (DerivedGeometry.isInvertibleEdge_cyclePointsMap _ hs
        (resolutionProj_exists_primitive C))⟩
  let R : SemifreeObj k := resolvedAlgebra A
  let S : SemifreeObj k := resolvedAlgebra B
  have hres : IsHomologyBijective (resolutionMap f) :=
    (hconn hB).1.of_trans (by
      rw [resolutionMap_proj]
      exact (hconn hA).1.trans hf)
  have hiso : IsIso (cls.map (cyclePointsMap (resolutionMap f))) := by
    refine (iso_iff _).1 ?_
    have h := (SSet.isInvertibleEdge_iff_isIso_homMk _).2
      ((InfinityCat.isInvertibleEdge_iff_isIso_class _).1 (InfinityCat.IsInvertibleEdge.map
        (hres.isInvertibleEdge (X := R) (Y := S)) (toPresheaves k)))
    have e : ((kanPresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (cyclePointsMap (resolutionMap f)))) =
        ((edgeOfHom R S (homOfMap (resolutionMap f))).map (toPresheaves k)).edge := by
      refine Eq.trans ?_ (congrArg (fun F => F.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (homOfMap (resolutionMap f) : R ⟶ S)))
          (ofNerve_toPresheaves k)).symm
      exact congrArg ((kanPresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌))
        (nerveMap_app_mk₁ (semifreePoints k) (homOfMap (resolutionMap f) : R ⟶ S)).symm
    exact e ▸ h
  have := (hconn hA).2
  have := (hconn hB).2
  refine (iso_iff _).2 ?_
  have h : cls.map (cyclePointsMap (resolutionProj A)) ≫ cls.map (cyclePointsMap f) =
      cls.map (cyclePointsMap (resolutionMap f)) ≫ cls.map (cyclePointsMap (resolutionProj B)) := by
    rw [← cls.map_comp, ← cls.map_comp, ← cyclePointsMap_comp, ← cyclePointsMap_comp,
      resolutionMap_proj]
  have : IsIso (cls.map (cyclePointsMap (resolutionProj A)) ≫ cls.map (cyclePointsMap f)) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left (cls.map (cyclePointsMap (resolutionProj A))) _

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces in
/-- Strict diagrams of connective algebras joined by a natural map bijective on homology give
naturally equivalent diagrams of animated algebras. -/
theorem areNaturallyEquivalent_strictDiagram {J : Type} [SmallCategory J]
    {D D' : J ⥤ CommDGAlgCat.{u} k} (hD : ∀ j, ∀ i < 0, (D.obj j).obj.deg i = ⊥)
    (hD' : ∀ j, ∀ i < 0, (D'.obj j).obj.deg i = ⊥) (η : D ⟶ D')
    (hη : ∀ j, IsHomologyBijective (η.app j)) :
    InfinityCat.AreNaturallyEquivalent (strictDiagram D) (strictDiagram D') := by
  refine InfinityCat.areNaturallyEquivalent_of_comp_ι ?_
  show InfinityCat.AreNaturallyEquivalent (strictDiagram D ≫ animatedAlgebras.ι k)
    (strictDiagram D' ≫ animatedAlgebras.ι k)
  rw [strictDiagram_ι, strictDiagram_ι]
  let α : downDiagram D ⋙ formsPoints k ⟶ downDiagram D' ⋙ formsPoints k :=
    Functor.whiskerRight (Functor.whiskerLeft (ULiftHom.down ⋙ ULift.downFunctor)
      (Functor.whiskerRight η (toFormsObj k))) (formsPoints k)
  refine ⟨shapeChains J ▷ Δ[1] ≫ InfinityCat.nerveHomotopy α ≫
    kanPresheaves (PolynomialAlgebraCat k), ?_, ?_, fun v => ?_⟩
  · rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, InfinityCat.ι₀_nerveHomotopy_assoc]
  · rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, InfinityCat.ι₁_nerveHomotopy_assoc]
  · refine InfinityCat.isInvertibleEdge_mk'_of_isInvertibleEdge ?_
    obtain ⟨j, hj⟩ := nerveEquiv.symm.surjective ((shapeChains J).app _ v)
    rw [lift_whiskerRight_assoc, SSet.const_comp, ← hj, ← Category.assoc, SSet.yonedaEquiv_comp,
      InfinityCat.component_nerveHomotopy α j]
    exact IsHomologyBijective.isInvertibleEdge_cyclePointsMap (hD _) (hD' _) (hη _)

/-- A strict diagram of connective algebras gives the diagram of its resolutions up to natural
equivalence. -/
theorem areNaturallyEquivalent_resolvedDiagram {J : Type} [SmallCategory J]
    (D : J ⥤ CommDGAlgCat.{u} k) (hD : ∀ j, ∀ i < 0, (D.obj j).obj.deg i = ⊥) :
    InfinityCat.AreNaturallyEquivalent (resolvedDiagram D) (strictDiagram D) := by
  rw [resolvedDiagram_eq_strictDiagram]
  refine areNaturallyEquivalent_strictDiagram (fun j i hi => ?_) hD
    { app := fun j => resolutionProj (D.obj j)
      naturality := fun j l f => resolutionMap_proj (D.map f) } fun j =>
    isHomologyBijective_of_surjective _ (surjective_resolutionProj _ fun i hi a ha =>
      (Submodule.mem_bot k).1 (hD j i hi ▸ ha)) (resolutionProj_exists_primitive _)
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree
    (isSemifree_semifreeResolution (D.obj j))
  exact (Submodule.eq_bot_iff _).2 fun a ha => G.eq_zero_of_neg hi ha

end Invertible

end DerivedGeometry

end
