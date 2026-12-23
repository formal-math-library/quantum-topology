import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteAdjunction
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteReflection
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# Commutative algebras are the discrete animated algebras

The discrete embedding is an equivalence from the nerve of the category of commutative algebras
to the animated algebras with constant values: connected components of the values give a
product-preserving presheaf of sets on polynomial algebras, so an algebra.

## Main definitions and results

* `DerivedGeometry.animatedAlgebras.componentsPresheaves`: components of all values.
* `DerivedGeometry.animatedAlgebras.ofAlgebraToDiscrete`, `isEquivalence_ofAlgebraToDiscrete`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet InfinityCat CoherentNerve FunctorNerve

noncomputable section

namespace DerivedGeometry.animatedAlgebras

/-- Maps to the nerve of a full subcategory are determined by their composites with the
inclusion. -/
theorem nerve_fullSubcategory_hom_ext {D : Type (u + 1)} [Category.{u} D] (P : ObjectProperty D)
    {X : SSet.{u + 1}} {f g : X ⟶ (nerve P.FullSubcategory : SSet.{u + 1})}
    (h : f ≫ nerveMap P.ι = g ≫ nerveMap P.ι) : f = g := by
  have e : ∀ f : X ⟶ (nerve P.FullSubcategory : SSet.{u + 1}),
      f = (f ≫ nerveToFull P) ≫ fullToNerve P := fun f => by
    rw [Category.assoc, nerveToFull_fullToNerve, Category.comp_id]
  rw [e f, e g]
  refine congrArg (· ≫ fullToNerve P) ?_
  rw [← cancel_mono (InfinityCat.fullSubcomplex (nerve D) (nerveVertices P)).ι, Category.assoc,
    Category.assoc, nerveToFull_ι]
  exact h

/-- Naturally equivalent maps out of a product have naturally equivalent transposes. -/
theorem areNaturallyEquivalent_curry {K X C : SSet.{u + 1}} [SSet.Quasicategory C]
    {f g : K ⊗ X ⟶ C} (h : AreNaturallyEquivalent f g) :
    AreNaturallyEquivalent (curry f) (curry g) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  refine ⟨curry ((α_ K X Δ[1]).inv ≫ H), ?_, ?_, fun x => ?_⟩
  · rw [← curry_natural_left, ← h₀]
    exact congrArg curry rfl
  · rw [← curry_natural_left, ← h₁]
    exact congrArg curry rfl
  · rw [← curry_natural_left]
    obtain ⟨I⟩ := isInvertibleEdge_curry_of_components
      ((K ◁ lift (const x) (𝟙 Δ[1])) ≫ (α_ K X Δ[1]).inv ≫ H) fun o => by
        obtain ⟨J⟩ := (hH (o, x)).nonempty_invStruct
        refine ⟨J.ofEq ?_⟩
        refine congrArg (fun φ => SSet.yonedaEquiv φ) ?_
        ext d t
        rfl
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- A map to spaces with constant values is naturally equivalent to the discrete spaces of the
components of its values. -/
theorem areNaturallyEquivalent_componentsMap_discreteMap {X : SSet.{u + 1}}
    (f : X ⟶ SSet.infinityCategoryOfSpaces.{u})
    (hf : ∀ z : X _⦋0⦌, IsConstantSpace (spaceObj (f.app _ z))) :
    AreNaturallyEquivalent f (f ≫ componentsMap.{u} ≫ discreteMap.{u}) := by
  refine ⟨(f ▷ Δ[1]) ≫ componentsTransformation.{u}, ?_, ?_, fun z => ?_⟩
  · refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ componentsTransformation.{u})
      (ι₀_comp f)).trans (Category.assoc _ _ _))).trans ?_
    exact (congrArg (f ≫ ·) ι₀_componentsTransformation.{u}).trans (Category.comp_id _)
  · refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ componentsTransformation.{u})
      (ι₁_comp f)).trans (Category.assoc _ _ _))).trans ?_
    exact congrArg (f ≫ ·) ι₁_componentsTransformation.{u}
  · have := hf z
    let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
      InfinityCat.Kan.{u} := f.app _ z
    refine isInvertibleEdge_of_edge_eq
      (f := (nerve.edgeMk (componentsUnit (spaceObj (f.app _ z)))).map
        (ofNerve InfinityCat.Kan.{u}))
      ?_ ((isInvertibleEdge_edgeMk_of_isIso _).map _)
    refine ((transformation_app_edge (C := InfinityCat.Kan.{u}) (D := InfinityCat.Kan.{u})
      (F₀ := EnrichedFunctor.id SSet.{u} InfinityCat.Kan.{u}) (F₁ := discreteComponents.{u})
      componentsUnit isNatural_componentsUnit S).symm).trans ?_
    exact congrArg₂ (fun x t => componentsTransformation.{u}.app (op ⦋1⦌) (x, t))
      ((NatTrans.naturality_apply f (SimplexCategory.σ (0 : Fin 1)).op z).symm.trans
        (congrArg (fun h => f.app (op ⦋1⦌) (X.map h z))
          (Quiver.Hom.unop_inj (Subsingleton.elim _ _))))
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)

variable (k : Type u) [CommRing k]

/-- Connected components of all values, as a map to the nerve of presheaves of sets on polynomial
algebras. -/
def componentsPresheaves : animatedAlgebras k ⟶
    (nerve ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) : SSet.{u + 1}) :=
  animatedAlgebras.ι k ≫ (componentsValues k).hom

/-- Components of all values as a transpose. -/
theorem componentsPresheaves_eq_curry : componentsPresheaves k =
    curry (evaluation k ≫ componentsMap.{u}) ≫ toFunctorNerve _ _ := by
  change animatedAlgebras.ι k ≫ (ihom (opIndex (PolynomialAlgebraCat k))).map componentsMap.{u} ≫
    toFunctorNerve _ _ = _
  rw [curry_natural_right, evaluation, curry_uncurry, Category.assoc]

/-- The presheaves of components preserve products at every vertex. -/
theorem isProductPreserving_componentsPresheaves_vertex (a : (animatedAlgebras k) _⦋0⦌) :
    AlgebraPresheaf.IsProductPreserving k
      (nerveEquiv ((componentsPresheaves k).app (op ⦋0⦌) a)) := by
  exact (componentsValues_vertex k ((animatedAlgebras.ι k).app _ a)).symm ▸
    isProductPreserving_componentsPresheaf k _
      ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 a.2)

/-- Components of the values of the animated algebras with constant values, as product-preserving
presheaves. -/
def discreteToPresheaves : (discretePart k : SSet.{u + 1}) ⟶
    (nerve (AlgebraPresheaf.IsProductPreserving k).FullSubcategory : SSet.{u + 1}) :=
  Subcomplex.lift ((discretePart k).ι ≫ componentsPresheaves k)
    (range_le_fullSubcomplex _ fun x => isProductPreserving_componentsPresheaves_vertex k x.1) ≫
    fullToNerve _

/-- An algebra as a discrete animated algebra lies in the discrete part. -/
theorem range_ofAlgebraFunctor_le :
    Subcomplex.range (ofAlgebraFunctor k) ≤ discretePart k := by
  rintro d _ ⟨x, rfl⟩ v o
  rw [← NatTrans.naturality_apply]
  generalize (nerve (CommAlgCat.{u} k)).map v.op x = y
  obtain ⟨A, rfl⟩ : ∃ A, y = ComposableArrows.mk₀ A := ⟨_, ComposableArrows.ext₀ rfl⟩
  obtain ⟨a, rfl⟩ : ∃ a, o = opVertex a :=
    ⟨(AsSmall.down.obj (o.obj 0)).unop, ComposableArrows.ext₀ rfl⟩
  have e : evaluation k = uncurry (animatedAlgebras.ι k) := rfl
  change IsConstantSpace (spaceObj (((opIndex (PolynomialAlgebraCat k) ◁ ofAlgebraFunctor k) ≫
    evaluation k).app _ (opVertex a, ComposableArrows.mk₀ A)))
  rw [e, ← uncurry_natural_left]
  change IsConstantSpace (spaceObj ((uncurry (curry (algebraPointsMap k))).app _
    (opVertex a, ComposableArrows.mk₀ A)))
  rw [uncurry_curry]
  exact isConstantSpace_discreteKanComplex _

/-- The discrete embedding, with values in the discrete part. -/
def ofAlgebraToDiscrete :
    (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ (discretePart k : SSet.{u + 1}) :=
  Subcomplex.lift (ofAlgebraFunctor k) (range_ofAlgebraFunctor_le k)

/-- The presheaves of components of the discrete spaces of algebra maps. -/
def componentsPoints : CommAlgCat.{u} k ⥤ (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u :=
  AlgebraPresheaf.points k ⋙
    (Functor.whiskeringRight _ _ _).obj (discreteKanComplex ⋙ componentsFunctor)

/-- They are the presheaves of algebra maps. -/
def componentsPointsIso : componentsPoints k ≅ AlgebraPresheaf.points k :=
  NatIso.ofComponents
    (fun A => NatIso.ofComponents
      (fun R => componentsConstantIso.app (((AlgebraPresheaf.points k).obj A).obj R))
      fun f => componentsConstantIso.hom.naturality (((AlgebraPresheaf.points k).obj A).map f))
    fun g => NatTrans.ext (funext fun R =>
      componentsConstantIso.hom.naturality (((AlgebraPresheaf.points k).map g).app R))

/-- They preserve products. -/
theorem isProductPreserving_componentsPoints (A : CommAlgCat.{u} k) :
    AlgebraPresheaf.IsProductPreserving k ((componentsPoints k).obj A) := by
  have h := isProductPreserving_componentsPresheaf k
    (spacesOfFunctor (pointsFunctor (k := k) A))
    ⟨takesToPoint_pointsFunctor A, takesToProduct_pointsFunctor A⟩
  rw [componentsPresheaf] at h
  have e : spacesOfFunctor (pointsFunctor (k := k) A) ≫ componentsMap.{u} =
      mapOfFunctor ((componentsPoints k).obj A) := by
    ext d x
    exact toNerveApp_ofOrderFunctor _ _ _
  rwa [e, functorOfMap_mapOfFunctor] at h

/-- The presheaves of components of the discrete embedding. -/
theorem ofAlgebraToDiscrete_discreteToPresheaves :
    ofAlgebraToDiscrete k ≫ discreteToPresheaves k =
      nerveMap ((AlgebraPresheaf.IsProductPreserving k).lift (componentsPoints k)
        (isProductPreserving_componentsPoints k)) := by
  have hc : (opIndex (PolynomialAlgebraCat k) ◁ ofAlgebraFunctor k) ≫ evaluation k ≫
      componentsMap.{u} = (opIndex (PolynomialAlgebraCat k) ◁ nerveMap (componentsPoints k)) ≫
        evalNerve _ _ := by
    rw [evaluation, ← uncurry_natural_left_assoc]
    change uncurry (curry (algebraPointsMap k)) ≫ _ = _
    rw [uncurry_curry]
    ext d ⟨x, y⟩
    refine (toNerveApp_ofOrderFunctor _ _ _).trans ?_
    refine CategoryTheory.Functor.hext (fun i => rfl) fun i j f => heq_of_eq ?_
    refine Eq.trans ?_ (componentsFunctor.map_comp (discreteKanComplex.map
      (((AlgebraPresheaf.points k).map (y.map f)).app _))
      (discreteKanComplex.map (((AlgebraPresheaf.points k).obj _).map
        (AsSmall.down.map (x.map f)))))
    rw [← Functor.map_comp]
    refine congrArg (fun g => componentsFunctor.map (discreteKanComplex.map g)) ?_
    ext φ
    rfl
  have hf : ofAlgebraToDiscrete k ≫ discreteToPresheaves k ≫
      nerveMap (AlgebraPresheaf.IsProductPreserving k).ι = nerveMap (componentsPoints k) := by
    rw [discreteToPresheaves, Category.assoc, ← nerveToFull_ι, ← Category.assoc (fullToNerve _),
      fullToNerve_nerveToFull, Category.id_comp, Subcomplex.lift_ι, ofAlgebraToDiscrete,
      Subcomplex.lift_ι_assoc,
      componentsPresheaves_eq_curry, ← Category.assoc, ← curry_natural_left, hc,
      curry_natural_left, Category.assoc]
    exact (congrArg (_ ≫ ·) ofFunctorNerve_toFunctorNerve).trans (Category.comp_id _)
  exact nerve_fullSubcategory_hom_ext _ ((Category.assoc _ _ _).trans hf)

/-- The inverse of the discrete embedding. -/
def discreteToAlgebras : (discretePart k : SSet.{u + 1}) ⟶
    (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) :=
  have := AlgebraPresheaf.toPresheaves_isEquivalence k
  discreteToPresheaves k ≫ nerveMap (AlgebraPresheaf.toPresheaves k).inv

/-- An algebra is the algebra of its discrete animated algebra. -/
theorem ofAlgebraToDiscrete_discreteToAlgebras :
    AreNaturallyEquivalent (ofAlgebraToDiscrete k ≫ discreteToAlgebras k) (𝟙 _) := by
  have := AlgebraPresheaf.toPresheaves_isEquivalence k
  let L : CommAlgCat.{u} k ⥤ (AlgebraPresheaf.IsProductPreserving k).FullSubcategory :=
    (AlgebraPresheaf.IsProductPreserving k).lift (componentsPoints k)
      (isProductPreserving_componentsPoints k)
  have e : L ≅ AlgebraPresheaf.toPresheaves k :=
    NatIso.ofComponents
      (fun A => (AlgebraPresheaf.IsProductPreserving k).isoMk ((componentsPointsIso k).app A))
      fun g => ObjectProperty.hom_ext _ ((componentsPointsIso k).hom.naturality g)
  rw [discreteToAlgebras, ← Category.assoc, ofAlgebraToDiscrete_discreteToPresheaves]
  change AreNaturallyEquivalent (nerveMap (L ⋙ (AlgebraPresheaf.toPresheaves k).inv))
    (nerveMap (𝟭 (CommAlgCat.{u} k)))
  exact CoherentNerve.areNaturallyEquivalent_nerveMap
    (Functor.isoWhiskerRight e _ ≪≫ (AlgebraPresheaf.toPresheaves k).asEquivalence.unitIso.symm)

/-- Composing components of values with the discrete spaces is a transpose. -/
theorem componentsPresheaves_discrete :
    (discretePart k).ι ≫ componentsPresheaves k ≫ ofFunctorNerve _ _ ≫
        (ihom (opIndex (PolynomialAlgebraCat k))).map discreteMap.{u} =
      curry ((opIndex (PolynomialAlgebraCat k) ◁ (discretePart k).ι) ≫ evaluation k ≫
        componentsMap.{u} ≫ discreteMap.{u}) := by
  rw [componentsPresheaves_eq_curry, Category.assoc,
    ← Category.assoc (toFunctorNerve _ _) (ofFunctorNerve _ _)]
  refine (congrArg (fun φ => (discretePart k).ι ≫ curry (evaluation k ≫ componentsMap.{u}) ≫
    φ ≫ (ihom (opIndex (PolynomialAlgebraCat k))).map discreteMap.{u})
      toFunctorNerve_ofFunctorNerve).trans ?_
  refine (congrArg (fun φ => (discretePart k).ι ≫ curry (evaluation k ≫ componentsMap.{u}) ≫ φ)
    (Category.id_comp _)).trans ?_
  rw [← curry_natural_right, ← curry_natural_left, Category.assoc]

/-- The inclusion of the discrete part into all functors is a transpose of evaluation. -/
theorem ι_comp_ι_eq_curry : (discretePart k).ι ≫ animatedAlgebras.ι k =
    curry ((opIndex (PolynomialAlgebraCat k) ◁ (discretePart k).ι) ≫ evaluation k) := by
  rw [curry_natural_left, evaluation, curry_uncurry]

/-- Discrete animated algebras are those of their algebras. -/
theorem discreteToAlgebras_ofAlgebraToDiscrete :
    AreNaturallyEquivalent (discreteToAlgebras k ≫ ofAlgebraToDiscrete k) (𝟙 _) := by
  have := AlgebraPresheaf.toPresheaves_isEquivalence k
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have := animatedAlgebras.quasicategory k
  let O := opIndex (PolynomialAlgebraCat k)
  let D' := ofFunctorNerve (PolynomialAlgebraCat k)ᵒᵖ (Type u) ≫ (ihom O).map discreteMap.{u}
  refine areNaturallyEquivalent_of_comp_ι (areNaturallyEquivalent_of_comp_ι ?_)
  have h₁ : ofAlgebraFunctor k ≫ animatedAlgebras.ι k =
      nerveMap (AlgebraPresheaf.points k) ≫ D' :=
    ofAlgebraFunctor_ι k
  have h₂ : AreNaturallyEquivalent
      ((discreteToAlgebras k ≫ ofAlgebraToDiscrete k) ≫ (discretePart k).ι ≫ animatedAlgebras.ι k)
      (discreteToPresheaves k ≫ nerveMap (AlgebraPresheaf.IsProductPreserving k).ι ≫ D') := by
    rw [Category.assoc]
    change AreNaturallyEquivalent
      (discreteToAlgebras k ≫ ofAlgebraFunctor k ≫ animatedAlgebras.ι k) _
    rw [h₁, discreteToAlgebras, Category.assoc]
    change AreNaturallyEquivalent (discreteToPresheaves k ≫
      nerveMap ((AlgebraPresheaf.toPresheaves k).inv ⋙ AlgebraPresheaf.points k) ≫ D') _
    exact ((CoherentNerve.areNaturallyEquivalent_nerveMap (Functor.isoWhiskerRight
      (AlgebraPresheaf.toPresheaves k).asEquivalence.counitIso
      (AlgebraPresheaf.IsProductPreserving k).ι ≪≫ Functor.leftUnitor _)).comp_right D').comp_left _
  have h₃ : discreteToPresheaves k ≫ nerveMap (AlgebraPresheaf.IsProductPreserving k).ι ≫ D' =
      curry ((O ◁ (discretePart k).ι) ≫ evaluation k ≫ componentsMap.{u} ≫ discreteMap.{u}) := by
    rw [← componentsPresheaves_discrete]
    rfl
  rw [h₃] at h₂
  let f := (O ◁ (discretePart k).ι) ≫ evaluation k
  have h₄ : AreNaturallyEquivalent f (f ≫ componentsMap.{u} ≫ discreteMap.{u}) :=
    areNaturallyEquivalent_componentsMap_discreteMap f fun z => by
      exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 z.2.2 z.1
  exact cast (congrArg₂ AreNaturallyEquivalent
    (Category.assoc (discreteToAlgebras k ≫ ofAlgebraToDiscrete k) (discretePart k).ι
      (animatedAlgebras.ι k)).symm
    ((congrArg (· ≫ animatedAlgebras.ι k) (Category.id_comp (discretePart k).ι)).trans
      (ι_comp_ι_eq_curry k)).symm)
    (h₂.trans (areNaturallyEquivalent_curry h₄).symm)

/-- The discrete embedding is an equivalence onto the animated algebras with constant values. -/
theorem isEquivalence_ofAlgebraToDiscrete : IsEquivalence (ofAlgebraToDiscrete k) := by
  have := quasicategory_discretePart k
  exact ⟨inferInstance, this, discreteToAlgebras k,
    (ofAlgebraToDiscrete_discreteToAlgebras k).symm, discreteToAlgebras_ofAlgebraToDiscrete k⟩

end DerivedGeometry.animatedAlgebras
