import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.Laft.AlgebraModules
import Canon.Lemmas.DerivedGeometry.Laft.FormsAlgebras

/-!
# Strict diagrams of algebras on categories of any size

A functor from a category to commutative dg algebras gives a diagram of animated algebras on the
nerve of the category.  Over a `ℚ`-algebra natural maps of connective algebras bijective on
homology give naturally equivalent diagrams, and commutative algebras in degree zero give the
discrete embedding.

## Main definitions and results

* `DerivedGeometry.formsDiagram G`: the diagram.
* `DerivedGeometry.areNaturallyEquivalent_formsDiagram`: invariance.
* `DerivedGeometry.areNaturallyEquivalent_formsDiagram_degreeZeroAlgebras`: the discrete embedding.
* `DerivedGeometry.formsFamilyDiagram G`: the family of strict diagrams of a functor to diagrams.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {C : Type (u + 1)} [Category.{u} C]

/-- The diagram of animated algebras of a functor to algebras. -/
def formsDiagram (G : C ⥤ CommDGAlgCat.{u} k) : nerve C ⟶ animatedAlgebras k :=
  nerveMap (G ⋙ toFormsObj k) ≫ CoherentNerve.ofNerve (FormsObj k) ≫ formsToAnimated k

/-- The diagram is that of the functors of points. -/
theorem formsDiagram_ι (G : C ⥤ CommDGAlgCat.{u} k) :
    formsDiagram G ≫ animatedAlgebras.ι k =
      nerveMap (G ⋙ toFormsObj k ⋙ formsPoints k) ≫ kanPresheaves (PolynomialAlgebraCat k) := by
  refine (Category.assoc _ _ _).trans
    ((congrArg (nerveMap (G ⋙ toFormsObj k) ≫ ·) (Category.assoc _ _ _)).trans ?_)
  refine (congrArg (fun g => nerveMap (G ⋙ toFormsObj k) ≫ CoherentNerve.ofNerve _ ≫ g)
    (SSet.Subcomplex.lift_ι _ _)).trans ?_
  rw [ofNerve_formsToPresheaves]
  rfl

/-- Diagrams along functors. -/
theorem nerveMap_formsDiagram {D : Type (u + 1)} [Category.{u} D] (P : D ⥤ C)
    (G : C ⥤ CommDGAlgCat.{u} k) : nerveMap P ≫ formsDiagram G = formsDiagram (P ⋙ G) := by
  rfl

section Family

attribute [local instance] uliftCategory

variable {J : Type} [SmallCategory J]

/-- The family of strict diagrams of a functor to diagrams. -/
def formsFamilyDiagram (G : C ⥤ J ⥤ CommDGAlgCat.{u} k) :
    nerve (AsSmall.{u + 1} J) ⊗ nerve C ⟶ animatedAlgebras k :=
  ({ app := fun d => ↾fun (σ : ComposableArrows (AsSmall.{u + 1} J) d.unop.len ×
        ComposableArrows C d.unop.len) =>
      (Functor.prod' ((shapeChains J).app d σ.1 : ComposableArrows (FormsShape.{u} J) d.unop.len)
        σ.2 : ComposableArrows (FormsShape.{u} J × C) d.unop.len)
     naturality := fun _ _ _ => rfl } :
    nerve (AsSmall.{u + 1} J) ⊗ nerve C ⟶ nerve (FormsShape.{u} J × C)) ≫
      formsDiagram ((ULiftHom.down ⋙ ULift.downFunctor).prod (𝟭 C) ⋙ Functor.uncurry.obj G.flip)

/-- The member of the family at an object. -/
theorem formsFamilyDiagram_at (G : C ⥤ J ⥤ CommDGAlgCat.{u} k) (c : C) :
    lift (𝟙 _) (SSet.const (nerveEquiv.symm c)) ≫ formsFamilyDiagram G =
      strictDiagram (G.obj c) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_
  refine congrArg (fun v => (formsToAnimated k).app d ((CoherentNerve.ofNerve _).app d v))
    (CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine congrArg (toFormsObj k).map ?_
  change (G.obj c).map _ ≫ (G.map (𝟙 c)).app _ = (G.obj c).map _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id]
  rfl

/-- The family at an object of the shape. -/
theorem formsFamilyDiagram_section (G : C ⥤ J ⥤ CommDGAlgCat.{u} k) (j : J) :
    lift (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj j) :
      (nerve (AsSmall.{u + 1} J)) _⦋0⦌)) (𝟙 _) ≫ formsFamilyDiagram G =
      formsDiagram (G.flip.obj j) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_
  refine congrArg (fun v => (formsToAnimated k).app d ((CoherentNerve.ofNerve _).app d v))
    (CategoryTheory.Functor.ext (fun _ => rfl) fun i l f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine congrArg (toFormsObj k).map ?_
  change (G.obj _).map (𝟙 j) ≫ (G.map _).app j = (G.map _).app j
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end Family

variable [Algebra ℚ k]

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces in
/-- A natural map of connective algebras bijective on homology gives naturally equivalent
diagrams. -/
theorem areNaturallyEquivalent_formsDiagram {G G' : C ⥤ CommDGAlgCat.{u} k}
    (hG : ∀ c, ∀ i < 0, (G.obj c).obj.deg i = ⊥) (hG' : ∀ c, ∀ i < 0, (G'.obj c).obj.deg i = ⊥)
    (η : G ⟶ G') (hη : ∀ c, IsHomologyBijective (η.app c)) :
    InfinityCat.AreNaturallyEquivalent (formsDiagram G) (formsDiagram G') := by
  refine InfinityCat.areNaturallyEquivalent_of_comp_ι ?_
  show InfinityCat.AreNaturallyEquivalent (formsDiagram G ≫ animatedAlgebras.ι k)
    (formsDiagram G' ≫ animatedAlgebras.ι k)
  rw [formsDiagram_ι, formsDiagram_ι]
  let α : G ⋙ toFormsObj k ⋙ formsPoints k ⟶ G' ⋙ toFormsObj k ⋙ formsPoints k :=
    Functor.whiskerRight η (toFormsObj k ⋙ formsPoints k)
  refine ⟨InfinityCat.nerveHomotopy α ≫ kanPresheaves (PolynomialAlgebraCat k), ?_, ?_, fun v => ?_⟩
  · rw [InfinityCat.ι₀_nerveHomotopy_assoc]
  · rw [InfinityCat.ι₁_nerveHomotopy_assoc]
  · refine InfinityCat.isInvertibleEdge_mk'_of_isInvertibleEdge ?_
    obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective v
    rw [← Category.assoc, SSet.yonedaEquiv_comp, InfinityCat.component_nerveHomotopy α c]
    exact IsHomologyBijective.isInvertibleEdge_cyclePointsMap (hG _) (hG' _) (hη _)

variable (k) in
/-- The diagram of commutative algebras in degree zero is the discrete embedding. -/
theorem areNaturallyEquivalent_formsDiagram_degreeZeroAlgebras :
    InfinityCat.AreNaturallyEquivalent (formsDiagram (degreeZeroAlgebras k))
      (animatedAlgebras.ofAlgebraFunctor k) := by
  have h := areNaturallyEquivalent_formsDiagram (G := resolvedAlgebras k)
    (G' := degreeZeroAlgebras k)
    (fun R i hi => (Submodule.eq_bot_iff _).2 fun a ha =>
      eq_zero_of_isSemifree_of_neg (isSemifree_resolvedAlgebras k R) i hi a ha)
    (fun R i hi => (Submodule.eq_bot_iff _).2 fun a ha =>
      CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) (A := R) hi.ne ha)
    (resolvedAlgebrasProj k) fun R =>
      isHomologyBijective_of_surjective _ (surjective_resolutionProj _ fun _ hi _ ha =>
        CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) (A := R) hi.ne ha)
        (resolutionProj_exists_primitive _)
  have e : formsDiagram (resolvedAlgebras k) = resolvedPoints k ≫ toAnimated k := by
    rw [← semifreeToFormsNerve_formsToAnimated, formsDiagram, resolvedPoints]
    simp only [← Category.assoc]
    congr 1
  have : SSet.Quasicategory (animatedAlgebras k : SSet.{u + 1}) := animatedAlgebras.quasicategory k
  exact h.symm.trans (e ▸ areNaturallyEquivalent_resolvedPoints_toAnimated k)

end DerivedGeometry

end
