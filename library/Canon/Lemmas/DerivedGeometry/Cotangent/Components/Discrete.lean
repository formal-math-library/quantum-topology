import Canon.Lemmas.DerivedGeometry.Cotangent.Components.ShapeMaps
import Canon.Lemmas.DerivedGeometry.Cotangent.DiscreteDerivation

/-!
# The components of the derivation of an ordinary derivation

An `A`-derivation `D : B → M` of ordinary algebras gives a derivation of animated algebras with
discrete values, and this derivation induces `D` on components.

## Main definitions and results

* `DerivedGeometry.discreteDerivationVertex`: the derivation, among those of its map.
* `DerivedGeometry.exists_inducesOnComponents_discreteDerivationVertex`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat InfinityCat.FunctorNerve

noncomputable section

namespace DerivedGeometry

/-- Naming the values of a natural map of sets by the components of their discrete spaces. -/
theorem comp_namedComponents {C : Type*} [Category C] {E : Type u ⥤ Type u} (c : E ≅ 𝟭 (Type u))
    {P Q a b : C ⥤ Type u} (p : a = P ⋙ E) (q : b = Q ⋙ E) (φ : P ⟶ Q) (η : a ⟶ b)
    (h : ComposableArrows.mk₁ η = ComposableArrows.mk₁ (Functor.whiskerRight φ E)) :
    η ≫ (eqToIso q ≪≫ Functor.isoWhiskerLeft Q c ≪≫ Q.rightUnitor).hom =
      (eqToIso p ≪≫ Functor.isoWhiskerLeft P c ≪≫ P.rightUnitor).hom ≫ φ := by
  subst p q
  obtain rfl := mk₁_injective h
  ext X x
  simp

variable {k : Type u} [CommRing k] {A B M : Type u} [CommRing A] [CommRing B] [Algebra k A]
  [Algebra k B] [Algebra A B] [IsScalarTower k A B] [AddCommGroup M] [Module B M] [Module A M]
  (D : Derivation A B M)

variable (k) in
/-- The derivation of animated algebras of an ordinary derivation, among those of its map. -/
def discreteDerivationVertex : (derivationsOf (discreteDerivationMap k D)) _⦋0⦌ :=
  ⟨discreteDerivation k D, (vertex_mem_fibre_iff _ _ _).2 rfl⟩

/-- The components of the diagram of the derivation of `D` are the maps of points with the
components of discrete spaces taken. -/
theorem componentsDiagram_discreteDerivation :
    derivations.componentsDiagram (discreteDerivation k D) =
      shapeNerve D ≫ nerveMap ((Functor.whiskeringRight (PolynomialAlgebraCat k)ᵒᵖ (Type u)
        (Type u)).obj (discreteKanComplex ⋙ componentsFunctor)) := by
  rw [derivations.componentsDiagram,
    show SSet.homOfVertex ((derivationData.diagram k).app _ (discreteDerivation k D).1) =
      shapeDiagram D from SSet.homOfVertex_diagramVertex_eq _, shapeDiagram, Category.assoc]
  exact congrArg (_ ≫ ·) (discretePresheaves_components _)

/-- The arrow of components of the derivation of `D` between two vertices of its shape. -/
theorem componentsDiagram_discreteDerivation_arrow {x y : DerivationShape} (h : x ≤ y) :
    (derivations.componentsDiagram (discreteDerivation k D)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (derivations.arrow h)) =
      ComposableArrows.mk₁
        (Functor.whiskerRight (shapeMap D x y h) (discreteKanComplex ⋙ componentsFunctor)) := by
  rw [componentsDiagram_discreteDerivation]
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The components of the pair of the derivation of `D` are the points, seen in discrete
spaces. -/
theorem pairComponents_discreteDerivation :
    animatedModules.components ((derivations.toPair k).app _ (discreteDerivation k D)) =
      PolynomialModuleCat.points B M ⋙ discreteKanComplex ⋙ componentsFunctor := by
  have h : spacesOfFunctor (PolynomialModuleCat.points (k := k) B M ⋙ discreteKanComplex) ≫
      componentsMap =
        mapOfFunctor (PolynomialModuleCat.points (k := k) B M ⋙ discreteKanComplex ⋙
          componentsFunctor) := by
    ext n x
    exact CoherentNerve.toNerveApp_ofOrderFunctor _ _ _
  refine (componentsOfVertex_diagramVertex _).trans ?_
  exact (congrArg functorOfMap h).trans (functorOfMap_mapOfFunctor _)

/-- The map on components of the derivation of `D` is that of the algebras. -/
theorem componentsBase_discreteDerivationVertex :
    ComposableArrows.mk₁ (derivations.componentsBase (discreteDerivation k D)) =
      ComposableArrows.mk₁ (Functor.whiskerRight (structureMap k A B M)
        (discreteKanComplex ⋙ componentsFunctor)) :=
  (derivations.arrow_base (discreteDerivation k D) true).symm.trans
    (componentsDiagram_discreteDerivation_arrow D (x := .base) (y := .overBase true)
      (Or.inr Nat.zero_lt_one))

/-- The value on components of the derivation of `D` is `D` on the points. -/
theorem componentsValue_discreteDerivationVertex :
    ComposableArrows.mk₁ (derivations.componentsValue (discreteDerivation k D)) =
      ComposableArrows.mk₁ (Functor.whiskerRight (derivationMap (k := k) D)
        (discreteKanComplex ⋙ componentsFunctor)) :=
  (derivations.arrow_value (discreteDerivation k D)).symm.trans
    (componentsDiagram_discreteDerivation_arrow D (x := .overBase true) (y := .extension)
      (Or.inr Nat.one_lt_two))

/-- Naming the values commutes with natural maps between restrictions. -/
theorem comp_namedComponents_restrict {C C' : Type*} [Category C] [Category C'] (F : C ⥤ C')
    {E : Type u ⥤ Type u} (c : E ≅ 𝟭 (Type u)) {Q X : C' ⥤ Type u} (q : X = Q ⋙ E)
    {P a : C ⥤ Type u} (p : a = P ⋙ E) (φ : P ⟶ F ⋙ Q) (η : a ⟶ F ⋙ X)
    (h : ComposableArrows.mk₁ η = ComposableArrows.mk₁ (Functor.whiskerRight φ E)) :
    η ≫ Functor.whiskerLeft F (eqToIso q ≪≫ Functor.isoWhiskerLeft Q c ≪≫ Q.rightUnitor).hom =
      (eqToIso p ≪≫ Functor.isoWhiskerLeft P c ≪≫ P.rightUnitor).hom ≫ φ := by
  subst q
  exact (congrArg (η ≫ ·) (by ext R x; simp)).trans (comp_namedComponents c p rfl φ η h)

/-- Naming the values commutes with natural maps between two restrictions of one functor. -/
theorem comp_namedComponents_restrict₂ {C C' : Type*} [Category C] [Category C'] (F G : C ⥤ C')
    {E : Type u ⥤ Type u} (c : E ≅ 𝟭 (Type u)) {Q X : C' ⥤ Type u} (q : X = Q ⋙ E)
    (φ : F ⋙ Q ⟶ G ⋙ Q) (η : F ⋙ X ⟶ G ⋙ X)
    (h : ComposableArrows.mk₁ η = ComposableArrows.mk₁ (Functor.whiskerRight φ E)) :
    η ≫ Functor.whiskerLeft G (eqToIso q ≪≫ Functor.isoWhiskerLeft Q c ≪≫ Q.rightUnitor).hom =
      Functor.whiskerLeft F (eqToIso q ≪≫ Functor.isoWhiskerLeft Q c ≪≫ Q.rightUnitor).hom ≫
        φ := by
  subst q
  exact (comp_namedComponents_restrict G c rfl (P := F ⋙ Q) rfl φ η h).trans
    (congrArg (· ≫ φ) (by ext R x; simp))

/-- Equations between natural maps show that a derivation induces `D`. -/
theorem inducesOnComponents_of_eq {f : (animatedAlgebraMaps k) _⦋0⦌} (d : (derivationsOf f) _⦋0⦌)
    {a : animatedAlgebras.components (derivationsOf.source d) ≅ PolynomialAlgebraCat.points A}
    {l : animatedModules.components (derivationsOf.pair d) ≅ PolynomialModuleCat.points B M}
    (e₀ : derivations.componentsBase d.1 ≫
      Functor.whiskerLeft (PolynomialModuleCat.zeroModule k).op l.hom =
        a.hom ≫ structureMap k A B M)
    (e₁ : derivations.componentsValue d.1 ≫
      Functor.whiskerLeft (PolynomialModuleCat.differentials k).op l.hom =
        Functor.whiskerLeft (PolynomialModuleCat.zeroModule k).op l.hom ≫ derivationMap D) :
    derivationsOf.InducesOnComponents d a l D := by
  refine ⟨fun R x => ?_, fun R y => ?_⟩
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app e₀ (op R)) x
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    exact congrArg Prod.fst h
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app e₁ (op R)) y
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, ConcreteCategory.comp_apply] at h
    exact h

/-- **The derivation of `D` induces `D` on components.** -/
theorem exists_inducesOnComponents_discreteDerivationVertex :
    ∃ a l, derivationsOf.InducesOnComponents (A₀ := A) (B₀ := B) (M₀ := M)
      (discreteDerivationVertex k D) a l D := by
  have hbase := componentsBase_discreteDerivationVertex (k := k) D
  have p : animatedAlgebras.components (derivations.source (discreteDerivation k D)) =
      PolynomialAlgebraCat.points A ⋙ discreteKanComplex ⋙ componentsFunctor :=
    congrArg (fun c => ComposableArrows.obj' c 0) hbase
  let q := pairComponents_discreteDerivation (k := k) D
  let l := eqToIso q ≪≫ Functor.isoWhiskerLeft _ componentsConstantIso ≪≫ Functor.rightUnitor _
  let a := eqToIso p ≪≫ Functor.isoWhiskerLeft _ componentsConstantIso ≪≫ Functor.rightUnitor _
  have e₀ : derivations.componentsBase (discreteDerivation k D) ≫
      Functor.whiskerLeft (PolynomialModuleCat.zeroModule k).op l.hom =
        a.hom ≫ structureMap k A B M :=
    comp_namedComponents_restrict (PolynomialModuleCat.zeroModule k).op componentsConstantIso q p
      (structureMap k A B M) (derivations.componentsBase (discreteDerivation k D)) hbase
  have e₁ : derivations.componentsValue (discreteDerivation k D) ≫
      Functor.whiskerLeft (PolynomialModuleCat.differentials k).op l.hom =
        Functor.whiskerLeft (PolynomialModuleCat.zeroModule k).op l.hom ≫ derivationMap D :=
    comp_namedComponents_restrict₂ (PolynomialModuleCat.zeroModule k).op
      (PolynomialModuleCat.differentials k).op componentsConstantIso q (derivationMap D)
      (derivations.componentsValue (discreteDerivation k D))
      (componentsValue_discreteDerivationVertex D)
  exact ⟨a, l, inducesOnComponents_of_eq D (discreteDerivationVertex k D) e₀ e₁⟩

end DerivedGeometry
