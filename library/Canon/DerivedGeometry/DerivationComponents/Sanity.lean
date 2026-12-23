import Canon.DerivedGeometry.DerivationComponents
import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ComponentsPresheaf
import Canon.Lemmas.DerivedGeometry.Cotangent.DiscreteComponents
import Canon.Lemmas.DerivedGeometry.Cotangent.DiscreteDerivation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Kaehler.Basic

/-!
# Tests of components of animated algebras, pairs and derivations

* An ordinary algebra, or pair, has its points as components, so two or four of them in small
  cases; the components of any animated algebra at one variable carry its algebra `π₀`.
* The derivation of animated algebras of an ordinary derivation induces that derivation on
  components; so partial derivatives and Kähler differentials are induced.
* An induced map is determined by the derivation and obeys the Leibniz rule; the partial
  derivative is not the zero map.
-/

namespace DerivedGeometry.DerivationComponentsSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat.FunctorNerve

variable {k : Type u} [CommRing k]

section components

variable {C : Type} [Category.{u} C]

/-- The components of a functor are the components of its values, as in the construction of
`π₀`. -/
theorem componentsOfVertex_eq
    (F : ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌) :
    componentsOfVertex F = componentsPresheaf (SSet.homOfVertex F) := by
  conv_lhs => rw [← SSet.diagramVertex_homOfVertex_eq F]
  exact componentsOfVertex_diagramVertex _

/-- The components of a functor at an object are those of the space there. -/
theorem componentsOfVertex_obj
    (F : ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌) (a : C) :
    (componentsOfVertex F).obj (op a) = SSet.π₀ (spaceAt (SSet.homOfVertex F) a) := by
  rw [componentsOfVertex_eq]
  rfl

/-- The algebra of components of an animated algebra has the components at one variable as its
underlying set. -/
theorem components_piZero (A : (animatedAlgebras k) _⦋0⦌) :
    ((((animatedAlgebras.piZero k).app (op ⦋0⦌) A).obj (0 : Fin 1) : CommAlgCat.{u} k) : Type u) =
      (animatedAlgebras.components A).obj (op (⟨1⟩ : PolynomialAlgebraCat k)) := by
  rw [animatedAlgebras.components, componentsOfVertex_eq]
  exact congrArg (fun G : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u =>
    G.obj (op (⟨1⟩ : PolynomialAlgebraCat k)))
    (valuesChain_vertex isProductInvariant_componentsFunctor A)

/-- The components of a discrete algebra are its points. -/
noncomputable def componentsOfAlgebraIso (A : Type u) [CommRing A] [Algebra k A] :
    animatedAlgebras.components (animatedAlgebras.ofAlgebra (k := k) A) ≅
      PolynomialAlgebraCat.points A :=
  componentsDiscreteIso (PolynomialAlgebraCat.points A)

/-- The components of an animated algebra take the algebra in no variables to a point and
coproducts to products. -/
theorem components_preserve_products (A : (animatedAlgebras k) _⦋0⦌) :
    AlgebraPresheaf.IsProductPreserving k (animatedAlgebras.components A) := by
  rw [animatedAlgebras.components, componentsOfVertex_eq]
  have h := A.2 (𝟙 _)
  rw [op_id, CategoryTheory.Functor.map_id_apply] at h
  exact isProductPreserving_componentsPresheaf k _ h

/-- The components of a pair at the zero modules are those of its algebra. -/
theorem components_zeroModule (X : (animatedModules k) _⦋0⦌) :
    animatedAlgebras.components ((animatedModules.toAlgebra k).app _ X) =
      (PolynomialModuleCat.zeroModule k).op ⋙ animatedModules.components X :=
  (congrArg componentsOfVertex (show ((animatedModules.toAlgebra k).app _ X).1 =
    ((pre (opIndexMap (PolynomialModuleCat.zeroModule k))).app _).app _ X.1 from rfl)).trans
      (componentsOfVertex_pre _ _)

/-- The components of a pair at the differentials are those of its square-zero extension. -/
theorem components_differentials (X : (animatedModules k) _⦋0⦌) :
    animatedAlgebras.components ((animatedModules.trivialSquareZero k).app _ X) =
      (PolynomialModuleCat.differentials k).op ⋙ animatedModules.components X :=
  (congrArg componentsOfVertex (show ((animatedModules.trivialSquareZero k).app _ X).1 =
    ((pre (opIndexMap (PolynomialModuleCat.differentials k))).app _).app _ X.1 from rfl)).trans
      (componentsOfVertex_pre _ _)

/-- Over the field with two elements, the discrete algebra of the field has two components at one
variable and one at none. -/
theorem card_components_zmod :
    Nat.card ((animatedAlgebras.components (animatedAlgebras.ofAlgebra (k := ZMod 2) (ZMod 2))).obj
        (op ⟨1⟩)) = 2 ∧
      Nat.card ((animatedAlgebras.components (animatedAlgebras.ofAlgebra (k := ZMod 2) (ZMod 2))).obj
        (op ⟨0⟩)) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [Nat.card_congr ((componentsOfAlgebraIso (k := ZMod 2) (ZMod 2)).app _).toEquiv]
    have e : (MvPolynomial (Fin 1) (ZMod 2) →ₐ[ZMod 2] ZMod 2) ≃ ZMod 2 :=
      { toFun := fun φ => φ (MvPolynomial.X 0)
        invFun := fun a => MvPolynomial.aeval fun _ => a
        left_inv := fun φ => MvPolynomial.algHom_ext fun i => by
          rw [Subsingleton.elim i 0]
          exact MvPolynomial.aeval_X _ _
        right_inv := fun a => MvPolynomial.aeval_X _ _ }
    exact (Nat.card_congr e).trans (Nat.card_zmod 2)
  · rw [Nat.card_congr ((componentsOfAlgebraIso (k := ZMod 2) (ZMod 2)).app _).toEquiv]
    let _ : Unique (MvPolynomial (Fin 0) (ZMod 2) →ₐ[ZMod 2] ZMod 2) :=
      { default := MvPolynomial.aeval fun i => i.elim0
        uniq := fun φ => MvPolynomial.algHom_ext fun i => i.elim0 }
    exact Nat.card_unique (α := MvPolynomial (Fin 0) (ZMod 2) →ₐ[ZMod 2] ZMod 2)

/-- The pair of the field with itself has two components at one basis vector and none but the
points at the zero module: the module counts, and only at basis vectors. -/
theorem card_components_pair :
    Nat.card ((animatedModules.components
        (animatedModules.ofModule (k := ZMod 2) (ZMod 2) (ZMod 2))).obj (op ⟨⟨0⟩, 1⟩)) = 2 ∧
      Nat.card ((animatedModules.components
        (animatedModules.ofModule (k := ZMod 2) (ZMod 2) (ZMod 2))).obj (op ⟨⟨0⟩, 0⟩)) = 1 := by
  let _ : Unique (MvPolynomial (Fin 0) (ZMod 2) →ₐ[ZMod 2] ZMod 2) :=
    { default := MvPolynomial.aeval fun i => i.elim0
      uniq := fun φ => MvPolynomial.algHom_ext fun i => i.elim0 }
  have e : animatedModules.components (animatedModules.ofModule (k := ZMod 2) (ZMod 2) (ZMod 2)) ≅
      PolynomialModuleCat.points (ZMod 2) (ZMod 2) :=
    componentsOfModuleIso (k := ZMod 2) (ZMod 2) (ZMod 2)
  constructor <;> rw [Nat.card_congr (e.app _).toEquiv]
  · change Nat.card ((MvPolynomial (Fin 0) (ZMod 2) →ₐ[ZMod 2] ZMod 2) × (Fin 1 → ZMod 2)) = 2
    rw [Nat.card_prod, Nat.card_unique, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    rfl
  · change Nat.card ((MvPolynomial (Fin 0) (ZMod 2) →ₐ[ZMod 2] ZMod 2) × (Fin 0 → ZMod 2)) = 1
    rw [Nat.card_prod, Nat.card_unique, Nat.card_unique]

end components

section discrete

variable {A B M : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B]
  [IsScalarTower k A B] [AddCommGroup M] [Module B M] [Module A M] (D : Derivation A B M)

/-- Components of discrete spaces, as sets. -/
noncomputable abbrev discreteComponents : Type u ⥤ Type u :=
  discreteKanComplex ⋙ InfinityCat.componentsFunctor

/-- Postcomposing presheaves with components of discrete spaces. -/
noncomputable abbrev whiskerComponents :
    ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) ⥤ ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) :=
  (Functor.whiskeringRight _ _ _).obj discreteComponents

/-- The components of a discrete functor, before the points are named. -/
theorem componentsOfVertex_discrete {C : Type} [Category.{u} C] (G : Cᵒᵖ ⥤ Type u) :
    componentsOfVertex (SSet.diagramVertex (spacesOfFunctor (G ⋙ discreteKanComplex))) =
      G ⋙ discreteComponents := by
  have h : spacesOfFunctor (G ⋙ discreteKanComplex) ≫ InfinityCat.componentsMap =
      mapOfFunctor (G ⋙ discreteKanComplex ⋙ InfinityCat.componentsFunctor) := by
    ext d x
    exact CoherentNerve.toNerveApp_ofOrderFunctor _ _ _
  rw [componentsOfVertex_diagramVertex, h, functorOfMap_mapOfFunctor]

theorem discretePresheaves_componentsPresheaves :
    discretePresheaves (PolynomialAlgebraCat k) ≫ componentsPresheaves (PolynomialAlgebraCat k) =
      nerveMap (whiskerComponents (k := k)) :=
  discretePresheaves_components _

/-- The components of the diagram of a derivation. -/
theorem components_shapeDiagram {n : SimplexCategoryᵒᵖ}
    (e : (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}).obj n) :
    (componentsPresheaves (PolynomialAlgebraCat k)).app n
        ((shapeDiagram (k := k) D).app n e) =
      (nerveMap (whiskerComponents (k := k))).app n ((shapeNerve (k := k) D).app n e) := by
  change (discretePresheaves (PolynomialAlgebraCat k) ≫
    componentsPresheaves (PolynomialAlgebraCat k)).app n ((shapeNerve (k := k) D).app n e) = _
  rw [discretePresheaves_componentsPresheaves]

theorem source_discreteDerivation :
    componentsOfVertex (derivations.source (discreteDerivation k D)).1 =
      PolynomialAlgebraCat.points A ⋙ discreteComponents := by
  have e : (derivations.source (discreteDerivation k D)).1 =
      SSet.diagramVertex (spacesOfFunctor
        (PolynomialAlgebraCat.points (k := k) A ⋙ discreteKanComplex)) := by
    change ((SSet.evalAt (animatedAlgebras k) (SSet.stdSimplex.obj₀Equiv.symm 0)).app _
      (discreteDerivationMap k D)).1 = _
    rw [discreteDerivationMap, SSet.evalAt_app_diagramVertex]
    exact (congrArg ((shapeDiagram (k := k) D).app (op ⦋0⦌)) (baseTargetEdge_vertex 0)).trans
      (shapeDiagram_vertex D _)
  rw [e, componentsOfVertex_discrete]

/-- The derivation of `D`, among the derivations of its map. -/
noncomputable def discreteVertex : (derivationsOf (discreteDerivationMap k D)) _⦋0⦌ :=
  ⟨discreteDerivation k D, by
    change _ ∈ (SSet.Subcomplex.ofSimplex (discreteDerivationMap k D)).obj _
    rw [SSet.vertex_mem_ofSimplex_iff]
    rfl⟩

theorem source_components :
    animatedAlgebras.components (derivationsOf.source (discreteVertex (k := k) D)) =
      PolynomialAlgebraCat.points A ⋙ discreteComponents :=
  source_discreteDerivation D

/-- The components of the source of the derivation of `D` are the points of `A`. -/
noncomputable def sourceIso :
    animatedAlgebras.components (derivationsOf.source (discreteVertex (k := k) D)) ≅
      PolynomialAlgebraCat.points A :=
  eqToIso (source_components D) ≪≫
    Functor.isoWhiskerLeft _ InfinityCat.componentsConstantIso ≪≫ Functor.rightUnitor _

theorem pair_components :
    animatedModules.components (derivationsOf.pair (discreteVertex (k := k) D)) =
      PolynomialModuleCat.points B M ⋙ discreteComponents :=
  componentsOfVertex_discrete (PolynomialModuleCat.points B M)

/-- The components of the pair of the derivation of `D` are the points of `(B, M)`. -/
noncomputable def pairIso :
    animatedModules.components (derivationsOf.pair (discreteVertex (k := k) D)) ≅
      PolynomialModuleCat.points B M :=
  eqToIso (pair_components D) ≪≫
    Functor.isoWhiskerLeft _ InfinityCat.componentsConstantIso ≪≫ Functor.rightUnitor _

/-- An edge of a nerve that is the edge of a map gives that map, up to the equalities of ends. -/
theorem hom_of_eq_mk₁ {E : Type*} [Category E] {c : ComposableArrows E 1} {x y : E} {f : x ⟶ y}
    (h : c = ComposableArrows.mk₁ f) {x' y' : E} (p : x' = c.left) (q : c.right = y') :
    eqToHom p ≫ c.hom ≫ eqToHom q =
      eqToHom (p.trans (congrArg ComposableArrows.left h)) ≫ f ≫
        eqToHom ((congrArg ComposableArrows.right h).symm.trans q) := by
  subst h
  rfl

theorem componentsBase_discreteDerivation :
    derivations.componentsBase (discreteVertex (k := k) D).1 =
      eqToHom (source_components D) ≫ whiskerComponents.map (structureMap k A B M) ≫
        eqToHom (congrArg ((PolynomialModuleCat.zeroModule k).op ⋙ ·)
          (pair_components D).symm) := by
  refine hom_of_eq_mk₁ (f := whiskerComponents.map (structureMap k A B M)) ?_ _ _
  rw [show ((derivationData.map k).app _ (discreteVertex (k := k) D).1.1) = _ from
    map_discreteDerivationData D, SSet.homOfVertex_diagramVertex_eq, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply, components_shapeDiagram]
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem componentsValue_discreteDerivation :
    derivations.componentsValue (discreteVertex (k := k) D).1 =
      eqToHom (congrArg ((PolynomialModuleCat.zeroModule k).op ⋙ ·) (pair_components D)) ≫
        whiskerComponents.map (derivationMap D) ≫
        eqToHom (congrArg ((PolynomialModuleCat.differentials k).op ⋙ ·)
          (pair_components D).symm) := by
  refine hom_of_eq_mk₁ (f := whiskerComponents.map (derivationMap D)) ?_ _ _
  change (componentsPresheaves (PolynomialAlgebraCat k)).app _
    ((SSet.homOfVertex (SSet.diagramVertex (shapeDiagram (k := k) D))).app _
      DerivationShape.derivationEdge) = _
  rw [SSet.homOfVertex_diagramVertex_eq, components_shapeDiagram]
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The value on components of the derivation of `D` is `D` on the points, seen in discrete
spaces. -/
theorem componentsValue_discrete :
    HEq (derivations.componentsValue (discreteDerivation k D))
      (Functor.whiskerRight (derivationMap (k := k) D)
        (discreteKanComplex ⋙ InfinityCat.componentsFunctor)) :=
  (heq_of_eq (componentsValue_discreteDerivation D)).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))

/-- The map on components of the derivation of `D` is the structure map on the points. -/
theorem componentsBase_discrete :
    HEq (derivations.componentsBase (discreteDerivation k D))
      (Functor.whiskerRight (structureMap k A B M)
        (discreteKanComplex ⋙ InfinityCat.componentsFunctor)) :=
  (heq_of_eq (componentsBase_discreteDerivation D)).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))

section conjugate

variable {C C' : Type*} [Category C] [Category C'] {E : Type u ⥤ Type u} (c : E ≅ 𝟭 (Type u))
  {Q : C' ⥤ Type u} {X : C' ⥤ Type u} (q : X = Q ⋙ E)

/-- Naming the components commutes with the map of a natural map of sets. -/
theorem name_source {P a : C ⥤ Type u} (p : a = P ⋙ E) (F : C ⥤ C') (φ : P ⟶ F ⋙ Q)
    (η : a ⟶ F ⋙ X)
    (hη : η = eqToHom p ≫ Functor.whiskerRight φ E ≫ eqToHom (congrArg (F ⋙ ·) q.symm))
    (R : C) (x : a.obj R) :
    (eqToIso q ≪≫ Functor.isoWhiskerLeft Q c ≪≫ Q.rightUnitor).hom.app (F.obj R) (η.app R x) =
      φ.app R ((eqToIso p ≪≫ Functor.isoWhiskerLeft P c ≪≫ P.rightUnitor).hom.app R x) := by
  subst hη p q
  simp

/-- The same between two restrictions of one functor. -/
theorem name_value (F F' : C ⥤ C') (φ : F ⋙ Q ⟶ F' ⋙ Q) (η : F ⋙ X ⟶ F' ⋙ X)
    (hη : η = eqToHom (congrArg (F ⋙ ·) q) ≫ Functor.whiskerRight φ E ≫
      eqToHom (congrArg (F' ⋙ ·) q.symm))
    (R : C) (x : X.obj (F.obj R)) :
    (eqToIso q ≪≫ Functor.isoWhiskerLeft Q c ≪≫ Q.rightUnitor).hom.app (F'.obj R) (η.app R x) =
      φ.app R ((eqToIso q ≪≫ Functor.isoWhiskerLeft Q c ≪≫ Q.rightUnitor).hom.app (F.obj R) x) := by
  subst hη q
  simp

end conjugate

/-- The derivation of animated algebras of `D` induces `D` on components. -/
theorem inducesOnComponents :
    derivationsOf.InducesOnComponents (discreteVertex (k := k) D) (sourceIso D) (pairIso D) D := by
  refine ⟨fun R x => ?_, fun R y => ?_⟩
  · have h := name_source InfinityCat.componentsConstantIso (pair_components D)
      (source_components D) (PolynomialModuleCat.zeroModule k).op (structureMap k A B M)
      (derivations.componentsBase (discreteVertex (k := k) D).1)
      (componentsBase_discreteDerivation D) (op R) x
    exact congrArg Prod.fst h
  · exact name_value InfinityCat.componentsConstantIso (pair_components D)
      (PolynomialModuleCat.zeroModule k).op (PolynomialModuleCat.differentials k).op
      (derivationMap D) (derivations.componentsValue (discreteVertex (k := k) D).1)
      (componentsValue_discreteDerivation D) (op R) y

end discrete

/-- Over a polynomial algebra the partial derivatives are induced by a derivation of animated
algebras. -/
theorem pderiv_induced (n : ℕ) :
    let D : Derivation k (MvPolynomial (Fin n) k) (Fin n → MvPolynomial (Fin n) k) :=
      Derivation.mk (LinearMap.pi fun j => (MvPolynomial.pderiv j).toLinearMap)
        (funext fun j => (MvPolynomial.pderiv j).map_one_eq_zero)
        (fun p q => funext fun j => (MvPolynomial.pderiv j).leibniz p q)
    derivationsOf.InducesOnComponents (discreteVertex (k := k) D) (sourceIso D) (pairIso D)
      fun p j => MvPolynomial.pderiv j p :=
  inducesOnComponents _

/-- The Kähler differential is induced by a derivation of animated algebras. -/
theorem kaehler_induced (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] :
    derivationsOf.InducesOnComponents (discreteVertex (k := k) (KaehlerDifferential.D A B))
      (sourceIso (KaehlerDifferential.D A B)) (pairIso (KaehlerDifferential.D A B))
      (KaehlerDifferential.D A B) :=
  inducesOnComponents _

section induced

variable {A₀ B₀ M₀ : Type u} [CommRing A₀] [CommRing B₀] [Algebra k A₀] [Algebra k B₀]
  [Algebra A₀ B₀] [IsScalarTower k A₀ B₀] [AddCommGroup M₀] [Module B₀ M₀]
  {f : (animatedAlgebraMaps k) _⦋0⦌} {d : (derivationsOf f) _⦋0⦌}
  {a : animatedAlgebras.components (derivationsOf.source d) ≅ PolynomialAlgebraCat.points A₀}
  {l : animatedModules.components (derivationsOf.pair d) ≅
    PolynomialModuleCat.points B₀ M₀} {D D' : B₀ → M₀}

/-- A component at the zero module with given values of the variables. -/
theorem exists_component {n : ℕ} (b : Fin n → B₀) :
    ∃ y, ((l.hom.app (op ((PolynomialModuleCat.zeroModule k).obj ⟨n⟩)) y).1 :
      MvPolynomial (Fin n) k →ₐ[k] B₀) = MvPolynomial.aeval b :=
  ⟨l.inv.app _ ((MvPolynomial.aeval b, Fin.elim0) :
      (MvPolynomial (Fin n) k →ₐ[k] B₀) × (Fin 0 → M₀)),
    congrArg Prod.fst (Iso.inv_hom_id_app_apply l _ _)⟩

/-- The map `A₀ → B₀` is determined by the derivation too: inducing is a condition on it. -/
theorem induced_algebraMap_unique (k A₀ B₀ M₀ : Type u) [CommRing k] [CommRing A₀] [CommRing B₀]
    [Algebra k A₀] [Algebra k B₀] [AddCommGroup M₀] [Module B₀ M₀] (s s' : Algebra A₀ B₀)
    (_ : letI := s; IsScalarTower k A₀ B₀) (_ : letI := s'; IsScalarTower k A₀ B₀)
    (f : (animatedAlgebraMaps k) _⦋0⦌) (d : (derivationsOf f) _⦋0⦌)
    (a : animatedAlgebras.components (derivationsOf.source d) ≅ PolynomialAlgebraCat.points A₀)
    (l : animatedModules.components (derivationsOf.pair d) ≅ PolynomialModuleCat.points B₀ M₀)
    (D : B₀ → M₀) (h : letI := s; derivationsOf.InducesOnComponents d a l D)
    (h' : letI := s'; derivationsOf.InducesOnComponents d a l D) :
    s.algebraMap = s'.algebraMap := by
  refine RingHom.ext fun c => ?_
  have e := DFunLike.congr_fun (((h.1 ⟨1⟩ (a.inv.app _
    (MvPolynomial.aeval fun _ => c : MvPolynomial (Fin 1) k →ₐ[k] A₀))).symm).trans
      (h'.1 ⟨1⟩ _)) (MvPolynomial.X (0 : Fin 1))
  have key : (show MvPolynomial (Fin 1) k →ₐ[k] A₀ from a.hom.app _ (a.inv.app (op ⟨1⟩)
      (MvPolynomial.aeval fun _ => c : MvPolynomial (Fin 1) k →ₐ[k] A₀))) (MvPolynomial.X 0) = c :=
    (congrArg (fun φ : MvPolynomial (Fin 1) k →ₐ[k] A₀ => φ (MvPolynomial.X 0))
      (Iso.inv_hom_id_app_apply a _ _)).trans (MvPolynomial.aeval_X _ _)
  exact ((congrArg s.algebraMap key).symm.trans e).trans (congrArg s'.algebraMap key)

/-- The map induced on components is determined by the derivation. -/
theorem induced_unique (h : derivationsOf.InducesOnComponents d a l D)
    (h' : derivationsOf.InducesOnComponents d a l D') : D = D' := by
  funext b
  obtain ⟨y, hy⟩ := exists_component (l := l) (n := 1) fun _ => b
  have e := congrFun (congrArg Prod.snd ((h.2 ⟨1⟩ y).symm.trans (h'.2 ⟨1⟩ y))) (0 : Fin 1)
  simp only [hy] at e
  exact ((congrArg D (MvPolynomial.aeval_X _ _)).symm.trans e).trans
    (congrArg D' (MvPolynomial.aeval_X _ _))

/-- A map induced on components obeys the Leibniz rule. -/
theorem induced_leibniz (h : derivationsOf.InducesOnComponents d a l D) (b c : B₀) :
    D (b * c) = b • D c + c • D b := by
  let g : (⟨1⟩ : PolynomialAlgebraCat k) ⟶ ⟨2⟩ :=
    (MvPolynomial.aeval fun _ : Fin 1 => MvPolynomial.X 0 * MvPolynomial.X 1 :
      MvPolynomial (Fin 1) k →ₐ[k] MvPolynomial (Fin 2) k)
  obtain ⟨y, hy⟩ := exists_component (l := l) (n := 2) ![b, c]
  have e₁ := ConcreteCategory.congr_hom ((derivations.componentsValue d.1).naturality g.op) y
  have e₂ := congrArg (l.hom.app _) e₁
  have e₃ := (h.2 ⟨1⟩ _).symm.trans e₂
  have e₄ := ConcreteCategory.congr_hom (l.hom.naturality
    ((PolynomialModuleCat.differentials k).map g).op) ((derivations.componentsValue d.1).app _ y)
  have e₅ := congrFun (congrArg Prod.snd ((e₃.trans e₄).trans (congrArg
    ((PolynomialModuleCat.points B₀ M₀).map ((PolynomialModuleCat.differentials k).map g).op)
      (h.2 ⟨2⟩ y)))) (0 : Fin 1)
  have e₆ := congrArg Prod.fst (ConcreteCategory.congr_hom (l.hom.naturality
    ((PolynomialModuleCat.zeroModule k).map g).op) y)
  replace e₅ : D ((MvPolynomial.aeval ![b, c] : MvPolynomial (Fin 2) k →ₐ[k] B₀)
      ((show MvPolynomial (Fin 1) k →ₐ[k] MvPolynomial (Fin 2) k from g) (MvPolynomial.X 0))) =
      ∑ j : Fin 2, (MvPolynomial.aeval ![b, c] : MvPolynomial (Fin 2) k →ₐ[k] B₀)
          (MvPolynomial.pderiv j
            ((show MvPolynomial (Fin 1) k →ₐ[k] MvPolynomial (Fin 2) k from g) (MvPolynomial.X 0))) •
        D ((MvPolynomial.aeval ![b, c] : MvPolynomial (Fin 2) k →ₐ[k] B₀) (MvPolynomial.X j)) := by
    rw [← hy]
    exact Eq.trans (congrArg (fun φ => D (φ (MvPolynomial.X (0 : Fin 1)))) e₆).symm e₅
  simp [g, Fin.sum_univ_two] at e₅
  rw [e₅, add_comm]

end induced

/-- The partial derivative is not induced as the zero map. -/
theorem pderiv_not_zero [Nontrivial k] :
    ∃ (D : Derivation k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k)),
      ¬ derivationsOf.InducesOnComponents (discreteVertex (k := k) D) (sourceIso D) (pairIso D) 0 := by
  refine ⟨MvPolynomial.pderiv 0, fun h => ?_⟩
  have e := congrFun (induced_unique h (inducesOnComponents _)) (MvPolynomial.X 0)
  simp at e

end DerivedGeometry.DerivationComponentsSanity
