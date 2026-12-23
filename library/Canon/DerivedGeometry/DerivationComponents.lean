import Canon.DerivedGeometry.Derivation
import Canon.Lemmas.DerivedGeometry.Cotangent.SquareZeroTriangle
import Canon.Lemmas.InfinityCat.FunctorNerve
import Canon.Lemmas.InfinityCat.SpacesComponents

/-!
# Connected components of animated algebras, modules and derivations

Taking connected components value by value turns a functor to spaces into a presheaf of sets, so
an animated algebra or a pair has a presheaf of components, and a derivation gives maps between
these.

## Main definitions

* `DerivedGeometry.componentsPresheaves C`: connected components, as a map to the nerve of the
  category of presheaves of sets.
* `DerivedGeometry.derivations.componentsBase`, `DerivedGeometry.derivations.componentsValue`:
  the maps that a derivation gives on components.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace DerivedGeometry

section components

variable (C : Type) [Category.{u} C]

/-- Connected components, value by value: the map from functors to spaces on the opposite of a
category to the nerve of the category of presheaves of sets on it. -/
noncomputable def componentsPresheaves :
    (ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u} ⟶
      (nerve (Cᵒᵖ ⥤ Type u) : SSet.{u + 1}) :=
  (ihom (opIndex C)).map InfinityCat.componentsMap ≫
    InfinityCat.FunctorNerve.toFunctorNerve Cᵒᵖ (Type u)

variable {C}

/-- The presheaf of components of a functor to spaces: its value at an object is the set of
connected components of the space there. -/
noncomputable def componentsOfVertex
    (F : ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌) : Cᵒᵖ ⥤ Type u :=
  nerveEquiv ((componentsPresheaves C).app _ F)

/-- Splitting a chain commutes with a functor. -/
theorem splitMap_whiskerRight {A B : Type} [Category.{u} A] [Category.{u} B] (F : A ⥤ B) (m : ℕ) :
    InfinityCat.FunctorNerve.splitMap.{u} A m ≫
        InfinityCat.FunctorNerve.smallNerveMap F ▷ (Δ[m] : SSet.{u + 1}) =
      InfinityCat.FunctorNerve.smallNerveMap ((𝟭 (Fin (m + 1))).prod F) ≫
        InfinityCat.FunctorNerve.splitMap B m := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => rfl)

/-- The components of a restriction are the restriction of the components. -/
theorem componentsOfVertex_pre {D : Type} [Category.{u} D] (G : C ⥤ D)
    (F : ((ihom (opIndex D)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌) :
    componentsOfVertex (((pre (opIndexMap G)).app _).app _ F) = G.op ⋙ componentsOfVertex F := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((pre (opIndexMap G)).naturality InfinityCat.componentsMap) (op ⦋0⦌)) F
  let σ := ((ihom (opIndex D)).map InfinityCat.componentsMap).app (op ⦋0⦌) F
  have h : InfinityCat.FunctorNerve.simplexMap (m := 0)
      (((pre (opIndexMap G)).app (nerve (Type u) : SSet.{u + 1})).app _ σ) =
      InfinityCat.FunctorNerve.smallNerveMap G.op ▷ (Δ[0] : SSet.{u + 1}) ≫
        InfinityCat.FunctorNerve.simplexMap σ := by
    rw [InfinityCat.FunctorNerve.simplexMap, InfinityCat.FunctorNerve.simplexMap,
      ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc,
      ← uncurry_eq]
    rfl
  change (Functor.curry.obj (InfinityCat.FunctorNerve.functorOfMap
    (InfinityCat.FunctorNerve.splitMap Cᵒᵖ 0 ≫ InfinityCat.FunctorNerve.simplexMap (m := 0)
      (((ihom (opIndex C)).map InfinityCat.componentsMap).app _
        (((pre (opIndexMap G)).app _).app _ F))))).obj 0 = _
  rw [show ((ihom (opIndex C)).map InfinityCat.componentsMap).app _
      (((pre (opIndexMap G)).app _).app _ F) =
        ((pre (opIndexMap G)).app (nerve (Type u) : SSet.{u + 1})).app _ σ from e.symm, h,
    ← Category.assoc, splitMap_whiskerRight, Category.assoc,
    InfinityCat.FunctorNerve.functorOfMap_comp]
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

end components

variable {k : Type u} [CommRing k]

/-- The presheaf of components of an animated algebra: at a polynomial algebra, the connected
components of the space of its points there, that is the points of `π₀` of the algebra.

See more: lurie-sag, Remark 25.1.1.3 -/
noncomputable abbrev animatedAlgebras.components (A : (animatedAlgebras k) _⦋0⦌) :
    (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u :=
  componentsOfVertex A.1

/-- The presheaf of components of a pair of an animated algebra and a connective module: the
points of `π₀` of the pair.

See more: lurie-sag, Notation 25.2.1.1 -/
noncomputable abbrev animatedModules.components (X : (animatedModules k) _⦋0⦌) :
    (PolynomialModuleCat k)ᵒᵖ ⥤ Type u :=
  componentsOfVertex X.1

variable (d : (derivations k : SSet.{u + 1}) _⦋0⦌)

/-- The target of the map of a derivation is the algebra of its pair. -/
theorem derivations.map_one :
    (SSet.homOfVertex ((derivationData.map k).app _ d.1)).app _
        (SSet.stdSimplex.obj₀Equiv.symm 1) =
      ((pre (opIndexMap (PolynomialModuleCat.zeroModule k))).app _).app _
        ((derivations.toPair k).app _ d).1 := by
  have h := d.2.1
  refine ((SSet.evalAt_app_eq_homOfVertex_app _ _).symm.trans h.symm).trans ?_
  exact congrArg (fun g => g.app (op ⦋0⦌) ((derivations.toPair k).app _ d))
    (show animatedModules.toAlgebra k ≫ animatedAlgebras.ι k =
      animatedModules.ι k ≫ (pre (opIndexMap (PolynomialModuleCat.zeroModule k))).app _ from
        SSet.Subcomplex.lift_ι _ _)

/-- The edge from the domain copy of the algebra to the square-zero extension. -/
def DerivationShape.derivationEdge : (nerve (ULift.{u} DerivationShape)) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (show (ULift.up (overBase true) : ULift.{u} DerivationShape) ≤
    ULift.up extension from show overBase true ≤ extension from Or.inr Nat.one_lt_two))

theorem derivations.componentsBase_left :
    ((componentsPresheaves (PolynomialAlgebraCat k)).app _
        (SSet.yonedaEquiv (SSet.homOfVertex ((derivationData.map k).app _ d.1)))).left =
      componentsOfVertex (derivations.source d).1 := by
  refine congrArg nerveEquiv ((NatTrans.naturality_apply (componentsPresheaves _)
    (SimplexCategory.δ (1 : Fin 2)).op _).symm.trans (congrArg _ ?_))
  refine ((SSet.yonedaEquiv_symm_app_vertex_zero _).symm.trans ?_)
  rw [Equiv.symm_apply_apply]
  exact (SSet.evalAt_app_eq_homOfVertex_app _ _).symm

theorem derivations.componentsBase_right :
    ((componentsPresheaves (PolynomialAlgebraCat k)).app _
        (SSet.yonedaEquiv (SSet.homOfVertex ((derivationData.map k).app _ d.1)))).right =
      (PolynomialModuleCat.zeroModule k).op ⋙ componentsOfVertex ((derivations.toPair k).app _ d).1 := by
  refine Eq.trans (congrArg nerveEquiv ((NatTrans.naturality_apply (componentsPresheaves _)
    (SimplexCategory.δ (0 : Fin 2)).op _).symm.trans (congrArg _ ?_))) (componentsOfVertex_pre _ _)
  refine ((SSet.yonedaEquiv_symm_app_vertex_one _).symm.trans ?_)
  rw [Equiv.symm_apply_apply]
  exact derivations.map_one d

theorem derivations.componentsValue_left :
    ((componentsPresheaves (PolynomialAlgebraCat k)).app _
        ((SSet.homOfVertex ((derivationData.diagram k).app _ d.1)).app _
          DerivationShape.derivationEdge)).left =
      (PolynomialModuleCat.zeroModule k).op ⋙ componentsOfVertex ((derivations.toPair k).app _ d).1 := by
  refine Eq.trans (congrArg nerveEquiv ((NatTrans.naturality_apply (componentsPresheaves _)
    (SimplexCategory.δ (1 : Fin 2)).op _).symm.trans (congrArg _ ?_))) (componentsOfVertex_pre _ _)
  have h := congrArg (fun F => (SSet.homOfVertex F).app (op ⦋0⦌)
    (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 3))) d.2.2.1
  replace h : (SSet.homOfVertex (((pre DerivationShape.sourceTriangle).app _).app _
      ((derivationData.diagram k).app _ d.1))).app _ (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 3)) =
      (SSet.homOfVertex (((pre (SSet.stdSimplex.σ 1)).app _).app _
        ((derivationData.map k).app _ d.1))).app _ (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 3)) := h
  rw [SSet.homOfVertex_pre_app_vertex, SSet.homOfVertex_pre_app_vertex] at h
  refine Eq.trans ?_ (derivations.map_one d)
  refine Eq.trans ?_ h
  refine (NatTrans.naturality_apply (SSet.homOfVertex ((derivationData.diagram k).app _ d.1))
    (SimplexCategory.δ (1 : Fin 2)).op _).symm.trans (congrArg _ ?_)
  exact ComposableArrows.ext₀ rfl

theorem derivations.componentsValue_right :
    ((componentsPresheaves (PolynomialAlgebraCat k)).app _
        ((SSet.homOfVertex ((derivationData.diagram k).app _ d.1)).app _
          DerivationShape.derivationEdge)).right =
      (PolynomialModuleCat.differentials k).op ⋙ componentsOfVertex ((derivations.toPair k).app _ d).1 := by
  refine Eq.trans (congrArg nerveEquiv ((NatTrans.naturality_apply (componentsPresheaves _)
    (SimplexCategory.δ (0 : Fin 2)).op _).symm.trans (congrArg _ ?_))) (componentsOfVertex_pre _ _)
  have h := congrArg (fun F => (SSet.evalAt (algebraPresheaves k)
    (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 3))).app (op ⦋0⦌) F) d.2.2.2.2
  replace h : (SSet.evalAt (algebraPresheaves k) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 3))).app _
      (((pre DerivationShape.extensionTriangle).app _).app _
        ((derivationData.diagram k).app _ d.1)) =
      (SSet.evalAt (algebraPresheaves k) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 3))).app _
        ((squareZeroTriangle k).app _ ((derivationData.pair k).app _ d.1)) := h
  rw [SSet.evalAt_app_eq_homOfVertex_app, SSet.homOfVertex_pre_app_vertex] at h
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app (squareZeroTriangle_vertex_one k)
    (op ⦋0⦌)) ((derivationData.pair k).app _ d.1)
  refine Eq.trans ?_ ((h.trans h').trans (congrArg (fun g => g.app (op ⦋0⦌)
    ((derivationData.pair k).app _ d.1))
      (SSet.Subcomplex.lift_ι _ _ : animatedModules.trivialSquareZero k ≫ animatedAlgebras.ι k =
        animatedModules.ι k ≫ (pre (opIndexMap (PolynomialModuleCat.differentials k))).app _)))
  refine (NatTrans.naturality_apply (SSet.homOfVertex ((derivationData.diagram k).app _ d.1))
    (SimplexCategory.δ (0 : Fin 2)).op _).symm.trans (congrArg _ ?_)
  exact ComposableArrows.ext₀ rfl

/-- The map on components of the map `f : A ⟶ B` of a derivation, from the components of `A` to
the components of its pair at the zero modules, which are those of `B`.

See more: lurie-sag, Definition 25.3.1.4 -/
noncomputable def derivations.componentsBase :
    animatedAlgebras.components (derivations.source d) ⟶
      (PolynomialModuleCat.zeroModule k).op ⋙
        animatedModules.components ((derivations.toPair k).app _ d) :=
  eqToHom (derivations.componentsBase_left d).symm ≫
    ((componentsPresheaves (PolynomialAlgebraCat k)).app _
      (SSet.yonedaEquiv (SSet.homOfVertex ((derivationData.map k).app _ d.1)))).hom ≫
    eqToHom (derivations.componentsBase_right d)

/-- The value of a derivation on components: a point of `π₀ B` at a polynomial algebra `R` goes to
the components of its pair at `R` with its differentials, that is to a point of
`π₀ B ⊕ π₀ M`.

See more: lurie-sag, Definition 25.3.1.4 -/
noncomputable def derivations.componentsValue :
    (PolynomialModuleCat.zeroModule k).op ⋙
        animatedModules.components ((derivations.toPair k).app _ d) ⟶
      (PolynomialModuleCat.differentials k).op ⋙
        animatedModules.components ((derivations.toPair k).app _ d) :=
  eqToHom (derivations.componentsValue_left d).symm ≫
    ((componentsPresheaves (PolynomialAlgebraCat k)).app _
      ((SSet.homOfVertex ((derivationData.diagram k).app _ d.1)).app _
        DerivationShape.derivationEdge)).hom ≫
    eqToHom (derivations.componentsValue_right d)

variable {f : (animatedAlgebraMaps k) _⦋0⦌} (d₀ : (derivationsOf f) _⦋0⦌)

/-- A derivation `d` of `f : A ⟶ B` into `M` *induces* the map `D : B₀ → M₀` on components, in
identifications `a` of the components of `A` with the points of an algebra `A₀` and `l` of the
components of the pair `(B, M)` with the points of a pair `(B₀, M₀)`, if `f` induces the structure
map of `B₀` and `d` takes a point `φ` of `B₀` at a polynomial algebra to `φ` with the values of
`D` at the images of the variables.

See more: lurie-sag, Definition 25.3.1.4 -/
def derivationsOf.InducesOnComponents {A₀ B₀ M₀ : Type u} [CommRing A₀] [CommRing B₀] [Algebra k A₀]
    [Algebra k B₀] [Algebra A₀ B₀] [IsScalarTower k A₀ B₀] [AddCommGroup M₀] [Module B₀ M₀]
    (a : animatedAlgebras.components (derivationsOf.source d₀) ≅ PolynomialAlgebraCat.points A₀)
    (l : animatedModules.components (derivationsOf.pair d₀) ≅
      PolynomialModuleCat.points B₀ M₀)
    (D : B₀ → M₀) : Prop :=
  (∀ (R : PolynomialAlgebraCat k) x,
    (l.hom.app (op ((PolynomialModuleCat.zeroModule k).obj R))
        ((derivations.componentsBase d₀.1).app (op R) x)).1 =
      (IsScalarTower.toAlgHom k A₀ B₀).comp (a.hom.app (op R) x)) ∧
  ∀ (R : PolynomialAlgebraCat k) y,
    l.hom.app (op ((PolynomialModuleCat.differentials k).obj R))
        ((derivations.componentsValue d₀.1).app (op R) y) =
      ((l.hom.app (op ((PolynomialModuleCat.zeroModule k).obj R)) y).1,
        fun i => D ((l.hom.app (op ((PolynomialModuleCat.zeroModule k).obj R)) y).1
          (MvPolynomial.X i)))

end DerivedGeometry
