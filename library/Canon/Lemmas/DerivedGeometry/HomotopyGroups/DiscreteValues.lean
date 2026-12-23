import Canon.DerivedGeometry.ComponentsInvariant
import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.DerivedGeometry.InvariantAlgebra
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Invariants of discrete animated algebras

The value of an invariant on the discrete animated algebras of a chain of algebras is its value on
the discrete spaces of points, so the algebras of components are the algebras of the chain.
-/

namespace DerivedGeometry.DiscreteValues

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet InfinityCat

noncomputable section

variable {k : Type u} [CommRing k]

/-- The simplex of discrete animated algebras of a chain of algebras. -/
abbrev discreteSimplex {m : SimplexCategoryᵒᵖ}
    (x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj m) : (animatedAlgebras k).obj m :=
  (animatedAlgebras.ofAlgebraFunctor k).app m x

/-- The discrete spaces of points along a chain of algebras. -/
abbrev chainPoints {m : ℕ} (x : ComposableArrows (CommAlgCat.{u} k) m) :
    Fin (m + 1) × (PolynomialAlgebraCat k)ᵒᵖ ⥤ Kan.{u} :=
  Functor.prod' (CategoryTheory.Prod.snd _ _ ⋙ AsSmall.up) (CategoryTheory.Prod.fst _ _ ⋙ x) ⋙
    algebraPoints k

/-- The values of an invariant on discrete animated algebras are its values on the discrete
spaces of points. -/
theorem valuesFunctor_discrete {P : Kan.{u} ⥤ Type u}
    (hP : CoherentNerve.IsConstantOnEdges P) {m : SimplexCategoryᵒᵖ}
    (x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj m) :
    valuesFunctor hP (simplexValues (discreteSimplex x)) = chainPoints x ⋙ P := by
  have h : uncurry (SSet.yonedaEquiv.symm (discreteSimplex x).1) =
      (opIndex (PolynomialAlgebraCat k) ◁ SSet.yonedaEquiv.symm x) ≫ algebraPointsMap k := by
    change uncurry (SSet.yonedaEquiv.symm ((curry (algebraPointsMap k)).app m x)) = _
    rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry]
  refine Eq.trans (congrArg FunctorNerve.functorOfMap ?_)
    (FunctorNerve.functorOfMap_mapOfFunctor (chainPoints x ⋙ P))
  rw [simplexValues, h]
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine (CoherentNerve.toNerveApp_ofOrderFunctor hP d.unop.len _).trans ?_
  exact CategoryTheory.Functor.hext (fun i => rfl) fun i j f => HEq.rfl

/-- The components of the discrete spaces of points are the points. -/
def componentsPointsIso {m : ℕ} (x : ComposableArrows (CommAlgCat.{u} k) m) :
    Functor.curry.obj (chainPoints x ⋙ componentsFunctor) ≅ x ⋙ AlgebraPresheaf.points k :=
  NatIso.ofComponents (fun i => NatIso.ofComponents
    (fun R => componentsConstantIso.app (R.unop.Ring →ₐ[k] x.obj i)) fun {R S} f => by
      ext c
      induction c using π₀.rec with
      | mk a =>
        change (x.map (𝟙 i)).hom.comp
          (AlgHom.comp (show R.unop.Ring →ₐ[k] x.obj i from a) f.unop) =
          AlgHom.comp (show R.unop.Ring →ₐ[k] x.obj i from a) f.unop
        rw [CategoryTheory.Functor.map_id]
        exact AlgHom.id_comp _) fun {i j} g => by
      ext R c
      induction c using π₀.rec with
      | mk a =>
        change (x.map g).hom.comp (AlgHom.comp (show R.unop.Ring →ₐ[k] x.obj i from a) _) =
          (x.map g).hom.comp (show R.unop.Ring →ₐ[k] x.obj i from a)
        exact congrArg (x.map g).hom.comp (AlgHom.comp_id _)

/-- The presheaves of components along discrete animated algebras are the presheaves of points. -/
def componentsChainIso {m : SimplexCategoryᵒᵖ}
    (x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj m) :
    modelChain isProductInvariant_componentsFunctor (discreteSimplex x) ≅
      x ⋙ AlgebraPresheaf.toPresheaves k :=
  ((ObjectProperty.fullyFaithfulι (AlgebraPresheaf.IsProductPreserving k)).whiskeringRight
      (Fin (m.unop.len + 1))).preimageIso
    (X := modelChain isProductInvariant_componentsFunctor (discreteSimplex x))
    (Y := x ⋙ AlgebraPresheaf.toPresheaves k)
    (Functor.curry.mapIso (eqToIso (valuesFunctor_discrete _ x)) ≪≫ componentsPointsIso x)

/-- The algebra of the presheaf of points of an algebra is that algebra. -/
def pointsAlgebraIso :
    AlgebraPresheaf.toPresheaves k ⋙ AlgebraPresheaf.toAlgebra k ≅ 𝟭 (CommAlgCat.{u} k) := by
  refine NatIso.ofComponents (fun A => CommAlgCat.isoMk ?_) fun f => ?_
  · let F := (AlgebraPresheaf.toPresheaves k).obj A
    let asHom (a : AlgebraPresheaf.Carrier F) : MvPolynomial (Fin 1) k →ₐ[k] A := a
    let val (a : AlgebraPresheaf.Carrier F) : A := asHom a (MvPolynomial.X 0)
    have hv : ∀ {n : ℕ} (p : MvPolynomial (Fin n) k) (a : Fin n → AlgebraPresheaf.Carrier F),
        val (AlgebraPresheaf.eval F p a) = MvPolynomial.aeval (fun i => val (a i)) p := by
      intro n p a
      let c : MvPolynomial (Fin n) k →ₐ[k] A := AlgebraPresheaf.combine F a
      have hc : c = MvPolynomial.aeval fun i => val (a i) := by
        refine MvPolynomial.algHom_ext fun i => ?_
        rw [MvPolynomial.aeval_X]
        exact (congrArg c (MvPolynomial.aeval_X _ 0)).symm.trans
          (congrArg val (congrFun (AlgebraPresheaf.coords_combine F a) i))
      exact (congrArg c (MvPolynomial.aeval_X _ 0)).trans (AlgHom.congr_fun hc p)
    refine AlgEquiv.ofBijective
      { toFun := val
        map_one' := (hv _ _).trans (map_one _)
        map_mul' := fun a b => (hv _ _).trans (by simp)
        map_zero' := (hv _ _).trans (map_zero _)
        map_add' := fun a b => (hv _ _).trans (by simp)
        commutes' := fun c => (hv _ _).trans (MvPolynomial.aeval_C _ c) } ?_
    refine ⟨fun a b h => MvPolynomial.algHom_ext (f := asHom a) (g := asHom b) fun i => ?_,
      fun r => ⟨(MvPolynomial.aeval fun _ => r : MvPolynomial (Fin 1) k →ₐ[k] A),
        MvPolynomial.aeval_X _ _⟩⟩
    rw [Subsingleton.elim i 0]
    exact h
  · ext a
    rfl

/-- The space at an object of a discrete animated algebra is the discrete space of points. -/
theorem kanObj_discrete {m : SimplexCategoryᵒᵖ}
    (x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj m)
    (iR : Fin (m.unop.len + 1) × (PolynomialAlgebraCat k)ᵒᵖ) :
    kanObj (simplexValues (discreteSimplex x)) iR = (chainPoints x).obj iR := by
  have h : uncurry (SSet.yonedaEquiv.symm (discreteSimplex x).1) =
      (opIndex (PolynomialAlgebraCat k) ◁ SSet.yonedaEquiv.symm x) ≫ algebraPointsMap k := by
    change uncurry (SSet.yonedaEquiv.symm ((curry (algebraPointsMap k)).app m x)) = _
    rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry]
  rw [simplexValues, h]
  rfl

/-- A simplex of a constant simplicial set is its value at a vertex. -/
theorem hom_ext_const {K : SSet.{u}} {T : Type u}
    {g g' : K ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T}
    (h : ∀ v : K _⦋0⦌, g.app _ v = g'.app _ v) : g = g' := by
  ext d σ
  exact (NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ d.unop 0).op σ).symm.trans
    ((h _).trans (NatTrans.naturality_apply g' (SimplexCategory.const ⦋0⦌ d.unop 0).op σ))

/-- The value of a constant class is its value. -/
theorem evaluateClass_constantClass {K X : SSet.{u}} (v : K _⦋0⦌) (c : π₀ X) :
    evaluateClass v (constantClass K c) = c := by
  obtain ⟨y, rfl⟩ := π₀.mk_surjective c
  change evaluateClass v (classOf K (SSet.const y)) = _
  rw [evaluateClass_classOf]
  simp

/-- Classes of maps from a simplicial set all of whose vertices are in one component to a
discrete space are determined by their value at one vertex. -/
theorem injective_evaluateClass_of_joined {K : SSet.{u}} (v₀ : K _⦋0⦌)
    (hv : ∀ v : K _⦋0⦌, π₀.mk v₀ = π₀.mk v) (T : Type u) :
    Function.Injective (evaluateClass v₀
      (X := (Functor.const SimplexCategoryᵒᵖ).obj T)) := fun c c' h => by
  obtain ⟨g, rfl⟩ := classOf_surjective _ c
  obtain ⟨g', rfl⟩ := classOf_surjective _ c'
  rw [evaluateClass_classOf, evaluateClass_classOf] at h
  refine congrArg _ (hom_ext_const fun v => ?_)
  have e : π₀.mk (X := (Functor.const SimplexCategoryᵒᵖ).obj T) (g.app _ v) =
      π₀.mk (g'.app _ v) :=
    (congrArg (mapπ₀ g) (hv v)).symm.trans (h.trans (congrArg (mapπ₀ g') (hv v)))
  exact congrArg ((componentsConstantIso.{u}.app T).hom) e

/-- The algebras of components of discrete animated algebras are the algebras, along every chain of
maps. -/
def componentsAlgebraIso {m : SimplexCategoryᵒᵖ}
    (x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj m) :
    ((invariantAlgebra isProductInvariant_componentsFunctor).app m (discreteSimplex x) :
      ComposableArrows (CommAlgCat.{u} k) m.unop.len) ≅ x :=
  Functor.isoWhiskerRight (componentsChainIso x) (AlgebraPresheaf.toAlgebra k) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft x pointsAlgebraIso ≪≫ x.rightUnitor

end

end DerivedGeometry.DiscreteValues
