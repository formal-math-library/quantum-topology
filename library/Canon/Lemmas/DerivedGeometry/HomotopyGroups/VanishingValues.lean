import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteObjects
import Canon.Lemmas.SSet.ContractibleKan
import Canon.Lemmas.SSet.DiscreteOfNullSpheres

/-!
# Algebras without higher homotopy groups have homotopy discrete values

The vanishing of a homotopy group says that evaluation of classes of maps from the sphere is
injective at one variable, hence at every polynomial algebra, as the presheaves of classes and of
components preserve products. So every sphere of positive dimension in a value bounds. Conversely,
maps from a connected sphere to a discrete space are constant.

## Main results

* `DerivedGeometry.animatedAlgebras.forall_subsingleton_homotopyGroup_iff`: the higher homotopy
  groups vanish exactly when all values are homotopy discrete.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace AlgebraPresheaf

/-- A map of product-preserving presheaves that is injective at one variable is injective at all
polynomial algebras. -/
theorem injective_app_of_injective_mapFun {F G : (IsProductPreserving k).FullSubcategory}
    (α : F ⟶ G) (h : Function.Injective (mapFun α)) (R : PolynomialAlgebraCat k) :
    Function.Injective (α.hom.app (op R)) := by
  obtain ⟨n⟩ := R
  intro x y hxy
  refine (coords_bijective F n).1 (funext fun i => h ?_)
  exact (NatTrans.naturality_apply α.hom _ x).trans
    ((congrArg (G.obj.map _) hxy).trans (NatTrans.naturality_apply α.hom _ y).symm)

end AlgebraPresheaf

/-- Maps with one class of maps are joined by homotopies. -/
theorem eqvGen_homotopy_of_classOf_eq {K X : SSet.{u}} {f g : K ⟶ X}
    (h : classOf K f = classOf K g) :
    Relation.EqvGen (fun a b : K ⟶ X => Nonempty (SSet.Homotopy a b)) f g := by
  have key : ∀ v w : (sHom K X) _⦋0⦌, Relation.EqvGen π₀Rel v w →
      Relation.EqvGen (fun a b : K ⟶ X => Nonempty (SSet.Homotopy a b))
        ((homEquiv' K X).symm v) ((homEquiv' K X).symm w) := fun v w hvw => by
    induction hvw with
    | rel v w e =>
      obtain ⟨E⟩ := e
      obtain ⟨H, hH⟩ := exists_mapEdge E.edge
      refine .rel _ _ ⟨RelativeMorphism.Homotopy.mk H ?_ ?_ ?_⟩
      · exact (homEquiv' K X).eq_symm_apply.2
          ((δ_one_mapEdge H).symm.trans ((congrArg _ hH).trans E.src_eq))
      · exact (homEquiv' K X).eq_symm_apply.2
          ((δ_zero_mapEdge H).symm.trans ((congrArg _ hH).trans E.tgt_eq))
      · ext ⟨⟨n⟩⟩ ⟨⟨x, hx⟩, _⟩
        exact hx.elim
    | refl v => exact .refl _
    | symm v w _ ih => exact .symm _ _ ih
    | trans u v w _ _ ih ih' => exact .trans _ _ _ ih ih'
  simpa using key _ _ ((π₀.mk_eq_mk_iff _ _).1 h)

namespace animatedAlgebras

/-- When evaluation of classes of spheres of positive dimension is injective the space is
homotopy discrete. -/
theorem isHomotopyEquivalence_componentsUnit_of_injective (X : InfinityCat.Kan.{u})
    (h : ∀ n, 0 < n → Function.Injective (evaluateClass (basePoint.{u} n) (X := X.obj))) :
    IsHomotopyEquivalence (componentsUnit X).hom := by
  have : SSet.KanComplex X.obj := X.property
  refine SSet.isHomotopyEquivalence_componentsUnit X fun n s => ?_
  let c : X.obj _⦋0⦌ := s.app _ (basePoint.{u} (n + 1))
  have hc : classOf (sphere.{u} (n + 1)) s = classOf _ (SSet.const c) :=
    h (n + 1) n.succ_pos (by
      rw [evaluateClass_classOf, evaluateClass_classOf, InfinityCat.const_app_vertex])
  exact (SSet.exists_extension_iff_of_eqvGen_homotopy _ (eqvGen_homotopy_of_classOf_eq hc)).2
    ⟨SSet.const c, SSet.comp_const _ _⟩

/-- Maps from a connected sphere to a constant simplicial set are constant. -/
theorem eq_const_of_sphere {n : ℕ} (hn : 0 < n) {T : Type u}
    (g : sphere.{u} n ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) :
    g = SSet.const (g.app _ (basePoint n)) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
  obtain ⟨m⟩ := m
  let φ : ⦋0⦌ ⟶ m := SimplexCategory.const ⦋0⦌ m 0
  let a := (sphere.{u} n).map φ.op z
  have hz : g.app (op m) z = g.app _ a := (NatTrans.naturality_apply g φ.op z).symm
  let p : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1] := yonedaEquiv.symm
    (stdSimplex.edge (n + 1) 0 (stdSimplex.obj₀Equiv a.1) (Fin.zero_le _))
  have hmem : yonedaEquiv p ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
    intro hs
    have := Fintype.card_le_of_surjective _ hs
    simp at this
    omega
  let e : (sphere.{u} n) _⦋1⦌ := ⟨yonedaEquiv p, hmem⟩
  have e₁ : (sphere.{u} n).δ 1 e = basePoint n := by
    apply Subtype.ext
    apply stdSimplex.obj₀Equiv.injective
    exact stdSimplex.obj₀Equiv.injective.eq_iff.2 (by
      apply stdSimplex.objEquiv.injective
      ext i
      fin_cases i
      simp [e, p]
      rfl)
  have e₀ : (sphere.{u} n).δ 0 e = a := by
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i
    simp [e, p]
    rfl
  have : g.app _ a = g.app _ (basePoint n) := by
    rw [← e₀, ← e₁]
    exact (NatTrans.naturality_apply g (SimplexCategory.δ 0).op e).trans
      (NatTrans.naturality_apply g (SimplexCategory.δ 1).op e).symm
  exact hz.trans this

/-- In a homotopy discrete space evaluation of classes of spheres of positive dimension is
injective. -/
theorem injective_evaluateClass_of_discrete (X : InfinityCat.Kan.{u})
    (h : IsHomotopyEquivalence (componentsUnit X).hom) {n : ℕ} (hn : 0 < n) :
    Function.Injective (evaluateClass (basePoint.{u} n) (X := X.obj)) := by
  intro c c' hcc'
  obtain ⟨g, rfl⟩ := classOf_surjective _ c
  obtain ⟨g', rfl⟩ := classOf_surjective _ c'
  refine (bijective_classMap (sphere.{u} n) h).1 ?_
  rw [classMap_classOf, classMap_classOf]
  refine congrArg (classOf (sphere.{u} n)) ?_
  refine (eq_const_of_sphere hn _).trans
    ((congrArg SSet.const ?_).trans (eq_const_of_sphere hn _).symm)
  rw [evaluateClass_classOf, evaluateClass_classOf] at hcc'
  exact (NerveComponents.comp_vertex _).trans (hcc'.trans (NerveComponents.comp_vertex _).symm)

variable (v : (animatedAlgebras k) _⦋0⦌)

/-- The value of an animated algebra at a polynomial algebra. -/
abbrev value (R : PolynomialAlgebraCat k) : InfinityCat.Kan.{u} :=
  valueKan k (SSet.homOfVertex v.1) (nerveEquiv.symm (AsSmall.up.obj (op R)))

/-- The space used by the invariants is the value. -/
theorem kanObj_simplexValues (R : PolynomialAlgebraCat k) :
    kanObj (simplexValues v) ((0 : Fin 1), op R) = value v R := by
  have h0 : FunctorNerve.smallNerveMap (CategoryTheory.Prod.sectR (0 : Fin 1)
        (PolynomialAlgebraCat k)ᵒᵖ) ≫ FunctorNerve.splitMap (PolynomialAlgebraCat k)ᵒᵖ 0 =
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rfl
  have h2 : FunctorNerve.smallNerveMap (CategoryTheory.Prod.sectR (0 : Fin 1)
        (PolynomialAlgebraCat k)ᵒᵖ) ≫ simplexValues v = SSet.homOfVertex v.1 :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h0)
  refine congrArg (fun s : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌ =>
    (show EnrichedFunctor SSet (SimplicialThickening (ULift.{u} (Fin 1))) InfinityCat.Kan.{u}
      from s).obj ⟨⟨0⟩⟩) (Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋0⦌)
        (nerveEquiv.symm ((AsSmall.up (C := (PolynomialAlgebraCat k)ᵒᵖ)).obj (op R)))) h2))
  exact congrArg ((simplexValues v).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- A transformation of functors with values in a full subcategory. -/
private abbrev liftHom {J D : Type*} [Category* J] [Category* D] {P : ObjectProperty D}
    {F G : J ⥤ D} (hF : ∀ j, P (F.obj j)) (hG : ∀ j, P (G.obj j)) (α : F ⟶ G) :
    P.lift F hF ⟶ P.lift G hG :=
  (P.fullyFaithfulι.whiskeringRight J).preimage (X := P.lift F hF) (Y := P.lift G hG) α

/-- The evaluation of classes of spheres at a polynomial algebra, as a map of presheaves. -/
abbrev evaluationHom (n : ℕ) :=
  (liftHom (isProductPreserving_valuesChain
      (isProductInvariant_homotopyClassesFunctor (sphere.{u} n)) v)
    (isProductPreserving_valuesChain isProductInvariant_componentsFunctor v)
    (Functor.curry.map (valuesHom
      (isProductInvariant_homotopyClassesFunctor (sphere.{u} n)).constant
      isProductInvariant_componentsFunctor.constant (evaluateClasses (basePoint.{u} n))
      (simplexValues v)))).app (0 : Fin 1)

/-- The vanishing of a homotopy group is the injectivity of evaluation at one variable. -/
theorem subsingleton_homotopyGroup_iff (n : ℕ) :
    Subsingleton (homotopyGroup n v (0 : Fin 1)) ↔
      Function.Injective ((evaluationHom v n).hom.app (op ⟨1⟩)) := by
  let f := ((sphereEvaluation n v).app (0 : Fin 1)).hom
  change Subsingleton (RingHom.ker f) ↔ Function.Injective f
  rw [RingHom.injective_iff_ker_eq_bot]
  exact ⟨fun _ => Submodule.eq_bot_of_subsingleton, fun h => h ▸ inferInstance⟩

/-- The higher homotopy groups of an animated algebra vanish exactly when all its values are
homotopy discrete. -/
theorem forall_subsingleton_homotopyGroup_iff :
    (∀ m, 0 < m → Subsingleton (homotopyGroup m v (0 : Fin 1))) ↔ ∀ a, IsHomotopyEquivalence
      (componentsUnit (valueKan k (SSet.homOfVertex v.1) a)).hom := by
  have key : ∀ (n : ℕ) (R : PolynomialAlgebraCat k),
      Function.Injective ((evaluationHom v n).hom.app (op R)) ↔
        Function.Injective (evaluateClass (basePoint.{u} n) (X := (value v R).obj)) := by
    intro n R
    rw [← kanObj_simplexValues]
    exact Iff.rfl
  constructor
  · intro h a
    obtain ⟨R, rfl⟩ : ∃ R : PolynomialAlgebraCat k,
        a = nerveEquiv.symm (AsSmall.up.obj (op R)) :=
      ⟨_, ComposableArrows.ext₀ rfl⟩
    exact isHomotopyEquivalence_componentsUnit_of_injective (value v R) fun n hn =>
      (key n R).1 (AlgebraPresheaf.injective_app_of_injective_mapFun (evaluationHom v n)
        ((subsingleton_homotopyGroup_iff v n).1 (h n hn)) R)
  · intro h n hn
    exact (subsingleton_homotopyGroup_iff v n).2
      ((key n _).2 (injective_evaluateClass_of_discrete (value v ⟨1⟩) (h _) hn))

end animatedAlgebras

end DerivedGeometry

end
