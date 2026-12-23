import Canon.DerivedGeometry.DerivationComponents
import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.Lemmas.InfinityCat.DiscreteValuedFunctors
import Canon.Lemmas.DerivedGeometry.Cotangent.DiscreteComponents
import Canon.Lemmas.InfinityCat.MultilinearCurrying

/-!
# The maps of components of a derivation

The components of the square-zero triangle of a pair are its zero section and its projection, and
those of the diagram of a derivation are the map of the algebras, the value of the derivation and
these two.  So the value is a section of the projection and agrees with the zero section on the
base.

## Main results

* `DerivedGeometry.componentsTriangle_squareZeroTriangle`.
* `DerivedGeometry.derivations.componentsValue_projection`,
  `DerivedGeometry.derivations.componentsBase_componentsValue`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat InfinityCat.FunctorNerve

noncomputable section

namespace DerivedGeometry

/-- A map of nerves takes a composite to the composite of the images. -/
theorem app_mk₁_comp {J : Type (u + 1)} [Category.{u + 1} J] {B : Type (u + 1)} [Category.{u} B]
    (Φ : (nerve J : SSet.{u + 1}) ⟶ nerve B) {x y z : J} {f : x ⟶ y} {g : y ⟶ z}
    {a b c : B} {p : a ⟶ b} {q : b ⟶ c}
    (hp : Φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ p)
    (hq : Φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g) = ComposableArrows.mk₁ q) :
    Φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (f ≫ g)) = ComposableArrows.mk₁ (p ≫ q) := by
  have h : Φ.app (op ⦋2⦌) (ComposableArrows.mk₂ f g) = ComposableArrows.mk₂ p q := by
    refine eq_of_δ_two_of_δ_zero ?_ ?_
    · exact (NatTrans.naturality_apply Φ (SimplexCategory.δ (2 : Fin 3)).op _).symm.trans
        ((congrArg _ (nerve.δ₂_mk₂_eq f g)).trans (hp.trans (nerve.δ₂_mk₂_eq p q).symm))
    · exact (NatTrans.naturality_apply Φ (SimplexCategory.δ (0 : Fin 3)).op _).symm.trans
        ((congrArg _ (nerve.δ₀_mk₂_eq f g)).trans (hq.trans (nerve.δ₀_mk₂_eq p q).symm))
  exact (congrArg _ (nerve.δ₁_mk₂_eq f g).symm).trans
    ((NatTrans.naturality_apply Φ (SimplexCategory.δ (1 : Fin 3)).op _).trans
      ((congrArg _ h).trans (nerve.δ₁_mk₂_eq p q)))

theorem mk₁_injective {B : Type*} [Category B] {a b : B} {p q : a ⟶ b}
    (h : ComposableArrows.mk₁ p = ComposableArrows.mk₁ q) : p = q :=
  ((mk₁_eq_mk₁_iff p q).1 h).2.2.trans (by simp)

theorem mk₁_conj {B : Type*} [Category B] {a' b' : B} (c : ComposableArrows B 1)
    (p : a' = c.left) (q : c.right = b') :
    ComposableArrows.mk₁ (eqToHom p ≫ c.hom ≫ eqToHom q) = c := by
  subst p q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {k : Type u} [CommRing k]

section squareZero

open PolynomialModuleCat

variable (P : (PolynomialModuleCat k)ᵒᵖ ⥤ Type u)

/-- The zero section of a presheaf on pairs. -/
def zeroSectionMap : (zeroModule k).op ⋙ P ⟶ (differentials k).op ⋙ P :=
  Functor.whiskerRight (NatTrans.op (ofDifferentials k)) P

/-- The projection of a presheaf on pairs. -/
def squareZeroProjectionMap : (differentials k).op ⋙ P ⟶ (zeroModule k).op ⋙ P :=
  Functor.whiskerRight (NatTrans.op (toDifferentials k)) P

/-- The zero section and the projection, as a triangle. -/
def squareZeroMaps : ComposableArrows ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) 2 :=
  ComposableArrows.mk₂ (zeroSectionMap P) (squareZeroProjectionMap P)

/-- The square-zero homotopy followed by a presheaf on pairs is the triangle of the zero section
and the projection. -/
theorem squareZeroHomotopy_mapOfFunctor :
    squareZeroHomotopy k ≫ mapOfFunctor P =
      (opIndex (PolynomialAlgebraCat k) ◁ SSet.yonedaEquiv.symm
        (show (nerve ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) : SSet.{u + 1}) _⦋2⦌ from
          squareZeroMaps P)) ≫ evalNerve (PolynomialAlgebraCat k)ᵒᵖ (Type u) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨y, i⟩ := x
  let y' : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) d.unop.len := y
  let i' : Fin (d.unop.len + 1) →o Fin 3 := SSet.stdSimplex.asOrderHom i
  let G : Fin 3 → ((PolynomialAlgebraCat k)ᵒᵖ ⥤ (PolynomialModuleCat k)ᵒᵖ) :=
    ![(zeroModule k).op, (differentials k).op, (zeroModule k).op]
  have ho : ∀ (s : Fin 3) (R : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ),
      P.obj (AsSmall.down.obj (((squareZeroChain k).obj s).obj R)) =
        ((squareZeroMaps P).obj s).obj (AsSmall.down.obj R) := by
    intro s R
    fin_cases s <;> rfl
  refine CategoryTheory.Functor.hext (fun l => ho (i' l) (y'.obj l)) fun a b g => ?_
  have hm : ∀ {s t : Fin 3} (h : s ⟶ t) {R S : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ}
      (r : R ⟶ S),
      HEq (P.map (AsSmall.down.map
          (((squareZeroChain k).map h).app R ≫ ((squareZeroChain k).obj t).map r)))
        (((squareZeroMaps P).map h).app (AsSmall.down.obj R) ≫
          ((squareZeroMaps P).obj t).map (AsSmall.down.map r)) := by
    intro s t h R S r
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    have hle := leOfHom h
    fin_cases s <;> fin_cases t
    all_goals first
      | exact absurd hle (by decide)
      | (rw [Subsingleton.elim h (𝟙 _)]
         refine heq_of_eq ?_
         rw [CategoryTheory.Functor.map_id, NatTrans.id_app, CategoryTheory.Functor.map_id,
           CategoryTheory.Functor.map_id]
         rfl)
      | (rw [Subsingleton.elim h (homOfLE (by decide))]
         refine heq_of_eq ?_
         rfl)
      | (rw [Subsingleton.elim h (homOfLE (show (0 : Fin 3) ≤ 1 by decide) ≫
           homOfLE (show (1 : Fin 3) ≤ 2 by decide))]
         refine heq_of_eq ?_
         simp only [CategoryTheory.Functor.map_comp, NatTrans.comp_app]
         rfl)
  exact hm (i'.monotone.functor.map g) (y'.map g)

/-- The map of a vertex of functors with components taken is that of its presheaf of
components. -/
theorem homOfVertex_componentsMap {C : Type} [Category.{u} C]
    (F : ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌) :
    SSet.homOfVertex F ≫ componentsMap = mapOfFunctor (componentsOfVertex F) := by
  conv_rhs => rw [← SSet.diagramVertex_homOfVertex_eq F, componentsOfVertex_diagramVertex,
    mapOfFunctor_functorOfMap]

/-- The map of the square-zero triangle of a pair. -/
theorem homOfVertex_squareZeroTriangle (X : (animatedModules k) _⦋0⦌) :
    SSet.homOfVertex ((squareZeroTriangle k).app _ X) =
      curry (squareZeroHomotopy k ≫ SSet.homOfVertex X.1) := by
  rw [squareZeroTriangle, homOfVertex_curry, ← curry_natural_left]
  refine congrArg curry ?_
  let H := squareZeroHomotopy k
  have e : (opIndex (PolynomialAlgebraCat k) ◁ lift (𝟙 (Δ[2] : SSet.{u + 1})) (SSet.const X)) ≫
      (α_ _ _ _).inv ≫ (H ▷ animatedModules k) ≫
        (opIndex (PolynomialModuleCat k) ◁ animatedModules.ι k) =
      lift H (SSet.const ((animatedModules.ι k).app _ X)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst]
      simp only [Category.assoc, whiskerLeft_fst, whiskerRight_fst]
      rw [← Category.assoc, ← Category.assoc]
      convert Category.id_comp H using 2
      ext <;> simp
    · rw [lift_snd]
      simp
  rw [reassoc_of% e, SSet.homOfVertex, MonoidalClosed.uncurry_eq, ← Category.assoc,
    ← Category.assoc]
  refine congrArg (· ≫ (ihom.ev _).app _) ?_
  rw [SSet.yonedaEquiv_symm_zero]
  ext
  simp
  rfl

/-- The components of the square-zero triangle of a pair are the zero section and the
projection. -/
theorem componentsTriangle_squareZeroTriangle (X : (animatedModules k) _⦋0⦌) :
    componentsTriangle ((squareZeroTriangle k).app _ X) =
      squareZeroMaps (animatedModules.components X) := by
  rw [componentsTriangle, valueComponents, homOfVertex_squareZeroTriangle, ← Category.assoc,
    ← curry_natural_right, Category.assoc, homOfVertex_componentsMap,
    squareZeroHomotopy_mapOfFunctor, curry_natural_left]
  change SSet.yonedaEquiv ((_ ≫ ofFunctorNerve _ _) ≫ toFunctorNerve _ _) = _
  rw [Category.assoc, ofFunctorNerve_toFunctorNerve, Category.comp_id]
  exact Equiv.apply_symm_apply _ _

end squareZero

namespace derivations

open DerivationShape

variable (d : (derivations k : SSet.{u + 1}) _⦋0⦌)

/-- The components of the diagram of a derivation, as a map to the nerve of presheaves. -/
def componentsDiagram : (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}) ⟶
    nerve ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) :=
  SSet.homOfVertex ((derivationData.diagram k).app _ d.1) ≫
    componentsPresheaves (PolynomialAlgebraCat k)

/-- The arrow of the shape between two vertices. -/
abbrev arrow {x y : DerivationShape} (h : x ≤ y) :
    (ULift.up x : ULift.{u + 1} DerivationShape) ⟶ ULift.up y :=
  homOfLE h

/-- A triangle of the shape gives the triangle of the components. -/
theorem triangle_componentsDiagram {t : (Δ[2] : SSet.{u + 1}) ⟶ nerve (ULift.{u + 1} DerivationShape)}
    {g : (Δ[2] : SSet.{u + 1}) ⟶ algebraPresheaves k}
    (h : t ≫ SSet.homOfVertex ((derivationData.diagram k).app _ d.1) = g) :
    (componentsDiagram d).app (op ⦋2⦌) (SSet.yonedaEquiv t) =
      SSet.yonedaEquiv (g ≫ componentsPresheaves (PolynomialAlgebraCat k)) := by
  rw [← h, Category.assoc]
  exact (SSet.yonedaEquiv_comp t (componentsDiagram d)).symm

theorem componentsDiagram_extension :
    (componentsDiagram d).app (op ⦋2⦌) (SSet.yonedaEquiv extensionTriangle) =
      squareZeroMaps (animatedModules.components ((derivations.toPair k).app _ d)) := by
  refine (triangle_componentsDiagram d ?_).trans
    (componentsTriangle_squareZeroTriangle ((derivations.toPair k).app _ d))
  rw [← SSet.homOfVertex_pre_app_vertex]
  exact congrArg SSet.homOfVertex d.2.2.2.2

theorem componentsDiagram_source :
    (componentsDiagram d).app (op ⦋2⦌) (SSet.yonedaEquiv sourceTriangle) =
      (nerve ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) : SSet.{u + 1}).σ 1
        (ComposableArrows.mk₁ (componentsBase d)) := by
  refine (triangle_componentsDiagram d (g := SSet.stdSimplex.σ 1 ≫
    SSet.homOfVertex ((derivationData.map k).app _ d.1)) ?_).trans ?_
  · rw [← SSet.homOfVertex_pre_app_vertex, ← SSet.homOfVertex_pre_app_vertex]
    exact congrArg SSet.homOfVertex d.2.2.1
  · refine Eq.trans ?_ (congrArg _ (mk₁_conj _ _ _)).symm
    rw [Category.assoc]
    refine (SSet.stdSimplex.yonedaEquiv_σ_comp _ _).trans ?_
    exact congrArg _ (SSet.yonedaEquiv_comp _ _)

theorem componentsDiagram_algebra :
    (componentsDiagram d).app (op ⦋2⦌) (SSet.yonedaEquiv algebraTriangle) =
      (nerve ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) : SSet.{u + 1}).σ 1
        (ComposableArrows.mk₁ (componentsBase d)) := by
  refine (triangle_componentsDiagram d (g := SSet.stdSimplex.σ 1 ≫
    SSet.homOfVertex ((derivationData.map k).app _ d.1)) ?_).trans ?_
  · rw [← SSet.homOfVertex_pre_app_vertex, ← SSet.homOfVertex_pre_app_vertex]
    exact congrArg SSet.homOfVertex d.2.2.2.1
  · refine Eq.trans ?_ (congrArg _ (mk₁_conj _ _ _)).symm
    rw [Category.assoc]
    refine (SSet.stdSimplex.yonedaEquiv_σ_comp _ _).trans ?_
    exact congrArg _ (SSet.yonedaEquiv_comp _ _)

/-- The faces of a triangle of the shape. -/
theorem δ_yonedaEquiv_triangle {x y z : DerivationShape} (h : x ≤ y) (h' : y ≤ z)
    (hv : Monotone ![x, y, z]) :
    (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}).δ 2
        (SSet.yonedaEquiv (triangle ![x, y, z] hv)) = ComposableArrows.mk₁ (arrow h) ∧
      (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}).δ 0
        (SSet.yonedaEquiv (triangle ![x, y, z] hv)) = ComposableArrows.mk₁ (arrow h') :=
  ⟨ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _),
    ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)⟩

theorem arrow_value :
    (componentsDiagram d).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (arrow (x := overBase true) (y := extension)
          (Or.inr Nat.one_lt_two))) =
      ComposableArrows.mk₁ (componentsValue d) := by
  exact (mk₁_conj _ _ _).symm

theorem arrow_zeroSection :
    (componentsDiagram d).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (arrow (x := overBase false) (y := extension)
          (Or.inr Nat.one_lt_two))) =
      ComposableArrows.mk₁
        (zeroSectionMap (animatedModules.components ((derivations.toPair k).app _ d))) := by
  rw [← (δ_yonedaEquiv_triangle (x := overBase false) (y := extension) (z := target)
    (Or.inr Nat.one_lt_two) (Or.inr (by decide)) (Fin.monotone_iff_le_succ.2 (by decide))).1]
  refine (NatTrans.naturality_apply (componentsDiagram d) (SimplexCategory.δ (2 : Fin 3)).op _).trans ?_
  refine (congrArg _ (componentsDiagram_extension d)).trans ?_
  exact nerve.δ₂_mk₂_eq _ _

theorem arrow_projection :
    (componentsDiagram d).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (arrow (x := extension) (y := target) (Or.inr (by decide)))) =
      ComposableArrows.mk₁
        (squareZeroProjectionMap (animatedModules.components ((derivations.toPair k).app _ d))) := by
  rw [← (δ_yonedaEquiv_triangle (x := overBase false) (y := extension) (z := target)
    (Or.inr Nat.one_lt_two) (Or.inr (by decide)) (Fin.monotone_iff_le_succ.2 (by decide))).2]
  refine (NatTrans.naturality_apply (componentsDiagram d) (SimplexCategory.δ (0 : Fin 3)).op _).trans ?_
  refine (congrArg _ (componentsDiagram_extension d)).trans ?_
  exact nerve.δ₀_mk₂_eq _ _

theorem arrow_base (b : Bool) :
    (componentsDiagram d).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (arrow (x := base) (y := overBase b) (Or.inr Nat.zero_lt_one))) =
      ComposableArrows.mk₁ (componentsBase d) := by
  rw [← (δ_yonedaEquiv_triangle (x := base) (y := overBase b) (z := target)
    (Or.inr Nat.zero_lt_one) (Or.inr (by cases b <;> decide))
    (Fin.monotone_iff_le_succ.2 (by cases b <;> decide))).1]
  refine (NatTrans.naturality_apply (componentsDiagram d) (SimplexCategory.δ (2 : Fin 3)).op _).trans ?_
  cases b
  · refine (congrArg _ (componentsDiagram_algebra d)).trans ?_
    exact SSet.δ_comp_σ_succ_apply (1 : Fin 2) _
  · refine (congrArg _ (componentsDiagram_source d)).trans ?_
    exact SSet.δ_comp_σ_succ_apply (1 : Fin 2) _

theorem arrow_target :
    (componentsDiagram d).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (arrow (x := overBase true) (y := target) (Or.inr (by decide)))) =
      ComposableArrows.mk₁ (𝟙 ((PolynomialModuleCat.zeroModule k).op ⋙
        animatedModules.components ((derivations.toPair k).app _ d))) := by
  rw [← (δ_yonedaEquiv_triangle (x := base) (y := overBase true) (z := target)
    (Or.inr Nat.zero_lt_one) (Or.inr (by decide))
    (Fin.monotone_iff_le_succ.2 (by decide))).2]
  refine (NatTrans.naturality_apply (componentsDiagram d) (SimplexCategory.δ (0 : Fin 3)).op _).trans ?_
  refine (congrArg _ (componentsDiagram_source d)).trans ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (ComposableArrows.mk₁ (componentsBase d)).map_id (1 : Fin 2)

/-- The value of a derivation on components is a section of the projection. -/
theorem componentsValue_projection :
    componentsValue d ≫
        squareZeroProjectionMap (animatedModules.components ((derivations.toPair k).app _ d)) = 𝟙 _ := by
  refine mk₁_injective ((app_mk₁_comp (componentsDiagram d) (arrow_value d)
    (arrow_projection d)).symm.trans ((congrArg _ ?_).trans (arrow_target d)))
  exact congrArg ComposableArrows.mk₁ (Subsingleton.elim _ _)

/-- On the base the value of a derivation on components is the zero section. -/
theorem componentsBase_componentsValue :
    componentsBase d ≫ componentsValue d = componentsBase d ≫
      zeroSectionMap (animatedModules.components ((derivations.toPair k).app _ d)) := by
  refine mk₁_injective ((app_mk₁_comp (componentsDiagram d) (arrow_base d true)
    (arrow_value d)).symm.trans ((congrArg _ ?_).trans
      (app_mk₁_comp (componentsDiagram d) (arrow_base d false) (arrow_zeroSection d))))
  exact congrArg ComposableArrows.mk₁ (Subsingleton.elim _ _)

end derivations

end DerivedGeometry
