import Canon.CobordismLow.Framed.Examples
import Canon.CobordismLow.Framed.Examples.Sanity
import Canon.CobordismLow.Framed.SymmetricMonoidal
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricWhiskering
import Canon.CobordismLow.FramedBicategory.Evaluation
import Canon.Lemmas.Bicategory.DeloopFourDual
import Canon.Lemmas.Bicategory.FullyDualCompletion
import Canon.Lemmas.Bicategory.IdentitySymmetricHomomorphism
import Canon.Lemmas.Bicategory.UnitFullyDualizable
import Canon.Lemmas.CobordismLow.ProductModelDual
import Canon.Lemmas.Bicategory.ThinSymmetricDual
import Canon.Lemmas.CobordismLow.EvaluationCells
import Canon.Lemmas.CobordismLow.Pullback.PositivePoint

/-!
# Tests for evaluation at an object

* General properties: the identity homomorphism is sent to the object itself, the value at the
  unit is equivalent to the unit, equivalent objects give equivalent values and equivalent
  homomorphisms of evaluation, evaluation after a homomorphism is evaluation at the image, at a
  fully dualizable object evaluation takes values in the core, and the homomorphism into the core
  has the same cells as evaluation.
* In the thin model of the integers evaluation takes values in the core at every object; at `1` it
  reaches only the non-negative integers, so it is not an equivalence onto the core.
* In the thin model of the natural numbers the component at `1` of the transformation from the
  identity to doubling is no equivalence, so evaluation at `1` does not land in the core, and `1`
  is not fully dualizable.
* In the double delooping of `ℤ/4` evaluation keeps the value of a modification, also into the
  core; in the thin model of the integers the value in the core of the identity at `x` is `x`.
* In the model of integers with multiplied values, whose 1-cells have degrees and whose 2-cells
  have values, evaluation at `1` reads off the degree of a transformation and the value of a
  modification at `1`.
* Over the framed bordism bicategory evaluation at the positively framed point sends the identity
  theory to that point; the elbows alone make its components of transformations with values in the
  thin model of an ordered commutative group equivalences, and of modifications with values in the
  model of integers with multiplied values, whose 2-cells are not all invertible, invertible.
* Over the framed bordism bicategory the empty manifold is fully dualizable, and evaluation there
  lands in the core at an object equivalent to the unit of the target, for every target and theory.
* Into the core, evaluation at the positively framed point is the map of the framed cobordism
  hypothesis: its cells are the values at that point, whatever witness of full dualizability is
  used, and for the framed bordisms themselves it tells that point from the negatively framed one.
-/

noncomputable section EvaluationTests

namespace CobordismLow.EvaluationSanity

open CategoryTheory CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod


universe w₁ v₁ u₁ w v u

section General

variable {B : SymMonBicat.{w₁, v₁, u₁}} {M : SymMonBicat.{w, v, u}}

/-- Evaluation at `x` sends the identity homomorphism to `x`. -/
theorem evaluation_idHom (x : B.carrier) :
    (evaluation B B x).obj (SymMonBicat.idHom B) = x :=
  rfl

/-- Evaluation at the unit has values equivalent to the unit. -/
theorem equivalent_evaluation_unit (Z : SymmetricMonoidalHomomorphism B M) :
    Bicategory.Equivalent M.carrier M.monoidal.tensorUnit.unit
      ((evaluation B M B.monoidal.tensorUnit.unit).obj Z) :=
  ⟨Z.ι.hom, Z.ι.inv, ⟨Z.ι.unit⟩, ⟨Z.ι.counit⟩⟩

/-- Equivalent objects give equivalent values. -/
theorem equivalent_evaluation {x y : B.carrier} (h : Bicategory.Equivalent B.carrier x y)
    (Z : SymmetricMonoidalHomomorphism B M) :
    Bicategory.Equivalent M.carrier ((evaluation B M x).obj Z) ((evaluation B M y).obj Z) :=
  let ⟨f, g, ⟨η⟩, ⟨ε⟩⟩ := h
  ⟨Z.map f, Z.map g,
    ⟨(Z.mapId x).symm ≪≫ Z.map₂Iso η ≪≫ Z.mapComp f g⟩,
    ⟨(Z.mapComp g f).symm ≪≫ Z.map₂Iso ε ≪≫ Z.mapId y⟩⟩

/-- At a fully dualizable object evaluation has fully dualizable objects as values. -/
theorem isFullyDualizableObject_evaluation {x : B.carrier}
    (hx : B.monoidal.IsFullyDualizableObject x) (Z : SymmetricMonoidalHomomorphism B M) :
    M.monoidal.IsFullyDualizableObject ((evaluation B M x).obj Z) :=
  Z.isFullyDualizableObject_obj hx

/-- At a fully dualizable object evaluation takes transformations to equivalences. -/
theorem isEquivalence_evaluation_map {x : B.carrier}
    (hx : B.monoidal.IsFullyDualizableObject x) {Z Z' : SymmetricMonoidalHomomorphism B M}
    (θ : Z ⟶ Z') : Bicategory.IsEquivalence ((evaluation B M x).map θ) :=
  SymmetricMonoidalTransformation.isEquivalence_app θ hx

/-- At a fully dualizable object evaluation takes modifications to invertible 2-cells. -/
theorem isIso_evaluation_map₂ {x : B.carrier} (hx : B.monoidal.IsFullyDualizableObject x)
    {Z Z' : SymmetricMonoidalHomomorphism B M} {θ θ' : Z ⟶ Z'} (m : θ ⟶ θ') :
    IsIso ((evaluation B M x).map₂ m) :=
  SymmetricMonoidalTransformation.Modification.isIso_app m hx

/-- Evaluation at `x` of the composite with a homomorphism `F` is evaluation at `F x`. -/
theorem evaluation_comp {B' : SymMonBicat.{w₁, v₁, u₁}}
    (F : SymmetricMonoidalHomomorphism B B') (x : B.carrier)
    (Z : SymmetricMonoidalHomomorphism B' M) :
    (evaluation B M x).obj (F.comp Z) = (evaluation B' M (F.obj x)).obj Z :=
  rfl

/-- Evaluation at `x` of a transformation whiskered with a homomorphism `F` is evaluation at
`F x`. -/
theorem evaluation_map_preWhisker {B' : SymMonBicat.{w₁, v₁, u₁}}
    (F : SymmetricMonoidalHomomorphism B B') (x : B.carrier)
    {Z Z' : SymmetricMonoidalHomomorphism B' M} (θ : SymmetricMonoidalTransformation Z Z') :
    (evaluation B M x).map (SymmetricMonoidalTransformation.preWhisker F θ) =
      (evaluation B' M (F.obj x)).map θ :=
  rfl

/-- A 1-cell `f : x ⟶ y` gives a transformation from evaluation at `x` to evaluation at
`y`. -/
def evaluationMap {x y : B.carrier} (f : x ⟶ y) : evaluation B M x ⟶ evaluation B M y where
  app Z := Z.map f
  naturality θ := (θ.naturality f).symm
  naturality_naturality {Z Z' θ θ'} m := by
    show m.app x ▷ Z'.map f ≫ (θ'.naturality f).inv = (θ.naturality f).inv ≫ Z.map f ◁ m.app y
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (m.naturality f).symm
  naturality_id Z := by
    show (ρ_ (Z.map f) ≪≫ (λ_ (Z.map f)).symm).inv ≫ Z.map f ◁ 𝟙 (𝟙 (Z.obj y)) =
      𝟙 (𝟙 (Z.obj x)) ▷ Z.map f ≫ (λ_ (Z.map f)).hom ≫ (ρ_ (Z.map f)).inv
    simp
  naturality_comp {Z Z' Z''} θ θ' := by
    show ((Pseudofunctor.StrongTrans.vcomp θ.toStrongTrans θ'.toStrongTrans).naturality f).inv ≫
        Z.map f ◁ 𝟙 (θ.app y ≫ θ'.app y) =
      𝟙 (θ.app x ≫ θ'.app x) ▷ Z''.map f ≫ (α_ (θ.app x) (θ'.app x) (Z''.map f)).hom ≫
        θ.app x ◁ (θ'.naturality f).inv ≫ (α_ (θ.app x) (Z'.map f) (θ'.app y)).inv ≫
          (θ.naturality f).inv ▷ θ'.app y ≫ (α_ (Z.map f) (θ.app y) (θ'.app y)).hom
    refine (congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans ((Category.comp_id _).trans ?_)
    refine Eq.trans ?_ (congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _)).symm
    refine Eq.trans ?_ (Category.id_comp _).symm
    simp [Pseudofunctor.StrongTrans.vcomp]
    rfl

/-- An equivalence of objects `x` and `y` gives an equivalence of the homomorphisms of evaluation
at them, componentwise. -/
theorem exists_evaluation_equivalence {x y : B.carrier}
    (h : Bicategory.Equivalent B.carrier x y) :
    ∃ σ : evaluation B M x ⟶ evaluation B M y, ∀ Z, Bicategory.IsEquivalence (σ.app Z) := by
  obtain ⟨f, g, ⟨η⟩, ⟨ε⟩⟩ := h
  exact ⟨evaluationMap f, fun Z => ⟨Z.map g, ⟨(Z.mapId x).symm ≪≫ Z.map₂Iso η ≪≫ Z.mapComp f g⟩,
    ⟨(Z.mapComp g f).symm ≪≫ Z.map₂Iso ε ≪≫ Z.mapId y⟩⟩⟩

variable {x : B.carrier} (hx : B.monoidal.IsFullyDualizableObject x)

/-- The object under the value in the core is the value at `x`. -/
theorem evaluationToCore_obj (Z : SymmetricMonoidalHomomorphism B M) :
    ((evaluationToCore B M x hx).obj Z).as.as.1 = Z.obj x :=
  rfl

/-- The 1-cell under the value in the core is the component at `x`. -/
theorem evaluationToCore_map {Z Z' : SymmetricMonoidalHomomorphism B M} (θ : Z ⟶ Z') :
    ((evaluationToCore B M x hx).map θ).of.1.hom = θ.app x :=
  rfl

/-- The 2-cell under the value in the core is the component at `x`. -/
theorem evaluationToCore_map₂ {Z Z' : SymmetricMonoidalHomomorphism B M} {θ θ' : Z ⟶ Z'}
    (m : θ ⟶ θ') :
    ((evaluationToCore B M x hx).map₂ m).iso.hom.hom = m.app x :=
  rfl

end General

section Thin

open ThinModel

/-- Doubling, evaluated at `1`, is `2`. -/
theorem evaluation_double :
    (evaluation (symMonBicat ℕ) (symMonBicat ℕ) ⟨1⟩).obj (symHom double) = ⟨2⟩ :=
  rfl

/-- In the thin model of the natural numbers some transformation has at `1` a component that is
no equivalence. -/
theorem exists_not_isEquivalence_evaluation_map :
    ∃ θ : symHom (OrderAddMonoidHom.id ℕ) ⟶ symHom double,
      ¬ Bicategory.IsEquivalence
        ((evaluation (symMonBicat ℕ) (symMonBicat ℕ) ⟨1⟩).map θ) := by
  refine ⟨symTrans (OrderAddMonoidHom.id ℕ) double fun a => Nat.le_add_right a a,
    fun ⟨g, _⟩ => ?_⟩
  have h : (2 : ℕ) ≤ 1 := le_of_hom g
  omega

/-- In the thin model of the natural numbers `1` is not fully dualizable. -/
theorem not_isFullyDualizableObject_one :
    ¬ (symMonBicat ℕ).monoidal.IsFullyDualizableObject (⟨1⟩ : (symMonBicat ℕ).carrier) := fun h =>
  let ⟨θ, hθ⟩ := exists_not_isEquivalence_evaluation_map
  hθ (SymmetricMonoidalTransformation.isEquivalence_app θ h)


/-- Evaluation at `1` of the endomorphisms of the thin model of the integers is no equivalence
onto the core: it misses `-1`. -/
theorem not_isEquivalence_evaluationToCore :
    ¬ (evaluationToCore (symMonBicat ℤ) (symMonBicat ℤ) ⟨1⟩
      (isFullyDualizableObject _)).IsEquivalence := by
  rintro ⟨G, ⟨σ, τ, -, -⟩, -⟩
  let y : (symMonBicat ℤ).monoidal.CoreOfFullyDualizable :=
    ⟨⟨⟨(⟨-1⟩ : (symMonBicat ℤ).carrier), isFullyDualizableObject _⟩⟩⟩
  let W := G.obj y
  have h₁ : (-1 : ℤ) ≤ (W.obj ⟨1⟩).as := le_of_hom (σ.app y).of.1.hom
  have h₂ : (W.obj ⟨1⟩).as ≤ -1 := le_of_hom (τ.app y).of.1.hom
  have h₃ : (W.obj ⟨0⟩).as ≤ (W.obj ⟨1⟩).as := le_of_hom (W.map (ofLE zero_le_one))
  have h₄ : (W.obj ⟨0⟩).as = 0 := le_antisymm (le_of_hom W.ι.inv) (le_of_hom W.ι.hom)
  omega

/-- In the thin model of the integers the value in the core of the identity at `x` is `x`. -/
theorem evaluationToCore_idHom (x : ℤ) :
    ((evaluationToCore (symMonBicat ℤ) (symMonBicat ℤ) ⟨x⟩ (isFullyDualizableObject _)).obj
        (SymMonBicat.idHom (symMonBicat ℤ))).as.as.1.as = x :=
  rfl

/-- Two objects joined by an evaluation and a coevaluation have values adding up to zero in the
thin model of an ordered commutative group. -/
theorem value_add_value {P : Type u} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    {B : SymMonBicat.{w₁, v₁, u₁}} {x y : B.carrier}
    (ev : B.monoidal.tensorObj x y ⟶ B.monoidal.tensorUnit.unit)
    (coev : B.monoidal.tensorUnit.unit ⟶ B.monoidal.tensorObj y x)
    (Z : SymmetricMonoidalHomomorphism B (symMonBicat P)) :
    (Z.obj x).as + (Z.obj y).as = 0 := by
  have h₁ : (Z.obj x).as + (Z.obj y).as ≤ (Z.obj (B.monoidal.tensorObj x y)).as :=
    le_of_hom (Z.χ.hom.app (x, y))
  have h₂ : (Z.obj (B.monoidal.tensorObj y x)).as ≤ (Z.obj y).as + (Z.obj x).as :=
    le_of_hom (Z.χ.inv.app (y, x))
  have h₃ := le_of_hom (Z.map ev)
  have h₄ := le_of_hom (Z.map coev)
  have hu : (Z.obj B.monoidal.tensorUnit.unit).as = 0 :=
    le_antisymm (le_of_hom Z.ι.inv) (le_of_hom Z.ι.hom)
  rw [add_comm (Z.obj y).as] at h₂
  exact le_antisymm (h₁.trans (h₃.trans hu.le)) (hu.ge.trans (h₄.trans h₂))

end Thin

section DeloopFour

open DeloopFour

/-- In the double delooping of `ℤ/4` evaluation keeps the value of a modification, here `1`. -/
theorem exists_evaluation_map₂_ne_zero :
    ∃ (θ θ' : symHom 0 0 0 0 0 0 0 0 ⟶ symHom 0 0 0 0 0 0 0 0) (m : θ ⟶ θ'),
      val ((evaluation (sym 0 0 0) (sym 0 0 0) pt).map₂ m) = 1 :=
  ⟨symTrans 0 0 0 0 0 0 0 0 0 1, symTrans 0 0 0 0 0 0 0 0 0 0,
    SymmetricMonoidalTransformation.Modification.ofMonoidalModification
      (symMod 0 0 0 0 0 0 0 0 0 1 0), rfl⟩

/-- In the double delooping of `ℤ/4` the value in the core of a modification keeps its value `1`
in the 2-cell under it. -/
theorem exists_evaluationToCore_map₂_eq_one :
    ∃ (θ θ' : symHom 0 0 0 0 0 0 0 0 ⟶ symHom 0 0 0 0 0 0 0 0) (m : θ ⟶ θ'),
      val ((evaluationToCore (sym 0 0 0) (sym 0 0 0) pt
        (isFullyDualizableObject 0 0 _)).map₂ m).iso.hom.hom = 1 :=
  ⟨symTrans 0 0 0 0 0 0 0 0 0 1, symTrans 0 0 0 0 0 0 0 0 0 0,
    SymmetricMonoidalTransformation.Modification.ofMonoidalModification
      (symMod 0 0 0 0 0 0 0 0 0 1 0), rfl⟩

end DeloopFour

section ProductModel

open ProductModel

/-- Evaluation at `1` takes the transformation of degree `a` at `a` to the 1-cell of degree
`1`. -/
theorem evaluation_map_degreeTrans :
    deg ((evaluation prodSym prodSym (⟨1⟩ : PModel)).map degreeTrans) = 1 :=
  rfl

/-- Evaluation at `1` takes the modification with value `(-1) ^ a` at `a` to the 2-cell of
value `-1`. -/
theorem evaluation_map₂_signMod :
    val ((evaluation prodSym prodSym (⟨1⟩ : PModel)).map₂ signMod) = -1 :=
  rfl

end ProductModel

section FramedBord

/-- Evaluation at the positively framed point sends the identity theory of the framed bordism
bicategory to that point, whose frame at the origin is the standard basis of the plane. -/
theorem evaluation_idHom_positive :
    ((evaluation framedBord framedBord FramedPoints.positive).obj
      (SymMonBicat.idHom framedBord) : FramedPoints).frame 0 = ![(1, 0), (0, 1)] :=
  if_pos rfl

/-- A transformation between theories with values in the thin model of an ordered commutative
group has an equivalence as its component at the positively framed point: the elbows make its
component at the negative point the inequality the other way. -/
theorem exists_equivalence_app_positive {P : Type u} [AddCommGroup P] [PartialOrder P]
    [IsOrderedAddMonoid P]
    ⦃Z Z' : SymmetricMonoidalHomomorphism framedBord (ThinModel.symMonBicat P)⦄ (θ : Z ⟶ Z') :
    ∃ e : Bicategory.Equivalence (Z.obj FramedPoints.positive) (Z'.obj FramedPoints.positive),
      e.hom = θ.app FramedPoints.positive := by
  obtain ⟨ev⟩ := ExamplesSanity.exists_evaluation
  obtain ⟨coev⟩ := ExamplesSanity.exists_coevaluation
  have h : (Z'.obj FramedPoints.positive).as ≤ (Z.obj FramedPoints.positive).as := by
    have h₁ := ThinModel.le_of_hom (θ.app FramedPoints.negative)
    have e₁ : (Z.obj FramedPoints.positive).as + (Z.obj FramedPoints.negative).as = 0 :=
      value_add_value (B := framedBord) (x := FramedPoints.positive) (y := FramedPoints.negative)
        ev coev Z
    have e₂ : (Z'.obj FramedPoints.positive).as + (Z'.obj FramedPoints.negative).as = 0 :=
      value_add_value (B := framedBord) (x := FramedPoints.positive) (y := FramedPoints.negative)
        ev coev Z'
    rw [eq_neg_of_add_eq_zero_right e₁, eq_neg_of_add_eq_zero_right e₂] at h₁
    exact neg_le_neg_iff.1 h₁
  exact ⟨⟨θ.app _, ThinModel.ofLE h, ThinModel.thinIso _ _, ThinModel.thinIso _ _,
    Iso.ext (Subsingleton.elim _ _)⟩, rfl⟩

/-- A modification between transformations of theories with values in the model of integers with
multiplied values, where not every 2-cell is invertible, has an invertible 2-cell as its component
at the positively framed point: the elbow makes its value there a unit. -/
theorem isIso_app_positive
    ⦃Z Z' : SymmetricMonoidalHomomorphism framedBord ProductModel.prodSym⦄ ⦃θ θ' : Z ⟶ Z'⦄
    (m : θ ⟶ θ') : IsIso ((evaluation framedBord ProductModel.prodSym
      FramedPoints.positive).map₂ m) := by
  obtain ⟨ev⟩ := ExamplesSanity.exists_evaluation
  exact ProductModel.isIso_app_of_evaluation (B := framedBord) (x := FramedPoints.positive)
    (y := FramedPoints.negative) ev m

/-- The empty manifold is fully dualizable in the framed bordism bicategory, and evaluation there
sends every theory, with values in every target, to an object of the core equivalent to the unit of
the target. -/
theorem evaluationToCore_empty (M : SymMonBicat.{w, v, u})
    (Z : SymmetricMonoidalHomomorphism framedBord M) :
    ∃ hx : framedBord.monoidal.IsFullyDualizableObject FramedPoints.empty,
      Bicategory.Equivalent M.carrier M.monoidal.tensorUnit.unit
        ((evaluationToCore framedBord M FramedPoints.empty hx).obj Z).as.as.1 :=
  ⟨framedBord.monoidal.isFullyDualizableObject_unit,
    equivalent_evaluation_unit (B := framedBord) Z⟩

/-- The positively framed point is fully dualizable, and there the homomorphism into the core is the
map of the cobordism hypothesis: a theory goes to its value at that point, a transformation and a
modification to their components there. -/
theorem evaluationToCore_positive (M : SymMonBicat.{w, v, u})
    {Z Z' : SymmetricMonoidalHomomorphism framedBord M} {θ θ' : Z ⟶ Z'} (m : θ ⟶ θ') :
    ∃ hx : framedBord.monoidal.IsFullyDualizableObject FramedPoints.positive,
      ((evaluationToCore framedBord M FramedPoints.positive hx).obj Z).as.as.1 =
          Z.obj FramedPoints.positive ∧
        ((evaluationToCore framedBord M FramedPoints.positive hx).map θ).of.1.hom =
          θ.app FramedPoints.positive ∧
        ((evaluationToCore framedBord M FramedPoints.positive hx).map₂ m).iso.hom.hom =
          m.app FramedPoints.positive :=
  ⟨isFullyDualizableObject_positive, rfl, rfl, rfl⟩

/-- The positively framed point and a dual complete to a fully dual pair, with the Serre automorphism
and its inverse. -/
theorem exists_fullyDualPair_positive :
    ∃ P : framedBord.monoidal.FullyDualPair framedBord.symmetric, P.left = FramedPoints.positive :=
  (SymMonBicat.isFullyDualizableObject_iff_exists_fullyDualPair _).1
    isFullyDualizableObject_positive

/-- Into the core of the framed bordisms themselves the identity theory goes to the positively
framed point, with the standard basis, and not to the negatively framed one. -/
theorem evaluationToCore_idHom_positive :
    ∃ hx : framedBord.monoidal.IsFullyDualizableObject FramedPoints.positive,
      (((evaluationToCore framedBord framedBord FramedPoints.positive hx).obj
          (SymMonBicat.idHom framedBord)).as.as.1 : FramedPoints).frame 0 = ![(1, 0), (0, 1)] ∧
        (((evaluationToCore framedBord framedBord FramedPoints.positive hx).obj
          (SymMonBicat.idHom framedBord)).as.as.1 : FramedPoints) ≠ FramedPoints.negative :=
  ⟨isFullyDualizableObject_positive, if_pos rfl, ExamplesSanity.positive_ne_negative⟩

end FramedBord

end CobordismLow.EvaluationSanity

end EvaluationTests
