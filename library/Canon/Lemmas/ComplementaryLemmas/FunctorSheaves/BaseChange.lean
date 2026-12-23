/-
Base change for families over functors to sets.
-/
import Canon.Lemmas.ComplementaryLemmas.FunctorSheaves.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Base change for sheaves on functors to sets

For a commutative square of functors there is the base change map `f'_! g'^* → g^* f_!`, which sends
the summand of a point `x'` to the summand of `g' x'`.  It is invertible when the square is
cartesian.

## Main definitions

* `ComplementaryLemmas.FunctorSheaves.baseChange`: the base change map.

## Main results

* `ComplementaryLemmas.FunctorSheaves.isIso_baseChange`: it is invertible for a cartesian square.
-/

universe w v₁ u₁ v u

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas.FunctorSheaves

variable {J : Type u₁} [Category.{v₁} J] {V : Type u} [Category.{v} V] [HasCoproducts.{w} V]
  {X Y X' Y' : J ⥤ Type w} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

/-- The map from the fibres of `f'` to the fibres of `f` for a commutative square. -/
def Fiber.ofSquare (h : g' ≫ f = f' ≫ g) {y : Y'.Elements} (x : Fiber f' y) :
    Fiber f ((CategoryOfElements.map g).obj y) :=
  ⟨g'.app y.1 x.1, (types_congr_hom (NatTrans.congr_app h y.1) x.1).trans
    (congrArg (g.app y.1) x.2)⟩

/-- The fibres of `f'` are the fibres of `f` when the square is cartesian. -/
theorem Fiber.ofSquare_bijective (h : IsPullback g' f' f g) (y : Y'.Elements) :
    Function.Bijective (Fiber.ofSquare h.w (y := y)) := by
  have hj := h.map ((evaluation J (Type w)).obj y.1)
  constructor
  · intro x x' hx
    exact Subtype.ext (Types.ext_of_isPullback hj (congrArg Subtype.val hx) (x.2.trans x'.2.symm))
  · intro x
    obtain ⟨x', h1, h2⟩ := Types.exists_of_isPullback hj x.1 y.2 x.2
    exact ⟨⟨x', h2⟩, Subtype.ext h1⟩

/-- A point of the fibre of `f'`, with its value of `M`, as a point of the fibre of `f`. -/
def ofSquareMap (h : g' ≫ f = f' ≫ g) (M : X.Elements ⥤ V) (y : Y'.Elements) (x : Fiber f' y) :
    onFiber f' (CategoryOfElements.map g' ⋙ M) y x ⟶
      (pushObj f M).obj ((CategoryOfElements.map g).obj y) :=
  incl f M ((CategoryOfElements.map g).obj y) (x.ofSquare h)

/-- **The base change map** `f'_! g'^* M → g^* f_! M` of a commutative square. -/
def baseChangeApp (h : g' ≫ f = f' ≫ g) (M : X.Elements ⥤ V) :
    pushObj f' (CategoryOfElements.map g' ⋙ M) ⟶ CategoryOfElements.map g ⋙ pushObj f M where
  app y := desc (ofSquareMap h M y)
  naturality y y' φ := hom_ext fun x => by
    refine (incl_pushObj_map_assoc f' _ φ x _).trans
      ((congrArg _ (incl_desc (ofSquareMap h M y') (x.map f' φ))).trans ?_)
    refine Eq.trans ?_ (incl_desc_assoc (ofSquareMap h M y) x _).symm
    exact map_incl f M ((CategoryOfElements.map g).map φ) (x := x.ofSquare h)
      (x' := (x.map f' φ).ofSquare h) ⟨φ.1, _⟩ rfl

/-- The base change map on each summand. -/
@[reassoc]
theorem incl_baseChangeApp (h : g' ≫ f = f' ≫ g) (M : X.Elements ⥤ V) (y : Y'.Elements)
    (x : Fiber f' y) :
    incl f' (CategoryOfElements.map g' ⋙ M) y x ≫ (baseChangeApp h M).app y = ofSquareMap h M y x :=
  incl_desc _ _

/-- The base change map is invertible when the square is cartesian. -/
theorem isIso_baseChangeApp (h : IsPullback g' f' f g) (M : X.Elements ⥤ V) :
    IsIso (baseChangeApp h.w M) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun y => ?_
  let e := Sigma.whiskerEquiv (f := onFiber f' (CategoryOfElements.map g' ⋙ M) y)
    (g := onFiber f M ((CategoryOfElements.map g).obj y))
    (Equiv.ofBijective _ (Fiber.ofSquare_bijective h y)) fun x => Iso.refl _
  have he : (baseChangeApp h.w M).app y = e.hom := by
    refine hom_ext fun x => ?_
    exact (incl_baseChangeApp h.w M y x).trans
      ((Sigma.ι_comp_map' _ _ x).trans (Category.id_comp _)).symm
  rw [he]
  exact e.isIso_hom

variable (V) in
/-- **The base change map** `f'_! g'^* → g^* f_!` of a commutative square. -/
def baseChange (h : g' ≫ f = f' ≫ g) : pull V g' ⋙ push V f' ⟶ push V f ⋙ pull V g where
  app := baseChangeApp h
  naturality M N α := by
    ext y
    refine hom_ext fun x => ?_
    refine (incl_pushMap_assoc f' (Functor.whiskerLeft (CategoryOfElements.map g') α) y x _).trans
      ((congrArg _ (incl_baseChangeApp h N y x)).trans ?_)
    refine Eq.trans ?_ (incl_baseChangeApp_assoc h M y x _).symm
    exact (incl_pushMap f α ((CategoryOfElements.map g).obj y) (x.ofSquare h)).symm

/-- **Base change**: the base change map of a cartesian square is invertible. -/
theorem isIso_baseChange (h : IsPullback g' f' f g) : IsIso (baseChange V h.w) :=
  (NatTrans.isIso_iff_isIso_app _).2 (isIso_baseChangeApp h)

end ComplementaryLemmas.FunctorSheaves
