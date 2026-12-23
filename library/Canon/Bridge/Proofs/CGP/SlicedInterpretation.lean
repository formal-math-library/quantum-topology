import Canon.Bridge.Proofs.CGP.SlicedExpression

/-!
# Reading expressions in elementary graphs in a braided category

Objects for the signed colours, a twist, arrows for the cups and caps and for every coupon give an
arrow for every expression, by the recursion of the functor of Reshetikhin and Turaev.  A monoidal
functor that respects braidings, twists and these data carries the arrow of an expression to the
arrow of the expression.

## Main definitions and results

* `RibbonDiagramB.OtherBridge.Interpretation`: the data.
* `RibbonDiagramB.OtherBridge.Interpretation.value`: the arrow of an expression.
* `RibbonDiagramB.OtherBridge.Interpretation.map_value`: a functor carries it along.
-/

universe v u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory

noncomputable section

namespace RibbonDiagramB.OtherBridge

open Functor.OplaxMonoidal (δ η δ_natural_assoc)

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (D : Type u₁) [Category.{v₁} D] [MonoidalCategory D]

/-- What the elementary graphs stand for in a monoidal category: objects for signed colours, a
twist, and arrows for cups, caps and coupons. -/
structure Interpretation where
  /-- The object of a signed colour. -/
  point : C × Bool → D
  /-- The full twist of an object. -/
  twist : ∀ A : D, A ≅ A
  /-- The arrow of a cup. -/
  cup : ∀ V : C, 𝟙_ D ⟶ point (V, true) ⊗ point (V, false)
  /-- The arrow of a cap. -/
  cap : ∀ V : C, point (V, false) ⊗ point (V, true) ⟶ 𝟙_ D
  /-- The arrow of a coupon between two rows. -/
  coupon : ∀ (X Y : FreeMonoidalCategory (C × Bool)), (obj X ⟶ obj Y) →
    ((FreeMonoidalCategory.project point).obj X ⟶ (FreeMonoidalCategory.project point).obj Y)

variable {C D} [BraidedCategory D]

/-- The object of a bracketed row. -/
abbrev Interpretation.row (I : Interpretation C D) (X : FreeMonoidalCategory (C × Bool)) : D :=
  (FreeMonoidalCategory.project I.point).obj X

/-- The arrow of an expression. -/
def Interpretation.value (I : Interpretation C D) :
    ∀ {X Y : FreeMonoidalCategory (C × Bool)}, RibbonDiagramB C X Y → (I.row X ⟶ I.row Y)
  | X, _, .id _ => 𝟙 (I.row X)
  | _, _, .comp f g => I.value f ≫ I.value g
  | _, _, .tensor f g => I.value f ⊗ₘ I.value g
  | _, _, .struct s => (FreeMonoidalCategory.project I.point).map s
  | _, _, .crossing X Y => (β_ (I.row X) (I.row Y)).hom
  | _, _, .crossingInv X Y => (β_ (I.row X) (I.row Y)).inv
  | X, _, .twist _ => (I.twist (I.row X)).hom
  | X, _, .twistInv _ => (I.twist (I.row X)).inv
  | _, _, .cup V => I.cup V
  | _, _, .cap V => I.cap V
  | X, Y, .coupon _ _ f => I.coupon X Y f

/-- A monoidal functor that respects the braidings and the data carries the arrow of an expression
to its arrow. -/
theorem Interpretation.map_value {D' : Type u₂} [Category.{v₂} D'] [MonoidalCategory D']
    [BraidedCategory D'] (F : D ⥤ D') [F.Monoidal] (I : Interpretation C D)
    (J : Interpretation C D') (j : ∀ a, F.obj (I.point a) ≅ J.point a)
    (hβ : ∀ a b : D, Functor.LaxMonoidal.μ F a b ≫ F.map (β_ a b).hom =
      (β_ (F.obj a) (F.obj b)).hom ≫ Functor.LaxMonoidal.μ F b a)
    (hθ : ∀ A, F.map (I.twist A).hom = (J.twist (F.obj A)).hom)
    (hn : ∀ {A B : D'} (f : A ⟶ B), f ≫ (J.twist B).hom = (J.twist A).hom ≫ f)
    (hcup : ∀ V, F.map (I.cup V) ≫ δ F _ _ ≫ ((j (V, true)).hom ⊗ₘ (j (V, false)).hom) =
      η F ≫ J.cup V)
    (hcap : ∀ V, F.map (I.cap V) ≫ η F =
      (δ F _ _ ≫ ((j (V, false)).hom ⊗ₘ (j (V, true)).hom)) ≫ J.cap V)
    (hcoupon : ∀ X Y f, F.map (I.coupon X Y f) ≫ (projectIso F I.point J.point j Y).hom =
      (projectIso F I.point J.point j X).hom ≫ J.coupon X Y f)
    {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) :
    F.map (I.value T) ≫ (projectIso F I.point J.point j Y).hom =
      (projectIso F I.point J.point j X).hom ≫ J.value T := by
  induction T with
  | id X => simp [Interpretation.value]
  | comp f g hf hg =>
    rw [Interpretation.value, Interpretation.value, F.map_comp, Category.assoc, hg,
      reassoc_of% hf]
  | @tensor A₁ A₂ B₁ B₂ f g hf hg =>
    show F.map (I.value f ⊗ₘ I.value g) ≫ δ F (I.row A₂) (I.row B₂) ≫
        ((projectIso F I.point J.point j A₂).hom ⊗ₘ (projectIso F I.point J.point j B₂).hom) =
      (δ F (I.row A₁) (I.row B₁) ≫ ((projectIso F I.point J.point j A₁).hom ⊗ₘ
        (projectIso F I.point J.point j B₁).hom)) ≫ (J.value f ⊗ₘ J.value g)
    rw [← δ_natural_assoc, Category.assoc, tensorHom_comp_tensorHom, hf, hg,
      tensorHom_comp_tensorHom]
  | struct s =>
    simp only [Interpretation.value]
    exact map_project_comp_projectIso F I.point J.point j s
  | crossing X Y => exact map_braiding_comp_delta F hβ _ _
  | crossingInv X Y =>
    exact map_inv_comp_eq F (β_ _ _) (β_ _ _) _ _ (map_braiding_comp_delta F hβ _ _)
  | twist X =>
    show F.map (I.twist (I.row X)).hom ≫ _ = _ ≫ (J.twist (J.row X)).hom
    rw [hθ, hn]
  | twistInv X =>
    refine map_inv_comp_eq F (I.twist _) (J.twist _) _ _ ?_
    rw [hθ, hn]
  | cup V => exact hcup V
  | cap V => exact hcap V
  | coupon X Y f => exact hcoupon X Y f

end RibbonDiagramB.OtherBridge
