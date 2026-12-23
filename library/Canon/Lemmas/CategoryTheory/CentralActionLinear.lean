/-
The actions of a category through a functor to the Drinfeld centre, and the tensor products with a
fixed object as module functors for them.
-/
import Canon.TensorCat.BimoduleBalanced
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# Tensoring commutes with the actions through the Drinfeld centre

A monoidal functor `F` from `B` to the Drinfeld centre of `M` gives the left action
`b ⊙ₗ m = F b ⊗ m` and the right action `m ⊙ᵣ b = m ⊗ F b` of `B` on `M`. For a fixed object `X` of
`M` the functors `X ⊗ -` and `- ⊗ X` commute with both actions, by the associator and, where `F b`
has to cross `X`, by its half-braiding.
-/

noncomputable section

namespace CategoryTheory.HalfBraiding

open MonoidalCategory

variable {M : Type*} [Category M] [MonoidalCategory M] {u : M} (b : HalfBraiding u)

/-- A morphism of `y` moves across `u` when `u` crosses `y` behind `x`. -/
theorem crossRight_naturality (x : M) {y y' : M} (f : y ⟶ y') :
    ((α_ x u y).hom ≫ x ◁ (b.β y).hom ≫ (α_ x y u).inv) ≫ (x ◁ f) ▷ u =
      (x ⊗ u) ◁ f ≫ (α_ x u y').hom ≫ x ◁ (b.β y').hom ≫ (α_ x y' u).inv := by
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, b.naturality]
  simp

/-- A morphism of `y` moves across `u` when `u` crosses `y` in front of `x`. -/
theorem crossLeft_naturality {y y' : M} (f : y ⟶ y') (x : M) :
    ((α_ u y x).inv ≫ (b.β y).hom ▷ x ≫ (α_ y u x).hom) ≫ f ▷ (u ⊗ x) =
      u ◁ f ▷ x ≫ (α_ u y' x).inv ≫ (b.β y').hom ▷ x ≫ (α_ y' u x).hom := by
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, b.naturality]
  simp

/-- `u` and `z` pass `y` behind `x`. Exchanging them afterwards is crossing `z` on the way. -/
theorem crossRight_tensor (x y : M) {z t t' : M} {m : u ⊗ z ⟶ t} {m' : z ⊗ u ⟶ t'} {f : t ⟶ t'}
    (h : m ≫ f = (b.β z).hom ≫ m') :
    ((α_ (x ⊗ u) y z).inv ≫ ((α_ x u y).hom ≫ x ◁ (b.β y).hom ≫ (α_ x y u).inv) ▷ z ≫
        (α_ (x ⊗ y) u z).hom ≫ (x ⊗ y) ◁ m) ≫ (x ⊗ y) ◁ f =
      ((α_ x u (y ⊗ z)).hom ≫ x ◁ (b.β (y ⊗ z)).hom ≫ (α_ x (y ⊗ z) u).inv) ≫
        (α_ x y z).inv ▷ u ≫ (α_ (x ⊗ y) z u).hom ≫ (x ⊗ y) ◁ m' := by
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h, b.monoidal]
  monoidal

/-- `u` and `z` pass `x` in front of `y`. Exchanging them before is crossing `z` on the way. -/
theorem crossLeft_tensor {z t t' : M} (x y : M) {p : t ⟶ z ⊗ u} {p' : t' ⟶ u ⊗ z} {f : t ⟶ t'}
    (h : f ≫ p' ≫ (b.β z).hom = p) :
    f ▷ (x ⊗ y) ≫ p' ▷ (x ⊗ y) ≫ (α_ u z (x ⊗ y)).hom ≫ u ◁ (α_ z x y).inv ≫
        (α_ u (z ⊗ x) y).inv ≫ (b.β (z ⊗ x)).hom ▷ y ≫ (α_ (z ⊗ x) u y).hom =
      p ▷ (x ⊗ y) ≫ (α_ z u (x ⊗ y)).hom ≫
        z ◁ ((α_ u x y).inv ≫ (b.β x).hom ▷ y ≫ (α_ x u y).hom) ≫ (α_ z x (u ⊗ y)).inv := by
  subst h
  rw [b.monoidal]
  monoidal

end CategoryTheory.HalfBraiding

namespace CategoryTheory.Center

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

variable {M : Type*} [Category M] [MonoidalCategory M]

section Crossing

/-- A morphism `g : t ⟶ y ⊗ z` that commutes with crossings over `X`, between the crossings
of `t` and of `y`, `z` behind an object `c`. -/
private theorem crossing_split {c X t y z : M} (g : t ⟶ y ⊗ z) (st : t ⊗ X ⟶ X ⊗ t)
    (sy : y ⊗ X ⟶ X ⊗ y) (sz : z ⊗ X ⟶ X ⊗ z)
    (h : g ▷ X ≫ (α_ y z X).hom ≫ y ◁ sz ≫ (α_ y X z).inv ≫ sy ▷ z ≫ (α_ X y z).hom =
      st ≫ X ◁ g) :
    ((α_ c t X).hom ≫ c ◁ st ≫ (α_ c X t).inv) ≫ (c ⊗ X) ◁ g ≫ (α_ (c ⊗ X) y z).inv =
      ((c ◁ g ≫ (α_ c y z).inv) ▷ X) ≫
        ((α_ (c ⊗ y) z X).hom ≫ (c ⊗ y) ◁ sz ≫ (α_ (c ⊗ y) X z).inv) ≫
          ((α_ c y X).hom ≫ c ◁ sy ≫ (α_ c X y).inv) ▷ z := by
  calc
    _ = 𝟙 _ ⊗≫ c ◁ (st ≫ X ◁ g) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← h]; monoidal

/-- A morphism `g : t ⟶ 𝟙` that commutes with crossings over `X`, behind an object `c`. -/
private theorem crossing_unit {c X t : M} (g : t ⟶ 𝟙_ M) (st : t ⊗ X ⟶ X ⊗ t)
    (h : g ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv = st ≫ X ◁ g) :
    ((α_ c t X).hom ≫ c ◁ st ≫ (α_ c X t).inv) ≫ (c ⊗ X) ◁ g ≫ (ρ_ (c ⊗ X)).hom =
      (c ◁ g ≫ (ρ_ c).hom) ▷ X := by
  calc
    _ = 𝟙 _ ⊗≫ c ◁ (st ≫ X ◁ g) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← h]; monoidal

/-- A morphism `g : t ⟶ y ⊗ z` that commutes with crossings under `X`, between the crossings
of `t` and of `y`, `z` in front of an object `c`. -/
private theorem crossing_split' {c X t y z : M} (g : t ⟶ y ⊗ z) (st : X ⊗ t ⟶ t ⊗ X)
    (sy : X ⊗ y ⟶ y ⊗ X) (sz : X ⊗ z ⟶ z ⊗ X)
    (h : X ◁ g ≫ (α_ X y z).inv ≫ sy ▷ z ≫ (α_ y X z).hom ≫ y ◁ sz ≫ (α_ y z X).inv =
      st ≫ g ▷ X) :
    ((α_ X t c).inv ≫ st ▷ c ≫ (α_ t X c).hom) ≫ g ▷ (X ⊗ c) ≫ (α_ y z (X ⊗ c)).hom =
      (X ◁ (g ▷ c ≫ (α_ y z c).hom)) ≫
        ((α_ X y (z ⊗ c)).inv ≫ sy ▷ (z ⊗ c) ≫ (α_ y X (z ⊗ c)).hom) ≫
          y ◁ ((α_ X z c).inv ≫ sz ▷ c ≫ (α_ z X c).hom) := by
  calc
    _ = 𝟙 _ ⊗≫ (st ≫ g ▷ X) ▷ c ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← h]; monoidal

/-- A morphism `g : t ⟶ 𝟙` that commutes with crossings under `X`, in front of an object
`c`. -/
private theorem crossing_unit' {c X t : M} (g : t ⟶ 𝟙_ M) (st : X ⊗ t ⟶ t ⊗ X)
    (h : X ◁ g ≫ (ρ_ X).hom ≫ (λ_ X).inv = st ≫ g ▷ X) :
    ((α_ X t c).inv ≫ st ▷ c ≫ (α_ t X c).hom) ≫ g ▷ (X ⊗ c) ≫ (λ_ (X ⊗ c)).hom =
      X ◁ (g ▷ c ≫ (λ_ c).hom) := by
  calc
    _ = 𝟙 _ ⊗≫ (st ≫ g ▷ X) ▷ c ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← h]; monoidal

end Crossing

variable {B : Type*} [Category B] [MonoidalCategory B] (F : B ⥤ Center M) [F.Monoidal]

attribute [local instance] endofunctorMonoidalCategory

/-- The left action `b ⊙ₗ m = F b ⊗ m` of `B` on `M` through a functor `F` to the centre of `M`. -/
@[instance_reducible]
def leftAction : MonoidalLeftAction B M :=
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    ((F ⋙ Center.forget M) ⋙ MonoidalLeftAction.curriedActionMop M M)

/-- The right action `m ⊙ᵣ b = m ⊗ F b` of `B` on `M` through a functor `F` to the centre of `M`. -/
@[instance_reducible]
def rightAction : MonoidalRightAction B M :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    ((F ⋙ Center.forget M) ⋙ MonoidalRightAction.curriedAction M M)

/-- The associator of the right action: the inverse tensor constraint of the central functor,
then the inverse associator. -/
theorem rightAction_actionAssocIso_hom (c : M) (b b' : B) :
    letI := rightAction F
    (αᵣ c b b').hom =
      c ◁ (δ F b b').f ≫ (α_ c (F.obj b).1 (F.obj b').1).inv := by
  exact congrArg (fun t => c ◁ t ≫ (α_ c (F.obj b).1 (F.obj b').1).inv)
    (Category.comp_id (δ F b b').f)

/-- The unitor of the right action: the inverse unit constraint of the central functor, then
the right unitor. -/
theorem rightAction_actionUnitIso_hom (c : M) :
    letI := rightAction F
    (ρᵣ c : c ⊙ᵣ 𝟙_ B ≅ c).hom = c ◁ (η F).f ≫ (ρ_ c).hom := by
  exact congrArg (fun t => c ◁ t ≫ (ρ_ c).hom) (Category.comp_id (η F).f)

/-- The associator of the left action: the inverse tensor constraint of the central functor,
then the associator. -/
theorem leftAction_actionAssocIso_hom (c : M) (a a' : B) :
    letI := leftAction F
    (αₗ a a' c).hom =
      (δ F a a').f ▷ c ≫ (α_ (F.obj a).1 (F.obj a').1 c).hom := by
  exact congrArg (fun t => t ▷ c ≫ (α_ (F.obj a).1 (F.obj a').1 c).hom)
    (Category.comp_id (δ F a a').f)

/-- The unitor of the left action: the inverse unit constraint of the central functor, then
the left unitor. -/
theorem leftAction_actionUnitIso_hom (c : M) :
    letI := leftAction F
    (λₗ c : 𝟙_ B ⊙ₗ c ≅ c).hom = (η F).f ▷ c ≫ (λ_ c).hom := by
  exact congrArg (fun t => t ▷ c ≫ (λ_ c).hom) (Category.comp_id (η F).f)

/-- `- ⊗ X` commutes with the right action: the half-braiding of `F b` moves it across `X`. -/
@[instance_reducible]
def tensorRightRightLinear (X : M) :
    letI := rightAction F
    (tensorRight X).RightLinear B :=
  letI := rightAction F
  TensorCat.rightLinearOfLineator (tensorRight X)
    (fun c b => α_ c (F.obj b).1 X ≪≫ whiskerLeftIso c ((F.obj b).2.β X) ≪≫
      (α_ c X (F.obj b).1).symm)
    (fun c b b' g => by
      change ((c ◁ (F.map g).f) ▷ X) ≫ (α_ c (F.obj b').1 X).hom ≫
          c ◁ ((F.obj b').2.β X).hom ≫ (α_ c X (F.obj b').1).inv =
        ((α_ c (F.obj b).1 X).hom ≫ c ◁ ((F.obj b).2.β X).hom ≫
          (α_ c X (F.obj b).1).inv) ≫ (c ⊗ X) ◁ (F.map g).f
      rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        (F.map g).comm, MonoidalCategory.whiskerLeft_comp_assoc]
      monoidal)
    (fun f b => by
      change ((f ▷ (F.obj b).1) ▷ X) ≫ (α_ _ (F.obj b).1 X).hom ≫
          _ ◁ ((F.obj b).2.β X).hom ≫ (α_ _ X (F.obj b).1).inv =
        ((α_ _ (F.obj b).1 X).hom ≫ _ ◁ ((F.obj b).2.β X).hom ≫
          (α_ _ X (F.obj b).1).inv) ≫ (f ▷ X) ▷ (F.obj b).1
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
      monoidal)
    (fun c b b' => by
      rw [rightAction_actionAssocIso_hom, rightAction_actionAssocIso_hom]
      change ((α_ c (F.obj (b ⊗ b')).1 X).hom ≫
            c ◁ ((F.obj (b ⊗ b')).2.β X).hom ≫ (α_ c X (F.obj (b ⊗ b')).1).inv) ≫
          (c ⊗ X) ◁ (δ F b b').f ≫ (α_ (c ⊗ X) (F.obj b).1 (F.obj b').1).inv =
        ((c ◁ (δ F b b').f ≫ (α_ c (F.obj b).1 (F.obj b').1).inv) ▷ X) ≫
          ((α_ (c ⊗ (F.obj b).1) (F.obj b').1 X).hom ≫
            (c ⊗ (F.obj b).1) ◁ ((F.obj b').2.β X).hom ≫
              (α_ (c ⊗ (F.obj b).1) X (F.obj b').1).inv) ≫
            ((α_ c (F.obj b).1 X).hom ≫ c ◁ ((F.obj b).2.β X).hom ≫
              (α_ c X (F.obj b).1).inv) ▷ (F.obj b').1
      have h := (δ F b b').comm X
      simp only [Center.tensor_β, Center.tensor_fst, Iso.trans_hom, whiskerLeftIso_hom,
        Iso.symm_hom, whiskerRightIso_hom] at h
      exact crossing_split _ _ _ _ h)
    (fun c => by
      rw [rightAction_actionUnitIso_hom, rightAction_actionUnitIso_hom]
      change ((α_ c (F.obj (𝟙_ B)).1 X).hom ≫
            c ◁ ((F.obj (𝟙_ B)).2.β X).hom ≫
              (α_ c X (F.obj (𝟙_ B)).1).inv) ≫
          (c ⊗ X) ◁ (η F).f ≫ (ρ_ (c ⊗ X)).hom =
        (c ◁ (η F).f ≫ (ρ_ c).hom) ▷ X
      have h := (η F).comm X
      simp only [Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom] at h
      exact crossing_unit _ _ h)

/-- `X ⊗ -` commutes with the right action by the inverse associator. -/
@[instance_reducible]
def tensorLeftRightLinear (X : M) :
    letI := rightAction F
    (tensorLeft X).RightLinear B :=
  letI := rightAction F
  TensorCat.rightLinearOfLineator (tensorLeft X)
    (fun c b => (α_ X c (F.obj b).1).symm)
    (fun c b b' g => by
      change (X ◁ (c ◁ (F.map g).f)) ≫ (α_ X c (F.obj b').1).inv =
        (α_ X c (F.obj b).1).inv ≫ (X ⊗ c) ◁ (F.map g).f
      monoidal)
    (fun f b => by
      change (X ◁ (f ▷ (F.obj b).1)) ≫ (α_ X _ (F.obj b).1).inv =
        (α_ X _ (F.obj b).1).inv ≫ (X ◁ f) ▷ (F.obj b).1
      monoidal)
    (fun c b b' => by
      rw [rightAction_actionAssocIso_hom, rightAction_actionAssocIso_hom]
      change (α_ X c (F.obj (b ⊗ b')).1).inv ≫
          (X ⊗ c) ◁ (δ F b b').f ≫ (α_ (X ⊗ c) (F.obj b).1 (F.obj b').1).inv =
        (X ◁ (c ◁ (δ F b b').f ≫ (α_ c (F.obj b).1 (F.obj b').1).inv)) ≫
          (α_ X (c ⊗ (F.obj b).1) (F.obj b').1).inv ≫
            (α_ X c (F.obj b).1).inv ▷ (F.obj b').1
      monoidal)
    (fun c => by
      rw [rightAction_actionUnitIso_hom, rightAction_actionUnitIso_hom]
      change (α_ X c (F.obj (𝟙_ B)).1).inv ≫
          (X ⊗ c) ◁ (η F).f ≫ (ρ_ (X ⊗ c)).hom = X ◁ (c ◁ (η F).f ≫ (ρ_ c).hom)
      monoidal)

/-- `- ⊗ X` commutes with the left action by the associator. -/
@[instance_reducible]
def tensorRightLeftLinear (X : M) :
    letI := leftAction F
    (tensorRight X).LeftLinear B :=
  letI := leftAction F
  TensorCat.leftLinearOfLineator (tensorRight X)
    (fun a c => α_ (F.obj a).1 c X)
    (fun g c => by
      change (((F.map g).f ▷ c) ▷ X) ≫ (α_ _ c X).hom =
        (α_ _ c X).hom ≫ (F.map g).f ▷ (c ⊗ X)
      monoidal)
    (fun a _ _ f => by
      change (((F.obj a).1 ◁ f) ▷ X) ≫ (α_ (F.obj a).1 _ X).hom =
        (α_ (F.obj a).1 _ X).hom ≫ (F.obj a).1 ◁ (f ▷ X)
      monoidal)
    (fun a a' c => by
      rw [leftAction_actionAssocIso_hom, leftAction_actionAssocIso_hom]
      change (α_ (F.obj (a ⊗ a')).1 c X).hom ≫
          (δ F a a').f ▷ (c ⊗ X) ≫ (α_ (F.obj a).1 (F.obj a').1 (c ⊗ X)).hom =
        (((δ F a a').f ▷ c ≫ (α_ (F.obj a).1 (F.obj a').1 c).hom) ▷ X) ≫
          (α_ (F.obj a).1 ((F.obj a').1 ⊗ c) X).hom ≫
            (F.obj a).1 ◁ (α_ (F.obj a').1 c X).hom
      monoidal)
    (fun c => by
      rw [leftAction_actionUnitIso_hom, leftAction_actionUnitIso_hom]
      change (α_ (F.obj (𝟙_ B)).1 c X).hom ≫
          (η F).f ▷ (c ⊗ X) ≫ (λ_ (c ⊗ X)).hom = ((η F).f ▷ c ≫ (λ_ c).hom) ▷ X
      monoidal)

/-- `X ⊗ -` commutes with the left action: the half-braiding of `F a` moves it across `X`. -/
@[instance_reducible]
def tensorLeftLeftLinear (X : M) :
    letI := leftAction F
    (tensorLeft X).LeftLinear B :=
  letI := leftAction F
  TensorCat.leftLinearOfLineator (tensorLeft X)
    (fun a c => (α_ X (F.obj a).1 c).symm ≪≫
      whiskerRightIso ((F.obj a).2.β X).symm c ≪≫ α_ (F.obj a).1 X c)
    (fun {a a'} g c => by
      change (X ◁ ((F.map g).f ▷ c)) ≫ (α_ X (F.obj a').1 c).inv ≫
          ((F.obj a').2.β X).inv ▷ c ≫ (α_ (F.obj a').1 X c).hom =
        ((α_ X (F.obj a).1 c).inv ≫ ((F.obj a).2.β X).inv ▷ c ≫
          (α_ (F.obj a).1 X c).hom) ≫ (F.map g).f ▷ (X ⊗ c)
      have h : X ◁ (F.map g).f ≫ ((F.obj a').2.β X).inv =
          ((F.obj a).2.β X).inv ≫ (F.map g).f ▷ X := by
        rw [Iso.eq_inv_comp, ← Category.assoc, ← (F.map g).comm, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      calc
        _ = 𝟙 _ ⊗≫ (X ◁ (F.map g).f ≫ ((F.obj a').2.β X).inv) ▷ c ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [h]; monoidal)
    (fun a _ _ f => by
      change (X ◁ ((F.obj a).1 ◁ f)) ≫ (α_ X (F.obj a).1 _).inv ≫
          ((F.obj a).2.β X).inv ▷ _ ≫ (α_ (F.obj a).1 X _).hom =
        ((α_ X (F.obj a).1 _).inv ≫ ((F.obj a).2.β X).inv ▷ _ ≫
          (α_ (F.obj a).1 X _).hom) ≫ (F.obj a).1 ◁ (X ◁ f)
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
      monoidal)
    (fun a a' c => by
      rw [leftAction_actionAssocIso_hom, leftAction_actionAssocIso_hom]
      change ((α_ X (F.obj (a ⊗ a')).1 c).inv ≫
            ((F.obj (a ⊗ a')).2.β X).inv ▷ c ≫ (α_ (F.obj (a ⊗ a')).1 X c).hom) ≫
          (δ F a a').f ▷ (X ⊗ c) ≫
            (α_ (F.obj a).1 (F.obj a').1 (X ⊗ c)).hom =
        (X ◁ ((δ F a a').f ▷ c ≫ (α_ (F.obj a).1 (F.obj a').1 c).hom)) ≫
          ((α_ X (F.obj a).1 ((F.obj a').1 ⊗ c)).inv ≫
            ((F.obj a).2.β X).inv ▷ ((F.obj a').1 ⊗ c) ≫
              (α_ (F.obj a).1 X ((F.obj a').1 ⊗ c)).hom) ≫
            (F.obj a).1 ◁ ((α_ X (F.obj a').1 c).inv ≫
              ((F.obj a').2.β X).inv ▷ c ≫ (α_ (F.obj a').1 X c).hom)
      have h : X ◁ (δ F a a').f ≫ ((F.obj a ⊗ F.obj a').2.β X).inv =
          ((F.obj (a ⊗ a')).2.β X).inv ≫ (δ F a a').f ▷ X := by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
        exact ((δ F a a').comm X).symm
      simp only [Center.tensor_β, Center.tensor_fst, Iso.trans_inv, whiskerLeftIso_inv,
        Iso.symm_inv, whiskerRightIso_inv, Category.assoc] at h
      exact crossing_split' _ _ _ _ h)
    (fun c => by
      rw [leftAction_actionUnitIso_hom, leftAction_actionUnitIso_hom]
      change ((α_ X (F.obj (𝟙_ B)).1 c).inv ≫
            ((F.obj (𝟙_ B)).2.β X).inv ▷ c ≫
              (α_ (F.obj (𝟙_ B)).1 X c).hom) ≫
          (η F).f ▷ (X ⊗ c) ≫ (λ_ (X ⊗ c)).hom = X ◁ ((η F).f ▷ c ≫ (λ_ c).hom)
      have h : X ◁ (η F).f ≫ ((𝟙_ (Center M)).2.β X).inv =
          ((F.obj (𝟙_ B)).2.β X).inv ≫ (η F).f ▷ X := by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
        exact ((η F).comm X).symm
      simp only [Center.tensorUnit_β, Iso.trans_inv, Iso.symm_inv] at h
      exact crossing_unit' _ _ h)

end CategoryTheory.Center
