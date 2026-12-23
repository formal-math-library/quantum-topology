import Canon.CategoryTheory.Monoidal.Module.Presentable

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Pr

open MonoidalCategory MonoidalCategory.MonoidalRightAction

/-- *Right module data* of `M` over a monoidal category `A`, with the associativity constraint in
the direction of α in Definition 2.18 (`α_` here): an action
`actionObj m a` (written `m ⊙ a` here) with its action on morphisms, a natural family
`assoc m a b : (m ⊙ a) ⊙ b ≅ m ⊙ (a ⊗ b)`, a natural `unit m : m ⊙ 1 ≅ m`, the pentagon
`pentagon` against `α_`, and the unit triangle `triangle` against `λ_`.
Regime: `A` is any monoidal category and `M` any category, each in its own pair of universes; the
source's right `A`-module in `Pr k` is the case of objects of `Pr k` with an `A` of
`IsTensorCategory`, where the action must moreover be bilinear cocontinuous
(`Pr.IsRightModuleCategory`, on the `MonoidalRightAction` that
`rightModuleData_equiv_monoidalRightAction` gives). The source prints the pentagon and the unit
isomorphism; the triangle is the unit axiom `actionHom_leftUnitor` of Mathlib's
`MonoidalRightAction`, the convention of Etingof–Gelaki–Nikshych–Ostrik (Section 7.1) and of
Douglas–Schommer-Pries–Snyder (Section 2.2). Mathlib's other unit axiom `actionHom_rightUnitor`
and its whiskering compatibilities are not fields: `RightModuleData.toMonoidalRightAction` derives
them, the first from the pentagon, the triangle and naturality by Kelly's argument.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.22.
Catalogue: qt-def-module-category-over-a-tensor-category-in-pr. -/
structure RightModuleData (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A]
    (M : Type u₂) [Category.{v₂} M] where
  /-- The action `m ⊙ a` on objects. -/
  actionObj : M → A → M
  /-- The action `f ⊙ a` of a morphism `f` of `M` on an object `a` of `A`. -/
  actionHomLeft {m m' : M} (f : m ⟶ m') (a : A) : actionObj m a ⟶ actionObj m' a
  /-- The action `m ⊙ g` of an object `m` of `M` on a morphism `g` of `A`. -/
  actionHomRight (m : M) {a a' : A} (g : a ⟶ a') : actionObj m a ⟶ actionObj m a'
  /-- The action `f ⊙ g` of a pair of morphisms. -/
  actionHom {m m' : M} {a a' : A} (f : m ⟶ m') (g : a ⟶ a') : actionObj m a ⟶ actionObj m' a'
  /-- The associativity constraint `(m ⊙ a) ⊙ b ≅ m ⊙ (a ⊗ b)`. -/
  assoc (m : M) (a b : A) : actionObj (actionObj m a) b ≅ actionObj m (a ⊗ b)
  /-- The unit constraint `m ⊙ 1 ≅ m`. -/
  unit (m : M) : actionObj m (𝟙_ A) ≅ m
  actionHom_def {m m' : M} {a a' : A} (f : m ⟶ m') (g : a ⟶ a') :
    actionHom f g = actionHomLeft f a ≫ actionHomRight m' g
  actionHomRight_id (m : M) (a : A) : actionHomRight m (𝟙 a) = 𝟙 (actionObj m a)
  id_actionHomLeft (m : M) (a : A) : actionHomLeft (𝟙 m) a = 𝟙 (actionObj m a)
  actionHom_comp {m m' m'' : M} {a a' a'' : A} (f₁ : m ⟶ m') (f₂ : m' ⟶ m'') (g₁ : a ⟶ a')
    (g₂ : a' ⟶ a'') : actionHom (f₁ ≫ f₂) (g₁ ≫ g₂) = actionHom f₁ g₁ ≫ actionHom f₂ g₂
  assoc_naturality {m m' : M} {a a' b b' : A} (f : m ⟶ m') (g : a ⟶ a') (h : b ⟶ b') :
    actionHom (actionHom f g) h ≫ (assoc m' a' b').hom = (assoc m a b).hom ≫ actionHom f (g ⊗ₘ h)
  unit_naturality {m m' : M} (f : m ⟶ m') :
    actionHomLeft f (𝟙_ A) ≫ (unit m').hom = (unit m).hom ≫ f
  pentagon (m : M) (a b c : A) :
    actionHomLeft (assoc m a b).hom c ≫ (assoc m (a ⊗ b) c).hom ≫ actionHomRight m (α_ a b c).hom =
      (assoc (actionObj m a) b c).hom ≫ (assoc m a (b ⊗ c)).hom
  triangle (m : M) (b : A) :
    (assoc m (𝟙_ A) b).hom ≫ actionHomRight m (λ_ b).hom = actionHomLeft (unit m).hom b

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {M : Type u₂} [Category.{v₂} M]

/-- The Mathlib right action of right module data `D`: the same action, with
`αᵣ m a b := (D.assoc m a b).symm` and `ρᵣ := D.unit`; the whiskering compatibilities are derived
from `D.assoc_naturality`, and `actionHom_rightUnitor` from `D.pentagon` and `D.triangle` (after
acting by `𝟙_ A`, which is faithful by `D.unit_naturality`). Auxiliary: the forward map of
`rightModuleData_equiv_monoidalRightAction`.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.22
(auxiliary; the notion in the direction of α in Definition 2.18 is `Pr.RightModuleData`).
Catalogue: qt-def-module-category-over-a-tensor-category-in-pr. -/
@[instance_reducible]
def RightModuleData.toMonoidalRightAction (D : RightModuleData A M) : MonoidalRightAction A M :=
  have hid_left : ∀ {m m' : M} (f : m ⟶ m') (a : A), D.actionHom f (𝟙 a) = D.actionHomLeft f a :=
    fun f a => by rw [D.actionHom_def, D.actionHomRight_id, Category.comp_id]
  have hid_right : ∀ (m : M) {a a' : A} (g : a ⟶ a'), D.actionHom (𝟙 m) g = D.actionHomRight m g :=
    by intro m a a' g; rw [D.actionHom_def, D.id_actionHomLeft, Category.id_comp]
  have hcomp : ∀ {m m' m'' : M} (f : m ⟶ m') (f' : m' ⟶ m'') (a : A),
      D.actionHomLeft (f ≫ f') a = D.actionHomLeft f a ≫ D.actionHomLeft f' a := fun f f' a => by
    have h := D.actionHom_comp f f' (𝟙 a) (𝟙 a)
    rwa [Category.comp_id, hid_left, hid_left, hid_left] at h
  have hcompR : ∀ (m : M) {a a' a'' : A} (g : a ⟶ a') (g' : a' ⟶ a''),
      D.actionHomRight m (g ≫ g') = D.actionHomRight m g ≫ D.actionHomRight m g' := by
    intro m a a' a'' g g'
    have h := D.actionHom_comp (𝟙 m) (𝟙 m) g g'
    rwa [Category.comp_id, hid_right, hid_right, hid_right] at h
  have hnat_mid : ∀ (m : M) {a a' : A} (g : a ⟶ a') (b : A),
      D.actionHomLeft (D.actionHomRight m g) b ≫ (D.assoc m a' b).hom =
        (D.assoc m a b).hom ≫ D.actionHomRight m (g ▷ b) := by
    intro m a a' g b
    have h := D.assoc_naturality (𝟙 m) g (𝟙 b)
    simpa only [hid_right, hid_left, tensorHom_id] using h
  have hnat_right : ∀ (m : M) (a : A) {b b' : A} (h : b ⟶ b'),
      D.actionHomRight (D.actionObj m a) h ≫ (D.assoc m a b').hom =
        (D.assoc m a b).hom ≫ D.actionHomRight m (a ◁ h) := by
    intro m a b b' h
    have h' := D.assoc_naturality (𝟙 m) (𝟙 a) h
    simpa only [hid_right, D.actionHomRight_id, id_tensorHom] using h'
  have hfaith : ∀ {x y : M} (f g : x ⟶ y),
      D.actionHomLeft f (𝟙_ A) = D.actionHomLeft g (𝟙_ A) → f = g := by
    intro x y f g H
    have h1 := D.unit_naturality f
    have h2 := D.unit_naturality g
    rw [H] at h1
    exact (cancel_epi (D.unit x).hom).1 (h1.symm.trans h2)
  { actionObj := D.actionObj
    actionHomLeft := D.actionHomLeft
    actionHomRight := D.actionHomRight
    actionHom := D.actionHom
    actionAssocIso := fun m a b => (D.assoc m a b).symm
    actionUnitIso := D.unit
    actionHom_def := D.actionHom_def
    actionHomRight_id := fun a m => D.actionHomRight_id m a
    id_actionHomLeft := fun a m => D.id_actionHomLeft m a
    actionHom_comp := D.actionHom_comp
    actionAssocIso_hom_naturality := fun f g h => by
      dsimp only [Iso.symm_hom]
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (D.assoc_naturality f g h).symm
    actionUnitIso_hom_naturality := fun f => (D.unit_naturality f).symm
    actionHomRight_whiskerRight := fun f c m => by
      have h := D.assoc_naturality (𝟙 m) f (𝟙 c)
      simp only [hid_right, hid_left, tensorHom_id] at h
      dsimp only [Iso.symm_hom, Iso.symm_inv]
      rw [h, Iso.inv_hom_id_assoc]
    whiskerRight_actionHomLeft := fun c _ _ f m => by
      have h := D.assoc_naturality (𝟙 m) (𝟙 c) f
      simp only [hid_right, D.actionHomRight_id, id_tensorHom] at h
      dsimp only [Iso.symm_hom, Iso.symm_inv]
      rw [h, Iso.inv_hom_id_assoc]
    actionHom_associator := fun a b c m => by
      dsimp only [Iso.symm_hom]
      have hX : D.actionHomLeft (D.assoc m a b).inv c ≫ D.actionHomLeft (D.assoc m a b).hom c =
          𝟙 _ := by
        rw [← hcomp, Iso.inv_hom_id, D.id_actionHomLeft]
      calc D.actionHomRight m (α_ a b c).hom ≫ (D.assoc m a (b ⊗ c)).inv ≫
            (D.assoc (D.actionObj m a) b c).inv
          = (D.assoc m (a ⊗ b) c).inv ≫ D.actionHomLeft (D.assoc m a b).inv c ≫
              (D.actionHomLeft (D.assoc m a b).hom c ≫ (D.assoc m (a ⊗ b) c).hom ≫
                D.actionHomRight m (α_ a b c).hom) ≫
              (D.assoc m a (b ⊗ c)).inv ≫ (D.assoc (D.actionObj m a) b c).inv := by
            simp only [Category.assoc]
            rw [reassoc_of% hX, Iso.inv_hom_id_assoc]
        _ = (D.assoc m (a ⊗ b) c).inv ≫ D.actionHomLeft (D.assoc m a b).inv c ≫
              ((D.assoc (D.actionObj m a) b c).hom ≫ (D.assoc m a (b ⊗ c)).hom) ≫
              (D.assoc m a (b ⊗ c)).inv ≫ (D.assoc (D.actionObj m a) b c).inv := by
            rw [D.pentagon]
        _ = (D.assoc m (a ⊗ b) c).inv ≫ D.actionHomLeft (D.assoc m a b).inv c := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    actionHom_leftUnitor := fun b m => by
      dsimp only [Iso.symm_hom]
      rw [← D.triangle, Iso.inv_hom_id_assoc]
    actionHom_rightUnitor := fun a m => by
      have hK : (D.assoc m a (𝟙_ A)).hom ≫ D.actionHomRight m (ρ_ a).hom =
          (D.unit (D.actionObj m a)).hom := by
        apply hfaith
        rw [hcomp, ← cancel_mono (D.assoc m a (𝟙_ A)).hom, Category.assoc, hnat_mid,
          ← MonoidalCategory.triangle, hcompR, reassoc_of% (D.pentagon m a (𝟙_ A) (𝟙_ A)),
          ← hnat_right, reassoc_of% (D.triangle (D.actionObj m a) (𝟙_ A))]
      dsimp only [Iso.symm_hom]
      rw [← hK, Iso.inv_hom_id_assoc] }

/-- The right module data of a Mathlib right action: the same action, with
`assoc m a b := (αᵣ m a b).symm` and `unit := ρᵣ`. Auxiliary: the inverse map of
`rightModuleData_equiv_monoidalRightAction`.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.22
(auxiliary; the notion in the direction of α in Definition 2.18 is `Pr.RightModuleData`).
Catalogue: qt-def-module-category-over-a-tensor-category-in-pr. -/
def RightModuleData.ofMonoidalRightAction (R : MonoidalRightAction A M) : RightModuleData A M :=
  letI := R
  { actionObj := fun m a => m ⊙ᵣ a
    actionHomLeft := fun f a => f ⊵ᵣ a
    actionHomRight := fun m _ _ g => m ⊴ᵣ g
    actionHom := fun f g => f ⊙ᵣₘ g
    assoc := fun m a b => (αᵣ m a b).symm
    unit := fun m => ρᵣ m
    actionHom_def := fun f g => MonoidalRightAction.actionHom_def f g
    actionHomRight_id := fun m a => MonoidalRightAction.actionHomRight_id a m
    id_actionHomLeft := fun m a => MonoidalRightAction.id_actionHomLeft a m
    actionHom_comp := fun f₁ f₂ g₁ g₂ => MonoidalRightAction.actionHom_comp f₁ f₂ g₁ g₂
    assoc_naturality := fun f g h => MonoidalRightAction.actionAssocIso_inv_naturality f g h
    unit_naturality := fun f => (MonoidalRightAction.actionUnitIso_hom_naturality f).symm
    pentagon := fun m a b c => by
      dsimp only [Iso.symm_hom]
      calc (αᵣ m a b).inv ⊵ᵣ c ≫ (αᵣ m (a ⊗ b) c).inv ≫ m ⊴ᵣ (α_ a b c).hom
          = (αᵣ m a b).inv ⊵ᵣ c ≫ (αᵣ m (a ⊗ b) c).inv ≫
              (m ⊴ᵣ (α_ a b c).hom ≫ (αᵣ m a (b ⊗ c)).hom ≫ (αᵣ (m ⊙ᵣ a) b c).hom) ≫
              (αᵣ (m ⊙ᵣ a) b c).inv ≫ (αᵣ m a (b ⊗ c)).inv := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
        _ = (αᵣ m a b).inv ⊵ᵣ c ≫ (αᵣ m (a ⊗ b) c).inv ≫
              ((αᵣ m (a ⊗ b) c).hom ≫ (αᵣ m a b).hom ⊵ᵣ c) ≫
              (αᵣ (m ⊙ᵣ a) b c).inv ≫ (αᵣ m a (b ⊗ c)).inv := by
            rw [actionHom_associator]
        _ = (αᵣ (m ⊙ᵣ a) b c).inv ≫ (αᵣ m a (b ⊗ c)).inv := by
            simp only [Category.assoc, Iso.inv_hom_id_assoc, inv_hom_actionHomLeft_assoc]
    triangle := fun m b => by
      dsimp only [Iso.symm_hom]
      rw [actionHom_leftUnitor, Iso.inv_hom_id_assoc] }

/-- The dictionary between right module data in the direction of α in Definition 2.18 and
Mathlib's `MonoidalRightAction`: the same action, `αᵣ m a b = (assoc m a b).symm` and
`ρᵣ m = unit m`. Both round trips hold definitionally (on the Mathlib side after a case split).
Regime: `A` any monoidal category, `M` any category; the source's case is `A`, `M : Pr k`.
Not claimed: linearity or cocontinuity; the dictionary leaves the mixin
`Pr.IsRightModuleCategory` untouched.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.22.
Catalogue: qt-def-module-category-over-a-tensor-category-in-pr. -/
def rightModuleData_equiv_monoidalRightAction (A : Type u₁) [Category.{v₁} A]
    [MonoidalCategory A] (M : Type u₂) [Category.{v₂} M] :
    RightModuleData A M ≃ MonoidalRightAction A M where
  toFun D := D.toMonoidalRightAction
  invFun R := RightModuleData.ofMonoidalRightAction R
  left_inv _ := rfl
  right_inv R := by
    cases R
    rfl

end CategoryTheory.Pr
