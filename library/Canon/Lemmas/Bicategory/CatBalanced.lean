/-
Balanced pseudomonoids in the cartesian symmetric monoidal bicategory of categories.
-/
import Canon.Lemmas.Bicategory.CatShuffle
import Canon.Lemmas.Bicategory.CatPseudomonoid

/-!
# Balanced pseudomonoids in the bicategory of categories

In the cartesian symmetric monoidal bicategory `Cat` a braiding for a multiplication functor
`T : V × V ⥤ V` is a natural isomorphism with components `T (x, y) ≅ T (y, x)`, and a twist is
a natural automorphism of the identity functor of `V`.  The two hexagon equations of balanced
pseudomonoids are the hexagon identities of a braided monoidal category for the components,
the balance equation says that the twist of `T (x, y)` is `T` of the two twists followed by the
double braiding, and the unit equation says that the twist of the unit object is the identity.

A monoidal category with a braiding and a twist which satisfy these equations is therefore a
balanced pseudomonoid in `Cat`.

## Main definitions

* `CategoryTheory.CatCartesian.ofBalanced`: a monoidal category with a braiding and a twist as a
  balanced pseudomonoid in `Cat`.
* `CategoryTheory.CatCartesian.ofBraidedCategory`: a braided monoidal category with a twist as a
  balanced pseudomonoid in `Cat`.

## Main statements

* `CategoryTheory.CatCartesian.hexagonLaw_iff`, `CategoryTheory.CatCartesian.hexagonLaw'_iff`,
  `CategoryTheory.CatCartesian.balanceLaw_iff`, `CategoryTheory.CatCartesian.twistUnitLaw_iff`:
  the equations of balanced pseudomonoids in `Cat`, in components.
-/

universe v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.CatCartesian

variable {V : Type u} [Category.{v} V] (T : V × V ⥤ V)

/-- The braiding 2-cell of `Cat` of a natural isomorphism with components
`T (x, y) ≅ T (y, x)`. -/
def braidCell (c : T ≅ CategoryTheory.Prod.swap V V ⋙ T) :
    T.toCatHom ≅ braiding.bApp (Cat.of V) (Cat.of V) ≫ T.toCatHom :=
  Cat.Hom.isoMk c

/-- The twist 2-cell of `Cat` of a natural automorphism of the identity functor. -/
def twistCell (θ : 𝟭 V ≅ 𝟭 V) : 𝟙 (Cat.of V) ≅ 𝟙 (Cat.of V) :=
  Cat.Hom.isoMk θ

/-- The double braiding of a braiding 2-cell of `Cat` has the composites of the two braidings
as components. -/
theorem doubleBraid_app (c : T ≅ CategoryTheory.Prod.swap V V ⋙ T) (x y : V) :
    (BalancedPseudomonoid.doubleBraid (A := Cat.of V) syllepsis T.toCatHom
        (braidCell T c)).hom.toNatTrans.app (x, y) =
      c.hom.app (x, y) ≫ c.hom.app (y, x) := by
  refine HasApp.app_eq (η := (BalancedPseudomonoid.doubleBraid (A := Cat.of V) syllepsis
    T.toCatHom (braidCell T c)).hom) ?_
  refine HasApp.comp (hasApp_isoMk_hom c _) (HasApp.comp_isEqToHom
    (HasApp.whiskerLeft _ (hasApp_isoMk_hom c _)) ?_)
  repeat' first
    | exact isEqToHom_id _
    | apply IsEqToHom.comp
    | apply IsEqToHom.whiskerLeft
    | apply IsEqToHom.whiskerRight

set_option maxHeartbeats 4000000 in
-- the identity 2-cells of both pastings are removed one after the other
/-- The hexagon equation of balanced pseudomonoids in `Cat` for one factor braided past the
product of the other two is the first hexagon identity for the components. -/
theorem hexagonLaw_iff
    (a : T.prod (𝟭 V) ⋙ T ≅ prod.associator V V V ⋙ (𝟭 V).prod T ⋙ T)
    (c : T ≅ CategoryTheory.Prod.swap V V ⋙ T) :
    BalancedPseudomonoid.HexagonLaw (A := Cat.of V) hexagonators T.toCatHom (assocCell T a)
        (braidCell T c) ↔
      ∀ x y z : V,
        a.hom.app ((x, y), z) ≫ c.hom.app (x, T.obj (y, z)) ≫ a.hom.app ((y, z), x) =
          T.map (c.hom.app (x, y) ×ₘ 𝟙 z) ≫ a.hom.app ((y, x), z) ≫
            T.map (𝟙 y ×ₘ c.hom.app (x, z)) := by
  refine Iff.trans (HasApp.eq_iff
    (C := prodObj (prodObj (Cat.of V) (Cat.of V)) (Cat.of V))
    (D := Cat.of V)
    (X := fun p : (V × V) × V => T.obj (T.obj p.1, p.2))
    (Y := fun p : (V × V) × V => T.obj (p.1.2, T.obj (p.2, p.1.1)))
    (Φ := fun p : (V × V) × V => a.hom.app p ≫ c.hom.app (p.1.1, T.obj (p.1.2, p.2)) ≫
      a.hom.app ((p.1.2, p.2), p.1.1))
    (Ψ := fun p : (V × V) × V => T.map (c.hom.app p.1 ×ₘ 𝟙 p.2) ≫
      a.hom.app ((p.1.2, p.1.1), p.2) ≫ T.map (𝟙 p.1.2 ×ₘ c.hom.app (p.1.1, p.2)))
    (fun p => ?_) (fun p => ?_))
    ⟨fun h x y z => h ((x, y), z), fun h p => h p.1.1 p.1.2 p.2⟩
  · refine HasApp.comp (hasApp_isoMk_hom a _) (HasApp.isEqToHom_comp ?_
      (HasApp.comp (HasApp.whiskerLeft _ (hasApp_isoMk_hom c _))
        (HasApp.isEqToHom_comp ?_ (HasApp.isEqToHom_comp ?_ (HasApp.isEqToHom_comp ?_
          (HasApp.comp_isEqToHom (HasApp.whiskerLeft _ (hasApp_isoMk_hom a _)) ?_))))))
    all_goals
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight
  · refine HasApp.comp (HasApp.whiskerRight (HasApp.comp_isEqToHom
        (HasApp.prodMap₂_left (hasApp_isoMk_hom c _) ?_) ?_) _)
      (HasApp.isEqToHom_comp ?_ (HasApp.comp (HasApp.whiskerLeft _ (hasApp_isoMk_hom a _))
        (HasApp.isEqToHom_comp ?_ (HasApp.comp_isEqToHom
          (HasApp.whiskerLeft _ (HasApp.whiskerRight (HasApp.comp_isEqToHom
            (HasApp.prodMap₂_right ?_ (hasApp_isoMk_hom c _)) ?_) _)) ?_))))
    all_goals
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight

/-- The component of the associator read through the inverse associativity equivalence is the
inverse of the component of the associator. -/
theorem hasApp_assocInv
    (a : T.prod (𝟭 V) ⋙ T ≅ prod.associator V V V ⋙ (𝟭 V).prod T ⋙ T) (x y z : V) :
    HasApp (C := prodObj (Cat.of V) (prodObj (Cat.of V) (Cat.of V))) (D := Cat.of V)
      (X := T.obj (x, T.obj (y, z))) (Y := T.obj (T.obj (x, y), z))
      (Pseudomonoid.assocInv (S := tensorAssociator) (A := Cat.of V) T.toCatHom
        (assocCell T a)).hom (x, (y, z))
      (a.inv.app ((x, y), z)) := by
  refine HasApp.isEqToHom_comp ?_ (HasApp.isEqToHom_comp ?_ (HasApp.isEqToHom_comp ?_
    (HasApp.whiskerLeft _ (hasApp_isoMk_inv a _))))
  all_goals
    repeat' first
      | exact isEqToHom_id _
      | apply IsEqToHom.comp
      | apply IsEqToHom.whiskerLeft
      | apply IsEqToHom.whiskerRight

set_option maxHeartbeats 4000000 in
-- the identity 2-cells of both pastings are removed one after the other
/-- The hexagon equation of balanced pseudomonoids in `Cat` for the product of two factors
braided past the third is the second hexagon identity for the components. -/
theorem hexagonLaw'_iff
    (a : T.prod (𝟭 V) ⋙ T ≅ prod.associator V V V ⋙ (𝟭 V).prod T ⋙ T)
    (c : T ≅ CategoryTheory.Prod.swap V V ⋙ T) :
    BalancedPseudomonoid.HexagonLaw' (A := Cat.of V) hexagonators T.toCatHom (assocCell T a)
        (braidCell T c) ↔
      ∀ x y z : V,
        a.inv.app ((x, y), z) ≫ c.hom.app (T.obj (x, y), z) ≫ a.inv.app ((z, x), y) =
          T.map (𝟙 x ×ₘ c.hom.app (y, z)) ≫ a.inv.app ((x, z), y) ≫
            T.map (c.hom.app (x, z) ×ₘ 𝟙 y) := by
  refine Iff.trans (HasApp.eq_iff
    (C := prodObj (Cat.of V) (prodObj (Cat.of V) (Cat.of V)))
    (D := Cat.of V)
    (X := fun p : V × (V × V) => T.obj (p.1, T.obj p.2))
    (Y := fun p : V × (V × V) => T.obj (T.obj (p.2.2, p.1), p.2.1))
    (Φ := fun p : V × (V × V) => a.inv.app ((p.1, p.2.1), p.2.2) ≫
      c.hom.app (T.obj (p.1, p.2.1), p.2.2) ≫ a.inv.app ((p.2.2, p.1), p.2.1))
    (Ψ := fun p : V × (V × V) => T.map (𝟙 p.1 ×ₘ c.hom.app p.2) ≫
      a.inv.app ((p.1, p.2.2), p.2.1) ≫ T.map (c.hom.app (p.1, p.2.2) ×ₘ 𝟙 p.2.1))
    (fun p => ?_) (fun p => ?_))
    ⟨fun h x y z => h (x, (y, z)), fun h p => h p.1 p.2.1 p.2.2⟩
  · refine HasApp.comp (hasApp_assocInv T a _ _ _) (HasApp.isEqToHom_comp ?_
      (HasApp.comp (HasApp.whiskerLeft _ (hasApp_isoMk_hom c _))
        (HasApp.isEqToHom_comp ?_ (HasApp.isEqToHom_comp ?_ (HasApp.isEqToHom_comp ?_
          (HasApp.comp_isEqToHom (HasApp.whiskerLeft _ (hasApp_assocInv T a _ _ _)) ?_))))))
    all_goals
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight
  · refine HasApp.comp (HasApp.whiskerRight (HasApp.comp_isEqToHom
        (HasApp.prodMap₂_right ?_ (hasApp_isoMk_hom c _)) ?_) _)
      (HasApp.isEqToHom_comp ?_ (HasApp.comp (HasApp.whiskerLeft _ (hasApp_assocInv T a _ _ _))
        (HasApp.isEqToHom_comp ?_ (HasApp.comp_isEqToHom
          (HasApp.whiskerLeft _ (HasApp.whiskerRight (HasApp.comp_isEqToHom
            (HasApp.prodMap₂_left (hasApp_isoMk_hom c _) ?_) ?_) _)) ?_))))
    all_goals
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight

set_option maxHeartbeats 4000000 in
-- the identity 2-cells of both pastings are removed one after the other
/-- The balance equation of balanced pseudomonoids in `Cat` says that the twist of `T (x, y)`
is `T` of the twists of `x` and `y` followed by the double braiding. -/
theorem balanceLaw_iff (c : T ≅ CategoryTheory.Prod.swap V V ⋙ T) (θ : 𝟭 V ≅ 𝟭 V) :
    BalancedPseudomonoid.BalanceLaw (A := Cat.of V) syllepsis T.toCatHom (braidCell T c)
        (twistCell θ) ↔
      ∀ x y : V,
        θ.hom.app (T.obj (x, y)) =
          T.map (θ.hom.app x ×ₘ θ.hom.app y) ≫ c.hom.app (x, y) ≫ c.hom.app (y, x) := by
  refine Iff.trans (HasApp.eq_iff
    (C := prodObj (Cat.of V) (Cat.of V))
    (D := Cat.of V)
    (X := fun p : V × V => T.obj p)
    (Y := fun p : V × V => T.obj p)
    (Φ := fun p : V × V => θ.hom.app (T.obj p))
    (Ψ := fun p : V × V => T.map (θ.hom.app p.1 ×ₘ θ.hom.app p.2) ≫ c.hom.app p ≫
      c.hom.app (p.2, p.1))
    (fun p => ?_) (fun p => ?_))
    ⟨fun h x y => h (x, y), fun h p => h p.1 p.2⟩
  · refine HasApp.isEqToHom_comp ?_ (HasApp.comp_isEqToHom
      (HasApp.whiskerLeft _ (hasApp_isoMk_hom θ _)) ?_)
    all_goals
      repeat' first
        | exact isEqToHom_id _
  · refine HasApp.isEqToHom_comp ?_ (HasApp.comp
      (HasApp.whiskerRight (HasApp.prod (hasApp_isoMk_hom θ _) (hasApp_isoMk_hom θ _)) _)
      (HasApp.isEqToHom_comp ?_ (HasApp.comp (hasApp_isoMk_hom c _)
        (HasApp.comp_isEqToHom (HasApp.whiskerLeft _ (hasApp_isoMk_hom c _)) ?_))))
    all_goals
      repeat' first
        | exact isEqToHom_id _
        | apply IsEqToHom.comp
        | apply IsEqToHom.whiskerLeft
        | apply IsEqToHom.whiskerRight

/-- The unit equation of the twist of balanced pseudomonoids in `Cat` says that the twist of the
unit object is the identity. -/
theorem twistUnitLaw_iff (u : Cat.chosenTerminal.{v, u} ⥤ V) (θ : 𝟭 V ≅ 𝟭 V) :
    BalancedPseudomonoid.TwistUnitLaw (A := Cat.of V) u.toCatHom (twistCell θ) ↔
      θ.hom.app (u.obj unitPoint) = 𝟙 (u.obj unitPoint) := by
  refine Iff.trans (HasApp.eq_iff
    (C := Cat.chosenTerminal)
    (D := Cat.of V)
    (X := fun p : Cat.chosenTerminal.{v, u} => u.obj p)
    (Y := fun p : Cat.chosenTerminal.{v, u} => u.obj p)
    (Φ := fun p : Cat.chosenTerminal.{v, u} => θ.hom.app (u.obj p))
    (Ψ := fun p : Cat.chosenTerminal.{v, u} => 𝟙 (u.obj p))
    (fun p => HasApp.whiskerLeft _ (hasApp_isoMk_hom θ _)) (fun p => hasApp_id _ _))
    ⟨fun h => h unitPoint, fun h _ => h⟩

/-! ### Monoidal categories with a braiding and a twist -/

section Monoidal

open MonoidalCategory

variable (V : Type u) [Category.{v} V] [MonoidalCategory V]

/-- For a monoidal category the hexagon equation of balanced pseudomonoids in `Cat` for one
factor braided past the product of the other two is the first hexagon identity of a braiding. -/
theorem hexagonLaw_monoidal_iff
    (c : MonoidalCategory.tensor V ≅ CategoryTheory.Prod.swap V V ⋙ MonoidalCategory.tensor V) :
    BalancedPseudomonoid.HexagonLaw (A := Cat.of V) hexagonators
        (MonoidalCategory.tensor V).toCatHom
        (assocCell (MonoidalCategory.tensor V) (associatorNatIso V))
        (braidCell (MonoidalCategory.tensor V) c) ↔
      ∀ x y z : V,
        (α_ x y z).hom ≫ c.hom.app (x, y ⊗ z) ≫ (α_ y z x).hom =
          c.hom.app (x, y) ▷ z ≫ (α_ y x z).hom ≫ y ◁ c.hom.app (x, z) := by
  refine (hexagonLaw_iff _ _ _).trans (forall₃_congr fun x y z => ?_)
  rw [← tensorHom_id, ← id_tensorHom]
  rfl

/-- For a monoidal category the hexagon equation of balanced pseudomonoids in `Cat` for the
product of two factors braided past the third is the second hexagon identity of a braiding. -/
theorem hexagonLaw'_monoidal_iff
    (c : MonoidalCategory.tensor V ≅ CategoryTheory.Prod.swap V V ⋙ MonoidalCategory.tensor V) :
    BalancedPseudomonoid.HexagonLaw' (A := Cat.of V) hexagonators
        (MonoidalCategory.tensor V).toCatHom
        (assocCell (MonoidalCategory.tensor V) (associatorNatIso V))
        (braidCell (MonoidalCategory.tensor V) c) ↔
      ∀ x y z : V,
        (α_ x y z).inv ≫ c.hom.app (x ⊗ y, z) ≫ (α_ z x y).inv =
          x ◁ c.hom.app (y, z) ≫ (α_ x z y).inv ≫ c.hom.app (x, z) ▷ y := by
  refine (hexagonLaw'_iff _ _ _).trans (forall₃_congr fun x y z => ?_)
  rw [← tensorHom_id, ← id_tensorHom]
  rfl

/-- For a monoidal category the balance equation of balanced pseudomonoids in `Cat` says that
the twist of `x ⊗ y` is the tensor product of the twists followed by the double braiding. -/
theorem balanceLaw_monoidal_iff
    (c : MonoidalCategory.tensor V ≅ CategoryTheory.Prod.swap V V ⋙ MonoidalCategory.tensor V)
    (θ : 𝟭 V ≅ 𝟭 V) :
    BalancedPseudomonoid.BalanceLaw (A := Cat.of V) syllepsis
        (MonoidalCategory.tensor V).toCatHom (braidCell (MonoidalCategory.tensor V) c)
        (twistCell θ) ↔
      ∀ x y : V,
        θ.hom.app (x ⊗ y) =
          (θ.hom.app x ⊗ₘ θ.hom.app y) ≫ c.hom.app (x, y) ≫ c.hom.app (y, x) :=
  balanceLaw_iff (MonoidalCategory.tensor V) c θ

/-- For a monoidal category the unit equation of the twist of balanced pseudomonoids in `Cat`
says that the twist of the unit object is the identity. -/
theorem twistUnitLaw_monoidal_iff (θ : 𝟭 V ≅ 𝟭 V) :
    BalancedPseudomonoid.TwistUnitLaw (A := Cat.of V) (unitFunctor V).toCatHom (twistCell θ) ↔
      θ.hom.app (𝟙_ V) = 𝟙 (𝟙_ V) :=
  twistUnitLaw_iff (unitFunctor V) θ

/-- A monoidal category with a braiding `c` and a twist `θ` as a balanced pseudomonoid in the
cartesian symmetric monoidal bicategory `Cat`: the pseudomonoid of the monoidal category with
the 2-cells of `c` and `θ`, when `c` satisfies the two hexagon identities, the twist of a tensor
product is the tensor product of the twists followed by the double braiding, and the twist of
the unit object is the identity. -/
def ofBalanced
    (c : MonoidalCategory.tensor V ≅ CategoryTheory.Prod.swap V V ⋙ MonoidalCategory.tensor V)
    (θ : 𝟭 V ≅ 𝟭 V)
    (hexagon_forward : ∀ x y z : V,
      (α_ x y z).hom ≫ c.hom.app (x, y ⊗ z) ≫ (α_ y z x).hom =
        c.hom.app (x, y) ▷ z ≫ (α_ y x z).hom ≫ y ◁ c.hom.app (x, z))
    (hexagon_reverse : ∀ x y z : V,
      (α_ x y z).inv ≫ c.hom.app (x ⊗ y, z) ≫ (α_ z x y).inv =
        x ◁ c.hom.app (y, z) ≫ (α_ x z y).inv ≫ c.hom.app (x, z) ▷ y)
    (balance : ∀ x y : V,
      θ.hom.app (x ⊗ y) =
        (θ.hom.app x ⊗ₘ θ.hom.app y) ≫ c.hom.app (x, y) ≫ c.hom.app (y, x))
    (twist_unit : θ.hom.app (𝟙_ V) = 𝟙 (𝟙_ V)) :
    BalancedPseudomonoid symMonBicat.{v, u} where
  toPseudomonoid := ofMonoidalCategory V
  braid := braidCell (MonoidalCategory.tensor V) c
  twist := twistCell θ
  hexagon := (hexagonLaw_monoidal_iff V c).2 hexagon_forward
  hexagon' := (hexagonLaw'_monoidal_iff V c).2 hexagon_reverse
  balance := (balanceLaw_monoidal_iff V c θ).2 balance
  twist_one := (twistUnitLaw_monoidal_iff V θ).2 twist_unit

variable [BraidedCategory V]

/-- The braiding of a braided monoidal category as a natural isomorphism between the tensor
product and the tensor product of the exchanged pair. -/
def braidingNatIso :
    MonoidalCategory.tensor V ≅ CategoryTheory.Prod.swap V V ⋙ MonoidalCategory.tensor V :=
  NatIso.ofComponents (fun p => β_ p.1 p.2) (by
    intro p q f
    exact BraidedCategory.braiding_naturality f.1 f.2)

/-- A braided monoidal category with a twist as a balanced pseudomonoid in the cartesian
symmetric monoidal bicategory `Cat`: the twist is a natural automorphism `θ` of the identity
functor whose component at `x ⊗ y` is the tensor product of its components followed by the
double braiding, and whose component at the unit object is the identity. -/
def ofBraidedCategory (θ : 𝟭 V ≅ 𝟭 V)
    (balance : ∀ x y : V,
      θ.hom.app (x ⊗ y) = (θ.hom.app x ⊗ₘ θ.hom.app y) ≫ (β_ x y).hom ≫ (β_ y x).hom)
    (twist_unit : θ.hom.app (𝟙_ V) = 𝟙 (𝟙_ V)) :
    BalancedPseudomonoid symMonBicat.{v, u} :=
  ofBalanced V (braidingNatIso V) θ (fun x y z => BraidedCategory.hexagon_forward x y z)
    (fun x y z => BraidedCategory.hexagon_reverse x y z) balance twist_unit

end Monoidal

end CategoryTheory.CatCartesian
