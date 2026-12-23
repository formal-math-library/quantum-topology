import Canon.CategoryTheory.Monoidal.CategoricalGroup.Basic
import Canon.Lemmas.CategoryTheory.TensorInverse

/-!
# The obstruction to lifting a homomorphism into a categorical group

In a categorical group `C` the automorphisms of the unit form an abelian group `A`, every
automorphism group `Aut X` is `A` through `a ↦ a ▷ X`, and comparing this with `a ↦ X ◁ a` makes
the objects act on `A`.

Given objects `x g` indexed by a monoid `G` and isomorphisms `φ g h : x g ⊗ x h ≅ x (g * h)`, the
two composites `(x g ⊗ x h) ⊗ x k ⟶ x (g * h * k)` differ by an element `discrepancy φ g h k` of
`A`. It is a twisted 3-cocycle, it changes by a coboundary with `φ`, and a monoidal functor
`Discrete G ⥤ C` with objects isomorphic to `x g` exists exactly when it is a coboundary.

## Main results

* `CategoryTheory.IsCategoricalGroup.unitActEquiv`: `A ≃* Aut X`.
* `CategoryTheory.IsCategoricalGroup.conjHom`: the action of `Skeleton C` on `A`.
* `CategoryTheory.IsCategoricalGroup.discrepancy_cocycle`: the cocycle identity.
* `CategoryTheory.IsCategoricalGroup.discrepancy_change`: the change by a coboundary.
* `CategoryTheory.IsCategoricalGroup.exists_monoidalFunctor_iff`: the lifting criterion.
-/

universe v u w

namespace CategoryTheory.IsCategoricalGroup

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section UnitAction

/-- The automorphisms of the unit object of a monoidal category form a commutative group. -/
@[reducible] def commGroupAutUnit : CommGroup (Aut (𝟙_ C)) where
  mul_comm a b := by
    ext
    change b.hom ≫ a.hom = a.hom ≫ b.hom
    have h := whisker_exchange b.hom a.hom
    simp only [whiskerRight_id, id_whiskerLeft, unitors_equal, unitors_inv_equal, Category.assoc,
      Iso.inv_hom_id_assoc, cancel_epi] at h
    exact ((cancel_mono (ρ_ (𝟙_ C)).inv).1 (by simpa only [Category.assoc] using h)).symm

attribute [local instance] commGroupAutUnit

/-- An automorphism of the unit acting on an object by tensoring from the left. -/
def unitAct (a : Aut (𝟙_ C)) (X : C) : Aut X :=
  (λ_ X).symm ≪≫ whiskerRightIso a X ≪≫ λ_ X

/-- An automorphism of the unit acting on an object by tensoring from the right. -/
def unitActRight (X : C) (a : Aut (𝟙_ C)) : Aut X :=
  (ρ_ X).symm ≪≫ whiskerLeftIso X a ≪≫ ρ_ X

theorem unitAct_hom (a : Aut (𝟙_ C)) (X : C) :
    (unitAct a X).hom = (λ_ X).inv ≫ a.hom ▷ X ≫ (λ_ X).hom := rfl

theorem unitActRight_hom (X : C) (a : Aut (𝟙_ C)) :
    (unitActRight X a).hom = (ρ_ X).inv ≫ X ◁ a.hom ≫ (ρ_ X).hom := rfl

theorem unitAct_comp (a b : Aut (𝟙_ C)) (X : C) :
    (unitAct a X).hom ≫ (unitAct b X).hom = (unitAct (a * b) X).hom := by
  rw [mul_comm a b]
  change _ = (λ_ X).inv ≫ (a.hom ≫ b.hom) ▷ X ≫ (λ_ X).hom
  simp [unitAct_hom]

@[simp] theorem unitAct_one (X : C) : (unitAct (1 : Aut (𝟙_ C)) X).hom = 𝟙 X := by
  change (λ_ X).inv ≫ 𝟙 (𝟙_ C) ▷ X ≫ (λ_ X).hom = 𝟙 X
  simp

theorem unitAct_mul (a b : Aut (𝟙_ C)) (X : C) : unitAct (a * b) X = unitAct a X * unitAct b X := by
  ext
  change _ = (unitAct b X).hom ≫ (unitAct a X).hom
  rw [unitAct_comp, mul_comm]

theorem unitActRight_mul (X : C) (a b : Aut (𝟙_ C)) :
    unitActRight X (a * b) = unitActRight X a * unitActRight X b := by
  ext
  change (ρ_ X).inv ≫ X ◁ (b.hom ≫ a.hom) ≫ (ρ_ X).hom =
    (unitActRight X b).hom ≫ (unitActRight X a).hom
  simp [unitActRight_hom]

/-- The action of an automorphism of the unit commutes with every morphism. -/
@[reassoc]
theorem unitAct_naturality (a : Aut (𝟙_ C)) {X Y : C} (f : X ⟶ Y) :
    (unitAct a X).hom ≫ f = f ≫ (unitAct a Y).hom := by
  simp only [unitAct_hom, Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc,
    leftUnitor_inv_naturality_assoc]

/-- The right action of an automorphism of the unit commutes with every morphism. -/
@[reassoc]
theorem unitActRight_naturality (a : Aut (𝟙_ C)) {X Y : C} (f : X ⟶ Y) :
    (unitActRight X a).hom ≫ f = f ≫ (unitActRight Y a).hom := by
  simp only [unitActRight_hom, Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc]

/-- The left action on a tensor product is the left action on the first factor. -/
theorem unitAct_tensor (a : Aut (𝟙_ C)) (X Y : C) :
    (unitAct a X).hom ▷ Y = (unitAct a (X ⊗ Y)).hom := by
  simp only [unitAct_hom]
  generalize a.hom = f
  monoidal

/-- Whiskering the left action on the second factor gives the right action on the first. -/
theorem whiskerLeft_unitAct (X : C) (a : Aut (𝟙_ C)) (Y : C) :
    X ◁ (unitAct a Y).hom = (unitActRight X a).hom ▷ Y := by
  simp only [unitAct_hom, unitActRight_hom]
  generalize a.hom = f
  monoidal

theorem unitAct_unit (a : Aut (𝟙_ C)) : unitAct a (𝟙_ C) = a := by
  ext
  rw [unitAct_hom, unitors_equal, unitors_inv_equal, rightUnitor_naturality,
    Iso.inv_hom_id_assoc]

theorem unitActRight_unit (a : Aut (𝟙_ C)) : unitActRight (𝟙_ C) a = a := by
  ext
  rw [unitActRight_hom, ← unitors_equal, leftUnitor_naturality, unitors_equal,
    Iso.inv_hom_id_assoc]

end UnitAction

variable [IsCategoricalGroup C]

attribute [local instance] commGroupAutUnit

/-- Every object of a categorical group has a tensor inverse. -/
theorem exists_tensorInverse (X : C) :
    ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C) :=
  (isUnit_toSkeleton_iff X).1 (isUnit_skeleton _)

/-- Tensoring on the right with an object of a categorical group is an equivalence. -/
instance isEquivalence_tensorRight (X : C) : (tensorRight X).IsEquivalence := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := exists_tensorInverse X
  exact Functor.IsEquivalence.mk' (tensorRight Y)
    (NatIso.ofComponents (fun Z => (ρ_ Z).symm ≪≫ whiskerLeftIso Z e₁.symm ≪≫ (α_ Z X Y).symm)
      (fun {Z W} f => by
        change f ≫ (ρ_ W).inv ≫ W ◁ e₁.inv ≫ (α_ W X Y).inv =
          ((ρ_ Z).inv ≫ Z ◁ e₁.inv ≫ (α_ Z X Y).inv) ≫ (f ▷ X) ▷ Y
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
          associator_inv_naturality_left]
        simp only [Category.assoc]))
    (NatIso.ofComponents (fun Z => α_ Z Y X ≪≫ whiskerLeftIso Z e₂ ≪≫ ρ_ Z)
      (fun {Z W} f => by
        change (f ▷ Y) ▷ X ≫ (α_ W Y X).hom ≫ W ◁ e₂.hom ≫ (ρ_ W).hom =
          ((α_ Z Y X).hom ≫ Z ◁ e₂.hom ≫ (ρ_ Z).hom) ≫ f
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
        simp only [Category.assoc, rightUnitor_naturality]))

/-- Tensoring on the left with an object of a categorical group is an equivalence. -/
instance isEquivalence_tensorLeft (X : C) : (tensorLeft X).IsEquivalence := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := exists_tensorInverse X
  exact isEquivalence_tensorLeft_of_tensorIso e₁ e₂

theorem unitAct_bijective (X : C) : Function.Bijective (fun a : Aut (𝟙_ C) => unitAct a X) := by
  refine ⟨fun a b h => ?_, fun f => ?_⟩
  · have h' := congrArg Iso.hom h
    simp only [unitAct_hom, cancel_epi, cancel_mono] at h'
    exact Iso.ext ((tensorRight X).map_injective h')
  · refine ⟨(tensorRight X).preimageIso (λ_ X ≪≫ f ≪≫ (λ_ X).symm), Iso.ext ?_⟩
    change (λ_ X).inv ≫ (tensorRight X).map ((tensorRight X).preimageIso _).hom ≫ (λ_ X).hom = _
    rw [Functor.preimageIso_hom, Functor.map_preimage]
    change (λ_ X).inv ≫ ((λ_ X).hom ≫ f.hom ≫ (λ_ X).inv) ≫ (λ_ X).hom = f.hom
    simp

theorem unitActRight_bijective (X : C) : Function.Bijective (unitActRight X) := by
  refine ⟨fun a b h => ?_, fun f => ?_⟩
  · have h' := congrArg Iso.hom h
    simp only [unitActRight_hom, cancel_epi, cancel_mono] at h'
    exact Iso.ext ((tensorLeft X).map_injective h')
  · refine ⟨(tensorLeft X).preimageIso (ρ_ X ≪≫ f ≪≫ (ρ_ X).symm), Iso.ext ?_⟩
    change (ρ_ X).inv ≫ (tensorLeft X).map ((tensorLeft X).preimageIso _).hom ≫ (ρ_ X).hom = _
    rw [Functor.preimageIso_hom, Functor.map_preimage]
    change (ρ_ X).inv ≫ ((ρ_ X).hom ≫ f.hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom = f.hom
    simp

/-- The automorphisms of any object of a categorical group are those of the unit. -/
noncomputable def unitActEquiv (X : C) : Aut (𝟙_ C) ≃* Aut X :=
  MulEquiv.ofBijective (MonoidHom.mk' (fun a => unitAct a X) fun a b => unitAct_mul a b X)
    (unitAct_bijective X)

@[simp] theorem unitActEquiv_apply (X : C) (a : Aut (𝟙_ C)) : unitActEquiv X a = unitAct a X :=
  rfl

theorem unitAct_inj {X : C} {a b : Aut (𝟙_ C)} (h : (unitAct a X).hom = (unitAct b X).hom) :
    a = b :=
  (unitAct_bijective X).1 (Iso.ext h)

/-- Conjugation by an object: the automorphism of `Aut (𝟙_ C)` comparing the right action on
`X` with the left action. -/
noncomputable def conj (X : C) : MulAut (Aut (𝟙_ C)) :=
  (MulEquiv.ofBijective (MonoidHom.mk' (unitActRight X) (unitActRight_mul X))
    (unitActRight_bijective X)).trans (unitActEquiv X).symm

theorem unitAct_conj (X : C) (a : Aut (𝟙_ C)) : unitAct (conj X a) X = unitActRight X a :=
  (unitActEquiv X).apply_symm_apply _

/-- Conjugation is determined by the comparison of the two actions on `X`. -/
theorem conj_eq_iff {X : C} {a b : Aut (𝟙_ C)} :
    conj X a = b ↔ unitAct b X = unitActRight X a :=
  ⟨fun h => h ▸ unitAct_conj X a, fun h => (unitAct_bijective X).1 ((unitAct_conj X a).trans h.symm)⟩

theorem whiskerLeft_unitAct_eq (X : C) (a : Aut (𝟙_ C)) (Y : C) :
    X ◁ (unitAct a Y).hom = (unitAct (conj X a) (X ⊗ Y)).hom := by
  rw [whiskerLeft_unitAct, ← unitAct_conj, unitAct_tensor]

theorem conj_congr {X Y : C} (e : X ≅ Y) : conj X = conj Y := by
  refine MulEquiv.ext fun a => conj_eq_iff.2 (Iso.ext ((cancel_mono e.hom).1 ?_))
  rw [unitAct_naturality, unitActRight_naturality, unitAct_conj]

@[simp] theorem conj_unit : conj (𝟙_ C) = 1 :=
  MulEquiv.ext fun a => conj_eq_iff.2 (by rw [MulAut.one_apply, unitAct_unit, unitActRight_unit])

theorem conj_tensor (X Y : C) : conj (X ⊗ Y) = conj X * conj Y := by
  refine MulEquiv.ext fun a => conj_eq_iff.2 (Iso.ext ?_)
  rw [MulAut.mul_apply, ← unitAct_tensor, unitAct_conj, ← whiskerLeft_unitAct, unitAct_conj]
  simp only [unitActRight_hom]
  generalize a.hom = f
  monoidal

/-- The action of the group of isomorphism classes of objects on `Aut (𝟙_ C)`. -/
noncomputable def conjHom : Skeleton C →* MulAut (Aut (𝟙_ C)) where
  toFun := _root_.Quotient.lift (s := isIsomorphicSetoid C) conj fun _ _ ⟨e⟩ => conj_congr e
  map_one' := conj_unit
  map_mul' x y := _root_.Quotient.inductionOn₂ x y fun X Y => by
    erw [← Skeleton.toSkeleton_tensorObj]
    exact conj_tensor X Y

@[simp] theorem conjHom_toSkeleton (X : C) : conjHom (toSkeleton X) = conj X := rfl

/-- Conjugation agrees with `MonoidalCategory.conjugationEnd` along any exact pairing. -/
theorem conjugationEnd_eq (X X' : C) [ExactPairing X X'] (a : Aut (𝟙_ C)) :
    conjugationEnd X X' a.hom = (conj X a).hom := by
  refine eq_of_whiskerRight_eq_of_exactPairing X X' ?_
  exact (conjugation_unitEnd_whiskerRight X X' a.hom).trans
    (congrArg Iso.hom (unitAct_conj X a)).symm

section Discrepancy

variable {G : Type w} [Monoid G] {x : G → C} (φ : ∀ g h, x g ⊗ x h ≅ x (g * h))

/-- The isomorphism `φ g h` with its target named by an equal element. -/
def compTo {g h m : G} (p : g * h = m) : x g ⊗ x h ⟶ x m :=
  (φ g h).hom ≫ eqToHom (congrArg x p)

omit [IsCategoricalGroup C] in
@[simp] theorem compTo_rfl (g h : G) : compTo φ (rfl : g * h = g * h) = (φ g h).hom := by
  simp [compTo]

instance {g h m : G} (p : g * h = m) : IsIso (compTo φ p) := by
  subst p
  rw [compTo_rfl]
  infer_instance

include φ in
theorem conj_mul (g h : G) : conj (x (g * h)) = conj (x g) * conj (x h) := by
  rw [← conj_tensor, conj_congr (φ g h)]

include φ in
theorem conj_one : conj (x 1) = 1 := by
  have h := conj_mul φ 1 1
  rw [mul_one] at h
  exact mul_eq_left.1 h.symm

/-- The action of `G` on `Aut (𝟙_ C)` given by conjugation with the objects `x g`. -/
noncomputable def actionHom : G →* MulAut (Aut (𝟙_ C)) where
  toFun g := conj (x g)
  map_one' := conj_one φ
  map_mul' := conj_mul φ

@[simp] theorem actionHom_apply (g : G) : actionHom φ g = conj (x g) := rfl

/-- The discrepancy between the two composites `(x g ⊗ x h) ⊗ x k ⟶ x (g * h * k)`. -/
noncomputable def discrepancy (g h k : G) : Aut (𝟙_ C) :=
  (unitActEquiv (x (g * h * k))).symm
    ((whiskerRightIso (φ g h) (x k) ≪≫ φ (g * h) k).symm ≪≫ α_ (x g) (x h) (x k) ≪≫
      whiskerLeftIso (x g) (φ h k) ≪≫ φ g (h * k) ≪≫ eqToIso (congrArg x (mul_assoc g h k).symm))

/-- The defining equation of the discrepancy. -/
theorem discrepancy_spec {g h k a b m : G} (ha : g * h = a) (hb : h * k = b) (hl : a * k = m)
    (hr : g * b = m) :
    (α_ (x g) (x h) (x k)).hom ≫ x g ◁ compTo φ hb ≫ compTo φ hr =
      compTo φ ha ▷ x k ≫ compTo φ hl ≫ (unitAct (discrepancy φ g h k) (x m)).hom := by
  subst ha hb hl
  rw [show (unitAct (discrepancy φ g h k) (x (g * h * k))) = _ from
    (unitActEquiv (x (g * h * k))).apply_symm_apply _]
  simp [compTo]

/-- The discrepancy is determined by its defining equation. -/
theorem discrepancy_eq {g h k a b m : G} (ha : g * h = a) (hb : h * k = b) (hl : a * k = m)
    (hr : g * b = m) {c : Aut (𝟙_ C)}
    (e : (α_ (x g) (x h) (x k)).hom ≫ x g ◁ compTo φ hb ≫ compTo φ hr =
      compTo φ ha ▷ x k ≫ compTo φ hl ≫ (unitAct c (x m)).hom) :
    discrepancy φ g h k = c := by
  rw [discrepancy_spec φ ha hb hl hr, cancel_epi, cancel_epi] at e
  exact unitAct_inj e

/-- The discrepancy satisfies the twisted cocycle identity. -/
theorem discrepancy_cocycle (g h k l : G) :
    discrepancy φ (g * h) k l * discrepancy φ g h (k * l) =
      discrepancy φ g h k * discrepancy φ g (h * k) l * conj (x g) (discrepancy φ h k l) := by
  have e₁ : (g * h) * (k * l) = g * h * k * l := (mul_assoc (g * h) k l).symm
  have e₄ : g * (h * k * l) = g * h * k * l := by simp only [mul_assoc]
  have e₅ : g * (h * k) = g * h * k := (mul_assoc g h k).symm
  have e₆ : h * (k * l) = h * k * l := (mul_assoc h k l).symm
  let T := compTo φ (rfl : g * h = g * h) ▷ x k ▷ x l ≫
    compTo φ (rfl : g * h * k = g * h * k) ▷ x l ≫ compTo φ (rfl : g * h * k * l = g * h * k * l)
  have P₁ : (α_ (x g ⊗ x h) (x k) (x l)).hom ≫ (α_ (x g) (x h) (x k ⊗ x l)).hom ≫
      x g ◁ x h ◁ compTo φ (rfl : k * l = k * l) ≫ x g ◁ compTo φ e₆ ≫ compTo φ e₄ =
      T ≫ (unitAct (discrepancy φ (g * h) k l * discrepancy φ g h (k * l)) (x (g * h * k * l))).hom := by
    rw [← associator_naturality_right_assoc,
      discrepancy_spec φ (rfl : g * h = g * h) e₆ e₁ e₄, whisker_exchange_assoc,
      ← associator_naturality_left_assoc]
    have h' := discrepancy_spec φ (rfl : g * h * k = g * h * k) (rfl : k * l = k * l)
      (rfl : g * h * k * l = g * h * k * l) e₁
    rw [reassoc_of% h', unitAct_comp]
    simp only [T, Category.assoc]
  have P₂ : ((α_ (x g) (x h) (x k)).hom ▷ x l ≫ (α_ (x g) (x h ⊗ x k) (x l)).hom ≫
      x g ◁ (α_ (x h) (x k) (x l)).hom) ≫
      x g ◁ x h ◁ compTo φ (rfl : k * l = k * l) ≫ x g ◁ compTo φ e₆ ≫ compTo φ e₄ =
      T ≫ (unitAct (discrepancy φ g h k * discrepancy φ g (h * k) l *
        conj (x g) (discrepancy φ h k l)) (x (g * h * k * l))).hom := by
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc,
      discrepancy_spec φ (rfl : h * k = h * k) (rfl : k * l = k * l)
        (rfl : h * k * l = h * k * l) e₆]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [whiskerLeft_unitAct_eq, unitAct_naturality, ← associator_naturality_middle_assoc,
      reassoc_of% (discrepancy_spec φ e₅ (rfl : h * k * l = h * k * l)
        (rfl : g * h * k * l = g * h * k * l) e₄), ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      Category.assoc, discrepancy_spec φ (rfl : g * h = g * h) (rfl : h * k = h * k)
        (rfl : g * h * k = g * h * k) e₅]
    simp only [comp_whiskerRight, Category.assoc]
    rw [unitAct_tensor, unitAct_naturality_assoc, unitAct_comp, unitAct_comp]
    simp only [T, Category.assoc, mul_assoc]
  have h₀ := congrArg (· ≫ x g ◁ x h ◁ compTo φ (rfl : k * l = k * l) ≫ x g ◁ compTo φ e₆ ≫
    compTo φ e₄) (pentagon (x g) (x h) (x k) (x l))
  simp only [Category.assoc] at P₁ P₂ h₀
  rw [P₂, P₁, cancel_epi] at h₀
  exact (unitAct_inj h₀).symm

/-- Replacing `φ g h` by its composite with the action of `β (g, h)`. -/
def change (β : G × G → Aut (𝟙_ C)) (g h : G) : x g ⊗ x h ≅ x (g * h) :=
  φ g h ≪≫ unitAct (β (g, h)) (x (g * h))

omit [IsCategoricalGroup C] in
theorem compTo_change (β : G × G → Aut (𝟙_ C)) {g h m : G} (p : g * h = m) :
    compTo (change φ β) p = compTo φ p ≫ (unitAct (β (g, h)) (x m)).hom := by
  subst p
  simp only [compTo, change, eqToHom_refl, Category.comp_id]
  rfl

/-- Changing `φ` by `β` changes the discrepancy by the coboundary of `β`. -/
theorem discrepancy_change (β : G × G → Aut (𝟙_ C)) (g h k : G) :
    discrepancy (change φ β) g h k = discrepancy φ g h k *
      (conj (x g) (β (h, k)) / β (g * h, k) * β (g, h * k) / β (g, h)) := by
  refine discrepancy_eq _ (rfl : g * h = g * h) (rfl : h * k = h * k)
    (rfl : g * h * k = g * h * k) (mul_assoc g h k).symm ?_
  simp only [compTo_change, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [whiskerLeft_unitAct_eq, unitAct_tensor, unitAct_naturality_assoc, unitAct_comp,
    unitAct_naturality_assoc, unitAct_comp, unitAct_comp,
    reassoc_of% (discrepancy_spec φ (rfl : g * h = g * h) (rfl : h * k = h * k)
      (rfl : g * h * k = g * h * k) (mul_assoc g h k).symm), unitAct_comp]
  congr 4
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

/-- Any other family of isomorphisms on the same objects is a change of `φ`. -/
theorem exists_change (φ' : ∀ g h, x g ⊗ x h ≅ x (g * h)) : ∃ β, change φ β = φ' := by
  refine ⟨fun p => (unitActEquiv _).symm ((φ p.1 p.2).symm ≪≫ φ' p.1 p.2), funext₂ fun g h => ?_⟩
  change φ g h ≪≫ unitActEquiv (x (g * h)) ((unitActEquiv (x (g * h))).symm _) = φ' g h
  exact (congrArg (fun f : Aut (x (g * h)) => φ g h ≪≫ f)
      ((unitActEquiv (x (g * h))).apply_symm_apply _)).trans ((φ g h).self_symm_id_assoc _)

/-- The discrepancy is invariant under isomorphisms of the objects. -/
theorem discrepancy_congr {y : G → C} (ψ : ∀ g h, y g ⊗ y h ≅ y (g * h)) (e : ∀ g, x g ≅ y g)
    (he : ∀ g h, (φ g h).hom ≫ (e (g * h)).hom = ((e g).hom ⊗ₘ (e h).hom) ≫ (ψ g h).hom)
    (g h k : G) : discrepancy φ g h k = discrepancy ψ g h k := by
  have he' : ∀ {a b m : G} (p : a * b = m),
      compTo φ p ≫ (e m).hom = ((e a).hom ⊗ₘ (e b).hom) ≫ compTo ψ p := by
    intro a b m p
    subst p
    simpa using he a b
  refine discrepancy_eq φ (rfl : g * h = g * h) (rfl : h * k = h * k)
    (rfl : g * h * k = g * h * k) (mul_assoc g h k).symm ((cancel_mono (e (g * h * k)).hom).1 ?_)
  simp only [Category.assoc]
  rw [unitAct_naturality, he', reassoc_of% (he' (rfl : g * h * k = g * h * k))]
  generalize hu : (unitAct (discrepancy ψ g h k) (y (g * h * k))).hom = u
  simp only [MonoidalCategory.tensorHom_def, Category.assoc]
  rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, he', ← comp_whiskerRight_assoc, he']
  simp only [MonoidalCategory.tensorHom_def, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← associator_naturality_left_assoc, ← associator_naturality_middle_assoc,
    ← associator_naturality_right_assoc, discrepancy_spec ψ (rfl : g * h = g * h)
      (rfl : h * k = h * k) (rfl : g * h * k = g * h * k) (mul_assoc g h k).symm, hu]
  simp only [← whisker_exchange_assoc]

/-- The discrepancies of two families on isomorphic objects differ by a coboundary. -/
theorem exists_discrepancy_eq_mul {y : G → C} (ψ : ∀ g h, y g ⊗ y h ≅ y (g * h))
    (e : ∀ g, x g ≅ y g) :
    ∃ β : G × G → Aut (𝟙_ C), ∀ g h k, discrepancy ψ g h k = discrepancy φ g h k *
      (conj (x g) (β (h, k)) / β (g * h, k) * β (g, h * k) / β (g, h)) := by
  obtain ⟨β, hβ⟩ := exists_change φ
    fun g h => (e g ⊗ᵢ e h) ≪≫ ψ g h ≪≫ (e (g * h)).symm
  refine ⟨β, fun g h k => ?_⟩
  rw [← discrepancy_change φ β, hβ]
  exact (discrepancy_congr _ ψ e (fun g h => by simp) g h k).symm

/-- The tensorators of a monoidal functor out of `Discrete G`, as a family on its objects. -/
def functorFamily (F : MonoidalFunctor (Discrete G) C) (g h : G) :
    F.obj ⟨g⟩ ⊗ F.obj ⟨h⟩ ≅ F.obj ⟨g * h⟩ :=
  Functor.Monoidal.μIso F.toFunctor ⟨g⟩ ⟨h⟩

theorem discrepancy_functorFamily (F : MonoidalFunctor (Discrete G) C) (g h k : G) :
    discrepancy (functorFamily F) g h k = 1 := by
  refine discrepancy_eq _ (rfl : g * h = g * h) (rfl : h * k = h * k)
    (rfl : g * h * k = g * h * k) (mul_assoc g h k).symm ?_
  have h₀ := Functor.LaxMonoidal.associativity F.toFunctor
    (⟨g⟩ : Discrete G) (⟨h⟩ : Discrete G) (⟨k⟩ : Discrete G)
  simp only [compTo, functorFamily, Functor.Monoidal.μIso_hom, eqToHom_refl, Category.comp_id,
    unitAct_one]
  have h₁ := reassoc_of% h₀
  erw [← h₁]
  rw [Subsingleton.elim
      (α_ (⟨g⟩ : Discrete G) ⟨h⟩ ⟨k⟩).hom (eqToHom (congrArg Discrete.mk (mul_assoc g h k))),
    eqToHom_map, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

/-- The unit isomorphism forced by a family with trivial discrepancy. -/
noncomputable def unitIso : 𝟙_ C ≅ x 1 :=
  (tensorRight (x 1)).preimageIso
    (λ_ (x 1) ≪≫ (asIso (compTo φ (mul_one 1))).symm)

theorem unitIso_spec :
    (unitIso φ).hom ▷ x 1 ≫ compTo φ (mul_one 1) = (λ_ (x 1)).hom := by
  change (tensorRight (x 1)).map (unitIso φ).hom ≫ _ = _
  rw [unitIso, Functor.preimageIso_hom, Functor.map_preimage]
  simp

variable (hφ : ∀ g h k, discrepancy φ g h k = 1)
include hφ

theorem compTo_assoc {g h k a b m : G} (ha : g * h = a) (hb : h * k = b) (hl : a * k = m)
    (hr : g * b = m) :
    (α_ (x g) (x h) (x k)).hom ≫ x g ◁ compTo φ hb ≫ compTo φ hr =
      compTo φ ha ▷ x k ≫ compTo φ hl := by
  rw [discrepancy_spec φ ha hb hl hr, hφ, unitAct_one, Category.comp_id]

theorem unitIso_right (g : G) :
    x g ◁ (unitIso φ).hom ≫ compTo φ (mul_one g) = (ρ_ (x g)).hom := by
  apply (tensorRight (x 1)).map_injective
  change (x g ◁ (unitIso φ).hom ≫ compTo φ (mul_one g)) ▷ x 1 = (ρ_ (x g)).hom ▷ x 1
  rw [← cancel_mono (compTo φ (mul_one g)), comp_whiskerRight, Category.assoc,
    ← compTo_assoc φ hφ (mul_one g) (mul_one 1) (mul_one g) (mul_one g),
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, unitIso_spec, triangle_assoc]

theorem unitIso_left (g : G) :
    (unitIso φ).hom ▷ x g ≫ compTo φ (one_mul g) = (λ_ (x g)).hom := by
  apply (tensorLeft (x 1)).map_injective
  change x 1 ◁ ((unitIso φ).hom ▷ x g ≫ compTo φ (one_mul g)) = x 1 ◁ (λ_ (x g)).hom
  rw [← cancel_mono (compTo φ (one_mul g)), ← cancel_epi (α_ (x 1) (𝟙_ C) (x g)).hom,
    whiskerLeft_comp, Category.assoc, ← associator_naturality_middle_assoc,
    compTo_assoc φ hφ (one_mul 1) (one_mul g) (one_mul g) (one_mul g), ← comp_whiskerRight_assoc,
    unitIso_right φ hφ 1, triangle_assoc]

/-- The monoidal functor of a family with trivial discrepancy. -/
noncomputable def monoidalFunctorOf : MonoidalFunctor (Discrete G) C where
  toFunctor := Discrete.functor x
  monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := unitIso φ
      μIso := fun g h => φ g.as h.as
      μIso_hom_natural_left := fun {g g'} f h => by
        obtain ⟨g⟩ := g; obtain ⟨g'⟩ := g'; obtain rfl : g = g' := Discrete.eq_of_hom f
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
        simp
      μIso_hom_natural_right := fun {g g'} h f => by
        obtain ⟨g⟩ := g; obtain ⟨g'⟩ := g'; obtain rfl : g = g' := Discrete.eq_of_hom f
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
        simp
      associativity := fun g h k => by
        have h₀ := compTo_assoc φ hφ (rfl : g.as * h.as = g.as * h.as) rfl
          (rfl : g.as * h.as * k.as = g.as * h.as * k.as) (mul_assoc _ _ _).symm
        simp only [compTo, eqToHom_refl, Category.comp_id] at h₀
        rw [Subsingleton.elim (α_ g h k).hom (eqToHom (Discrete.ext (mul_assoc _ _ _))),
          eqToHom_map]
        change (φ g.as h.as).hom ▷ x k.as ≫ (φ (g.as * h.as) k.as).hom ≫
            eqToHom (congrArg x (mul_assoc g.as h.as k.as)) =
          (α_ (x g.as) (x h.as) (x k.as)).hom ≫ x g.as ◁ (φ h.as k.as).hom ≫
            (φ g.as (h.as * k.as)).hom
        rw [← reassoc_of% h₀, eqToHom_trans, eqToHom_refl, Category.comp_id]
      left_unitality := fun g => by
        rw [Subsingleton.elim (λ_ g).hom (eqToHom (Discrete.ext (one_mul _))), eqToHom_map]
        exact (unitIso_left φ hφ g.as).symm
      right_unitality := fun g => by
        rw [Subsingleton.elim (ρ_ g).hom (eqToHom (Discrete.ext (mul_one _))), eqToHom_map]
        exact (unitIso_right φ hφ g.as).symm }

end Discrepancy

/-- A monoidal functor `Discrete G ⥤ C` with objects isomorphic to the `x g` exists exactly when
the discrepancy of one, hence any, family `φ` is a coboundary. -/
theorem exists_monoidalFunctor_iff {G : Type w} [Monoid G] {x : G → C}
    (φ : ∀ g h, x g ⊗ x h ≅ x (g * h)) :
    (∃ F : MonoidalFunctor (Discrete G) C, ∀ g, Nonempty (F.obj ⟨g⟩ ≅ x g)) ↔
      ∃ β : G × G → Aut (𝟙_ C), ∀ g h k, discrepancy φ g h k =
        conj (x g) (β (h, k)) / β (g * h, k) * β (g, h * k) / β (g, h) := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨β, hβ⟩ := exists_discrepancy_eq_mul φ (functorFamily F) fun g => (hF g).some.symm
    refine ⟨fun p => (β p)⁻¹, fun g h k => ?_⟩
    have h₀ := hβ g h k
    rw [discrepancy_functorFamily] at h₀
    rw [eq_inv_of_mul_eq_one_left h₀.symm]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  · rintro ⟨β, hβ⟩
    refine ⟨monoidalFunctorOf (change φ fun p => (β p)⁻¹) fun g h k => ?_, fun g => ⟨Iso.refl _⟩⟩
    rw [discrepancy_change, hβ]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv, ofMul_one, map_inv]
    abel

end CategoryTheory.IsCategoricalGroup
