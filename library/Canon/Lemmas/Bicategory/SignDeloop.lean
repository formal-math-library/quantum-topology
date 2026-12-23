/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.Bicategory.Pivotal
import Canon.Lemmas.Bicategory.DiscDeloop
import Mathlib.Data.ZMod.Basic

/-!
# A pivotal 2-category in which tensoring on the two sides differs

The group `ℤ/2` acts on `ℤ/3` by the sign: its non-zero element negates. The 2-category
`DiscDeloop (ZMod 2) (ZMod 3)` has the elements of `ℤ/2` as objects, one 1-morphism from each
object to itself and none between different objects, and the elements of `ℤ/3` as 2-morphisms,
composed by addition. The sum of `ℤ/2` on objects, together with `(a, b) ↦ q • a + b` on
2-morphisms, where `q` is the object on which `b` lives, is a tensor product: tensoring a
2-morphism with an object on the right lets the object act on it, and tensoring on the left does
nothing. With all structure 2-morphisms equal to `0` this is a Gray monoid, and with the only
possible duals, folds and adjunctions it is a pivotal 2-category.

## Main definitions and results

* `CategoryTheory.Bicategory.SignDeloop.act`: the action of `ℤ/2` on `ℤ/3`.
* `CategoryTheory.Bicategory.SignDeloop.monoidal`: the monoidal 2-category;
  `isGrayMonoid_monoidal`: it is a Gray monoid.
* `CategoryTheory.Bicategory.SignDeloop.pivotal`: its pivotal structure.
* `CategoryTheory.Bicategory.SignDeloop.val_tensor_map₂`: the tensor product of two 2-morphisms.
* `CategoryTheory.Bicategory.SignDeloop.val_rightTrace`, `val_leftTrace`: a planar trace of a
  2-morphism is the 2-morphism.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.SignDeloop

open DiscDeloop

/-- The sign action of `ℤ/2` on `ℤ/3`: the element `1` of `ℤ/2` acts by negation. -/
def act (q : ZMod 2) (a : ZMod 3) : ZMod 3 := if a = 0 then 0 else if q = 0 then a else -a

/-- The action is additive. -/
theorem act_add : ∀ (q : ZMod 2) (a b : ZMod 3), act q (a + b) = act q a + act q b := by decide

/-- The action is an action of the group `ℤ/2`. -/
theorem act_act : ∀ (q r : ZMod 2) (a : ZMod 3), act r (act q a) = act (q + r) a := by decide

/-- The element `0` of `ℤ/2` acts trivially. -/
theorem act_zero_left : ∀ a : ZMod 3, act 0 a = a := by decide

/-- The element `1` of `ℤ/2` acts by negation. -/
theorem act_one : ∀ a : ZMod 3, act 1 a = -a := by decide

/-- The action fixes `0`. -/
@[simp] theorem act_zero_right (q : ZMod 2) : act q 0 = 0 := rfl

/-- The objects of the 2-category: the elements of `ℤ/2`. -/
abbrev Obj : Type := DiscDeloop (ZMod 2) (ZMod 3)

/-- The object `1`. -/
abbrev one : Obj := ⟨1⟩

/-- Two parallel 1-morphisms are equal. -/
theorem cell_eq {a b : Obj} (f g : a ⟶ b) : f = g := by cases f; cases g; rfl

/-- The 2-category is strict. -/
instance : Bicategory.Strict Obj where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- The tensor product: the sum of `ℤ/2` on objects, and `(a, b) ↦ q • a + b` on 2-morphisms,
where `q` is the object of the second factor. Its constraints are `0`. -/
def tensor : Obj × Obj ⥤ᵖ Obj where
  obj p := ⟨p.1.pt + p.2.pt⟩
  map f := ⟨by rw [f.1.eq, f.2.eq]⟩
  map₂ {p _ _ _} θ := cell (act p.2.pt (val (ZMod 3) θ.1) + val (ZMod 3) θ.2)
  map₂_id _ := rfl
  map₂_comp {p _ _ _ _} η θ := val_injective (by
    show act p.2.pt (val (ZMod 3) η.1 + val (ZMod 3) θ.1) +
        (val (ZMod 3) η.2 + val (ZMod 3) θ.2) =
      act p.2.pt (val (ZMod 3) η.1) + val (ZMod 3) η.2 +
        (act p.2.pt (val (ZMod 3) θ.1) + val (ZMod 3) θ.2)
    rw [act_add]; abel)
  mapId _ := isoOf 0
  mapComp _ _ := isoOf 0
  map₂_whisker_left := by
    intro a b c f g h η
    have h2 : a.2 = b.2 := f.2.eq
    exact val_injective (by simp [h2])
  map₂_whisker_right := by intros; exact val_injective (by simp)
  map₂_associator := by intros; exact val_injective (by simp)
  map₂_left_unitor := by intros; exact val_injective (by simp)
  map₂_right_unitor := by intros; exact val_injective (by simp)

/-- The tensor product of 2-morphisms `a` and `b` is `q • a + b`, for the object `q` of `b`. -/
@[simp] theorem val_tensor_map₂ {p q : Obj × Obj} {f g : p ⟶ q} (θ : f ⟶ g) :
    val (ZMod 3) (tensor.map₂ θ) = act p.2.pt (val (ZMod 3) θ.1) + val (ZMod 3) θ.2 := rfl

/-- The tensor product with its associator, whose naturality 2-morphisms are `0`. -/
def tensorAssociator : TensorAssociator Obj :=
  ⟨tensor, equivOfEq _ _ (fun _ => DiscDeloop.ext (add_assoc _ _ _))
    (fun {a _ _ _} η => by
      show act a.2.pt (act a.1.2.pt (val (ZMod 3) η.1.1) + val (ZMod 3) η.1.2) +
          val (ZMod 3) η.2 =
        act (a.1.2.pt + a.2.pt) (val (ZMod 3) η.1.1) +
          (act a.2.pt (val (ZMod 3) η.1.2) + val (ZMod 3) η.2)
      rw [act_add, act_act, add_assoc])
    (fun _ => rfl) fun _ _ => rfl⟩

/-- The unit object `0` with its unitors, whose naturality 2-morphisms are `0`. -/
def tensorUnit : TensorUnit tensorAssociator :=
  ⟨⟨0⟩,
    equivOfEq _ _ (fun _ => DiscDeloop.ext (zero_add _))
      (fun η => zero_add (val (ZMod 3) η)) (fun _ => rfl) fun _ _ => rfl,
    equivOfEq _ _ (fun _ => DiscDeloop.ext (add_zero _))
      (fun η => by
        show act 0 (val (ZMod 3) η) + 0 = val (ZMod 3) η
        rw [act_zero_left, add_zero]) (fun _ => rfl) fun _ _ => rfl⟩

/-- The pentagonator `0`. -/
def pentagonator : Pentagonator tensorAssociator where
  app _ _ _ _ := isoOf 0
  naturality _ _ _ _ := rfl

/-- The 2-unitors `0`. -/
def twoUnitors : TwoUnitors tensorUnit :=
  TwoUnitors.ofInverse
    (leftApp := fun _ _ => isoOf 0)
    (left_naturality := fun _ _ => rfl)
    (middleApp := fun _ _ => isoOf 0)
    (middle_naturality := fun _ _ => rfl)
    (rightApp := fun _ _ => isoOf 0)
    (right_naturality := fun _ _ => rfl)

/-- The monoidal 2-category of the sign action of `ℤ/2` on `ℤ/3`. -/
def monoidal : MonoidalBicategory Obj where
  toTensorAssociator := tensorAssociator
  pentagonator := pentagonator
  associahedron := fun _ _ _ _ _ => rfl
  tensorUnit := tensorUnit
  twoUnitors := twoUnitors
  unitPrism₂ _ _ _ := rfl
  unitPrism₃ _ _ _ := rfl

/-- A 2-morphism `0` is an `eqToHom`. -/
theorem exists_eq_eqToHom {a b : Obj} {f g : a ⟶ b} (x : f ⟶ g) (hx : val (ZMod 3) x = 0) :
    ∃ e, x = eqToHom e :=
  ⟨cell_eq f g, val_injective (hx.trans (val_eqToHom _).symm)⟩

/-- An invertible 2-morphism `0` is an `eqToIso`. -/
theorem exists_eq_eqToIso {a b : Obj} {f g : a ⟶ b} (i : f ≅ g) (hi : val (ZMod 3) i.hom = 0) :
    ∃ e, i = eqToIso e :=
  ⟨cell_eq f g, Iso.ext (val_injective (hi.trans (val_eqToHom (cell_eq f g)).symm))⟩

/-- The monoidal 2-category is a Gray monoid. -/
theorem isGrayMonoid_monoidal :
    IsGrayMonoid monoidal.toTensorAssociator monoidal.pentagonator monoidal.twoUnitors where
  tensorObj_assoc _ _ _ := DiscDeloop.ext (add_assoc _ _ _)
  tensorObj_unit_left _ := DiscDeloop.ext (zero_add _)
  tensorObj_unit_right _ := DiscDeloop.ext (add_zero _)
  assocApp _ _ _ := cell_eq _ _
  assocInvApp _ _ _ := cell_eq _ _
  assocNat _ _ _ := exists_eq_eqToIso _ rfl
  assocInvNat _ _ _ := exists_eq_eqToIso _ rfl
  assocUnit _ _ _ := exists_eq_eqToHom _ rfl
  assocCounit _ _ _ := exists_eq_eqToHom _ rfl
  lApp _ := cell_eq _ _
  rApp _ := cell_eq _ _
  lInvApp _ := cell_eq _ _
  rInvApp _ := cell_eq _ _
  lNat _ := exists_eq_eqToIso _ rfl
  rNat _ := exists_eq_eqToIso _ rfl
  lUnit _ := exists_eq_eqToHom _ rfl
  lCounit _ := exists_eq_eqToHom _ rfl
  rUnit _ := exists_eq_eqToHom _ rfl
  rCounit _ := exists_eq_eqToHom _ rfl
  pentagonator _ _ _ _ := exists_eq_eqToIso _ rfl
  leftApp _ _ := exists_eq_eqToIso _ rfl
  middleApp _ _ := exists_eq_eqToIso _ rfl
  rightApp _ _ := exists_eq_eqToIso _ rfl
  isCubical := ⟨fun _ => exists_eq_eqToIso _ rfl, fun _ _ _ => exists_eq_eqToIso _ rfl,
    fun _ _ _ => exists_eq_eqToIso _ rfl⟩

/-- The adjunction of a 1-morphism with its reverse, with unit and counit `0`. -/
def adj {a b : Obj} (f : a ⟶ b) : f ⊣ (⟨f.eq.symm⟩ : b ⟶ a) where
  unit := cell 0
  counit := cell 0
  left_triangle := rfl
  right_triangle := rfl

/-- The planar pivotal structure: the dual of a 1-morphism is its reverse, and all units and
counits are `0`. -/
def planarPivotal : PlanarPivotal Obj where
  dual f := ⟨f.eq.symm⟩
  adj f := adj f
  dual_id _ := rfl
  dual_comp _ _ := rfl
  unit_id _ := rfl
  counit_id _ := rfl
  unit_comp _ _ := rfl
  counit_comp _ _ := rfl
  dual_dual _ := rfl
  mate_eq α := by
    rw [Equiv.eq_symm_apply, conjugateEquiv_apply', conjugateEquiv_apply']
    apply val_injective
    simp [adj]

/-- The right planar trace of a 2-morphism is the 2-morphism. -/
theorem val_rightTrace {a b : Obj} {f : a ⟶ b} (α : f ⟶ f) :
    val (ZMod 3) (planarPivotal.rightTrace α) = val (ZMod 3) α := by
  simp [PlanarPivotal.rightTrace, planarPivotal, adj]

/-- The left planar trace of a 2-morphism is the 2-morphism. -/
theorem val_leftTrace {a b : Obj} {f : a ⟶ b} (α : f ⟶ f) :
    val (ZMod 3) (planarPivotal.leftTrace α) = val (ZMod 3) α := by
  simp [PlanarPivotal.leftTrace, planarPivotal, adj]

/-- The monoidal planar pivotal structure. -/
def monoidalPlanarPivotal : MonoidalPlanarPivotal Obj monoidal where
  toPlanarPivotal := planarPivotal
  dual_tensorLeft _ _ _ _ := rfl
  dual_tensorRight _ _ _ _ := rfl
  unit_tensorLeft _ _ _ _ := rfl
  counit_tensorLeft _ _ _ _ := rfl
  unit_tensorRight _ _ _ _ := rfl
  counit_tensorRight _ _ _ _ := rfl

/-- The dual pair of an object `A` and its negative: the folds are the only 1-morphisms there
are, and the cusps are `0`. -/
def pair (A : Obj) : monoidal.DualPair where
  left := A
  right := ⟨-A.pt⟩
  ev := ⟨DiscDeloop.ext (add_neg_cancel A.pt)⟩
  coev := ⟨DiscDeloop.ext (neg_add_cancel A.pt).symm⟩
  cuspLeft := isoOf 0
  cuspRight := isoOf 0

/-- The pivotal 2-category of the sign action of `ℤ/2` on `ℤ/3`. -/
def pivotal : MonoidalPivotal Obj monoidal isGrayMonoid_monoidal where
  toMonoidalPlanarPivotal := monoidalPlanarPivotal
  pair := pair
  pair_left _ := rfl
  isCoherent _ := ⟨rfl, rfl⟩
  pair_right_unit := DiscDeloop.ext neg_zero
  pair_right_tensor _ _ := DiscDeloop.ext (neg_add_rev _ _)
  pair_right_right _ := DiscDeloop.ext (neg_neg _)
  dual_ev _ := cell_eq _ _
  coev_unit := ⟨DiscDeloop.ext (by decide), cell_eq _ _⟩
  ev_unit := ⟨DiscDeloop.ext (by decide), cell_eq _ _⟩
  cuspLeft_unit := exists_eq_eqToHom _ rfl
  cuspRight_unit := exists_eq_eqToHom _ rfl
  coev_tensor A A' := ⟨DiscDeloop.ext (by
    show -A'.pt + -A.pt + (A.pt + A'.pt) = -(A.pt + A'.pt) + (A.pt + A'.pt)
    rw [neg_add_rev]), cell_eq _ _⟩
  ev_tensor A A' := ⟨DiscDeloop.ext (by
    show A.pt + A'.pt + -(A.pt + A'.pt) = A.pt + A'.pt + (-A'.pt + -A.pt)
    rw [neg_add_rev]), cell_eq _ _⟩
  cuspLeft_tensor _ _ := ⟨rfl, cell_eq _ _, cell_eq _ _, cell_eq _ _, val_injective rfl⟩
  cuspRight_tensor _ _ := ⟨DiscDeloop.ext (neg_add_rev _ _).symm, cell_eq _ _, cell_eq _ _,
    cell_eq _ _, val_injective rfl⟩
  dual_cuspRight _ := ⟨cell_eq _ _, cell_eq _ _, val_injective rfl⟩
  surfaceRibbon _ := ⟨cell_eq _ _, cell_eq _ _, val_injective rfl⟩

end CategoryTheory.Bicategory.SignDeloop
