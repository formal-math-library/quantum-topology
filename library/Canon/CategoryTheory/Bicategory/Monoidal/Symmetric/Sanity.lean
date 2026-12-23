import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric.Witnesses.BraidedCategories
import Canon.Lemmas.Bicategory.DoubleDeloopMonoidal
import Canon.Lemmas.Bicategory.LocallyDiscreteTensor
import Canon.Lemmas.Supplements.SymmetricBicategory.AreaBraiding
import Canon.Lemmas.Supplements.SymmetricBicategory.CocycleStructures
import Canon.Lemmas.Supplements.SymmetricBicategory.IndiscreteValues
import Canon.Lemmas.Supplements.SymmetricBicategory.Involutory
import Canon.Lemmas.Supplements.SymmetricBicategory.Mates
import Canon.Lemmas.Supplements.SymmetricBicategory.MiddleUnitor
import Canon.Lemmas.Supplements.SymmetricBicategory.SkeletalExistence
import Canon.Lemmas.Supplements.SymmetricBicategory.TwistedAssociator
import Canon.Morita.SymmetricMonoidal
import Mathlib.Data.ZMod.Basic

/-!
# Tests of braided, sylleptic and symmetric monoidal bicategories

The tests use these monoidal bicategories, in which 1-cells and 2-cells are elements of abelian
groups and composition is addition.

* A monoidal category `C` without 2-cells other than identities. There a braiding with hexagonators
  is a braided structure in the sense of Mathlib, and a syllepsis makes it symmetric.
* `DiscDeloop G A`: the objects are the elements of a commutative monoid `G`, the 1-cells are
  identities, and the 2-cells are the elements of an abelian group `A`, their *labels*. There each
  diagram is a sum of labels, and each law is the equation of a cocycle.
* `Indiscrete G A`: there is one 1-cell between any two objects, so naturality says that a label
  does not depend on the objects.
* `Skeletal G H A`: the 1-cells have degrees in `H`, so a braiding can fail to have hexagonators or
  a syllepsis.
* `DoubleDeloop A`: there is one object and one 1-cell.

The last example is the bicategory of algebras and bimodules over a commutative ring.
-/

namespace Supplements.SymmetricBicategoryTest

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-! ### The inverse associator -/

section AssociatorLaws

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M) {X Y Z X' Y' Z' : M}

/-- The naturality squares of `a` and `a•` are mates. -/
theorem mateEquiv_assocNat_hom (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    mateEquiv (S.assocAdjunction X Y Z) (S.assocAdjunction X' Y' Z') (S.assocNat f g h).hom =
      (S.assocInvNat f g h).inv :=
  mateEquiv_naturality S.associator ((f ×ₘ g) ×ₘ h) _ _ rfl rfl

/-- Every right adjoint of the associator is isomorphic to `a•`. -/
theorem nonempty_iso_assocInvApp
    {r : S.tensorObj X (S.tensorObj Y Z) ⟶ S.tensorObj (S.tensorObj X Y) Z}
    (adj : S.assocApp X Y Z ⊣ r) : Nonempty (r ≅ S.assocInvApp X Y Z) :=
  ⟨conjugateIsoEquiv adj (S.assocAdjunction X Y Z) (Iso.refl _)⟩

/-- The unit `1 ≅ a ≫ a•` and the counit `a• ≫ a ≅ 1` satisfy both triangle identities. -/
theorem assocUnitIso_triangles (X Y Z : M) :
    leftZigzag (S.assocUnitIso X Y Z).hom (S.assocCounitIso X Y Z).hom =
        (λ_ (S.assocApp X Y Z)).hom ≫ (ρ_ (S.assocApp X Y Z)).inv ∧
      rightZigzag (S.assocUnitIso X Y Z).hom (S.assocCounitIso X Y Z).hom =
        (ρ_ (S.assocInvApp X Y Z)).hom ≫ (λ_ (S.assocInvApp X Y Z)).inv :=
  ⟨(S.assocAdjunction X Y Z).left_triangle, (S.assocAdjunction X Y Z).right_triangle⟩

/-- The adjunctions `a ⊣ a•` and `a• ⊣ a` have inverse units and counits. -/
theorem assocInvAdjunction_comp_eq_id (X Y Z : M) :
    (S.assocInvAdjunction X Y Z).unit ≫ (S.assocAdjunction X Y Z).counit = 𝟙 _ ∧
      (S.assocAdjunction X Y Z).unit ≫ (S.assocInvAdjunction X Y Z).counit = 𝟙 _ :=
  ⟨(S.assocCounitIso X Y Z).inv_hom_id, (S.assocUnitIso X Y Z).hom_inv_id⟩

/-- Tensored with an object, the unit of an adjunction `f ⊣ g` is the unit of `X ⊗ f ⊣ X ⊗ g`. -/
theorem whiskerTensorLeft_hom_eq_unit (X : M) {f : Y ⟶ Y'} {g : Y' ⟶ Y} (adj : f ⊣ g)
    (e : 𝟙 Y ≅ f ≫ g) (he : e.hom = adj.unit) :
    (S.whiskerTensorLeft X e).hom = (S.tensorAdjunction (Adjunction.id X) adj).unit := by
  show (S.tensorIdIso X Y).inv ≫ S.tensor.map₂ ((λ_ (𝟙 X)).inv ×ₘ e.hom) ≫ _ = _
  rw [he, unitors_inv_equal]
  rfl

/-- Tensored with an object, the unit of an adjunction `f ⊣ g` is the unit of `f ⊗ Z ⊣ g ⊗ Z`. -/
theorem whiskerTensorRight_hom_eq_unit {f : Y ⟶ Y'} {g : Y' ⟶ Y} (adj : f ⊣ g)
    (e : 𝟙 Y ≅ f ≫ g) (he : e.hom = adj.unit) (Z : M) :
    (S.whiskerTensorRight e Z).hom = (S.tensorAdjunction adj (Adjunction.id Z)).unit := by
  show (S.tensorIdIso Y Z).inv ≫ S.tensor.map₂ (e.hom ×ₘ (λ_ (𝟙 Z)).inv) ≫ _ = _
  rw [he, unitors_inv_equal]
  rfl

end AssociatorLaws

section AssociatorValues

/-- In a monoidal category the inverse associator is the inverse of the associator. -/
theorem assocInvApp_locallyDiscrete (C : Type u) [Category.{v} C] [MonoidalCategory C] (X Y Z : C) :
    ((LocallyDiscrete.tensorAssociator C).assocInvApp ⟨X⟩ ⟨Y⟩ ⟨Z⟩).as =
      (MonoidalCategory.associator X Y Z).inv := rfl

open Skeletal in
/-- If the associator at `x`, `y`, `z` has the degree `c x y z`, its inverse has the degree
`-c x y z`. -/
theorem deg_assocInvApp {G H A : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]
    (c : G → G → G → H) (x y z : Skeletal G H A) :
    deg ((twistedAssociator c).assocInvApp x y z) = -c x.pt y.pt z.pt := rfl

open Skeletal in
/-- If the associator at `x`, `y`, `z` has the degree `c x y z`, the left adjoint of `a• ⊣ a` has
the degree `-c x y z`. -/
theorem deg_leftAdjoint_assocInvAdjunction {G H A : Type} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup A] (c : G → G → G → H) (x y z : Skeletal G H A) :
    deg (leftAdjoint ((twistedAssociator c).assocInvAdjunction x y z)) = -c x.pt y.pt z.pt := rfl

section Units

open Skeletal

variable {G H A : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A] (ω : H →+ H →+ A)
  (u : G → G → G → A) (x y z : Skeletal G H A)

/-- The unit `1 ≅ a ≫ a•` has the labels `u`. -/
theorem lbl_assocUnitIso_hom :
    lbl ((tensorAssociator ω u).assocUnitIso x y z).hom = u x.pt y.pt z.pt := rfl

/-- The counit `a• ≫ a ≅ 1` has the negative labels. -/
theorem lbl_assocCounitIso_hom :
    lbl ((tensorAssociator ω u).assocCounitIso x y z).hom = -u x.pt y.pt z.pt := rfl

/-- If the associator has the degree `x` at `x`, `y`, `z`, its inverse has the degree minus one at
one, zero, zero. -/
theorem deg_assocInvApp_one :
    deg ((twistedAssociator fun x _ _ => x : TensorAssociator (Skeletal ℤ ℤ ℤ)).assocInvApp
      ⟨1⟩ ⟨0⟩ ⟨0⟩) = -1 := rfl

/-- If the unit `1 ≅ a ≫ a•` has the label `x` at `x`, `y`, `z`, it has the label one at one, zero,
zero. -/
theorem lbl_assocUnitIso_one :
    lbl ((tensorAssociator (0 : ℤ →+ ℤ →+ ℤ) fun x _ _ : ℤ => x).assocUnitIso
      ⟨1⟩ ⟨0⟩ ⟨0⟩).hom = 1 := rfl

/-- There the counit `a• ≫ a ≅ 1` has the label minus one. -/
theorem lbl_assocCounitIso_one :
    lbl ((tensorAssociator (0 : ℤ →+ ℤ →+ ℤ) fun x _ _ : ℤ => x).assocCounitIso
      ⟨1⟩ ⟨0⟩ ⟨0⟩).hom = -1 := rfl

/-- There the unit of the reversed adjunction `a• ⊣ a` has the label one. -/
theorem lbl_assocInvAdjunction_one :
    lbl ((tensorAssociator (0 : ℤ →+ ℤ →+ ℤ) fun x _ _ : ℤ => x).assocInvAdjunction
      ⟨1⟩ ⟨0⟩ ⟨0⟩).unit = 1 := rfl

end Units

open DoubleDeloop

variable {A : Type} [AddCommGroup A] (c : A) (φ : A →+ A) (hφ : ∀ a, φ (φ a) = φ a) (e : A)
  {X Y Z X' Y' Z' : DoubleDeloop A}

/-- Over one object and one 1-cell, with `φ` the action of the second factor and `c` the composition
cell of the tensor product, the naturality squares of `a•` are `c - φ c`. -/
theorem val_assocInvNat_hom (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    val A ((tensorAssociator c φ hφ e).assocInvNat f g h).hom = c - φ c := neg_sub _ _

/-- Tensored with an object from the left, a 2-cell is acted on by `φ`. -/
theorem val_whiskerTensorLeft_hom {f : Y ⟶ Z} {g : Z ⟶ Y} (η : 𝟙 Y ≅ f ≫ g) :
    val A ((tensorAssociator c φ hφ e).whiskerTensorLeft X η).hom = c + φ (val A η.hom) + c := by
  simp [TensorAssociator.whiskerTensorLeft, add_assoc]

/-- Tensored with an object from the right, a 2-cell is not changed. -/
theorem val_whiskerTensorRight_hom {f : Y ⟶ Z} {g : Z ⟶ Y} (η : 𝟙 Y ≅ f ≫ g) :
    val A ((tensorAssociator c φ hφ e).whiskerTensorRight η X).hom = c + val A η.hom + c := by
  simp [TensorAssociator.whiskerTensorRight, add_assoc]

end AssociatorValues

/-! ### The braiding -/

section Laws

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} (β : Braiding S)
  {A B A' B' A'' B'' : M}

/-- The naturality squares of a braiding are natural in both 2-cells. -/
theorem bNat_naturality {f f' : A ⟶ A'} {g g' : B ⟶ B'} (φ : f ⟶ f') (ψ : g ⟶ g') :
    S.tensor.map₂ (φ ×ₘ ψ) ▷ β.bApp A' B' ≫ (β.bNat f' g').hom =
      (β.bNat f g).hom ≫ β.bApp A B ◁ S.tensor.map₂ (ψ ×ₘ φ) :=
  β.hom.naturality_naturality (a := (A, B)) (b := (A', B')) (f := f ×ₘ g) (g := f' ×ₘ g') (φ ×ₘ ψ)

/-- The naturality square of a braiding at two identities is the identity. -/
theorem bNat_id (A B : M) : (β.bNat (𝟙 A) (𝟙 B)).hom ≫ β.bApp A B ◁ (S.tensorIdIso B A).hom =
    (S.tensorIdIso A B).hom ▷ β.bApp A B ≫ (λ_ (β.bApp A B)).hom ≫ (ρ_ (β.bApp A B)).inv := by
  have e : (((Bicategory.Prod.swap M M).toPseudofunctor.comp S.tensor).mapId (A, B)).hom =
      (S.tensorIdIso B A).hom :=
    (congrArg (· ≫ _) (S.tensor.map₂_id _)).trans (Category.id_comp _)
  exact (congrArg (fun x => (β.bNat (𝟙 A) (𝟙 B)).hom ≫ β.bApp A B ◁ x) e.symm).trans
    (β.hom.naturality_id (A, B))

/-- The naturality square of a braiding at composites is the pasting of two squares. -/
theorem bNat_comp (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'') :
    whiskerRightIso (tensorator S.tensor f f' g g') (β.bApp A'' B'') ≪≫ β.bNat (f ≫ f') (g ≫ g') =
      α_ _ _ _ ≪≫ whiskerLeftIso (S.tensorHom f g) (β.bNat f' g') ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (β.bNat f g) (S.tensorHom g' f') ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (β.bApp A B) (tensorator S.tensor g g' f f') := by
  have e : (((Bicategory.Prod.swap M M).toPseudofunctor.comp S.tensor).mapComp
      (a := (A, B)) (b := (A', B')) (c := (A'', B'')) (f ×ₘ g) (f' ×ₘ g')).hom =
      (tensorator S.tensor g g' f f').inv :=
    (congrArg (· ≫ _) (S.tensor.map₂_id _)).trans (Category.id_comp _)
  have h : (β.bNat (f ≫ f') (g ≫ g')).hom ≫ β.bApp A B ◁ (tensorator S.tensor g g' f f').inv =
      (tensorator S.tensor f f' g g').inv ▷ β.bApp A'' B'' ≫ (α_ _ _ _).hom ≫
        S.tensorHom f g ◁ (β.bNat f' g').hom ≫ (α_ _ _ _).inv ≫
          (β.bNat f g).hom ▷ S.tensorHom g' f' ≫ (α_ _ _ _).hom :=
    (congrArg (fun x => (β.bNat (f ≫ f') (g ≫ g')).hom ≫ β.bApp A B ◁ x) e.symm).trans
      (β.hom.naturality_comp (a := (A, B)) (b := (A', B')) (c := (A'', B'')) (f ×ₘ g) (f' ×ₘ g'))
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← cancel_mono (β.bApp A B ◁ (tensorator S.tensor g g' f f').inv)]
  simp only [Category.assoc, h, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- The naturality squares of the braiding and of its inverse are mates. -/
theorem mateEquiv_bNat_hom (f : A ⟶ A') (g : B ⟶ B') :
    mateEquiv (β.bAdjunction A B) (β.bAdjunction A' B') (β.bNat f g).hom = (β.bInvNat f g).inv :=
  mateEquiv_naturality β (f ×ₘ g) _ _ rfl rfl

/-- The unit and the counit of a braiding satisfy the triangle identity. -/
theorem leftZigzag_bCounitIso (A B : M) :
    leftZigzag (β.bAdjunction A B).unit (β.bCounitIso A B).hom =
      (λ_ (β.bApp A B)).hom ≫ (ρ_ (β.bApp A B)).inv :=
  (β.bAdjunction A B).left_triangle

end Laws

/-- The braiding of a braided monoidal category is a braiding of its locally discrete bicategory. -/
theorem exists_braiding_locallyDiscrete (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] : ∃ β : Braiding (LocallyDiscrete.tensorAssociator C), ∀ X Y : C,
      (β.bApp ⟨X⟩ ⟨Y⟩).as = (BraidedCategory.braiding X Y).hom ∧
        (β.bInvApp ⟨X⟩ ⟨Y⟩).as = (BraidedCategory.braiding X Y).inv :=
  ⟨LocallyDiscrete.equivOfNatIso (fun X => BraidedCategory.braiding X.1.as X.2.as) fun f =>
    BraidedCategory.braiding_naturality f.1.as f.2.as, fun _ _ => ⟨rfl, rfl⟩⟩

section Commutative

open DiscDeloop

/-- With the elements of a monoid as objects, and their sum as tensor product, a braiding exists
exactly if the monoid is commutative. -/
theorem nonempty_braiding_discDeloop_iff (G A : Type) [AddMonoid G] [AddCommGroup A] :
    Nonempty (Braiding (tensorAssociator G A)) ↔ ∀ x y : G, x + y = y + x := by
  refine ⟨fun ⟨β⟩ x y => congrArg DiscDeloop.pt (β.hom.app (⟨x⟩, ⟨y⟩)).eq, fun h =>
    ⟨equivOfEq _ _ (fun _ => DiscDeloop.ext (h _ _)) (fun η => add_comm (val A η.1) (val A η.2))
      (fun _ => ?_) fun _ _ => ?_⟩⟩
  · exact (by simp : (0 : A) = 0 + 0 + 0)
  · exact (by simp : (0 : A) = 0 + 0 + 0)

/-- If there is exactly one 1-cell between any two objects, there is a braiding, also where `x + y`
and `y + x` are different objects. -/
theorem nonempty_braiding_indiscrete (G A : Type) [Add G] [AddCommGroup A] :
    Nonempty (Braiding (Indiscrete.tensorAssociator G A)) := ⟨Indiscrete.braiding G A⟩

end Commutative

section Skeletal

open Skeletal

/-- For numbers `a` and `b` let the braiding of `a` and `b` have the degree `a b`. Then moving `a`
past `b` and back is the identity only if one of them is zero. -/
theorem exists_braiding_fullTwist :
    ∃ β : Braiding (tensorAssociator (0 : ℤ →+ ℤ →+ ℤ) (0 : ℤ → ℤ → ℤ → ℤ)), ∀ a b,
      Nonempty (β.bApp ⟨a⟩ ⟨b⟩ ≫ β.bApp ⟨b⟩ ⟨a⟩ ≅ 𝟙 _) ↔ a = 0 ∨ b = 0 := by
  refine ⟨braiding 0 (fun _ _ => rfl) 0 (fun a b => a * b) 0, fun a b =>
    ⟨fun ⟨e⟩ => mul_eq_zero.1 ?_, fun h => ⟨isoOf 0 ?_⟩⟩⟩
  · have h : a * b + b * a = 0 := deg_eq e.hom
    rw [mul_comm b] at h
    omega
  · show a * b + b * a = 0
    rw [mul_comm b, mul_eq_zero.2 h]
    rfl

variable {G H A : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A] (ω : H →+ H →+ A)
  (u : G → G → G → A)

/-- The tensor product of a skeletal bicategory has a braiding exactly if its interchange form is
antisymmetric: naturality in one variable has to respect naturality in the other. -/
theorem nonempty_braiding_iff :
    Nonempty (Braiding (tensorAssociator ω u)) ↔ ∀ x y, ω x y = -ω y x := by
  refine ⟨fun ⟨β⟩ x y => ?_, fun h => ⟨braiding ω h u 0 0⟩⟩
  let a : Skeletal G H A := ⟨0⟩
  let n (s t : H) : A := lbl (β.bNat (arrow s rfl : a ⟶ a) (arrow t rfl : a ⟶ a)).hom
  have key (s t s' t' : H) : n (s + s') (t + t') = n s t + n s' t' + (ω t s' - ω s t') := by
    have h := congrArg (fun e => lbl e.hom) (bNat_comp β (arrow s rfl : a ⟶ a)
      (arrow s' rfl : a ⟶ a) (arrow t rfl : a ⟶ a) (arrow t' rfl : a ⟶ a))
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, lbl_comp,
      lbl_whiskerRight, lbl_whiskerLeft, lbl_tensorator, lbl_associator_hom, lbl_inv, deg_arrow,
      neg_zero, zero_add] at h
    change -ω t s' + n (s + s') (t + t') = n s' t' + (n s t + -ω s t') at h
    rw [neg_add_eq_iff_eq_add.1 h]
    abel
  have h₁ := key 0 y x 0
  have h₂ := key x 0 0 y
  simp only [zero_add, add_zero, map_zero, sub_zero, zero_sub] at h₁ h₂
  rw [h₁, add_comm (n 0 y)] at h₂
  rw [add_left_cancel h₂, neg_neg]

variable (hω : ∀ x y, ω x y = -ω y x) (χ : G → G → H) (v : G → G → A) {a b a' b' : Skeletal G H A}

/-- The naturality squares of a braiding are the values of the interchange form. -/
theorem lbl_bNat_hom (f : a ⟶ a') (g : b ⟶ b') :
    lbl (Braiding.bNat (braiding ω hω u χ v) f g).hom = ω (deg g) (deg f) := rfl

/-- The naturality squares of the inverse braiding are the negative values. -/
theorem lbl_bInvNat_hom (f : a ⟶ a') (g : b ⟶ b') :
    lbl (Braiding.bInvNat (braiding ω hω u χ v) f g).hom = -ω (deg g) (deg f) := rfl

/-- The counit `b• ≫ b ≅ 1` has the negative label of the unit `1 ≅ b ≫ b•`. -/
theorem lbl_bCounitIso_hom (a b : Skeletal G H A) :
    lbl (Braiding.bCounitIso (braiding ω hω u χ v) a b).hom = -v a.pt b.pt := rfl

/-- In the adjunction `b ⊣ b•` the braiding is the left adjoint, and unit and counit have opposite
labels. -/
theorem bAdjunction_values (a b : Skeletal G H A) :
    deg (leftAdjoint (Braiding.bAdjunction (braiding ω hω u χ v) a b)) = χ a.pt b.pt ∧
      lbl (Braiding.bAdjunction (braiding ω hω u χ v) a b).unit = v a.pt b.pt ∧
        lbl (Braiding.bAdjunction (braiding ω hω u χ v) a b).counit = -v a.pt b.pt :=
  ⟨rfl, rfl, rfl⟩

/-- The naturality square of the area form at two unit vectors is their area. -/
theorem lbl_bNat_areaBraiding :
    lbl (Braiding.bNat areaBraiding (arrow (0, 1) rfl : (⟨0⟩ : Skeletal ℤ (ℤ × ℤ) ℤ) ⟶ ⟨0⟩)
      (arrow (1, 0) rfl : (⟨0⟩ : Skeletal ℤ (ℤ × ℤ) ℤ) ⟶ ⟨0⟩)).hom = 1 := rfl

/-- The square of the inverse braiding is the negative area. -/
theorem lbl_bInvNat_areaBraiding :
    lbl (Braiding.bInvNat areaBraiding (arrow (0, 1) rfl : (⟨0⟩ : Skeletal ℤ (ℤ × ℤ) ℤ) ⟶ ⟨0⟩)
      (arrow (1, 0) rfl : (⟨0⟩ : Skeletal ℤ (ℤ × ℤ) ℤ) ⟶ ⟨0⟩)).hom = -1 := rfl

/-- If the unit `1 ≅ b ≫ b•` has the label `a` at `a`, `b`, the counit `b• ≫ b ≅ 1` has the label
minus one at one, zero. -/
theorem lbl_bCounitIso_one :
    lbl (Braiding.bCounitIso (braiding (0 : ℤ →+ ℤ →+ ℤ) (fun _ _ => rfl) 0 0 fun x _ : ℤ => x)
      ⟨1⟩ ⟨0⟩).hom = -1 := rfl

/-- There the unit of the adjunction `b ⊣ b•` has the label one. -/
theorem lbl_bAdjunction_one :
    lbl (Braiding.bAdjunction (braiding (0 : ℤ →+ ℤ →+ ℤ) (fun _ _ => rfl) 0 0 fun x _ : ℤ => x)
      ⟨1⟩ ⟨0⟩).unit = 1 := rfl

end Skeletal

/-! ### Hexagonators -/

section Hexagonators

open QT.Witnesses.CategoryTheory.Bicategory.Monoidal.Symmetric in
/-- A monoidal category has a braided structure exactly if its monoidal bicategory has a braiding
with hexagonators: `R` and `S` are the two hexagon identities. -/
theorem nonempty_braidedCategory_iff (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Nonempty (BraidedCategory C) ↔ ∃ β : Braiding (ldS C), Nonempty (Hexagonators β) :=
  ⟨fun ⟨_⟩ => ⟨ldβ C, ⟨ldH C⟩⟩, fun ⟨_, ⟨H⟩⟩ => ⟨SymmetricBicategory.braidedCategory H⟩⟩

open Skeletal in
/-- A braiding with components of the degrees `χ` has hexagonators exactly if `χ` is additive in
both variables. -/
theorem nonempty_hexagonators_iff {G H : Type} [AddCommGroup G] [AddCommGroup H] (χ : G → G → H) :
    Nonempty (Hexagonators (braiding (0 : H →+ H →+ ℤ) (by simp) 0 χ 0)) ↔
      (∀ a b c, χ a (b + c) = χ a b + χ a c) ∧ ∀ a b c, χ (a + b) c = χ a c + χ b c := by
  simp [Skeletal.nonempty_hexagonators_iff]

section Indiscrete

open Indiscrete

variable {G A : Type} [Add G] [AddCommGroup A] (H : Hexagonators (braiding G A))
  (a b c a' b' c' : Indiscrete G A)

/-- The hexagonator `R` is natural: its label is the same at any three objects. -/
theorem lbl_hexR_eq : lbl (H.hexR a b c).hom = lbl (H.hexR a' b' c').hom :=
  Indiscrete.lbl_hexR_eq H a b c a' b' c'

/-- The hexagonator `S` is natural: its label is the same at any three objects. -/
theorem lbl_hexS_eq : lbl (H.hexS a b c).hom = lbl (H.hexS a' b' c').hom :=
  Indiscrete.lbl_hexS_eq H a b c a' b' c'

end Indiscrete

open DiscDeloop

variable {G A : Type} [AddCommMonoid G] [AddCommGroup A]

/-- Over `DiscDeloop G A`, a 2-cell is given by its label, and any two functions are the labels of
hexagonators. -/
theorem existsUnique_hexagonators (R S : G → G → G → A) :
    ∃! H : Hexagonators (braiding G A), ∀ a b c : G,
      val A (H.hexR ⟨a⟩ ⟨b⟩ ⟨c⟩).hom = R a b c ∧ val A (H.hexS ⟨a⟩ ⟨b⟩ ⟨c⟩).hom = S a b c := by
  refine ⟨DiscDeloopLaws.hexagonators R S, fun _ _ _ => ⟨rfl, rfl⟩, fun H h => ?_⟩
  obtain ⟨r, _, s, _⟩ := H
  congr
  · exact funext₃ fun a b c => Iso.ext (val_injective (h a.pt b.pt c.pt).1)
  · exact funext₃ fun a b c => Iso.ext (val_injective (h a.pt b.pt c.pt).2)

variable (H : Hexagonators (braiding G A)) (p : G → G → G → G → A) (a b c d : G)

/-- The diagram (SM3.i.a) has the face `R_{A|B,C⊗D}` and three pentagonators. -/
theorem val_shuffleOneThreeA :
    val A (H.shuffleOneThreeA (pentagonator A p) ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩) =
      p a b c d - p b a c d - p b c d a + val A (H.hexR ⟨a⟩ ⟨b⟩ ⟨c + d⟩).hom := by
  rw [DiscDeloopLaws.val_shuffleOneThreeA, DiscDeloopLaws.valR]
  abel

/-- The diagram (SM3.i.b) has the faces `R_{A|B⊗C,D}`, `R_{A|B,C}` and, the other way round,
`R_{A|C,D}`, with one pentagonator. -/
theorem val_shuffleOneThreeB :
    val A (H.shuffleOneThreeB (pentagonator A p) ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩) =
      -p b c a d + val A (H.hexR ⟨a⟩ ⟨b + c⟩ ⟨d⟩).hom + val A (H.hexR ⟨a⟩ ⟨b⟩ ⟨c⟩).hom -
        val A (H.hexR ⟨a⟩ ⟨c⟩ ⟨d⟩).hom := by
  simp only [DiscDeloopLaws.val_shuffleOneThreeB, DiscDeloopLaws.valR]
  abel

/-- The diagram (SM3.ii.a) has the face `S_{A⊗B,C|D}` and three pentagonators. -/
theorem val_shuffleThreeOneA :
    val A (H.shuffleThreeOneA (pentagonator A p) ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩) =
      p a b d c - p a b c d + p d a b c + val A (H.hexS ⟨a + b⟩ ⟨c⟩ ⟨d⟩).hom := by
  rw [DiscDeloopLaws.val_shuffleThreeOneA, DiscDeloopLaws.valS]
  abel

/-- The diagram (SM3.ii.b) has the faces `S_{A,B⊗C|D}`, `S_{B,C|D}` and, the other way round,
`S_{A,B|D}`, with one pentagonator. -/
theorem val_shuffleThreeOneB :
    val A (H.shuffleThreeOneB (pentagonator A p) ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩) =
      p a d b c + val A (H.hexS ⟨a⟩ ⟨b + c⟩ ⟨d⟩).hom + val A (H.hexS ⟨b⟩ ⟨c⟩ ⟨d⟩).hom -
        val A (H.hexS ⟨a⟩ ⟨b⟩ ⟨d⟩).hom := by
  simp only [DiscDeloopLaws.val_shuffleThreeOneB, DiscDeloopLaws.valS]
  abel

/-- The diagram (SM4.a) has the faces `S_{A,B|C⊗D}` and, the other way round, `R_{A⊗B|C,D}`, with
two pentagonators. -/
theorem val_shuffleTwoTwoA :
    val A (H.shuffleTwoTwoA (pentagonator A p) ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩) =
      -p a b c d - p c d a b - val A (H.hexR ⟨a + b⟩ ⟨c⟩ ⟨d⟩).hom +
        val A (H.hexS ⟨a⟩ ⟨b⟩ ⟨c + d⟩).hom := by
  rw [DiscDeloopLaws.val_shuffleTwoTwoA, DiscDeloopLaws.valR, DiscDeloopLaws.valS]
  abel

/-- The law (SM5) compares two copies of `R` with two copies of `S`. -/
theorem breenPolytope_iff : H.BreenPolytope ↔ ∀ a b c : G,
    val A (H.hexR ⟨a⟩ ⟨c⟩ ⟨b⟩).hom - val A (H.hexR ⟨a⟩ ⟨b⟩ ⟨c⟩).hom =
      val A (H.hexS ⟨a⟩ ⟨b⟩ ⟨c⟩).hom - val A (H.hexS ⟨b⟩ ⟨a⟩ ⟨c⟩).hom :=
  (DiscDeloopLaws.breenPolytope_iff H).trans (forall₃_congr fun _ _ _ =>
    eq_iff_eq_of_sub_eq_sub (by simp only [DiscDeloopLaws.valR, DiscDeloopLaws.valS]; abel))

/-- The hexagonators `R(a, b, c) = b` and `S = 0` do not satisfy (SM5). -/
theorem exists_not_breenPolytope : ∃ H : Hexagonators (braiding ℕ ℤ), ¬H.BreenPolytope :=
  ⟨DiscDeloopLaws.hexagonators (fun _ b _ => b) 0, fun h => by
    simpa using (DiscDeloopLaws.breenPolytope_iff _).1 h 0 0 1⟩

end Hexagonators

/-! ### Syllepses -/

section Syllepsis

open QT.Witnesses.CategoryTheory.Bicategory.Monoidal.Symmetric in
/-- A monoidal category has a symmetric structure exactly if its monoidal bicategory has a braiding
with hexagonators and a syllepsis. -/
theorem nonempty_symmetricCategory_iff (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Nonempty (SymmetricCategory C) ↔
      ∃ β : Braiding (ldS C), Nonempty (Hexagonators β) ∧ Nonempty (Syllepsis β) :=
  ⟨fun ⟨_⟩ => ⟨ldβ C, ⟨ldH C⟩, ⟨ldσ C⟩⟩,
    fun ⟨_, ⟨H⟩, ⟨σ⟩⟩ => ⟨SymmetricBicategory.symmetricCategory H σ⟩⟩

open Skeletal in
/-- A braiding with components of the degrees `χ` has a syllepsis exactly if `χ` is
antisymmetric. -/
theorem nonempty_syllepsis_iff {G H : Type} [AddCommGroup G] [AddCommGroup H] (χ : G → G → H) :
    Nonempty (Syllepsis (braiding (0 : H →+ H →+ ℤ) (by simp) 0 χ 0)) ↔ ∀ a b, χ b a = -χ a b :=
  Skeletal.nonempty_syllepsis_iff ..

open Indiscrete in
/-- A syllepsis is natural: its label is the same at any two objects. -/
theorem lbl_syllepsis_eq {G A : Type} [Add G] [AddCommGroup A] (σ : Syllepsis (braiding G A))
    (a b a' b' : Indiscrete G A) : lbl (σ.app a b).hom = lbl (σ.app a' b').hom :=
  Indiscrete.lbl_app_eq σ a b a' b'

section General

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {β : Braiding S}
  (σ : Syllepsis β)

/-- The isomorphism from the full twist `b_{A,B} ≫ b_{B,A}` to the identity corresponds to the
syllepsis, from `b_{A,B}` to the adjoint inverse of `b_{B,A}`, under this adjunction. -/
theorem homEquiv₂_fullTwistIso (A B : M) :
    (β.bAdjunction B A).homEquiv₂ (σ.fullTwistIso A B).hom = (σ.app A B).hom ≫ (λ_ _).inv :=
  SymmetricBicategory.homEquiv₂_fullTwistIso σ A B

/-- The law (SM7) says that the two isomorphisms from `b_{A,B}` to the inverse of `b_{B,A}`
coincide: the syllepsis and its horizontal inverse. -/
theorem symmetric_iff : σ.Symmetric ↔ ∀ A B, σ.app A B = horizontalSyllepsis σ A B :=
  SymmetricBicategory.symmetric_iff σ

end General

open DiscDeloop

variable {G A : Type} [AddCommMonoid G] [AddCommGroup A] (σ : Syllepsis (braiding G A))

/-- At the objects `a` and `b`, the full twist is untwisted by the label `v(a, b)` of the syllepsis,
not by `v(b, a)`. -/
theorem val_fullTwistIso (a b : G) :
    val A (σ.fullTwistIso ⟨a⟩ ⟨b⟩).hom = val A (σ.app ⟨a⟩ ⟨b⟩).hom :=
  DiscDeloopLaws.val_fullTwistIso σ ⟨a⟩ ⟨b⟩

/-- The law (SM7) says that the labels of a syllepsis are symmetric. -/
theorem symmetric_iff_val : σ.Symmetric ↔
    ∀ a b : G, val A (σ.app ⟨a⟩ ⟨b⟩).hom = val A (σ.app ⟨b⟩ ⟨a⟩).hom :=
  (DiscDeloopLaws.symmetric_iff σ).trans forall_comm

end Syllepsis

/-! ### Braided monoidal bicategories -/

section Braided

section General

variable {M : Type u} [Bicategory.{w, v} M]

/-- A braided monoidal bicategory has an underlying monoidal bicategory, with the given tensor
product, pentagonator and unit. -/
def monoidal {S : TensorAssociator M} {π : Pentagonator S} {hπ : π.Associahedron} {U : TensorUnit S}
    {ν : TwoUnitors U} (B : BraidedMonoidalBicategory S π hπ U ν) : MonoidalBicategory M :=
  ⟨S, π, hπ, U, B.twoUnitors, B.unitLaws.out.2.1, B.unitLaws.out.2.2⟩

/-- Over the parts of a monoidal bicategory `N`, the underlying monoidal bicategory is `N`. -/
theorem monoidal_eq (N : MonoidalBicategory M) (B : BraidedMonoidalBicategory N.toTensorAssociator
    N.pentagonator N.associahedron N.tensorUnit N.twoUnitors) : monoidal B = N := by
  have h : B.twoUnitors = N.twoUnitors := SymmetricBicategory.twoUnitors_eq B.unitLaws.out.2.1
    B.unitLaws.out.2.2 N.unitPrism₂ N.unitPrism₃ B.unitLaws.out.1
  cases N
  simp only [monoidal, h]

end General

section LocallyDiscrete

open QT.Witnesses.CategoryTheory.Bicategory.Monoidal.Symmetric

/-- A monoidal category has a braided structure exactly if its monoidal bicategory has one. -/
theorem nonempty_braided_iff (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Nonempty (BraidedMonoidalBicategory (ldS C) (ldπ C) (ldπ_associahedron C) (ldU C) (ldν C)) ↔
      Nonempty (BraidedCategory C) :=
  SymmetricBicategory.nonempty_braided_iff C

/-- The monoidal bicategory of a monoid that is not commutative has no braided structure. -/
theorem isEmpty_braided_of_ne {G : Type} [Monoid G] (a b : G) (h : a * b ≠ b * a) :
    IsEmpty (BraidedMonoidalBicategory (ldS (Discrete G)) (ldπ _) (ldπ_associahedron _) (ldU _)
      (ldν _)) :=
  ⟨fun B => h (Discrete.eq_of_hom (B.braiding.bApp ⟨⟨a⟩⟩ ⟨⟨b⟩⟩).as)⟩

end LocallyDiscrete

open DiscDeloop

variable {G A : Type} [AddCommMonoid G] [AddCommGroup A]

/-- The zero pentagonator satisfies (SM1). -/
theorem associahedron_zero : (pentagonator A (0 : G → G → G → G → A)).Associahedron :=
  (associahedron_iff 0).2 fun _ _ _ _ _ => rfl

/-- The unit laws have to hold: with the zero pentagonator, no 2-unitors have a middle part with the
labels `a * c`, so there is no braided structure. -/
theorem isEmpty_braided_mul (l r : ZMod 2 → ZMod 2 → ZMod 2) :
    IsEmpty (BraidedMonoidalBicategory (tensorAssociator (ZMod 2) (ZMod 2))
      (pentagonator (ZMod 2) 0) associahedron_zero (tensorUnit (ZMod 2) (ZMod 2))
      (twoUnitors (ZMod 2) l (fun a c => a * c) r)) := by
  refine ⟨fun B => ?_⟩
  have h := (SymmetricBicategory.unitPrism₂_iff 0 _).1 B.unitLaws.out.2.1
  rw [B.unitLaws.out.1] at h
  have h₀ := h 0 0 1
  have h₁ := h 1 0 1
  simp at h₀ h₁
  exact zero_ne_one (h₀.trans h₁.symm)

/-- On the strict monoidal 2-category `DiscDeloop G A`, functions `R` and `S` are the hexagonators
of a braided structure exactly if they satisfy the equations of (SM3.i), (SM3.ii), (SM4) and
(SM5). -/
theorem exists_braided_iff (R S : G → G → G → A) :
    (∃ B : BraidedMonoidalBicategory (tensorAssociator G A) (pentagonator A 0) associahedron_zero
        (tensorUnit G A) (twoUnitors A 0 0 0),
        B.braiding = braiding G A ∧ ∀ a b c : G,
          val A (B.hexagonators.hexR ⟨a⟩ ⟨b⟩ ⟨c⟩).hom = R a b c ∧
            val A (B.hexagonators.hexS ⟨a⟩ ⟨b⟩ ⟨c⟩).hom = S a b c) ↔
      (∀ a b c d, R a b (c + d) + R a c d = R a (b + c) d + R a b c) ∧
      (∀ a b c d, S (a + b) c d + S a b d = S a (b + c) d + S b c d) ∧
      (∀ a b c d, R a c d + R b c d + S a b (c + d) = R (a + b) c d + S a b c + S a b d) ∧
      ∀ a b c, R a c b + S b a c = R a b c + S a b c := by
  have h : SymmetricBicategory.UnitEquations (0 : G → G → G → G → A) 0 :=
    ⟨0, 0, by simp, by simp⟩
  refine (SymmetricBicategory.exists_braided_iff 0 associahedron_zero 0 0 0).trans ?_
  simp [h, SymmetricBicategory.BraidedEquations]

end Braided

/-! ### Sylleptic and symmetric monoidal bicategories -/

section Symmetric

section LocallyDiscrete

open QT.Witnesses.CategoryTheory.Bicategory.Monoidal.Symmetric

/-- A monoidal category has a symmetric structure exactly if its monoidal bicategory has a sylleptic
one. -/
theorem nonempty_sylleptic_iff (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Nonempty (SyllepticMonoidalBicategory (ldS C) (ldπ C) (ldπ_associahedron C) (ldU C) (ldν C)) ↔
      Nonempty (SymmetricCategory C) :=
  SymmetricBicategory.nonempty_sylleptic_iff C

/-- A monoidal category has a symmetric structure exactly if its monoidal bicategory has one. -/
theorem nonempty_symmetric_iff (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Nonempty (SymmetricMonoidalBicategory (ldS C) (ldπ C) (ldπ_associahedron C) (ldU C) (ldν C)) ↔
      Nonempty (SymmetricCategory C) :=
  SymmetricBicategory.nonempty_symmetric_iff C

end LocallyDiscrete

/-- A symmetric monoidal bicategory is strongly involutory: the two isomorphisms from `b` to the
inverse braiding coincide. -/
theorem app_eq_horizontal {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}
    {π : Pentagonator S} {hπ : π.Associahedron} {U : TensorUnit S} {ν : TwoUnitors U}
    (B : SymmetricMonoidalBicategory S π hπ U ν) (X Y : M) :
    B.syllepsis.app X Y = B.horizontal B.syllepsis X Y :=
  ((SymmetricBicategory.symmetric_iff _).1 B.symmetric X Y).trans
    (congrArg (fun h : ∀ {β : Braiding S}, Syllepsis β → ∀ A B : M, β.bApp A B ≅ β.bInvApp B A =>
      h B.syllepsis X Y) B.isHorizontal.out.symm)

open DiscDeloop

variable {G A : Type} [AddCommMonoid G] [AddCommGroup A]

variable {π : Pentagonator (tensorAssociator G A)} {hπ : π.Associahedron}
  {U : TensorUnit (tensorAssociator G A)} {ν : TwoUnitors U}

/-- Over `DiscDeloop G A`, a function `f` is a syllepsis of a braided structure exactly if the
hexagonators `R` and `S` measure how far `f` is from being additive. -/
theorem exists_sylleptic_iff (B : BraidedMonoidalBicategory (tensorAssociator G A) π hπ U ν)
    (hB : B.braiding = braiding G A) (R S : G → G → G → A)
    (h : ∀ a b c : G, val A (B.hexagonators.hexR ⟨a⟩ ⟨b⟩ ⟨c⟩).hom = R a b c ∧
      val A (B.hexagonators.hexS ⟨a⟩ ⟨b⟩ ⟨c⟩).hom = S a b c) (f : G → G → A) :
    (∃ C : SyllepticMonoidalBicategory (tensorAssociator G A) π hπ U ν,
        C.toBraidedMonoidalBicategory = B ∧
          ∀ a b : G, val A (C.syllepsis.app ⟨a⟩ ⟨b⟩).hom = f a b) ↔
      (∀ a b c, f a (b + c) = f a b + f a c + R a b c + S b c a) ∧
        ∀ a b c, f (a + b) c = f a c + f b c + R c a b + S a b c := by
  simpa only [h] using SymmetricBicategory.exists_sylleptic_iff B hB f

/-- There a sylleptic structure is symmetric exactly if the labels of its syllepsis are. -/
theorem exists_symmetric_iff (B : SyllepticMonoidalBicategory (tensorAssociator G A) π hπ U ν)
    (hB : B.braiding = braiding G A) :
    (∃ C : SymmetricMonoidalBicategory (tensorAssociator G A) π hπ U ν,
        C.toSyllepticMonoidalBicategory = B) ↔
      ∀ a b : G, val A (B.syllepsis.app ⟨a⟩ ⟨b⟩).hom = val A (B.syllepsis.app ⟨b⟩ ⟨a⟩).hom :=
  SymmetricBicategory.exists_symmetric_iff B hB

open Skeletal in
/-- A symmetric monoidal bicategory with one object, the 1-cells `1` and `f` with `f ≫ f = 1`, and
two 2-cells from each 1-cell to itself, in which the braiding exchanges `f` and `f` by the 2-cell
that is not the identity. -/
theorem exists_symmetric_involution :
    ∃ B : SymmetricMonoidalBicategory (M := Skeletal PUnit (ZMod 2) (ZMod 2))
      (Skeletal.tensorAssociator AddMonoidHom.mul 0) (Skeletal.pentagonator _ _ 0)
      ((Skeletal.associahedron_iff _ _ 0).2 fun _ _ _ _ _ => rfl) (Skeletal.tensorUnit _ _)
      (Skeletal.twoUnitors _ _ 0 0 0),
      ∀ {a b a' b' : Skeletal PUnit (ZMod 2) (ZMod 2)} (f : a ⟶ a') (g : b ⟶ b'),
        lbl (B.braiding.bNat f g).hom = deg f * deg g := by
  let β := Skeletal.braiding (G := PUnit) (AddMonoidHom.mul (R := ZMod 2)) (by decide) 0 0 0
  let R : Hexagonators β := Skeletal.hexagonators _ _ 0 0 0 (by simp) (by simp) (by simp) 0 0
  let v : Syllepsis β := Skeletal.syllepsis _ _ 0 0 0 (by simp) 0
  refine ⟨{
    twoUnitors := Skeletal.twoUnitors _ _ 0 0 0
    unitLaws := ⟨rfl, (Skeletal.unitPrism₂_iff _ _ _ _ _ _).2 fun _ _ _ => rfl,
      (unitPrism₃_iff _ _ _ _ _ _).2 fun _ _ _ => rfl⟩
    braiding := β
    hexagonators := R
    shuffleOneThree := ?_
    shuffleThreeOne := ?_
    shuffleTwoTwo := ?_
    breenPolytope := ?_
    syllepsis := v
    compatR := ?_
    compatS := ?_
    symmetric := ?_ }, fun _ _ => mul_comm _ _⟩
  all_goals
    rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩
    iterate 2 try rintro ⟨⟨⟩⟩
    exact Skeletal.hom_ext (by decide +kernel)

/-- The bicategory of algebras, bimodules and maps of bimodules over a commutative ring is a
symmetric monoidal bicategory. -/
theorem nonempty_symmetric_alg2 (k : Type u) [CommRing k] :
    Nonempty (SymmetricMonoidalBicategory (Morita.Alg2.tensorAssociator k)
      (Morita.Alg2.pentagonator k) (Morita.Alg2.associahedron k) (Morita.Alg2.tensorUnit k)
      (Morita.Alg2.twoUnitors k)) :=
  ⟨{ (Morita.Alg2.symMonBicat k).sylleptic with symmetric := Morita.Alg2.syllepsis_symmetric k }⟩

end Symmetric

end Supplements.SymmetricBicategoryTest
