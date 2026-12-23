/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Bicategory/EqToHom.lean
  Copyright (c) 2025 Robin Carlier. Authors: Robin Carlier
-/
import Canon.CategoryTheory.Bicategory.Pivotal
import Canon.Lemmas.Bicategory.HomotopyCategoryMonoidal
import Canon.Lemmas.Bicategory.IntegerModelAdjunction
import Canon.Lemmas.Bicategory.WordFoldModel
import Canon.Models.SkeletalZTwo
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.LinearCombination

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.PivotalSanity

section B2

/-- The object of `B²ℤ`. -/
structure Pt : Type where
  /-- The point. -/
  star ::

/-- The 1-cell of `B²ℤ`. -/
structure Cell : Type where
  /-- The identity 1-cell. -/
  one ::

theorem eq_one_mul_mul_one (x : ℤ) : x = 1 * (x * 1) := by simp only [mul_one, one_mul]

/-- The 2-cells of `B²ℤ`: the integers under multiplication. -/
instance : Category Cell where
  Hom _ _ := ℤ
  id _ := (1 : ℤ)
  comp a b := (show ℤ from a) * (show ℤ from b)
  id_comp a := one_mul (show ℤ from a)
  comp_id a := mul_one (show ℤ from a)
  assoc a b c := mul_assoc (show ℤ from a) (show ℤ from b) (show ℤ from c)

/-- `B²ℤ`, the double delooping of the commutative monoid `(ℤ, ·)`. -/
instance : Bicategory Pt where
  Hom _ _ := Cell
  id _ := .one
  comp _ _ := .one
  homCategory _ _ := (inferInstance : Category Cell)
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := eq_one_mul_mul_one η
  comp_whiskerLeft _ _ _ _ η := eq_one_mul_mul_one η
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := eq_one_mul_mul_one η
  whiskerRight_comp η _ _ := eq_one_mul_mul_one η
  whisker_assoc _ _ _ η _ := eq_one_mul_mul_one η
  whisker_exchange η θ :=
    show (show ℤ from θ) * (show ℤ from η) = (show ℤ from η) * (show ℤ from θ) from mul_comm _ _
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance : Bicategory.Strict Pt where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso f := by
    cases f; rfl
  rightUnitor_eqToIso f := by
    cases f; rfl
  associator_eqToIso f g h := by
    cases f; cases g; cases h; rfl

theorem comp_def {a b : Pt} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    η ≫ θ = ((show ℤ from η) * (show ℤ from θ) : ℤ) := rfl
theorem whiskerLeft_def {a b c : Pt} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    f ◁ η = (show ℤ from η) := rfl
theorem whiskerRight_def {a b c : Pt} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    η ▷ h = (show ℤ from η) := rfl
theorem eqToHom_def {a b : Pt} {f g : a ⟶ b} (h : f = g) : eqToHom h = (1 : ℤ) := by
  subst h; rfl
theorem leftUnitor_hom_def {a b : Pt} (f : a ⟶ b) : (λ_ f).hom = (1 : ℤ) := rfl
theorem rightUnitor_inv_def {a b : Pt} (f : a ⟶ b) : (ρ_ f).inv = (1 : ℤ) := rfl
theorem associator_inv_def {a b c d : Pt} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).inv = (1 : ℤ) := rfl

/-- The adjunction `f ⊣ g` of `B²ℤ` with unit and counit `1`. -/
def adjB2 {a b : Pt} (f : a ⟶ b) (g : b ⟶ a) : f ⊣ g where
  unit := (1 : ℤ)
  counit := (1 : ℤ)
  left_triangle := rfl
  right_triangle := rfl

/-- The planar pivotal structure of `B²ℤ` (unit and counit `1`). -/
def pivB2 : PlanarPivotal Pt where
  dual _ := .one
  adj f := adjB2 f _
  dual_id _ := rfl
  dual_comp _ _ := rfl
  unit_id _ := rfl
  counit_id _ := rfl
  unit_comp _ _ := rfl
  counit_comp _ _ := rfl
  dual_dual _ := rfl
  mate_eq α := by
    rw [Equiv.eq_symm_apply, conjugateEquiv_apply', conjugateEquiv_apply']
    simp only [comp_def, whiskerLeft_def, whiskerRight_def, eqToHom_def, leftUnitor_hom_def,
      rightUnitor_inv_def, associator_inv_def, adjB2]
    simp only [mul_one, one_mul]

/-- Existence: `B²ℤ` carries a planar pivotal structure. -/
theorem nonempty_planarPivotal_b2 : Nonempty (PlanarPivotal Pt) := ⟨pivB2⟩

/-- Test (C3): every planar pivotal structure on `B²ℤ` has trivial unit `η_{id} = 1` on the
identity 1-cell. -/
theorem planarPivotal_b2_unit_id (P : PlanarPivotal Pt) :
    (show ℤ from (P.adj (𝟙 Pt.star)).unit) = 1 := by
  simpa only [comp_def, eqToHom_def, Adjunction.id, rightUnitor_inv_def, mul_one]
    using P.unit_id Pt.star

/-- `η = ε = -1` on the identity 1-cell of `B²ℤ` satisfy both cusp equations, so it is
C3 and not C1 that forces `η_{id} = 1`. -/
theorem b2_neg_one_cusps :
    leftZigzag (show 𝟙 Pt.star ⟶ 𝟙 Pt.star ≫ 𝟙 Pt.star from (-1 : ℤ))
        (show 𝟙 Pt.star ≫ 𝟙 Pt.star ⟶ 𝟙 Pt.star from (-1 : ℤ)) = (λ_ _).hom ≫ (ρ_ _).inv ∧
      rightZigzag (show 𝟙 Pt.star ⟶ 𝟙 Pt.star ≫ 𝟙 Pt.star from (-1 : ℤ))
        (show 𝟙 Pt.star ≫ 𝟙 Pt.star ⟶ 𝟙 Pt.star from (-1 : ℤ)) = (ρ_ _).hom ≫ (λ_ _).inv :=
  ⟨rfl, rfl⟩

/-- The 2-cell `2 : 𝟙 ⟶ 𝟙` of `B²ℤ`. -/
def two : (𝟙 Pt.star ⟶ 𝟙 Pt.star) := (2 : ℤ)

/-- Left planar trace in `B²ℤ`: `tr_L(2) = 2`. -/
theorem leftTrace_b2_two : (show ℤ from pivB2.leftTrace two) = 2 := rfl

/-- Right planar trace in `B²ℤ`: `tr_R(2) = 2`. -/
theorem rightTrace_b2_two : (show ℤ from pivB2.rightTrace two) = 2 := rfl

/-- Graphical calculus: in `B²ℤ` the reversed-wire dot `α*` of `α = 2` is `2`. -/
theorem conjugate_b2_two :
    (show ℤ from conjugateEquiv (pivB2.adj (𝟙 Pt.star)) (pivB2.adj (𝟙 Pt.star)) two) = 2 := rfl

end B2

section VecZ4

/-- The object of `Vec_{ℤ/4}`. -/
structure PtZ4 : Type where
  /-- The point. -/
  star ::

/-- The 1-cells of `Vec_{ℤ/4}`: `ℤ/4` under addition. -/
def Cell1 : Type := ZMod 4

instance : AddCommGroup Cell1 := inferInstanceAs (AddCommGroup (ZMod 4))
instance : DecidableEq Cell1 := inferInstanceAs (DecidableEq (ZMod 4))
instance : Fintype Cell1 := inferInstanceAs (Fintype (ZMod 4))

/-- The 2-cells `f ⟶ g` of `Vec_{ℤ/4}`: elements of `ZMod 5`, zero unless `f = g`. -/
@[ext]
structure Cell2 (f g : Cell1) : Type where
  /-- The scalar. -/
  val : ZMod 5
  eq_zero : f ≠ g → val = 0

/-- The character `χ : ℤ/4 → (ZMod 5)ˣ`, `χ(g) = 2 ^ g`. -/
def chi (g : Cell1) : ZMod 5 := 2 ^ (show ZMod 4 from g).val

theorem chi_mul_chi_neg : ∀ g : Cell1, chi g * chi (-g) = 1 := by decide

theorem chi_add : ∀ g h : Cell1, chi (g + h) = chi g * chi h := by decide

theorem chi_zero : chi 0 = 1 := by decide

/-- The 2-cells of `Vec_{ℤ/4}` under multiplication. -/
instance : Category Cell1 where
  Hom := Cell2
  id _ := ⟨1, fun h => absurd rfl h⟩
  comp {f g h} x y := ⟨x.val * y.val, fun hfh => by
    by_cases hfg : f = g
    · subst hfg; rw [y.eq_zero hfh, mul_zero]
    · rw [x.eq_zero hfg, zero_mul]⟩
  id_comp x := Cell2.ext (one_mul x.val)
  comp_id x := Cell2.ext (mul_one x.val)
  assoc x y z := Cell2.ext (mul_assoc x.val y.val z.val)

/-- The structural 2-cell `1` between equal 1-cells. -/
def oneIso {f g : Cell1} (h : f = g) : f ≅ g where
  hom := ⟨1, fun h' => absurd h h'⟩
  inv := ⟨1, fun h' => absurd h.symm h'⟩
  hom_inv_id := Cell2.ext (mul_one 1)
  inv_hom_id := Cell2.ext (mul_one 1)

/-- Left whiskering in `Vec_{ℤ/4}`: the identity on scalars. -/
def whiskerL (f : Cell1) {g h : Cell1} (η : g ⟶ h) : (f + g ⟶ f + h) :=
  Cell2.mk (Cell2.val η) (fun hne => Cell2.eq_zero η fun e => hne (congrArg (f + ·) e))

/-- Right whiskering in `Vec_{ℤ/4}`: the identity on scalars. -/
def whiskerR {f g : Cell1} (η : f ⟶ g) (h : Cell1) : (f + h ⟶ g + h) :=
  Cell2.mk (Cell2.val η) (fun hne => Cell2.eq_zero η fun e => hne (congrArg (· + h) e))

theorem eq_one_mul_mul_one' (x : ZMod 5) : x = 1 * (x * 1) := by rw [one_mul, mul_one]

/-- `Vec_{ℤ/4}`: one object, 1-cells `ℤ/4`, 2-cells `Cell2`, all constraints `1`. -/
instance : Bicategory PtZ4 where
  Hom _ _ := Cell1
  id _ := (0 : Cell1)
  comp f g := (f + g : Cell1)
  whiskerLeft f _ _ η := whiskerL f η
  whiskerRight η h := whiskerR η h
  associator f g h := oneIso (add_assoc f g h)
  leftUnitor f := oneIso (zero_add f)
  rightUnitor f := oneIso (add_zero f)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  comp_whiskerLeft _ _ _ _ η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  whiskerRight_comp η _ _ := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  whisker_assoc _ _ _ η _ := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  whisker_exchange η θ := Cell2.ext (mul_comm (Cell2.val θ) (Cell2.val η))
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance (a b : PtZ4) : AddCommGroup (a ⟶ b) := inferInstanceAs (AddCommGroup Cell1)

variable {a b c d : PtZ4} {f g h : a ⟶ b}

theorem val_comp (x : f ⟶ g) (y : g ⟶ h) : Cell2.val (x ≫ y) = x.val * y.val := rfl
theorem val_id (f : a ⟶ b) : Cell2.val (𝟙 f) = 1 := rfl
theorem val_whiskerLeft (f : c ⟶ a) (x : g ⟶ h) : Cell2.val (f ◁ x) = x.val := rfl
theorem val_whiskerRight (x : f ⟶ g) (h : b ⟶ c) : Cell2.val (x ▷ h) = x.val := rfl
theorem val_eqToHom (e : f = g) : Cell2.val (eqToHom e) = 1 := by subst e; rfl
theorem val_associator_hom (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Cell2.val (α_ f g h).hom = 1 := rfl
theorem val_associator_inv (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Cell2.val (α_ f g h).inv = 1 := rfl
theorem val_leftUnitor_hom (f : a ⟶ b) : Cell2.val (λ_ f).hom = 1 := rfl
theorem val_leftUnitor_inv (f : a ⟶ b) : Cell2.val (λ_ f).inv = 1 := rfl
theorem val_rightUnitor_hom (f : a ⟶ b) : Cell2.val (ρ_ f).hom = 1 := rfl
theorem val_rightUnitor_inv (f : a ⟶ b) : Cell2.val (ρ_ f).inv = 1 := rfl
theorem id_eq_zero (a : PtZ4) : 𝟙 a = (0 : a ⟶ a) := rfl

/-- `Vec_{ℤ/4}` is a strict 2-category. -/
instance : Bicategory.Strict PtZ4 where
  id_comp := zero_add
  comp_id := add_zero
  assoc := add_assoc
  leftUnitor_eqToIso _ := Iso.ext (Cell2.ext (by rw [eqToIso.hom, val_eqToHom]; rfl))
  rightUnitor_eqToIso _ := Iso.ext (Cell2.ext (by rw [eqToIso.hom, val_eqToHom]; rfl))
  associator_eqToIso _ _ _ := Iso.ext (Cell2.ext (by rw [eqToIso.hom, val_eqToHom]; rfl))

/-- The unit `η_f = χ(f) : 𝟙 ⟶ f ≫ (-f)`. -/
def unitZ4 (f : a ⟶ b) : 𝟙 a ⟶ f ≫ (-f : b ⟶ a) :=
  Cell2.mk (chi f) (fun h => absurd (add_neg_cancel (show Cell1 from f)).symm h)

/-- The counit `ε_f = χ(-f) = χ(f)⁻¹ : (-f) ≫ f ⟶ 𝟙`. -/
def counitZ4 (f : a ⟶ b) : (-f : b ⟶ a) ≫ f ⟶ 𝟙 b :=
  Cell2.mk (chi (-f)) (fun h => absurd (neg_add_cancel (show Cell1 from f)) h)

theorem val_unitZ4 (f : a ⟶ b) : Cell2.val (unitZ4 f) = chi f := rfl
theorem val_counitZ4 (f : a ⟶ b) : Cell2.val (counitZ4 f) = chi (-f) := rfl

/-- The adjunction `f ⊣ -f` of `Vec_{ℤ/4}` with unit `χ(f)` and counit `χ(f)⁻¹`. -/
def adjZ4 (f : a ⟶ b) : f ⊣ (-f : b ⟶ a) where
  unit := unitZ4 f
  counit := counitZ4 f
  left_triangle := Cell2.ext (by
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, Iso.trans_hom,
      Iso.refl_hom, whiskerRightIso_hom, val_id, val_associator_hom, val_leftUnitor_hom,
      val_rightUnitor_inv, val_comp, val_whiskerLeft, val_whiskerRight, val_unitZ4, val_counitZ4]
    simp only [one_mul, mul_one]
    exact chi_mul_chi_neg f)
  right_triangle := Cell2.ext (by
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, val_id, val_associator_inv,
      val_leftUnitor_inv, val_rightUnitor_hom, val_comp, val_whiskerLeft, val_whiskerRight,
      val_unitZ4, val_counitZ4]
    simp only [one_mul, mul_one]
    exact chi_mul_chi_neg f)

/-- The planar pivotal structure of `Vec_{ℤ/4}`: `g* = -g`, `η_g = χ(g)`, `ε_g = χ(g)⁻¹`. C3 holds
because `χ` is a character, C5 because the only non-zero 2-cells are endomorphisms. -/
def pivZ4 : PlanarPivotal PtZ4 where
  dual f := -f
  adj f := adjZ4 f
  dual_id _ := neg_zero
  dual_comp f g := neg_add_rev f g
  unit_id _ := Cell2.ext (by
    simp only [val_comp, val_eqToHom, Bicategory.Adjunction.id, val_rightUnitor_inv, mul_one, adjZ4,
      val_unitZ4, id_eq_zero]
    exact chi_zero)
  counit_id _ := Cell2.ext (by
    simp only [val_comp, val_eqToHom, Bicategory.Adjunction.id, val_rightUnitor_hom, one_mul, adjZ4,
      val_counitZ4, id_eq_zero]
    exact (congrArg chi neg_zero).trans chi_zero)
  unit_comp f g := Cell2.ext (by
    simp only [val_comp, val_eqToHom, Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit,
      bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left'_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, val_id,
      val_associator_hom, val_associator_inv, val_leftUnitor_inv, val_whiskerLeft, val_whiskerRight,
      mul_one, adjZ4, val_unitZ4]
    rw [one_mul]
    exact chi_add f g)
  counit_comp f g := Cell2.ext (by
    simp only [val_comp, val_eqToHom, Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit,
      bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, val_id,
      val_associator_hom, val_associator_inv, val_leftUnitor_hom, val_whiskerLeft, val_whiskerRight,
      one_mul, adjZ4, val_counitZ4]
    exact (congrArg chi (neg_add (show Cell1 from f) g)).trans (chi_add _ _))
  dual_dual f := neg_neg f
  mate_eq {_ _ f g} α := by
    rw [Equiv.eq_symm_apply, conjugateEquiv_apply', conjugateEquiv_apply']
    apply Cell2.ext
    simp only [val_comp, val_eqToHom, val_whiskerLeft, val_whiskerRight, val_associator_inv,
      val_leftUnitor_hom, val_rightUnitor_inv, adjZ4, val_unitZ4, val_counitZ4]
    rcases eq_or_ne f g with rfl | hfg
    · rw [neg_neg]
      linear_combination (Cell2.val α * (chi f * chi (-f) + 1)) * chi_mul_chi_neg f
    · rw [Cell2.eq_zero α hfg]
      simp only [mul_zero, zero_mul]

/-- The non-identity 1-cell `1 ∈ ℤ/4` of `Vec_{ℤ/4}`. -/
def oneZ4 : PtZ4.star ⟶ PtZ4.star := (1 : ZMod 4)

/-- The left planar trace of `𝟙` on the simple 1-cell `1` of `Vec_{ℤ/4}` is its dimension
`χ(1) · χ(-(-1)) = χ(1)² = 4 = -1`, not `1`. -/
theorem leftTrace_z4_id_one : Cell2.val (pivZ4.leftTrace (𝟙 oneZ4)) = 4 := by
  simp only [PlanarPivotal.leftTrace, val_comp, val_whiskerRight, val_id, val_eqToHom]
  simp only [pivZ4, adjZ4, val_unitZ4, val_counitZ4]
  rfl

/-- The right planar trace of `𝟙` on the 1-cell `1` of `Vec_{ℤ/4}` is
`χ(-1) · χ(-1) = 3² = 4 = -1`. -/
theorem rightTrace_z4_id_one : Cell2.val (pivZ4.rightTrace (𝟙 oneZ4)) = 4 := by
  simp only [PlanarPivotal.rightTrace, val_comp, val_whiskerLeft, val_id, val_eqToHom]
  simp only [pivZ4, adjZ4, val_unitZ4, val_counitZ4]
  rfl

end VecZ4

section VecZ4Laws

/-- C3 in value form: for every planar pivotal structure on `Vec_{ℤ/4}` the units are
multiplicative along composition of 1-cells, `η_{f ≫ g} = η_f · η_g`. -/
theorem planarPivotal_z4_unit_comp (P : PlanarPivotal PtZ4) (f g : PtZ4.star ⟶ PtZ4.star) :
    Cell2.val (P.adj (f ≫ g)).unit = Cell2.val (P.adj f).unit * Cell2.val (P.adj g).unit := by
  have h := congrArg Cell2.val (P.unit_comp f g)
  simp only [val_comp, val_eqToHom, Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit,
    bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, val_id,
    val_associator_hom, val_associator_inv, val_leftUnitor_inv, val_whiskerLeft, val_whiskerRight,
    mul_one, one_mul] at h
  exact h

/-- C3 in value form: for every planar pivotal structure on `Vec_{ℤ/4}` the counits are
multiplicative along composition of 1-cells, `ε_{f ≫ g} = ε_f · ε_g`. -/
theorem planarPivotal_z4_counit_comp (P : PlanarPivotal PtZ4) (f g : PtZ4.star ⟶ PtZ4.star) :
    Cell2.val (P.adj (f ≫ g)).counit = Cell2.val (P.adj f).counit * Cell2.val (P.adj g).counit := by
  have h := congrArg Cell2.val (P.counit_comp f g)
  simp only [val_comp, val_eqToHom, Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit,
    bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, val_id,
    val_associator_hom, val_associator_inv, val_leftUnitor_hom, val_whiskerLeft, val_whiskerRight,
    mul_one, one_mul] at h
  rw [h, mul_comm]

theorem val_counit_congr (P : PlanarPivotal PtZ4) {f g : PtZ4.star ⟶ PtZ4.star}
    (h : f = g) : Cell2.val (P.adj f).counit = Cell2.val (P.adj g).counit := by
  subst h; rfl

/-- The value of the left planar trace of an identity 2-cell of `Vec_{ℤ/4}`: `η_f · ε_{f*}`. -/
theorem planarPivotal_z4_leftTrace_id (P : PlanarPivotal PtZ4) (f : PtZ4.star ⟶ PtZ4.star) :
    Cell2.val (P.leftTrace (𝟙 f)) =
      Cell2.val (P.adj f).unit * Cell2.val (P.adj (P.dual f)).counit := by
  simp only [PlanarPivotal.leftTrace, val_comp, val_whiskerRight, val_id, val_eqToHom, one_mul]

/-- C3 at work: for every planar pivotal structure on `Vec_{ℤ/4}` the planar dimension
`tr_L(1_f)` is multiplicative, `tr_L(1_{f ≫ g}) = tr_L(1_f) · tr_L(1_g)`. -/
theorem planarPivotal_z4_leftTrace_id_comp (P : PlanarPivotal PtZ4)
    (f g : PtZ4.star ⟶ PtZ4.star) :
    Cell2.val (P.leftTrace (𝟙 (f ≫ g))) =
      Cell2.val (P.leftTrace (𝟙 f)) * Cell2.val (P.leftTrace (𝟙 g)) := by
  rw [planarPivotal_z4_leftTrace_id, planarPivotal_z4_leftTrace_id,
    planarPivotal_z4_leftTrace_id, planarPivotal_z4_unit_comp,
    val_counit_congr P (P.dual_comp f g), planarPivotal_z4_counit_comp]
  ring

end VecZ4Laws

/-- Non-instance: the locally discrete 2-category of the order `0 < 1` on `Fin 2` has a
1-cell `0 ⟶ 1` with no 1-cell `1 ⟶ 0`, so it admits no planar pivotal structure. -/
theorem isEmpty_planarPivotal_fin2 : IsEmpty (PlanarPivotal (LocallyDiscrete (Fin 2))) :=
  ⟨fun P => absurd (leOfHom (P.dual (a := ⟨0⟩) (b := ⟨1⟩) ⟨homOfLE (by decide)⟩).as)
    (by decide)⟩

/-- Graphical calculus: the straightened zig-zag, `(ε_f ∘ f) · (f ∘ η_f) = 1_f`. -/
theorem planarPivotal_leftZigzag {B : Type u} [Bicategory.{w, v} B]
    (P : PlanarPivotal B) {a b : B} (f : a ⟶ b) :
    leftZigzag (P.adj f).unit (P.adj f).counit = (λ_ f).hom ≫ (ρ_ f).inv :=
  (P.adj f).left_triangle

section StrictForm

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (P : PlanarPivotal B)

/-- (C1) in a strict 2-category: `(ε_f ∘ 1_f) · (1_f ∘ η_f) = 1_f`, the coherence cells of the
triangle identity being identities. -/
theorem PlanarPivotal.left_zigzag_of_strict {a b : B} (f : a ⟶ b) :
    (P.adj f).unit ▷ f ≫ eqToHom (Bicategory.Strict.assoc f (P.dual f) f) ≫
        f ◁ (P.adj f).counit =
      eqToHom ((Bicategory.Strict.id_comp f).trans (Bicategory.Strict.comp_id f).symm) := by
  have h := (P.adj f).left_triangle
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom,
    Iso.refl_hom, whiskerRightIso_hom, Bicategory.Strict.associator_eqToIso,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv, eqToHom_trans, id_whiskerRight, Category.comp_id] at h
  exact h

/-- (C1) in a strict 2-category, the second cusp: `(1_{f*} ∘ ε_f) · (η_f ∘ 1_{f*}) = 1_{f*}`. -/
theorem PlanarPivotal.right_zigzag_of_strict {a b : B} (f : a ⟶ b) :
    P.dual f ◁ (P.adj f).unit ≫ eqToHom (Bicategory.Strict.assoc (P.dual f) f (P.dual f)).symm ≫
        (P.adj f).counit ▷ P.dual f =
      eqToHom ((Bicategory.Strict.comp_id (P.dual f)).trans
        (Bicategory.Strict.id_comp (P.dual f)).symm) := by
  have h := (P.adj f).right_triangle
  simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom,
    Iso.refl_hom, Iso.symm_hom, whiskerRightIso_hom, Bicategory.Strict.associator_eqToIso,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv, eqToHom_trans, id_whiskerRight, Category.id_comp] at h
  exact h

/-- (C3) in a strict 2-category: `η_{1_a} = 1_{1_a}`. -/
theorem PlanarPivotal.unit_id_of_strict (a : B) :
    (P.adj (𝟙 a)).unit = eqToHom (by rw [P.dual_id, Bicategory.Strict.id_comp]) := by
  have h : (P.adj (𝟙 a)).unit = (Adjunction.id a).unit ≫
      eqToHom (congrArg (𝟙 a ≫ ·) (P.dual_id a)).symm := by
    rw [← P.unit_id a]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [h]
  simp only [Adjunction.id, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.inv, eqToHom_trans]

/-- (C3) in a strict 2-category: `ε_{1_a} = 1_{1_a}`. -/
theorem PlanarPivotal.counit_id_of_strict (a : B) :
    (P.adj (𝟙 a)).counit = eqToHom (by rw [P.dual_id, Bicategory.Strict.id_comp]) := by
  have h : (P.adj (𝟙 a)).counit =
      eqToHom (congrArg (· ≫ 𝟙 a) (P.dual_id a)) ≫ (Adjunction.id a).counit := by
    rw [← P.counit_id a]; simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [h]
  simp only [Adjunction.id, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToHom_trans]

/-- (C3) in a strict 2-category, the whiskered form: `η_{g ∘ f} = (1_{f*} ∘ η_g ∘ 1_f) · η_f`
for `f : a ⟶ b` and `g : b ⟶ c`; the unit of the composite adjunction reduces to it. -/
theorem PlanarPivotal.unit_comp_of_strict {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (P.adj (f ≫ g)).unit =
      (P.adj f).unit ≫ eqToHom (by rw [Bicategory.Strict.id_comp]) ≫
        f ◁ (P.adj g).unit ▷ P.dual f ≫
        eqToHom (by rw [P.dual_comp]; simp only [Bicategory.Strict.assoc]) := by
  have h : (P.adj (f ≫ g)).unit = ((P.adj f).comp (P.adj g)).unit ≫
      eqToHom (congrArg ((f ≫ g) ≫ ·) (P.dual_comp f g)).symm := by
    rw [← P.unit_comp f g]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [h]
  simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit, bicategoricalComp,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv, id_whiskerRight, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans,
    Category.id_comp, Category.comp_id]

/-- (C3) in a strict 2-category, the whiskered form: `ε_{g ∘ f} = ε_g · (1_g ∘ ε_f ∘ 1_{g*})`
for `f : a ⟶ b` and `g : b ⟶ c`; the counit of the composite adjunction reduces to it. -/
theorem PlanarPivotal.counit_comp_of_strict {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (P.adj (f ≫ g)).counit =
      eqToHom (by rw [P.dual_comp]; simp only [Bicategory.Strict.assoc]) ≫
        P.dual g ◁ (P.adj f).counit ▷ g ≫
        eqToHom (by rw [Bicategory.Strict.id_comp]) ≫ (P.adj g).counit := by
  have h : (P.adj (f ≫ g)).counit =
      eqToHom (congrArg (· ≫ (f ≫ g)) (P.dual_comp f g)) ≫ ((P.adj f).comp (P.adj g)).counit := by
    rw [← P.counit_comp f g]; simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [h]
  simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit, bicategoricalComp,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv, id_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc,
    Category.id_comp, Category.comp_id]

/-- (C5) in a strict 2-category: for `α : f ⟶ g` the right mate
`(1_{f*} ∘ ε_g) · (1_{f*} ∘ α ∘ 1_{g*}) · (η_f ∘ 1_{g*})` equals the left mate
`(ε_{g*} ∘ 1_{f*}) · (1_{g*} ∘ α ∘ 1_{f*}) · (1_{g*} ∘ η_{f*})`, where `α` is carried along
`f** = f` and `g** = g`. -/
theorem PlanarPivotal.mate_eq_of_strict {a b : B} {f g : a ⟶ b} (α : f ⟶ g) :
    eqToHom (Bicategory.Strict.comp_id (P.dual g)).symm ≫ P.dual g ◁ (P.adj f).unit ≫
        P.dual g ◁ α ▷ P.dual f ≫
        eqToHom (Bicategory.Strict.assoc (P.dual g) g (P.dual f)).symm ≫
        (P.adj g).counit ▷ P.dual f ≫ eqToHom (Bicategory.Strict.id_comp (P.dual f)) =
      eqToHom (Bicategory.Strict.id_comp (P.dual g)).symm ≫
        (P.adj (P.dual f)).unit ▷ P.dual g ≫
        eqToHom (Bicategory.Strict.assoc (P.dual f) (P.dual (P.dual f)) (P.dual g)) ≫
        P.dual f ◁ (eqToHom (P.dual_dual f) ≫ α ≫ eqToHom (P.dual_dual g).symm) ▷ P.dual g ≫
        P.dual f ◁ (P.adj (P.dual g)).counit ≫ eqToHom (Bicategory.Strict.comp_id (P.dual f)) := by
  have h := P.mate_eq α
  rw [conjugateEquiv_apply', conjugateEquiv_symm_apply'] at h
  simpa only [Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv] using h

end StrictForm

section Traces

variable {B : Type u} [Bicategory.{w, v} B] (P : PlanarPivotal B)

theorem PlanarPivotal.adj_unit_congr {a b : B} {f g : a ⟶ b} (h : f = g) :
    (P.adj f).unit = (P.adj g).unit ≫ eqToHom (by rw [h]) := by
  subst h; simp only [eqToHom_refl, Category.comp_id]

theorem PlanarPivotal.adj_counit_congr {a b : B} {f g : a ⟶ b} (h : f = g) :
    (P.adj f).counit = eqToHom (by rw [h]) ≫ (P.adj g).counit := by
  subst h; simp only [eqToHom_refl, Category.id_comp]

theorem whiskerRight_congr {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (h : g = g') :
    η ▷ g = eqToHom (by rw [h]) ≫ η ▷ g' ≫ eqToHom (by rw [h]) := by
  subst h; simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

theorem whiskerLeft_congr {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : g ⟶ g') (h : f = f') :
    f ◁ η = eqToHom (by rw [h]) ≫ f' ◁ η ≫ eqToHom (by rw [h]) := by
  subst h; simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Characterisation: on the identity 1-cell of a strict 2-category the left planar trace is the
identity, `tr_L(α) = α` for `α : 𝟙 a ⟶ 𝟙 a`: `η_{𝟙}` and `ε_{𝟙*}` are the unitors (C2, C3). -/
theorem PlanarPivotal.leftTrace_id [Bicategory.Strict B] {a : B} (α : 𝟙 a ⟶ 𝟙 a) :
    P.leftTrace α = α := by
  have hu : (P.adj (𝟙 a)).unit =
      (Adjunction.id a).unit ≫ eqToHom (congrArg (𝟙 a ≫ ·) (P.dual_id a)).symm := by
    rw [← P.unit_id a]; simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hc : (P.adj (P.dual (𝟙 a))).counit =
      eqToHom (by simp only [P.dual_id]) ≫ (Adjunction.id a).counit := by
    rw [PlanarPivotal.adj_counit_congr P (P.dual_id a), ← P.counit_id a]
    simp only [eqToHom_trans_assoc]
  simp only [PlanarPivotal.leftTrace, hu, hc, whiskerRight_congr α (P.dual_id a),
    whiskerRight_id, Adjunction.id, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-- Characterisation: on the identity 1-cell of a strict 2-category the right planar trace is the
identity, `tr_R(α) = α` for `α : 𝟙 a ⟶ 𝟙 a`: `η_{𝟙*}` and `ε_{𝟙}` are the unitors (C2, C3). -/
theorem PlanarPivotal.rightTrace_id [Bicategory.Strict B] {a : B} (α : 𝟙 a ⟶ 𝟙 a) :
    P.rightTrace α = α := by
  have hu : (P.adj (P.dual (𝟙 a))).unit =
      (Adjunction.id a).unit ≫ eqToHom (by simp only [P.dual_id]) := by
    rw [PlanarPivotal.adj_unit_congr P (P.dual_id a), ← P.unit_id a]
    simp only [Category.assoc, eqToHom_trans]
  have hc : (P.adj (𝟙 a)).counit =
      eqToHom (congrArg (· ≫ 𝟙 a) (P.dual_id a)) ≫ (Adjunction.id a).counit := by
    rw [← P.counit_id a]; simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  simp only [PlanarPivotal.rightTrace, hu, hc, whiskerLeft_congr α (P.dual_id a),
    id_whiskerLeft, Adjunction.id, Bicategory.Strict.rightUnitor_eqToIso,
    Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

end Traces

section Cyclic

variable {B : Type u} [Bicategory.{w, v} B]

/-- Sliding a 2-cell round a cup: `(l₁ ◁ α*) · η₁ = (α ▷ r₂) · η₂` for the conjugate `α*` of
`α : l₂ ⟶ l₁` under adjunctions `l₁ ⊣ r₁` and `l₂ ⊣ r₂`. -/
theorem unit_comp_whiskerLeft_conjugateEquiv {c d : B} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) :
    adj₁.unit ≫ l₁ ◁ conjugateEquiv adj₁ adj₂ α = adj₂.unit ≫ α ▷ r₂ := by
  rw [conjugateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ (adj₁.unit ▷ 𝟙 c ≫ (l₁ ≫ r₁) ◁ (adj₂.unit ≫ α ▷ r₂)) ⊗≫
          l₁ ◁ adj₁.counit ▷ r₂ ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (adj₂.unit ≫ α ▷ r₂) ⊗≫ leftZigzag adj₁.unit adj₁.counit ▷ r₂ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [adj₁.left_triangle]; bicategory

/-- Sliding a 2-cell round a cap: `ε₂ · (α* ▷ l₂) = ε₁ · (r₁ ◁ α)` for the conjugate `α*` of
`α : l₂ ⟶ l₁` under adjunctions `l₁ ⊣ r₁` and `l₂ ⊣ r₂`. -/
theorem conjugateEquiv_whiskerRight_comp_counit {c d : B} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) :
    conjugateEquiv adj₁ adj₂ α ▷ l₂ ≫ adj₂.counit = r₁ ◁ α ≫ adj₁.counit := by
  rw [conjugateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ adj₂.unit ▷ l₂ ⊗≫
          ((r₁ ◁ α ≫ adj₁.counit) ▷ (r₂ ≫ l₂) ≫ 𝟙 d ◁ adj₂.counit) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ leftZigzag adj₂.unit adj₂.counit ⊗≫ (r₁ ◁ α ≫ adj₁.counit) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [adj₂.left_triangle]; bicategory

/-- Cyclicity of the left planar trace: `tr_L(β · α) = tr_L(α · β)` for `α : f ⟶ g` and
`β : g ⟶ f`. The 2-cell `α` is slid once round the loop, through the cup by its mate and back
through the cap by the mate of its mate, which C5 identifies with `α`. -/
theorem PlanarPivotal.leftTrace_comp_comm (P : PlanarPivotal B) {a b : B} {f g : a ⟶ b}
    (α : f ⟶ g) (β : g ⟶ f) : P.leftTrace (α ≫ β) = P.leftTrace (β ≫ α) := by
  have hU := unit_comp_whiskerLeft_conjugateEquiv (P.adj g) (P.adj f) α
  have hC := conjugateEquiv_whiskerRight_comp_counit (P.adj (P.dual f)) (P.adj (P.dual g))
    (conjugateEquiv (P.adj g) (P.adj f) α)
  rw [P.mate_eq α, Equiv.apply_symm_apply] at hC
  rw [← P.mate_eq α] at hC
  have ef : eqToHom (congrArg (· ≫ P.dual f) (P.dual_dual f).symm) =
      eqToHom (P.dual_dual f).symm ▷ P.dual f := (eqToHom_whiskerRight _ _).symm
  unfold PlanarPivotal.leftTrace
  rw [comp_whiskerRight, Category.assoc, ← reassoc_of% hU, whisker_exchange_assoc, ef,
    whisker_exchange_assoc, ← hC]
  simp only [comp_whiskerRight, Category.assoc, eqToHom_whiskerRight, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

/-- Cyclicity of the right planar trace: `tr_R(β · α) = tr_R(α · β)` for `α : f ⟶ g` and
`β : g ⟶ f`. -/
theorem PlanarPivotal.rightTrace_comp_comm (P : PlanarPivotal B) {a b : B} {f g : a ⟶ b}
    (α : f ⟶ g) (β : g ⟶ f) : P.rightTrace (α ≫ β) = P.rightTrace (β ≫ α) := by
  have hC := conjugateEquiv_whiskerRight_comp_counit (P.adj f) (P.adj g) β
  have hU := unit_comp_whiskerLeft_conjugateEquiv (P.adj (P.dual g)) (P.adj (P.dual f))
    (conjugateEquiv (P.adj f) (P.adj g) β)
  rw [P.mate_eq β, Equiv.apply_symm_apply] at hU
  rw [← P.mate_eq β] at hU
  have ef : eqToHom (congrArg (P.dual f ≫ ·) (P.dual_dual f)) =
      P.dual f ◁ eqToHom (P.dual_dual f) := (whiskerLeft_eqToHom _ _).symm
  unfold PlanarPivotal.rightTrace
  rw [whiskerLeft_comp, Category.assoc, ← hC, whisker_exchange_assoc, ef,
    whisker_exchange_assoc, ← reassoc_of% hU]
  simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_eqToHom, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

/-- Left against right: the left planar trace of `α : f ⟶ f` is the right planar trace of its
mate `α* : f* ⟶ f*`, the same loop read on the 1-cell `f*`. -/
theorem PlanarPivotal.leftTrace_eq_rightTrace_conjugateEquiv (P : PlanarPivotal B) {a b : B}
    {f : a ⟶ b} (α : f ⟶ f) :
    P.leftTrace α = P.rightTrace (conjugateEquiv (P.adj f) (P.adj f) α) := by
  have hC := conjugateEquiv_whiskerRight_comp_counit (P.adj (P.dual f)) (P.adj (P.dual f))
    (conjugateEquiv (P.adj f) (P.adj f) α)
  rw [P.mate_eq α, Equiv.apply_symm_apply] at hC
  rw [← P.mate_eq α] at hC
  unfold PlanarPivotal.leftTrace PlanarPivotal.rightTrace
  rw [← hC, PlanarPivotal.adj_unit_congr P (P.dual_dual f)]
  simp only [comp_whiskerRight, Category.assoc, eqToHom_whiskerRight, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

end Cyclic

section Triv

/-- The trivial bicategory: one object, one 1-cell, one 2-cell. -/
abbrev Triv := LocallyDiscrete (Discrete PUnit.{1})

instance : Subsingleton Triv := ⟨fun ⟨⟨⟨⟩⟩⟩ ⟨⟨⟨⟩⟩⟩ => rfl⟩

instance (x y : Triv) : Subsingleton (x ⟶ y) :=
  show Subsingleton (Discrete (x.as ⟶ y.as)) from inferInstance

/-- The unique 1-cell of `Triv`. -/
def triv1 (x y : Triv) : x ⟶ y := ⟨eqToHom (Subsingleton.elim _ _)⟩

/-- The unique invertible 2-cell of `Triv`. -/
def triv2 {x y : Triv} (f g : x ⟶ y) : f ≅ g := eqToIso (Subsingleton.elim f g)

/-- The unique pseudofunctor into `Triv`. -/
def toTriv (X : Type*) [Bicategory X] : X ⥤ᵖ Triv where
  obj _ := ⟨⟨PUnit.unit⟩⟩
  map _ := triv1 _ _
  map₂ _ := (triv2 _ _).hom
  mapId _ := triv2 _ _
  mapComp _ _ := triv2 _ _
  map₂_id := by intros; exact Subsingleton.elim _ _
  map₂_comp := by intros; exact Subsingleton.elim _ _
  map₂_whisker_left := by intros; exact Subsingleton.elim _ _
  map₂_whisker_right := by intros; exact Subsingleton.elim _ _
  map₂_associator := by intros; exact Subsingleton.elim _ _
  map₂_left_unitor := by intros; exact Subsingleton.elim _ _
  map₂_right_unitor := by intros; exact Subsingleton.elim _ _

/-- The unique strong transformation between pseudofunctors into `Triv`. -/
def transTriv {X : Type*} [Bicategory X] (F G : X ⥤ᵖ Triv) : F ⟶ G where
  app _ := triv1 _ _
  naturality _ := triv2 _ _
  naturality_naturality := by intros; exact Subsingleton.elim _ _
  naturality_id := by intros; exact Subsingleton.elim _ _
  naturality_comp := by intros; exact Subsingleton.elim _ _

/-- Any two pseudofunctors into `Triv` are adjoint-equivalent. -/
def equivTriv {X : Type*} [Bicategory X] (F G : X ⥤ᵖ Triv) : F ≌ G where
  hom := transTriv F G
  inv := transTriv G F
  unit := Pseudofunctor.StrongTrans.isoMk (fun _ => triv2 _ _)
    (by intros; exact Subsingleton.elim _ _)
  counit := Pseudofunctor.StrongTrans.isoMk (fun _ => triv2 _ _)
    (by intros; exact Subsingleton.elim _ _)
  left_triangle := by ext; exact Subsingleton.elim _ _

/-- The monoidal structure on `Triv`. -/
def trivM : MonoidalBicategory Triv where
  toTensorAssociator := ⟨toTriv _, equivTriv _ _⟩
  pentagonator := ⟨fun _ _ _ _ => triv2 _ _, by intros; exact Subsingleton.elim _ _⟩
  associahedron := by intros _ _ _ _ _; exact Subsingleton.elim _ _
  tensorUnit := ⟨⟨⟨PUnit.unit⟩⟩, equivTriv _ _, equivTriv _ _⟩
  twoUnitors := ⟨fun _ _ => triv2 _ _, by intros; exact Subsingleton.elim _ _,
    fun _ _ => triv2 _ _, by intros; exact Subsingleton.elim _ _,
    fun _ _ => triv2 _ _, by intros; exact Subsingleton.elim _ _⟩
  unitPrism₂ := by intros _ _ _; exact Subsingleton.elim _ _
  unitPrism₃ := by intros _ _ _; exact Subsingleton.elim _ _

/-- The monoidal planar pivotal structure on `Triv`. -/
def trivMPP : MonoidalPlanarPivotal Triv trivM where
  dual _ := triv1 _ _
  adj _ := ⟨(triv2 _ _).hom, (triv2 _ _).hom, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  dual_id _ := Subsingleton.elim _ _
  dual_comp _ _ := Subsingleton.elim _ _
  unit_id _ := Subsingleton.elim _ _
  counit_id _ := Subsingleton.elim _ _
  unit_comp _ _ := Subsingleton.elim _ _
  counit_comp _ _ := Subsingleton.elim _ _
  dual_dual _ := Subsingleton.elim _ _
  mate_eq _ := Subsingleton.elim _ _
  dual_tensorLeft := by intros; exact Subsingleton.elim _ _
  dual_tensorRight := by intros; exact Subsingleton.elim _ _
  unit_tensorLeft := by intros; exact Subsingleton.elim _ _
  counit_tensorLeft := by intros; exact Subsingleton.elim _ _
  unit_tensorRight := by intros; exact Subsingleton.elim _ _
  counit_tensorRight := by intros; exact Subsingleton.elim _ _

/-- Degenerate case: the trivial monoidal 2-category is monoidal planar pivotal. -/
theorem nonempty_monoidalPlanarPivotal_triv : Nonempty (MonoidalPlanarPivotal Triv trivM) :=
  ⟨trivMPP⟩

/-- The trivial monoidal 2-category is a Gray monoid. -/
theorem isGrayMonoid_trivM :
    IsGrayMonoid trivM.toTensorAssociator trivM.pentagonator trivM.twoUnitors where
  tensorObj_assoc _ _ _ := Subsingleton.elim _ _
  tensorObj_unit_left _ := Subsingleton.elim _ _
  tensorObj_unit_right _ := Subsingleton.elim _ _
  assocApp _ _ _ := Subsingleton.elim _ _
  assocInvApp _ _ _ := Subsingleton.elim _ _
  assocNat _ _ _ := ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩
  assocInvNat _ _ _ := ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩
  assocUnit _ _ _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  assocCounit _ _ _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  lApp _ := Subsingleton.elim _ _
  rApp _ := Subsingleton.elim _ _
  lInvApp _ := Subsingleton.elim _ _
  rInvApp _ := Subsingleton.elim _ _
  lNat _ := ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩
  rNat _ := ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩
  lUnit _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  lCounit _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rUnit _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rCounit _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  pentagonator _ _ _ _ := ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩
  leftApp _ _ := ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩
  middleApp _ _ := ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩
  rightApp _ _ := ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩
  isCubical := ⟨fun _ => ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩,
    fun _ _ _ => ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩,
    fun _ _ _ => ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩⟩

/-- Degenerate case: the trivial monoidal 2-category (a Gray monoid) is pivotal, with `⟨∗, ∗⟩` as
dual pair. -/
theorem nonempty_monoidalPivotal_triv : Nonempty (MonoidalPivotal Triv trivM isGrayMonoid_trivM) :=
  ⟨{ trivMPP with
    pair _ := ⟨⟨⟨PUnit.unit⟩⟩, ⟨⟨PUnit.unit⟩⟩, triv1 _ _, triv1 _ _, triv2 _ _, triv2 _ _⟩
    pair_left _ := rfl
    isCoherent _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    pair_right_unit := rfl
    pair_right_tensor _ _ := rfl
    pair_right_right _ := rfl
    dual_ev _ := Subsingleton.elim _ _
    coev_unit := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    ev_unit := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    cuspLeft_unit := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    cuspRight_unit := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    coev_tensor _ _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    ev_tensor _ _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    cuspLeft_tensor _ _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    cuspRight_tensor _ _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    dual_cuspRight _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    surfaceRibbon _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩ }⟩

end Triv

section Abstract

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B}

/-- Characterisation: `(A ⊗ f ≫ A ⊗ g)* = A ⊗ g* ≫ A ⊗ f*` (C2 with condition (1)). -/
theorem MonoidalPlanarPivotal.dual_tensorLeft_comp (P : MonoidalPlanarPivotal B M) (A : B)
    {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.dual (M.tensorHom (𝟙 A) f ≫ M.tensorHom (𝟙 A) g) =
      M.tensorHom (𝟙 A) (P.dual g) ≫ M.tensorHom (𝟙 A) (P.dual f) := by
  rw [P.dual_comp, P.dual_tensorLeft, P.dual_tensorLeft]

theorem comp_eqToHom_cancel {C : Type*} [Category C] {X X₁ X₂ Y Z Z' : C} (u : X ⟶ Y)
    (a : X ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ Z) (e₁ : Y = Z') (e₂ : Z = Z')
    (h : u ≫ eqToHom e₁ = a ≫ b ≫ c ≫ eqToHom e₂) : u ≫ eqToHom (e₁.trans e₂.symm) = a ≫ b ≫ c := by
  subst e₂; simpa using h

/-- Characterisation (condition (2)): tensoring by `A` carries the unit of the identity adjunction
to the unit of `A ⊗ 1_X ⊣ (A ⊗ 1_X)*`: along `eqToHom`, `η_{A ⊗ 1_X}` is the image of `ρ⁻¹` under
`A ⊗ -` (`unit_tensorLeft` with `unit_id`). -/
theorem MonoidalPlanarPivotal.unit_tensorLeft_id (P : MonoidalPlanarPivotal B M) (A X : B) :
    ∃ h, (P.adj (M.tensorHom (𝟙 A) (𝟙 X))).unit ≫ eqToHom h =
      (((Prod.sectR A B).toPseudofunctor.comp M.tensor).mapId X).inv ≫
        ((Prod.sectR A B).toPseudofunctor.comp M.tensor).map₂ (ρ_ (𝟙 X)).inv ≫
        (((Prod.sectR A B).toPseudofunctor.comp M.tensor).mapComp (𝟙 X) (𝟙 X)).hom := by
  set F := (Prod.sectR A B).toPseudofunctor.comp M.tensor
  have hu : (P.adj (𝟙 X)).unit =
      (ρ_ (𝟙 X)).inv ≫ eqToHom (congrArg (𝟙 X ≫ ·) (P.dual_id X)).symm := by
    rw [← show (Adjunction.id X).unit = (ρ_ (𝟙 X)).inv from rfl, ← P.unit_id X]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hc : ∀ {g g' : X ⟶ X} (h : g = g'), (F.mapComp (𝟙 X) g).hom =
      eqToHom (by rw [h]) ≫ (F.mapComp (𝟙 X) g').hom ≫ eqToHom (by rw [h]) := by
    intro g g' h; subst h; simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  have h1 := P.unit_tensorLeft A (𝟙 X)
  change _ = (F.mapId X).inv ≫ F.map₂ (P.adj (𝟙 X)).unit ≫ (F.mapComp (𝟙 X) (P.dual (𝟙 X))).hom
    at h1
  rw [hu, hc (P.dual_id X), F.map₂_comp, PrelaxFunctor.map₂_eqToHom] at h1
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h1
  exact ⟨_, comp_eqToHom_cancel _ _ _ _ _ _ h1⟩

/-- Characterisation (C2): `((A ⊗ A') ⊗ A'')# = A''# ⊗ (A'# ⊗ A#)`, the duals of an iterated tensor
in reversed order. -/
theorem MonoidalPivotal.pair_right_tensor_tensor [Bicategory.Strict B]
    {hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors}
    (P : MonoidalPivotal B M hG) (A A' A'' : B) :
    (P.pair (M.tensorObj (M.tensorObj A A') A'')).right =
      M.tensorObj (P.pair A'').right (M.tensorObj (P.pair A').right (P.pair A).right) := by
  rw [P.pair_right_tensor, P.pair_right_tensor]

theorem PlanarPivotal.dual_eqToHom (P : PlanarPivotal B) {x y : B} (h : x = y) :
    P.dual (eqToHom h) = eqToHom h.symm := by
  subst h; exact P.dual_id x

/-- Characterisation: `(i_{A#})* = e_A` along `eqToHom`, from C5 (`(e_A)* = i_{A#}`), C2 of the
planar structure (`(f ≫ g)* = g* ≫ f*`, duals of identities) and `f** = f`. -/
theorem MonoidalPivotal.dual_coev_right [Bicategory.Strict B]
    {hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors}
    (P : MonoidalPivotal B M hG)
    (A : B) : ∃ h, P.dual (P.pair (P.pair A).right).coev = eqToHom h ≫ (P.pair A).ev := by
  have hc : (P.pair (P.pair A).right).coev = P.dual (P.pair A).ev ≫ eqToHom (congrArg₂ M.tensorObj
      ((P.pair_right_right A).trans (P.pair_left A).symm) (P.pair_left _)).symm := by
    rw [P.dual_ev A]; simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hc, P.dual_comp, PlanarPivotal.dual_eqToHom P.toPlanarPivotal, P.dual_dual]
  exact ⟨_, rfl⟩

variable (P Q : M.DualPair)

/-- Characterisation: the right mate of an identity is isomorphic to the identity,
`(1_A)# ≅ 1_{A#}`, through the cusp `β` (`D_A⁻¹`). -/
theorem DualPair.rightMate_id_iso : Nonempty (P.rightMate P (𝟙 P.left) ≅ 𝟙 P.right) :=
  ⟨whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso
    (M.tensorHomIso (Iso.refl _) (M.tensorIdIso _ _) ≪≫ M.tensorIdIso _ _) _ ≪≫ λ_ _))) ≪≫
    P.cuspRight⟩

/-- Characterisation: the left mate of an identity is isomorphic to the identity,
`#(1) ≅ 1`, through the cusp `α` (`C`). -/
theorem DualPair.leftMate_id_iso : Nonempty (P.leftMate P (𝟙 P.right) ≅ 𝟙 P.left) :=
  ⟨whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso
    (M.tensorHomIso (Iso.refl _) (M.tensorIdIso _ _) ≪≫ M.tensorIdIso _ _) _ ≪≫ λ_ _)) ≪≫
    P.cuspLeft⟩

/-- Characterisation: the 2-cell right mate preserves identities, `(1_f)# = 1_{f#}`. -/
theorem DualPair.rightMate₂_id (f : P.left ⟶ Q.left) : P.rightMate₂ Q (𝟙 f) = 𝟙 _ := by
  have h₁ : M.tensor.map₂ (𝟙 f ×ₘ 𝟙 (𝟙 Q.right) : (f ×ₘ 𝟙 Q.right) ⟶ (f ×ₘ 𝟙 Q.right)) = 𝟙 _ :=
    M.tensor.map₂_id (f ×ₘ 𝟙 Q.right)
  have h₂ : M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ 𝟙 (M.tensorHom f (𝟙 Q.right)) :
      (𝟙 P.right ×ₘ M.tensorHom f (𝟙 Q.right)) ⟶ (𝟙 P.right ×ₘ M.tensorHom f (𝟙 Q.right))) =
        𝟙 _ := M.tensor.map₂_id (𝟙 P.right ×ₘ M.tensorHom f (𝟙 Q.right))
  unfold MonoidalBicategory.DualPair.rightMate₂ MonoidalBicategory.DualPair.rightMate
  erw [h₁, h₂]
  simp only [id_whiskerRight, whiskerLeft_id]

/-- Characterisation: the 2-cell left mate preserves identities, `#(1_f) = 1_{#f}`. -/
theorem DualPair.leftMate₂_id (f : P.right ⟶ Q.right) : P.leftMate₂ Q (𝟙 f) = 𝟙 _ := by
  have h₁ : M.tensor.map₂ (𝟙 f ×ₘ 𝟙 (𝟙 P.left) : (f ×ₘ 𝟙 P.left) ⟶ (f ×ₘ 𝟙 P.left)) = 𝟙 _ :=
    M.tensor.map₂_id (f ×ₘ 𝟙 P.left)
  have h₂ : M.tensor.map₂ (𝟙 (𝟙 Q.left) ×ₘ 𝟙 (M.tensorHom f (𝟙 P.left)) :
      (𝟙 Q.left ×ₘ M.tensorHom f (𝟙 P.left)) ⟶ (𝟙 Q.left ×ₘ M.tensorHom f (𝟙 P.left))) =
        𝟙 _ := M.tensor.map₂_id (𝟙 Q.left ×ₘ M.tensorHom f (𝟙 P.left))
  unfold MonoidalBicategory.DualPair.leftMate₂ MonoidalBicategory.DualPair.leftMate
  erw [h₁, h₂]
  simp only [id_whiskerRight, whiskerLeft_id]

/-- Characterisation: the 2-cell right mate preserves vertical composites, `(α ≫ β)# = α# ≫ β#`:
with `rightMate₂_id`, the right mate is a functor between the categories of 1-cells. -/
theorem DualPair.rightMate₂_comp {f g h : P.left ⟶ Q.left} (α : f ⟶ g) (β : g ⟶ h) :
    P.rightMate₂ Q (α ≫ β) = P.rightMate₂ Q α ≫ P.rightMate₂ Q β := by
  have h₁ : M.tensor.map₂ ((α ≫ β) ×ₘ 𝟙 (𝟙 Q.right) : (f ×ₘ 𝟙 Q.right) ⟶ (h ×ₘ 𝟙 Q.right)) =
      M.tensor.map₂ (α ×ₘ 𝟙 (𝟙 Q.right) : (f ×ₘ 𝟙 Q.right) ⟶ (g ×ₘ 𝟙 Q.right)) ≫
        M.tensor.map₂ (β ×ₘ 𝟙 (𝟙 Q.right) : (g ×ₘ 𝟙 Q.right) ⟶ (h ×ₘ 𝟙 Q.right)) := by
    rw [← M.tensor.map₂_comp]
    exact congrArg M.tensor.map₂ (Prod.ext rfl (Category.id_comp _).symm)
  have h₂ {u v w : M.tensorObj P.left Q.right ⟶ M.tensorObj Q.left Q.right} (x : u ⟶ v)
      (y : v ⟶ w) :
      M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ (x ≫ y) : (𝟙 P.right ×ₘ u) ⟶ (𝟙 P.right ×ₘ w)) =
        M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ x : (𝟙 P.right ×ₘ u) ⟶ (𝟙 P.right ×ₘ v)) ≫
          M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ y : (𝟙 P.right ×ₘ v) ⟶ (𝟙 P.right ×ₘ w)) := by
    rw [← M.tensor.map₂_comp]
    exact congrArg M.tensor.map₂ (Prod.ext (Category.id_comp _).symm rfl)
  unfold MonoidalBicategory.DualPair.rightMate₂ MonoidalBicategory.DualPair.rightMate
  erw [h₁, h₂]
  simp only [comp_whiskerRight, whiskerLeft_comp]

end Abstract

section HomotopyMates

/-- In a monoidal category the right adjoint mate undoes the left one. -/
theorem rightAdjointMate_leftAdjointMate {C : Type*} [Category C] [MonoidalCategory C] {X Y : C}
    [HasLeftDual X] [HasLeftDual Y] (f : X ⟶ Y) : (ᘁf)ᘁ = f := by
  rw [← cancel_mono (MonoidalCategoryStruct.leftUnitor Y).inv]
  have h := congrArg (tensorRightHomEquiv X (ᘁY) Y _)
    ((rightAdjointMate_comp_evaluation (ᘁf)).trans (leftAdjointMate_comp_evaluation f))
  exact (tensorRightHomEquiv_whiskerRight_comp_evaluation (X := ᘁY) ((ᘁf)ᘁ)).symm.trans
    (h.trans (tensorRightHomEquiv_whiskerRight_comp_evaluation (X := ᘁY) f))

/-- In a monoidal category the left adjoint mate undoes the right one. -/
theorem leftAdjointMate_rightAdjointMate {C : Type*} [Category C] [MonoidalCategory C] {X Y : C}
    [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y) : (ᘁ(fᘁ)) = f := by
  rw [← cancel_mono (MonoidalCategoryStruct.rightUnitor Y).inv]
  have h := congrArg (tensorLeftHomEquiv X Y (Yᘁ) _)
    ((leftAdjointMate_comp_evaluation (fᘁ)).trans (rightAdjointMate_comp_evaluation f))
  exact (tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := Yᘁ) (ᘁ(fᘁ))).symm.trans
    (h.trans (tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := Yᘁ) f))

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B} (P Q R : M.DualPair)

/-- Link to Mathlib: on isomorphism classes of 1-cells, which form a monoidal category, the left
mate is Mathlib's right adjoint mate for the exact pairings given by the two dual pairs. -/
theorem DualPair.homMk_leftMate (f : P.right ⟶ Q.right) :
    letI := Ho.monoidalCategory M
    letI hP : HasRightDual (⟨P.right⟩ : Ho B) := { rightDual := _, exact := Ho.exactPairing P }
    letI hQ : HasRightDual (⟨Q.right⟩ : Ho B) := { rightDual := _, exact := Ho.exactPairing Q }
    Ho.homMk (P.leftMate Q f) = @rightAdjointMate _ _ _ _ _ hP hQ (Ho.homMk f) :=
  rfl

/-- Link to Mathlib: on isomorphism classes of 1-cells, which form a monoidal category, the right
mate is Mathlib's left adjoint mate for the exact pairings given by the two dual pairs. -/
theorem DualPair.homMk_rightMate (f : P.left ⟶ Q.left) :
    letI := Ho.monoidalCategory M
    letI hP : HasLeftDual (⟨P.left⟩ : Ho B) := { leftDual := _, exact := Ho.exactPairing P }
    letI hQ : HasLeftDual (⟨Q.left⟩ : Ho B) := { leftDual := _, exact := Ho.exactPairing Q }
    Ho.homMk (P.rightMate Q f) = @leftAdjointMate _ _ _ _ _ hP hQ (Ho.homMk f) := by
  let _ := Ho.monoidalCategory M
  let _ := Ho.exactPairing P
  let _ := Ho.exactPairing Q
  unfold leftAdjointMate
  rw [MonoidalCategory.associator_naturality_middle_assoc]
  rfl

/-- The left mate reverses composition, `#(f ≫ g) ≅ #g ≫ #f`, in every monoidal bicategory and for
any three dual pairs. -/
theorem DualPair.leftMate_comp_iso (f : P.right ⟶ Q.right) (g : Q.right ⟶ R.right) :
    Nonempty (P.leftMate R (f ≫ g) ≅ Q.leftMate R g ≫ P.leftMate Q f) := by
  let _ := Ho.monoidalCategory M
  let hP : HasRightDual (⟨P.right⟩ : Ho B) := { rightDual := _, exact := Ho.exactPairing P }
  let hQ : HasRightDual (⟨Q.right⟩ : Ho B) := { rightDual := _, exact := Ho.exactPairing Q }
  let hR : HasRightDual (⟨R.right⟩ : Ho B) := { rightDual := _, exact := Ho.exactPairing R }
  exact Ho.nonempty_iso_of_homMk_eq
    (@comp_rightAdjointMate _ _ _ _ _ _ hP hQ hR (Ho.homMk f) (Ho.homMk g))

/-- The right mate reverses composition, `(f ≫ g)# ≅ g# ≫ f#`, in every monoidal bicategory and for
any three dual pairs. -/
theorem DualPair.rightMate_comp_iso (f : P.left ⟶ Q.left) (g : Q.left ⟶ R.left) :
    Nonempty (P.rightMate R (f ≫ g) ≅ Q.rightMate R g ≫ P.rightMate Q f) := by
  let _ := Ho.monoidalCategory M
  let hP : HasLeftDual (⟨P.left⟩ : Ho B) := { leftDual := _, exact := Ho.exactPairing P }
  let hQ : HasLeftDual (⟨Q.left⟩ : Ho B) := { leftDual := _, exact := Ho.exactPairing Q }
  let hR : HasLeftDual (⟨R.left⟩ : Ho B) := { leftDual := _, exact := Ho.exactPairing R }
  refine Ho.nonempty_iso_of_homMk_eq ?_
  rw [Ho.homMk_comp, DualPair.homMk_rightMate, DualPair.homMk_rightMate, DualPair.homMk_rightMate]
  exact @comp_leftAdjointMate _ _ _ _ _ _ hP hQ hR (Ho.homMk f) (Ho.homMk g)

/-- The left mate undoes the right mate up to isomorphism, `#(f#) ≅ f`. -/
theorem DualPair.leftMate_rightMate_iso (f : P.left ⟶ Q.left) :
    Nonempty (Q.leftMate P (P.rightMate Q f) ≅ f) := by
  let _ := Ho.monoidalCategory M
  let hP : HasLeftDual (⟨P.left⟩ : Ho B) := { leftDual := _, exact := Ho.exactPairing P }
  let hQ : HasLeftDual (⟨Q.left⟩ : Ho B) := { leftDual := _, exact := Ho.exactPairing Q }
  refine Ho.nonempty_iso_of_homMk_eq ?_
  rw [DualPair.homMk_leftMate, DualPair.homMk_rightMate]
  exact rightAdjointMate_leftAdjointMate (Ho.homMk f)

/-- The right mate undoes the left mate up to isomorphism, `(#f)# ≅ f`. -/
theorem DualPair.rightMate_leftMate_iso (f : P.right ⟶ Q.right) :
    Nonempty (Q.rightMate P (P.leftMate Q f) ≅ f) := by
  let _ := Ho.monoidalCategory M
  let hP : HasRightDual (⟨P.right⟩ : Ho B) := { rightDual := _, exact := Ho.exactPairing P }
  let hQ : HasRightDual (⟨Q.right⟩ : Ho B) := { rightDual := _, exact := Ho.exactPairing Q }
  refine Ho.nonempty_iso_of_homMk_eq ?_
  rw [DualPair.homMk_rightMate, DualPair.homMk_leftMate]
  exact leftAdjointMate_rightAdjointMate (Ho.homMk f)

end HomotopyMates

section GrayForm

/-- A composite of identity isomorphisms is an identity isomorphism. -/
theorem exists_eqToIso_trans {C : Type*} [Category C] {x y z : C} {i : x ≅ y} {j : y ≅ z}
    (hi : ∃ e, i = eqToIso e) (hj : ∃ e, j = eqToIso e) : ∃ e, i ≪≫ j = eqToIso e := by
  obtain ⟨e, rfl⟩ := hi
  obtain ⟨e', rfl⟩ := hj
  exact ⟨e.trans e', eqToIso_trans _ _⟩

/-- A pseudofunctor carries identity 2-isomorphisms to identity 2-isomorphisms. -/
theorem exists_eqToIso_map₂Iso {B C : Type*} [Bicategory B] [Bicategory C] (G : B ⥤ᵖ C)
    {a b : B} {f g : a ⟶ b} {i : f ≅ g} (hi : ∃ e, i = eqToIso e) :
    ∃ e, G.map₂Iso i = eqToIso e := by
  obtain ⟨e, rfl⟩ := hi
  subst e
  exact ⟨rfl, by ext; simp; rfl⟩

/-- A pair of identity isomorphisms is an identity isomorphism of the product category. -/
theorem exists_eqToIso_prod {C D : Type*} [Category C] [Category D] {x x' : C} {y y' : D}
    {i : x ≅ x'} {j : y ≅ y'} (hi : ∃ e, i = eqToIso e) (hj : ∃ e, j = eqToIso e) :
    ∃ e, Iso.prod i j = eqToIso e := by
  obtain ⟨e, rfl⟩ := hi
  obtain ⟨e', rfl⟩ := hj
  subst e e'
  exact ⟨rfl, rfl⟩

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : MonoidalBicategory B}

/-- In a Gray monoid the pseudofunctor `A ⊗ -` is strict: its unit and composition cells are
identities. -/
theorem exists_eqToIso_sectR (hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors)
    (A : B) :
    (∀ X : B, ∃ e, ((Prod.sectR A B).toPseudofunctor.comp M.tensor).mapId X = eqToIso e) ∧
      ∀ {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z),
        ∃ e, ((Prod.sectR A B).toPseudofunctor.comp M.tensor).mapComp f g = eqToIso e := by
  obtain ⟨h1, h2, -⟩ := hG.isCubical
  refine ⟨fun X => ?_, fun {X Y Z} f g => ?_⟩
  · exact exists_eqToIso_trans
      (exists_eqToIso_map₂Iso M.tensor ⟨_, (Prod.sectR A B).mapId_eq_eqToIso X⟩) (h1 (A, X))
  · have h5 : ∃ e, (ρ_ (𝟙 A)).symm = eqToIso e :=
      ⟨(Bicategory.Strict.comp_id (𝟙 A)).symm, by rw [Bicategory.Strict.rightUnitor_eqToIso]; rfl⟩
    have h6 : ∃ e, Iso.refl (f ≫ g) = eqToIso e := ⟨rfl, rfl⟩
    have h4 : ∃ e, (Prod.sectR A B).toPseudofunctor.mapComp f g = eqToIso e :=
      exists_eqToIso_prod h5 h6
    exact exists_eqToIso_trans (exists_eqToIso_map₂Iso M.tensor h4) (h2 (𝟙 A) f g)

/-- In a Gray monoid the pseudofunctor `- ⊗ A` is strict: its unit and composition cells are
identities. -/
theorem exists_eqToIso_sectL (hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors)
    (A : B) :
    (∀ X : B, ∃ e, ((Prod.sectL B A).toPseudofunctor.comp M.tensor).mapId X = eqToIso e) ∧
      ∀ {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z),
        ∃ e, ((Prod.sectL B A).toPseudofunctor.comp M.tensor).mapComp f g = eqToIso e := by
  obtain ⟨h1, -, h2⟩ := hG.isCubical
  refine ⟨fun X => ?_, fun {X Y Z} f g => ?_⟩
  · exact exists_eqToIso_trans
      (exists_eqToIso_map₂Iso M.tensor ⟨_, (Prod.sectL B A).mapId_eq_eqToIso X⟩) (h1 (X, A))
  · have h5 : ∃ e, (λ_ (𝟙 A)).symm = eqToIso e :=
      ⟨(Bicategory.Strict.id_comp (𝟙 A)).symm, by rw [Bicategory.Strict.leftUnitor_eqToIso]; rfl⟩
    have h6 : ∃ e, Iso.refl (f ≫ g) = eqToIso e := ⟨rfl, rfl⟩
    have h4 : ∃ e, (Prod.sectL B A).toPseudofunctor.mapComp f g = eqToIso e :=
      exists_eqToIso_prod h6 h5
    exact exists_eqToIso_trans (exists_eqToIso_map₂Iso M.tensor h4) (h2 f g (𝟙 A))

/-- Moving an identity across an equation of morphisms, on the right. -/
theorem exists_eq_eqToHom_comp_of_comp_eqToHom {C : Type*} [Category C] {X X₁ X₂ Y Z : C}
    {u : X ⟶ Y} {b : X₁ ⟶ X₂} {e₁ : X = X₁} {e₂ : X₂ = Z} {p : Y = Z}
    (h : u ≫ eqToHom p = eqToHom e₁ ≫ b ≫ eqToHom e₂) :
    ∃ (h : X = X₁) (h' : X₂ = Y), u = eqToHom h ≫ b ≫ eqToHom h' := by
  subst p e₁ e₂
  exact ⟨rfl, rfl, by simpa using h⟩

/-- Moving an identity across an equation of morphisms, on the left. -/
theorem exists_eq_eqToHom_comp_of_eqToHom_comp {C : Type*} [Category C] {X X₁ X₂ Y Z : C}
    {u : X ⟶ Y} {b : X₁ ⟶ X₂} {e₁ : Z = X₁} {e₂ : X₂ = Y} {p : Z = X}
    (h : eqToHom p ≫ u = eqToHom e₁ ≫ b ≫ eqToHom e₂) :
    ∃ (h : X = X₁) (h' : X₂ = Y), u = eqToHom h ≫ b ≫ eqToHom h' := by
  subst p e₁ e₂
  exact ⟨rfl, rfl, by simpa using h⟩

/-- Condition (2) in the source's form: in a Gray monoid `η_{A ⊗ f} = A ⊗ η_f`, along the
identities `1_{A ⊗ X} = A ⊗ 1_X` and `A ⊗ (f ≫ f*) = (A ⊗ f) ≫ (A ⊗ f)*`. -/
theorem MonoidalPlanarPivotal.unit_tensorLeft_of_isGrayMonoid
    (hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors)
    (P : MonoidalPlanarPivotal B M) (A : B) {X Y : B} (f : X ⟶ Y) :
    ∃ h h', (P.adj (M.tensorHom (𝟙 A) f)).unit =
      eqToHom h ≫ M.tensor.map₂ (𝟙 (𝟙 A) ×ₘ (P.adj f).unit) ≫ eqToHom h' := by
  obtain ⟨hid, hcomp⟩ := exists_eqToIso_sectR hG A
  obtain ⟨e1, he1⟩ := hid X
  obtain ⟨e2, he2⟩ := hcomp f (P.dual f)
  have h1 := P.unit_tensorLeft A f
  change _ = (((Prod.sectR A B).toPseudofunctor.comp M.tensor).mapId X).inv ≫
    ((Prod.sectR A B).toPseudofunctor.comp M.tensor).map₂ (P.adj f).unit ≫
    (((Prod.sectR A B).toPseudofunctor.comp M.tensor).mapComp f (P.dual f)).hom at h1
  rw [he1, he2, eqToIso.inv, eqToIso.hom] at h1
  exact exists_eq_eqToHom_comp_of_comp_eqToHom h1

/-- Condition (2) in the source's form: in a Gray monoid `ε_{A ⊗ f} = A ⊗ ε_f`, along the
identities `(A ⊗ f)* ≫ (A ⊗ f) = A ⊗ (f* ≫ f)` and `A ⊗ 1_Y = 1_{A ⊗ Y}`. -/
theorem MonoidalPlanarPivotal.counit_tensorLeft_of_isGrayMonoid
    (hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors)
    (P : MonoidalPlanarPivotal B M) (A : B) {X Y : B} (f : X ⟶ Y) :
    ∃ h h', (P.adj (M.tensorHom (𝟙 A) f)).counit =
      eqToHom h ≫ M.tensor.map₂ (𝟙 (𝟙 A) ×ₘ (P.adj f).counit) ≫ eqToHom h' := by
  obtain ⟨hid, hcomp⟩ := exists_eqToIso_sectR hG A
  obtain ⟨e1, he1⟩ := hid Y
  obtain ⟨e2, he2⟩ := hcomp (P.dual f) f
  have h1 := P.counit_tensorLeft A f
  change _ = (((Prod.sectR A B).toPseudofunctor.comp M.tensor).mapComp (P.dual f) f).inv ≫
    ((Prod.sectR A B).toPseudofunctor.comp M.tensor).map₂ (P.adj f).counit ≫
    (((Prod.sectR A B).toPseudofunctor.comp M.tensor).mapId Y).hom at h1
  rw [he1, he2, eqToIso.inv, eqToIso.hom] at h1
  exact exists_eq_eqToHom_comp_of_eqToHom_comp h1

/-- Condition (2) in the source's form: in a Gray monoid `η_{f ⊗ A} = η_f ⊗ A`. -/
theorem MonoidalPlanarPivotal.unit_tensorRight_of_isGrayMonoid
    (hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors)
    (P : MonoidalPlanarPivotal B M) (A : B) {X Y : B} (f : X ⟶ Y) :
    ∃ h h', (P.adj (M.tensorHom f (𝟙 A))).unit =
      eqToHom h ≫ M.tensor.map₂ ((P.adj f).unit ×ₘ 𝟙 (𝟙 A)) ≫ eqToHom h' := by
  obtain ⟨hid, hcomp⟩ := exists_eqToIso_sectL hG A
  obtain ⟨e1, he1⟩ := hid X
  obtain ⟨e2, he2⟩ := hcomp f (P.dual f)
  have h1 := P.unit_tensorRight A f
  change _ = (((Prod.sectL B A).toPseudofunctor.comp M.tensor).mapId X).inv ≫
    ((Prod.sectL B A).toPseudofunctor.comp M.tensor).map₂ (P.adj f).unit ≫
    (((Prod.sectL B A).toPseudofunctor.comp M.tensor).mapComp f (P.dual f)).hom at h1
  rw [he1, he2, eqToIso.inv, eqToIso.hom] at h1
  exact exists_eq_eqToHom_comp_of_comp_eqToHom h1

/-- Condition (2) in the source's form: in a Gray monoid `ε_{f ⊗ A} = ε_f ⊗ A`. -/
theorem MonoidalPlanarPivotal.counit_tensorRight_of_isGrayMonoid
    (hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors)
    (P : MonoidalPlanarPivotal B M) (A : B) {X Y : B} (f : X ⟶ Y) :
    ∃ h h', (P.adj (M.tensorHom f (𝟙 A))).counit =
      eqToHom h ≫ M.tensor.map₂ ((P.adj f).counit ×ₘ 𝟙 (𝟙 A)) ≫ eqToHom h' := by
  obtain ⟨hid, hcomp⟩ := exists_eqToIso_sectL hG A
  obtain ⟨e1, he1⟩ := hid Y
  obtain ⟨e2, he2⟩ := hcomp (P.dual f) f
  have h1 := P.counit_tensorRight A f
  change _ = (((Prod.sectL B A).toPseudofunctor.comp M.tensor).mapComp (P.dual f) f).inv ≫
    ((Prod.sectL B A).toPseudofunctor.comp M.tensor).map₂ (P.adj f).counit ≫
    (((Prod.sectL B A).toPseudofunctor.comp M.tensor).mapId Y).hom at h1
  rw [he1, he2, eqToIso.inv, eqToIso.hom] at h1
  exact exists_eq_eqToHom_comp_of_eqToHom_comp h1

end GrayForm

section TwoZ4

/-- The two objects. -/
inductive TwoObj : Type where
  /-- The first object. -/
  | zero : TwoObj
  /-- The second object. -/
  | one : TwoObj

/-- `TwoObj` really has two objects. -/
theorem twoObj_zero_ne_one : TwoObj.zero ≠ TwoObj.one := nofun

/-- The two-object `Vec_{ℤ/4}`: every hom-category is `Cell1` with 2-cells `Cell2`, all
constraints `1`. -/
instance : Bicategory TwoObj where
  Hom _ _ := Cell1
  id _ := (0 : Cell1)
  comp f g := (f + g : Cell1)
  whiskerLeft f _ _ η := whiskerL f η
  whiskerRight η h := whiskerR η h
  associator f g h := oneIso (add_assoc f g h)
  leftUnitor f := oneIso (zero_add f)
  rightUnitor f := oneIso (add_zero f)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  comp_whiskerLeft _ _ _ _ η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  whiskerRight_comp η _ _ := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  whisker_assoc _ _ _ η _ := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  whisker_exchange η θ := Cell2.ext (mul_comm (Cell2.val θ) (Cell2.val η))
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance (p q : TwoObj) : AddCommGroup (p ⟶ q) := inferInstanceAs (AddCommGroup Cell1)

variable {p q r s : TwoObj} {f g h : p ⟶ q}

theorem val_comp₂ (x : f ⟶ g) (y : g ⟶ h) : Cell2.val (x ≫ y) = x.val * y.val := rfl
theorem val_id₂ (f : p ⟶ q) : Cell2.val (𝟙 f) = 1 := rfl
theorem val_whiskerLeft₂ (f : r ⟶ p) (x : g ⟶ h) : Cell2.val (f ◁ x) = x.val := rfl
theorem val_whiskerRight₂ (x : f ⟶ g) (h : q ⟶ r) : Cell2.val (x ▷ h) = x.val := rfl
theorem val_eqToHom₂ (e : f = g) : Cell2.val (eqToHom e) = 1 := by subst e; rfl
theorem val_associator_hom₂ (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s) :
    Cell2.val (α_ f g h).hom = 1 := rfl
theorem val_associator_inv₂ (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s) :
    Cell2.val (α_ f g h).inv = 1 := rfl
theorem val_leftUnitor_hom₂ (f : p ⟶ q) : Cell2.val (λ_ f).hom = 1 := rfl
theorem val_leftUnitor_inv₂ (f : p ⟶ q) : Cell2.val (λ_ f).inv = 1 := rfl
theorem val_rightUnitor_hom₂ (f : p ⟶ q) : Cell2.val (ρ_ f).hom = 1 := rfl
theorem val_rightUnitor_inv₂ (f : p ⟶ q) : Cell2.val (ρ_ f).inv = 1 := rfl
theorem id_eq_zero₂ (p : TwoObj) : 𝟙 p = (0 : p ⟶ p) := rfl

/-- The two-object `Vec_{ℤ/4}` is a strict 2-category. -/
instance : Bicategory.Strict TwoObj where
  id_comp := zero_add
  comp_id := add_zero
  assoc := add_assoc
  leftUnitor_eqToIso _ := Iso.ext (Cell2.ext (by rw [eqToIso.hom, val_eqToHom₂]; rfl))
  rightUnitor_eqToIso _ := Iso.ext (Cell2.ext (by rw [eqToIso.hom, val_eqToHom₂]; rfl))
  associator_eqToIso _ _ _ := Iso.ext (Cell2.ext (by rw [eqToIso.hom, val_eqToHom₂]; rfl))

/-- The unit `η_f = χ(f) : 𝟙 ⟶ f ≫ (-f)` between two objects. -/
def unitTwo (f : p ⟶ q) : 𝟙 p ⟶ f ≫ (-f : q ⟶ p) :=
  Cell2.mk (chi f) (fun h => absurd (add_neg_cancel (show Cell1 from f)).symm h)

/-- The counit `ε_f = χ(-f) : (-f) ≫ f ⟶ 𝟙` between two objects. -/
def counitTwo (f : p ⟶ q) : @CategoryStruct.comp TwoObj _ q p q (-f : q ⟶ p) f ⟶ 𝟙 q :=
  Cell2.mk (chi (-f)) (fun h => absurd (neg_add_cancel (show Cell1 from f)) h)

theorem val_unitTwo (f : p ⟶ q) : Cell2.val (unitTwo f) = chi f := rfl
theorem val_counitTwo (f : p ⟶ q) : Cell2.val (counitTwo f) = chi (-f) := rfl

/-- The adjunction `f ⊣ -f` of the two-object `Vec_{ℤ/4}`, unit `χ(f)`, counit `χ(f)⁻¹`. -/
def adjTwo (f : p ⟶ q) : f ⊣ (-f : q ⟶ p) where
  unit := unitTwo f
  counit := counitTwo f
  left_triangle := Cell2.ext (by
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, Iso.trans_hom,
      Iso.refl_hom, whiskerRightIso_hom, val_id₂, val_associator_hom₂, val_leftUnitor_hom₂,
      val_rightUnitor_inv₂, val_comp₂, val_whiskerLeft₂, val_whiskerRight₂, val_unitTwo,
      val_counitTwo]
    simp only [one_mul, mul_one]
    exact chi_mul_chi_neg f)
  right_triangle := Cell2.ext (by
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, val_id₂, val_associator_inv₂,
      val_leftUnitor_inv₂, val_rightUnitor_hom₂, val_comp₂, val_whiskerLeft₂, val_whiskerRight₂,
      val_unitTwo, val_counitTwo]
    simp only [one_mul, mul_one]
    exact chi_mul_chi_neg f)

/-- The planar pivotal structure of the two-object `Vec_{ℤ/4}`: `g* = -g`, `η_g = χ(g)`,
`ε_g = χ(g)⁻¹` for 1-cells between any two objects (C3 by `χ(g + h) = χ(g)χ(h)`, C5 because the
only non-zero 2-cells are endomorphisms). -/
def pivTwoZ4 : PlanarPivotal TwoObj where
  dual f := -f
  adj f := adjTwo f
  dual_id _ := neg_zero
  dual_comp f g := neg_add_rev f g
  unit_id _ := Cell2.ext (by
    simp only [val_comp₂, val_eqToHom₂, Bicategory.Adjunction.id, val_rightUnitor_inv₂, mul_one,
      adjTwo, val_unitTwo, id_eq_zero₂]
    exact chi_zero)
  counit_id _ := Cell2.ext (by
    simp only [val_comp₂, val_eqToHom₂, Bicategory.Adjunction.id, val_rightUnitor_hom₂, one_mul,
      adjTwo, val_counitTwo, id_eq_zero₂]
    exact (congrArg chi neg_zero).trans chi_zero)
  unit_comp f g := Cell2.ext (by
    simp only [val_comp₂, val_eqToHom₂, Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit,
      bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left'_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, val_id₂,
      val_associator_hom₂, val_associator_inv₂, val_leftUnitor_inv₂, val_whiskerLeft₂,
      val_whiskerRight₂, mul_one, adjTwo, val_unitTwo]
    rw [one_mul]
    exact chi_add f g)
  counit_comp f g := Cell2.ext (by
    simp only [val_comp₂, val_eqToHom₂, Bicategory.Adjunction.comp,
      Bicategory.Adjunction.compCounit, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.left_iso, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, val_id₂, val_associator_hom₂, val_associator_inv₂,
      val_leftUnitor_hom₂, val_whiskerLeft₂, val_whiskerRight₂, one_mul, adjTwo, val_counitTwo]
    exact (congrArg chi (neg_add (show Cell1 from f) g)).trans (chi_add _ _))
  dual_dual f := neg_neg f
  mate_eq {_ _ f g} α := by
    rw [Equiv.eq_symm_apply, conjugateEquiv_apply', conjugateEquiv_apply']
    apply Cell2.ext
    simp only [val_comp₂, val_eqToHom₂, val_whiskerLeft₂, val_whiskerRight₂, val_associator_inv₂,
      val_leftUnitor_hom₂, val_rightUnitor_inv₂, adjTwo, val_unitTwo, val_counitTwo]
    rcases eq_or_ne f g with rfl | hfg
    · rw [neg_neg]
      linear_combination (Cell2.val α * (chi f * chi (-f) + 1)) * chi_mul_chi_neg f
    · rw [Cell2.eq_zero α hfg]
      simp only [mul_zero, zero_mul]

/-- The 1-cell `1 ∈ ℤ/4` from the first object to the second. -/
def oneTwo : TwoObj.zero ⟶ TwoObj.one := (1 : ZMod 4)

/-- The left planar trace of `𝟙` on the 1-cell `1 : zero ⟶ one` between the two objects
is `χ(1)² = 4 = -1`, not `1`: the structure is not the identity one, and it lives on a 1-cell
between distinct objects. -/
theorem leftTrace_two_id_one : Cell2.val (pivTwoZ4.leftTrace (𝟙 oneTwo)) = 4 := by
  simp only [PlanarPivotal.leftTrace, val_comp₂, val_whiskerRight₂, val_id₂, val_eqToHom₂]
  simp only [pivTwoZ4, adjTwo, val_unitTwo, val_counitTwo]
  rfl

/-- The unit of `1 : zero ⟶ one` is `χ(1) = 2 ≠ 1`. -/
theorem val_unit_oneTwo_ne_one : Cell2.val (pivTwoZ4.adj oneTwo).unit ≠ 1 := by decide

end TwoZ4

namespace PrepWitness

theorem val_oneIso_hom {a b : PtZ4} {f g : a ⟶ b} (h : f = g) : Cell2.val (oneIso h).hom = 1 :=
  rfl

theorem chi_zero_add (f : Cell1) : chi (0 + f) = chi f := congrArg chi (zero_add f)
theorem chi_add_zero (f : Cell1) : chi (f + 0) = chi f := congrArg chi (add_zero f)

/-- A 2-cell with non-zero scalar is an endomorphism: `f ⟶ g` is zero unless `f = g`. -/
theorem eq_of_val_eq_one {a b : PtZ4} {f g : a ⟶ b} (x : f ⟶ g) (hx : Cell2.val x = 1) : f = g :=
  by_contra fun h => absurd ((Cell2.eq_zero x h).symm.trans hx) (by decide)

theorem exists_eq_eqToIso {a b : PtZ4} {f g : a ⟶ b} (i : f ≅ g) (hi : Cell2.val i.hom = 1) :
    ∃ e, i = eqToIso e :=
  ⟨eq_of_val_eq_one i.hom hi, Iso.ext (Cell2.ext (by rw [hi, eqToIso.hom, val_eqToHom]))⟩

/-- The tensor `(f, g) ↦ f + g`, `(a, b) ↦ a · b`, all constraints `1`. -/
def tensorZ4 : PtZ4 × PtZ4 ⥤ᵖ PtZ4 where
  obj _ := PtZ4.star
  map f := (f.1 + f.2 : Cell1)
  map₂ {_ _ f g} η := Cell2.mk (Cell2.val η.1 * Cell2.val η.2) (fun h => by
    by_cases h1 : f.1 = g.1
    · rw [Cell2.eq_zero η.2 (fun h2 => h (by rw [h1, h2])), mul_zero]
    · rw [Cell2.eq_zero η.1 h1, zero_mul])
  map₂_id := by intros; exact Cell2.ext (one_mul 1)
  map₂_comp := by intros; exact Cell2.ext (mul_mul_mul_comm _ _ _ _)
  mapId _ := oneIso (add_zero _)
  mapComp f g := oneIso (add_add_add_comm f.1 g.1 f.2 g.2)
  map₂_whisker_left := by intros; exact Cell2.ext (eq_one_mul_mul_one' _)
  map₂_whisker_right := by intros; exact Cell2.ext (eq_one_mul_mul_one' _)
  map₂_associator := by intros; exact Cell2.ext rfl
  map₂_left_unitor := by intros; exact Cell2.ext rfl
  map₂_right_unitor := by intros; exact Cell2.ext rfl

section Scalar

variable {X : Type u} [Bicategory.{w, v} X]

/-- A homomorphism into `Vec_{ℤ/4}` is *scalar* if its unit and composition cells are `1`. -/
structure IsScalar (F : X ⥤ᵖ PtZ4) : Prop where
  mapId (x : X) : Cell2.val (F.mapId x).hom = 1
  mapComp {x y z : X} (f : x ⟶ y) (g : y ⟶ z) : Cell2.val (F.mapComp f g).hom = 1

/-- The strong transformation with identity components and naturality cells `1` between two scalar
homomorphisms agreeing on 1-cells and on the scalars of 2-cells. -/
def scalarTrans (F G : X ⥤ᵖ PtZ4) (hF : IsScalar F) (hG : IsScalar G)
    (hmap : ∀ {x y : X} (f : x ⟶ y), (F.map f : Cell1) = G.map f)
    (hmap₂ : ∀ {x y : X} {f g : x ⟶ y} (η : f ⟶ g), Cell2.val (F.map₂ η) = Cell2.val (G.map₂ η)) :
    F ⟶ G where
  app _ := (0 : Cell1)
  naturality f := oneIso (show (F.map f : Cell1) + 0 = 0 + G.map f by rw [add_zero, zero_add, hmap])
  naturality_naturality η := Cell2.ext (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_oneIso_hom, hmap₂, mul_one,
      one_mul])
  naturality_id x := Cell2.ext (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_oneIso_hom, hF.mapId, hG.mapId,
      val_leftUnitor_hom, val_rightUnitor_inv, mul_one])
  naturality_comp f g := Cell2.ext (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_oneIso_hom, hF.mapComp,
      hG.mapComp, val_associator_hom, val_associator_inv, mul_one])

/-- The adjoint equivalence of `scalarTrans` and its reverse, unit and counit `1`. -/
def scalarEquiv (F G : X ⥤ᵖ PtZ4) (hF : IsScalar F) (hG : IsScalar G)
    (hmap : ∀ {x y : X} (f : x ⟶ y), (F.map f : Cell1) = G.map f)
    (hmap₂ : ∀ {x y : X} {f g : x ⟶ y} (η : f ⟶ g), Cell2.val (F.map₂ η) = Cell2.val (G.map₂ η)) :
    F ≌ G where
  hom := scalarTrans F G hF hG hmap hmap₂
  inv := scalarTrans G F hG hF (fun f => (hmap f).symm) (fun η => (hmap₂ η).symm)
  unit := Pseudofunctor.StrongTrans.isoMk (fun _ => oneIso rfl) (fun _ => Cell2.ext rfl)
  counit := Pseudofunctor.StrongTrans.isoMk (fun _ => oneIso rfl) (fun _ => Cell2.ext rfl)
  left_triangle := by ext; exact Cell2.ext rfl

end Scalar

/-- The tensor product and associator of `Vec_{ℤ/4}`: `a = 1`. -/
def assocZ4 : TensorAssociator PtZ4 where
  tensor := tensorZ4
  associator := scalarEquiv _ _ ⟨fun _ => rfl, fun _ _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl⟩
    (fun _ => add_assoc _ _ _) (fun _ => mul_assoc _ _ _)

/-- The pentagonator `π = 1`. -/
def pentZ4 : Pentagonator assocZ4 where
  app _ _ _ _ := oneIso rfl
  naturality _ _ _ _ := Cell2.ext rfl

/-- The unit `I = ∗` with unitors `l = r = 1`. -/
def unitZ4' : TensorUnit assocZ4 where
  unit := PtZ4.star
  leftUnitor := scalarEquiv _ _ ⟨fun _ => rfl, fun _ _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl⟩
    (fun _ => zero_add _) (fun _ => one_mul _)
  rightUnitor := scalarEquiv _ _ ⟨fun _ => rfl, fun _ _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl⟩
    (fun _ => add_zero _) (fun _ => mul_one _)

/-- The 2-unitors `λ = μ = ρ = 1`. -/
def twoUnitorsZ4 : TwoUnitors unitZ4' :=
  TwoUnitors.ofInverse
    (leftApp := fun _ _ => oneIso rfl)
    (left_naturality := fun _ _ => Cell2.ext rfl)
    (middleApp := fun _ _ => oneIso rfl)
    (middle_naturality := fun _ _ => Cell2.ext rfl)
    (rightApp := fun _ _ => oneIso rfl)
    (right_naturality := fun _ _ => Cell2.ext rfl)

/-- `Vec_{ℤ/4}` as a monoidal 2-category: the delooping of the symmetric monoidal category of
`ℤ/4`-graded lines over `ZMod 5`, restricted to the simple objects. -/
def monZ4 : MonoidalBicategory PtZ4 where
  toTensorAssociator := assocZ4
  pentagonator := pentZ4
  associahedron := fun _ _ _ _ _ => Cell2.ext rfl
  tensorUnit := unitZ4'
  twoUnitors := twoUnitorsZ4
  unitPrism₂ _ _ _ := Cell2.ext rfl
  unitPrism₃ _ _ _ := Cell2.ext rfl

/-- `(Vec_{ℤ/4}, +)` is a Gray monoid: strict, all constraint cells `1`, and `⊗` cubical. -/
theorem isGrayMonoid_monZ4 :
    IsGrayMonoid monZ4.toTensorAssociator monZ4.pentagonator monZ4.twoUnitors where
  tensorObj_assoc _ _ _ := rfl
  tensorObj_unit_left _ := rfl
  tensorObj_unit_right _ := rfl
  assocApp _ _ _ := rfl
  assocInvApp _ _ _ := rfl
  assocNat _ _ _ := exists_eq_eqToIso _ rfl
  assocInvNat _ _ _ := exists_eq_eqToIso _ rfl
  assocUnit _ _ _ := ⟨rfl, rfl⟩
  assocCounit _ _ _ := ⟨rfl, rfl⟩
  lApp _ := rfl
  rApp _ := rfl
  lInvApp _ := rfl
  rInvApp _ := rfl
  lNat _ := exists_eq_eqToIso _ rfl
  rNat _ := exists_eq_eqToIso _ rfl
  lUnit _ := ⟨rfl, rfl⟩
  lCounit _ := ⟨rfl, rfl⟩
  rUnit _ := ⟨rfl, rfl⟩
  rCounit _ := ⟨rfl, rfl⟩
  pentagonator _ _ _ _ := exists_eq_eqToIso _ rfl
  leftApp _ _ := exists_eq_eqToIso _ rfl
  middleApp _ _ := exists_eq_eqToIso _ rfl
  rightApp _ _ := exists_eq_eqToIso _ rfl
  isCubical := ⟨fun _ => exists_eq_eqToIso _ rfl, fun _ _ _ => exists_eq_eqToIso _ rfl,
    fun _ _ _ => exists_eq_eqToIso _ rfl⟩

/-- The dual pair `⟨∗, ∗⟩` of the unit object: `e = c = 1_∗`, cusps `1`. -/
def pairZ4 : monZ4.DualPair where
  left := PtZ4.star
  right := PtZ4.star
  ev := (0 : Cell1)
  coev := (0 : Cell1)
  cuspLeft := oneIso rfl
  cuspRight := oneIso rfl

end PrepWitness

open PrepWitness in
/-- Witness: `Vec_{ℤ/4}` with `⊗ = +` and the planar pivotal structure `g* = -g`, `η_g = χ(g)`,
`ε_g = χ(g)⁻¹` of `pivZ4` is a monoidal planar pivotal 2-category: `(A ⊗ f)* = A ⊗ f*` and
`η_{A ⊗ f} = χ(A + f) = χ(f)` is the image of `η_f`. Non-degenerate: the unit on the 1-cell `1`
is `χ(1) = 2 ≠ 1` (`mpZ4_unit_one`) and `⊗` is addition in `ℤ/4`. The model has one object,
so it tests `A ⊗ -` only at `A = I`.
Catalogue: qt-def-monoidal-planar-pivotal-2-category. -/
def mpZ4 : MonoidalPlanarPivotal PtZ4 monZ4 where
  toPlanarPivotal := pivZ4
  dual_tensorLeft _ _ _ f := by
    show -((0 : Cell1) + f) = 0 + -f
    rw [zero_add, zero_add]
  dual_tensorRight _ _ _ f := by
    show -(f + (0 : Cell1)) = -f + 0
    rw [add_zero, add_zero]
  unit_tensorLeft _ _ _ f := Cell2.ext (by
    rw [val_comp, val_eqToHom]
    change chi (0 + f) * 1 = 1 * ((1 * chi f) * 1)
    rw [chi_zero_add]; ring)
  counit_tensorLeft _ _ _ f := Cell2.ext (by
    rw [val_comp, val_eqToHom]
    change 1 * chi (-(0 + f)) = 1 * ((1 * chi (-f)) * 1)
    rw [zero_add]; ring)
  unit_tensorRight _ _ _ f := Cell2.ext (by
    rw [val_comp, val_eqToHom]
    change chi (f + 0) * 1 = 1 * ((chi f * 1) * 1)
    rw [chi_add_zero]; ring)
  counit_tensorRight _ _ _ f := Cell2.ext (by
    rw [val_comp, val_eqToHom]
    change 1 * chi (-(f + 0)) = 1 * ((chi (-f) * 1) * 1)
    rw [add_zero]; ring)

open PrepWitness in
/-- Witness: `Vec_{ℤ/4}` with `⊗ = +`, the planar pivotal structure `g* = -g`, `η_g = χ(g)`,
`ε_g = χ(g)⁻¹` of `mpZ4`, and the coherent dual pair `⟨∗, ∗⟩` of its one object: a pivotal
monoidal 2-category (a Gray monoid). Non-degenerate: its planar pivotal part has unit
`χ(1) = 2 ≠ 1` on the 1-cell `1`, duals `g* = -g ≠ g` (`pivMonZ4_dual_one`), and `⊗` is addition
in `ℤ/4`.
Catalogue: qt-def-pivotal-structure-on-a-monoidal-2-category-object-level-dual. -/
def pivMonZ4 : MonoidalPivotal PtZ4 monZ4 isGrayMonoid_monZ4 where
  toMonoidalPlanarPivotal := mpZ4
  pair _ := pairZ4
  pair_left _ := rfl
  isCoherent _ := ⟨Cell2.ext rfl, Cell2.ext rfl⟩
  pair_right_unit := rfl
  pair_right_tensor _ _ := rfl
  pair_right_right _ := rfl
  dual_ev _ := rfl
  coev_unit := ⟨rfl, rfl⟩
  ev_unit := ⟨rfl, rfl⟩
  cuspLeft_unit := ⟨rfl, Cell2.ext rfl⟩
  cuspRight_unit := ⟨rfl, Cell2.ext rfl⟩
  coev_tensor _ _ := ⟨rfl, rfl⟩
  ev_tensor _ _ := ⟨rfl, rfl⟩
  cuspLeft_tensor _ _ := ⟨rfl, rfl, rfl, rfl, Cell2.ext rfl⟩
  cuspRight_tensor _ _ := ⟨rfl, rfl, rfl, rfl, Cell2.ext rfl⟩
  dual_cuspRight _ := ⟨rfl, rfl, Cell2.ext rfl⟩
  surfaceRibbon {A A'} f := by
    rcases A with ⟨⟩; rcases A' with ⟨⟩
    refine ⟨?_, ?_, Cell2.ext ?_⟩
    · revert f; show ∀ f : Cell1, @Eq Cell1 _ _; decide
    · revert f; show ∀ f : Cell1, @Eq Cell1 _ _; decide
    · revert f; show ∀ f : Cell1, _; decide

/-- Non-degeneracy of `mpZ4`: the pivotal unit of the 1-cell `1` is `χ(1) = 2`, not `1`. -/
theorem mpZ4_unit_one : Cell2.val (mpZ4.adj oneZ4).unit = 2 := rfl

/-- Non-degeneracy of `pivMonZ4`: the dual of the 1-cell `1` is `-1 = 3`, not `1`. -/
theorem pivMonZ4_dual_one : (pivMonZ4.dual oneZ4 : Cell1) = (3 : ZMod 4) := rfl

section Agreement

variable {B : Type u} [Bicategory.{w, v} B]

/-- Agreement (cups, caps, cusps; Douglas–Reutter §2.1.2): a `DualPair` carries the cup/cap
1-cells `e_A : A ⊗ A# ⟶ I` (`ev`) and `i_A : I ⟶ A# ⊗ A` (`coev`); its cusps `cuspLeft`,
`cuspRight` are isomorphisms out of the composites `(e_A ⊗ A) ∘ (A ⊗ i_A)` and
`(A# ⊗ e_A) ∘ (i_A ⊗ A#)` (with the unitors and associator written out) to the identities; and the
swallowtail equations are exactly `DualPair.IsCoherent`.
Catalogue: qt-not-cup-cap-and-cusp-diagrammatic-notation-for-2-categorical-dua. -/
theorem dualPair_agreement {M : MonoidalBicategory B} (P : MonoidalBicategory.DualPair M) :
    M.leftCuspPath P.ev P.coev =
        @id (P.left ⟶ M.tensorObj P.left M.tensorUnit.unit)
            (M.tensorUnit.rightUnitor.inv.app P.left) ≫
          M.tensorHom (𝟙 P.left) P.coev ≫ M.assocInvApp P.left P.right P.left ≫
          M.tensorHom P.ev (𝟙 P.left) ≫ M.tensorUnit.lApp P.left ∧
      M.rightCuspPath P.ev P.coev =
        @id (P.right ⟶ M.tensorObj M.tensorUnit.unit P.right)
            (M.tensorUnit.leftUnitor.inv.app P.right) ≫
          M.tensorHom P.coev (𝟙 P.right) ≫ M.assocApp P.right P.left P.right ≫
          M.tensorHom (𝟙 P.right) P.ev ≫ M.tensorUnit.rApp P.right ∧
      (P.IsCoherent ↔ P.swallowtailEv.hom = 𝟙 P.ev ∧ P.swallowtailCoev.hom = 𝟙 P.coev) :=
  ⟨rfl, rfl, ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩⟩

/-- Agreement (oriented strings; Douglas–Reutter pp. 47-48): the downward wire on `f` is
`P.dual f`, with cap `η_f : 𝟙 ⟶ f ≫ f*` and cup `ε_f : f* ≫ f ⟶ 𝟙`; the zig-zags straighten
(C1: `(ε_f ∘ f) · (f ∘ η_f) = 1_f`, `(f* ∘ ε_f) · (η_f ∘ f*) = 1_{f*}`); and the dot `α` on the
reversed wire is the mate `α* : g* ⟶ f*`, the composite of `η_f`, `α` and `ε_g` with unitors.
Catalogue: qt-not-string-diagram-calculus-for-2-categories-with-adjoints. -/
theorem planarPivotal_dual_agreement (P : PlanarPivotal B) {a b : B} {f g : a ⟶ b} (α : f ⟶ g) :
    leftZigzag (P.adj f).unit (P.adj f).counit = (λ_ f).hom ≫ (ρ_ f).inv ∧
      rightZigzag (P.adj f).unit (P.adj f).counit =
        (ρ_ (P.dual f)).hom ≫ (λ_ (P.dual f)).inv ∧
      conjugateEquiv (P.adj g) (P.adj f) α =
        (ρ_ _).inv ≫ P.dual g ◁ (P.adj f).unit ≫ P.dual g ◁ α ▷ P.dual f ≫ (α_ _ _ _).inv ≫
          (P.adj g).counit ▷ P.dual f ≫ (λ_ _).hom :=
  ⟨(P.adj f).left_triangle, (P.adj f).right_triangle, by rw [conjugateEquiv_apply']⟩

/-- Agreement (surface diagrams; Douglas–Reutter §2.1.2): `A ⊗ B` is the tensor homomorphism on
`(A, B)` (`A` the front layer), `f ⊗ g` its value on `(f, g)`, and the interchanger (the crossing
with a gap) is the invertible 2-cell `(f ⊗ 1) ≫ (1 ⊗ g) ≅ (1 ⊗ g) ≫ (f ⊗ 1)` assembled from the
tensorator and the unitors.
Catalogue: qt-not-surface-diagrams-for-monoidal-2-categories. -/
theorem tensorObj_agreement (S : TensorAssociator B) {X X' Y Y' : B} (f : X ⟶ X')
    (g : Y ⟶ Y') :
    S.tensorObj X Y = S.tensor.obj (X, Y) ∧ S.tensorHom f g = S.tensor.map (f ×ₘ g) ∧
      Nonempty (S.tensorHom f (𝟙 Y) ≫ S.tensorHom (𝟙 X') g ≅
        S.tensorHom (𝟙 X) g ≫ S.tensorHom f (𝟙 Y')) :=
  ⟨rfl, rfl, ⟨tensorator S.tensor f (𝟙 X') (𝟙 Y) g ≪≫
    S.tensorHomIso (ρ_ f ≪≫ (λ_ f).symm) (λ_ g ≪≫ (ρ_ g).symm) ≪≫
    (tensorator S.tensor (𝟙 X) f g (𝟙 Y')).symm⟩⟩

end Agreement

section IntegerModelWitness

open IntegerModel

/-- The planar pivotal structures of the bicategory of integers (objects the integers, a 1-cell
`a ⟶ b` of each integer degree when `a = b`, 2-cells the integers between 1-cells of equal
degree, everything composed and tensored by addition): for a function `c` of the objects, the
chosen adjoint of `f` is the 1-cell of the opposite degree, with unit of value `c(a) · deg f` at
the object `a` and counit of the opposite value. The tensor product of this bicategory moves a
1-cell from the object `a` to the object `A + a`, so whiskering by an object is not the
identity. -/
def pivInt (c : ℤ → ℤ) : PlanarPivotal GModel.{0} where
  dual f := negCell f
  adj {a _} f := adjOfInt f (c a.n * deg f)
  dual_id a := hom_ext (show -(0 : ℤ) = 0 from neg_zero)
  dual_comp f g := hom_ext (show -(deg f + deg g) = -deg g + -deg f from neg_add_rev _ _)
  unit_id a := hom₂_ext (by
    rw [IntegerModel.val_comp, IntegerModel.val_eqToHom, val_adjOfInt_unit, val_id_unit]
    show c a.n * 0 + 0 = 0
    rw [mul_zero, add_zero])
  counit_id a := hom₂_ext (by
    rw [IntegerModel.val_comp, IntegerModel.val_eqToHom, val_adjOfInt_counit, val_id_counit]
    show 0 + -(c a.n * 0) = 0
    rw [mul_zero, neg_zero, add_zero])
  unit_comp {a b _} f g := hom₂_ext (by
    rw [IntegerModel.val_comp, IntegerModel.val_eqToHom, val_comp_unit, val_adjOfInt_unit,
      val_adjOfInt_unit, val_adjOfInt_unit]
    show c a.n * (deg f + deg g) + 0 = c a.n * deg f + c b.n * deg g
    rw [← GCell₁.eq f, add_zero, mul_add])
  counit_comp {a b _} f g := hom₂_ext (by
    rw [IntegerModel.val_comp, IntegerModel.val_eqToHom, val_comp_counit, val_adjOfInt_counit,
      val_adjOfInt_counit, val_adjOfInt_counit]
    show 0 + -(c a.n * (deg f + deg g)) = -(c a.n * deg f) + -(c b.n * deg g)
    rw [← GCell₁.eq f, zero_add, mul_add, neg_add])
  dual_dual f := hom_ext (show - -deg f = deg f from neg_neg _)
  mate_eq {a b f g} α := by
    rw [Equiv.eq_symm_apply]
    apply hom₂_ext
    rw [val_conjugateEquiv, val_conjugateEquiv, IntegerModel.val_comp, IntegerModel.val_comp,
      IntegerModel.val_eqToHom, IntegerModel.val_eqToHom, val_adjOfInt_unit, val_adjOfInt_unit,
      val_adjOfInt_counit, val_adjOfInt_counit]
    have h : deg f = deg g := GCell₂.eq α
    show c b.n * -deg g + (c a.n * deg f + IntegerModel.val α + -(c a.n * deg g)) +
      -(c b.n * -deg f) = 0 + (IntegerModel.val α + 0)
    rw [← GCell₁.eq f, h]
    ring

/-- Example with whiskering that is not the identity: on the monoidal bicategory of integers,
the planar pivotal structure with unit of value `deg f` on every 1-cell `f` (the constant
function `c = 1`) is a monoidal planar pivotal structure. The 1-cell `A ⊗ f` lives at the
object `A + a` and `f` at the object `a`; their chosen adjoints and units correspond because
`c` does not depend on the object. -/
def mpInt : MonoidalPlanarPivotal GModel.{0} intSym.{0}.monoidal where
  toPlanarPivotal := pivInt fun _ => 1
  dual_tensorLeft _ _ _ f := hom_ext (show -(0 + deg f) = 0 + -deg f by
    rw [zero_add, zero_add])
  dual_tensorRight _ _ _ f := hom_ext (show -(deg f + 0) = -deg f + 0 by
    rw [add_zero, add_zero])
  unit_tensorLeft A _ _ f := hom₂_ext (by
    rw [IntegerModel.val_comp, IntegerModel.val_eqToHom]
    refine Eq.trans ?_ (val_mapAdjunction_sectR_unit A _).symm
    show 1 * (0 + deg f) + 0 = 1 * deg f
    rw [zero_add, add_zero])
  counit_tensorLeft A _ _ f := hom₂_ext (by
    rw [IntegerModel.val_comp, IntegerModel.val_eqToHom]
    refine Eq.trans ?_ (val_mapAdjunction_sectR_counit A _).symm
    show 0 + -(1 * (0 + deg f)) = -(1 * deg f)
    rw [zero_add, zero_add])
  unit_tensorRight A _ _ f := hom₂_ext (by
    rw [IntegerModel.val_comp, IntegerModel.val_eqToHom]
    refine Eq.trans ?_ (val_mapAdjunction_sectL_unit A _).symm
    show 1 * (deg f + 0) + 0 = 1 * deg f
    rw [add_zero, add_zero])
  counit_tensorRight A _ _ f := hom₂_ext (by
    rw [IntegerModel.val_comp, IntegerModel.val_eqToHom]
    refine Eq.trans ?_ (val_mapAdjunction_sectL_counit A _).symm
    show 0 + -(1 * (deg f + 0)) = -(1 * deg f)
    rw [zero_add, add_zero])

/-- Example: the monoidal bicategory of integers has a monoidal planar pivotal structure whose
unit on the 1-cell of degree `k` at any object has value `k`. -/
theorem exists_monoidalPlanarPivotal_int_unit_eq_deg :
    ∃ Q : MonoidalPlanarPivotal GModel.{0} intSym.{0}.monoidal,
      ∀ (a : GModel.{0}) (k : ℤ), IntegerModel.val (Q.adj (oneCell a k)).unit = k :=
  ⟨mpInt, fun _ k => one_mul k⟩

/-- Value: in `mpInt` the 1-cell of degree `3` at the object `2`, whiskered by the object `5`,
is the 1-cell of degree `3` at the object `7`; the unit chosen for it has value `3`, the value
of the unit of the 1-cell of degree `3` at the object `2`. -/
theorem mpInt_unit_whisker :
    intSym.{0}.monoidal.tensorHom (𝟙 (GModel.mk 5)) (oneCell (GModel.mk 2) 3) =
        oneCell (GModel.mk 7) 3 ∧
      IntegerModel.val (mpInt.adj (intSym.{0}.monoidal.tensorHom (𝟙 (GModel.mk 5))
        (oneCell (GModel.mk 2) 3))).unit = 3 ∧
      IntegerModel.val (mpInt.adj (oneCell (GModel.mk 2) 3)).unit = 3 :=
  ⟨rfl, rfl, rfl⟩

/-- Property (2) of the source, for units, on the bicategory of integers: in a monoidal planar
pivotal structure the unit chosen for `A ⊗ f` has the value of the unit chosen for `f`. -/
theorem val_unit_tensorLeft_int (Q : MonoidalPlanarPivotal GModel.{0} intSym.{0}.monoidal)
    (A : GModel.{0}) {X Y : GModel.{0}} (f : X ⟶ Y) :
    IntegerModel.val (Q.adj (intSym.{0}.monoidal.tensorHom (𝟙 A) f)).unit =
      IntegerModel.val (Q.adj f).unit := by
  have h := congrArg IntegerModel.val (Q.unit_tensorLeft A f)
  rw [IntegerModel.val_comp, IntegerModel.val_eqToHom, add_zero] at h
  exact h.trans (val_mapAdjunction_sectR_unit A (Q.adj f))

/-- Property (2) of the source, for units and whiskering on the right, on the bicategory of
integers: the unit chosen for `f ⊗ A` has the value of the unit chosen for `f`. -/
theorem val_unit_tensorRight_int (Q : MonoidalPlanarPivotal GModel.{0} intSym.{0}.monoidal)
    (A : GModel.{0}) {X Y : GModel.{0}} (f : X ⟶ Y) :
    IntegerModel.val (Q.adj (intSym.{0}.monoidal.tensorHom f (𝟙 A))).unit =
      IntegerModel.val (Q.adj f).unit := by
  have h := congrArg IntegerModel.val (Q.unit_tensorRight A f)
  rw [IntegerModel.val_comp, IntegerModel.val_eqToHom, add_zero] at h
  exact h.trans (val_mapAdjunction_sectL_unit A (Q.adj f))

/-- Property (1) of the source on the bicategory of integers: in a monoidal planar pivotal
structure the chosen adjoint of `A ⊗ f` has the degree of the chosen adjoint of `f`, on either
side. -/
theorem deg_dual_tensor_int (Q : MonoidalPlanarPivotal GModel.{0} intSym.{0}.monoidal)
    (A : GModel.{0}) {X Y : GModel.{0}} (f : X ⟶ Y) :
    deg (Q.dual (intSym.{0}.monoidal.tensorHom (𝟙 A) f)) = deg (Q.dual f) ∧
      deg (Q.dual (intSym.{0}.monoidal.tensorHom f (𝟙 A))) = deg (Q.dual f) := by
  rw [Q.dual_tensorLeft A f, Q.dual_tensorRight A f]
  exact ⟨zero_add _, add_zero _⟩

/-- A planar pivotal structure of the bicategory of integers with unit of value `a · k` on the
1-cell of degree `k` at the object `a`: the function `c` is the identity. -/
theorem exists_planarPivotal_int_unit_eq_obj_mul_deg :
    ∃ P : PlanarPivotal GModel.{0},
      ∀ (a : GModel.{0}) (k : ℤ), IntegerModel.val (P.adj (oneCell a k)).unit = a.n * k :=
  ⟨pivInt id, fun _ _ => rfl⟩

/-- Non-example: a planar pivotal structure that fails the whiskering conditions. No monoidal
planar pivotal structure of the monoidal bicategory of integers has unit of value `a · k` on the
1-cell of degree `k` at the object `a`, although a planar pivotal structure has
(`exists_planarPivotal_int_unit_eq_obj_mul_deg`): the 1-cell of degree `1` at the object `0`
has unit of value `0`, and whiskered by the object `1` it is the 1-cell of degree `1` at the
object `1`, with unit of value `1`. -/
theorem not_exists_monoidalPlanarPivotal_int_unit_eq_obj_mul_deg :
    ¬ ∃ Q : MonoidalPlanarPivotal GModel.{0} intSym.{0}.monoidal,
      ∀ (a : GModel.{0}) (k : ℤ), IntegerModel.val (Q.adj (oneCell a k)).unit = a.n * k := by
  rintro ⟨Q, hQ⟩
  have h : IntegerModel.val (Q.adj (oneCell (GModel.mk 1) 1)).unit =
      IntegerModel.val (Q.adj (oneCell (GModel.mk 0) 1)).unit :=
    val_unit_tensorLeft_int Q (GModel.mk 1) (oneCell (GModel.mk 0) 1)
  rw [hQ, hQ] at h
  exact absurd h (by decide)

end IntegerModelWitness

section TraceValues

open IntegerModel

/-- The left planar trace in the bicategory of integers (all of whose 1-cells are endo-1-cells),
for every planar pivotal structure: the value of `tr_L(x)` is that of `x` plus the unit of `f`
minus the unit of `f*` (the counit of `f*` has the opposite value of its unit). -/
theorem val_leftTrace_int (P : PlanarPivotal GModel.{0}) {a : GModel.{0}} {f : a ⟶ a}
    (x : f ⟶ f) :
    IntegerModel.val (P.leftTrace x) = IntegerModel.val x + IntegerModel.val (P.adj f).unit -
      IntegerModel.val (P.adj (P.dual f)).unit := by
  unfold PlanarPivotal.leftTrace
  rw [IntegerModel.val_comp, IntegerModel.val_comp, IntegerModel.val_comp,
    IntegerModel.val_eqToHom, IntegerModel.val_whiskerRight, val_counit]
  omega

/-- The right planar trace in the bicategory of integers, for every planar pivotal structure: the
value of `tr_R(x)` is that of `x` plus the unit of `f*` minus the unit of `f`. -/
theorem val_rightTrace_int (P : PlanarPivotal GModel.{0}) {a : GModel.{0}} {f : a ⟶ a}
    (x : f ⟶ f) :
    IntegerModel.val (P.rightTrace x) = IntegerModel.val x +
      IntegerModel.val (P.adj (P.dual f)).unit - IntegerModel.val (P.adj f).unit := by
  unfold PlanarPivotal.rightTrace
  rw [IntegerModel.val_comp, IntegerModel.val_comp, IntegerModel.val_comp,
    IntegerModel.val_eqToHom, IntegerModel.val_whiskerLeft, val_counit]
  omega

/-- The 2-cell of value `5` on the 1-cell of degree `1` at the object `1` of the bicategory of
integers: neither an identity 2-cell nor on an identity 1-cell. -/
def fiveCell : oneCell (GModel.mk.{0} 1) 1 ⟶ oneCell (GModel.mk.{0} 1) 1 := cell rfl 5

/-- Left against right: in the bicategory of integers with units `η_f = a · deg f` at the object
`a` (`pivInt id`), the left planar trace of the 2-cell `5` on the 1-cell of degree `1` at the
object `1` is `5 + 1 + 1 = 7`. -/
theorem leftTrace_pivInt_fiveCell : IntegerModel.val ((pivInt id).leftTrace fiveCell) = 7 := rfl

/-- Left against right: the right planar trace of the same 2-cell is `5 - 1 - 1 = 3`, not `7`. -/
theorem rightTrace_pivInt_fiveCell : IntegerModel.val ((pivInt id).rightTrace fiveCell) = 3 := rfl

/-- The 2-cell `3` on the 1-cell `1 : zero ⟶ one` of the two-object `Vec_{ℤ/4}`. -/
def threeTwo : oneTwo ⟶ oneTwo := ⟨3, fun h => absurd rfl h⟩

/-- A value between two objects: the left planar trace of the 2-cell `3` on `1 : zero ⟶ one` is
the endomorphism `χ(1) · 3 · χ(1) = 12 = 2` of the identity of the source object `zero`. -/
theorem leftTrace_two_three :
    Cell2.val (show 𝟙 TwoObj.zero ⟶ 𝟙 TwoObj.zero from pivTwoZ4.leftTrace threeTwo) = 2 := by
  simp only [PlanarPivotal.leftTrace, val_comp₂, val_whiskerRight₂, val_eqToHom₂]
  simp only [pivTwoZ4, adjTwo, val_unitTwo, val_counitTwo]
  rfl

/-- A value between two objects: the right planar trace of the 2-cell `3` on `1 : zero ⟶ one` is
the endomorphism `χ(-1) · 3 · χ(-1) = 27 = 2` of the identity of the target object `one`. -/
theorem rightTrace_two_three :
    Cell2.val (show 𝟙 TwoObj.one ⟶ 𝟙 TwoObj.one from pivTwoZ4.rightTrace threeTwo) = 2 := by
  simp only [PlanarPivotal.rightTrace, val_comp₂, val_whiskerLeft₂, val_eqToHom₂]
  simp only [pivTwoZ4, adjTwo, val_unitTwo, val_counitTwo]
  rfl

end TraceValues

section TensorFolds

open scoped SkeletalZTwo

/-- Schommer-Pries' Example 2.30 as a monoidal bicategory: one object, the 1-cells `ℤ/2`
(composed and tensored by addition), on each 1-cell the 2-cells with a label in `ℤ/2`, and the
composition cell of the tensor at `(f₁, g₁)` then `(f₂, g₂)` labelled `g₁ f₂`, so that the
interchanger of two odd 1-cells is not an identity 2-cell. -/
def monZ2 : MonoidalBicategory SkeletalZTwo.Pt where
  toTensorAssociator := SkeletalZTwo.tensorAssociator
  pentagonator := SkeletalZTwo.pentagonator
  associahedron := SkeletalZTwo.pentagonator_associahedron
  tensorUnit := SkeletalZTwo.tensorUnit
  twoUnitors := SkeletalZTwo.twoUnitors
  unitPrism₂ A B C := by cases A; cases B; cases C; exact SkeletalZTwo.cell_ext (by decide)
  unitPrism₃ A B C := by cases A; cases B; cases C; exact SkeletalZTwo.cell_ext (by decide)

/-- The monoidal bicategory `monZ2` is a Gray monoid. -/
theorem isGrayMonoid_monZ2 :
    IsGrayMonoid monZ2.toTensorAssociator monZ2.pentagonator monZ2.twoUnitors :=
  SkeletalZTwo.isGrayMonoid

/-- In `monZ2` the two cusp composites of the folds `e` and `e` are the identity 1-cell: a
1-cell of `monZ2` is its own inverse. -/
theorem cuspPath_monZ2 (e : ZMod 2) :
    (show ZMod 2 from
        monZ2.leftCuspPath (L := SkeletalZTwo.Pt.pt) (R := SkeletalZTwo.Pt.pt) e e) = 0 ∧
      (show ZMod 2 from
        monZ2.rightCuspPath (L := SkeletalZTwo.Pt.pt) (R := SkeletalZTwo.Pt.pt) e e) = 0 := by
  revert e
  decide

/-- The dual pairs of the object of `monZ2` with itself: both folds are the 1-cell `e`, and the
two cusps are the 2-cells with labels `x` and `y`. -/
def pairZ2 (e x y : ZMod 2) : monZ2.DualPair where
  left := SkeletalZTwo.Pt.pt
  right := SkeletalZTwo.Pt.pt
  ev := e
  coev := e
  cuspLeft := SkeletalZTwo.isoLbl x (cuspPath_monZ2 e).1
  cuspRight := SkeletalZTwo.isoLbl y (cuspPath_monZ2 e).2

/-- The two swallowtail composites of the pair `pairZ2 e x y` have label `x + y + e`: the cusps
contribute `x` and `y`, and the interchanger of the fold with itself contributes `e · e = e`. -/
theorem lbl_swallowtail_pairZ2 : ∀ e x y : ZMod 2,
    SkeletalZTwo.Cell.lbl (pairZ2 e x y).swallowtailEv.hom = x + y + e ∧
      SkeletalZTwo.Cell.lbl (pairZ2 e x y).swallowtailCoev.hom = x + y + e := by
  decide

/-- The pair `pairZ2 e x y` is coherent exactly when `y = x + e`: with an odd fold the two cusps
of a coherent pair have different labels. -/
theorem isCoherent_pairZ2_iff (e x y : ZMod 2) : (pairZ2 e x y).IsCoherent ↔ y = x + e := by
  have key : x + y + e = 0 ↔ y = x + e := by revert e x y; decide
  constructor
  · intro h
    have h₁ := congrArg SkeletalZTwo.Cell.lbl h.swallowtailEv_hom
    rw [(lbl_swallowtail_pairZ2 e x y).1] at h₁
    exact key.1 h₁
  · intro h
    exact ⟨SkeletalZTwo.cell_ext (((lbl_swallowtail_pairZ2 e x y).1).trans (key.2 h)),
      SkeletalZTwo.cell_ext (((lbl_swallowtail_pairZ2 e x y).2).trans (key.2 h))⟩

/-- Value of `tensorCoev` (C3 of the source, `i_{A ⊠ B} = (B# ⊠ i_A ⊠ B) ∘ i_B`) on the dual
pairs of `monZ2`: the fold of the tensor product is the sum of the fold `e₂` of the second pair
and the fold `e₁` of the first. -/
theorem val_tensorCoev_pairZ2 : ∀ e₁ x₁ y₁ e₂ x₂ y₂ : ZMod 2,
    SkeletalZTwo.val ((pairZ2 e₁ x₁ y₁).tensorCoev (pairZ2 e₂ x₂ y₂) isGrayMonoid_monZ2) =
      e₂ + e₁ := by
  decide

/-- Non-example for `tensorCoev`: the fold of a tensor product is not the fold of its second
factor alone. For the pair with odd fold and the pair with identity fold it is the odd
1-cell, while the second factor has the identity as its fold. -/
theorem tensorCoev_pairZ2_ne_coev :
    SkeletalZTwo.val ((pairZ2 1 0 1).tensorCoev (pairZ2 0 0 0) isGrayMonoid_monZ2) ≠
      SkeletalZTwo.val (pairZ2 0 0 0).coev := by
  decide

/-- Value of `tensorEv` (C3 of the source, `e_{A ⊠ B} = e_A ∘ (A ⊠ e_B ⊠ A#)`) on the dual
pairs of `monZ2`: the sum of the folds of the two pairs. -/
theorem val_tensorEv_pairZ2 : ∀ e₁ x₁ y₁ e₂ x₂ y₂ : ZMod 2,
    SkeletalZTwo.val ((pairZ2 e₁ x₁ y₁).tensorEv (pairZ2 e₂ x₂ y₂) isGrayMonoid_monZ2) =
      e₂ + e₁ := by
  decide

/-- Non-example for `tensorEv`: the fold of a tensor product is not the fold of its first
factor alone. -/
theorem tensorEv_pairZ2_ne_ev :
    SkeletalZTwo.val ((pairZ2 0 0 0).tensorEv (pairZ2 1 0 1) isGrayMonoid_monZ2) ≠
      SkeletalZTwo.val (pairZ2 0 0 0).ev := by
  decide

/-- Value of `tensorCuspLeftSwap` on the dual pairs of `monZ2`: the cell is the interchanger of
the fold `e_B` of the second pair with the fold `i_A` of the first, and its label is the
product `e₁ · e₂` of the two folds. It does not see the cusps. -/
theorem lbl_tensorCuspLeftSwap_pairZ2 : ∀ e₁ x₁ y₁ e₂ x₂ y₂ : ZMod 2,
    SkeletalZTwo.Cell.lbl
        ((pairZ2 e₁ x₁ y₁).tensorCuspLeftSwap (pairZ2 e₂ x₂ y₂) isGrayMonoid_monZ2) =
      e₁ * e₂ := by
  decide

/-- Non-example for `tensorCuspLeftSwap`: for two pairs with odd folds the cell is not an
identity 2-cell, since it has label `1` and identities have label `0`; and it is the label of
the cell that the braiding of `monZ2` has on the two folds. -/
theorem lbl_tensorCuspLeftSwap_pairZ2_odd :
    SkeletalZTwo.Cell.lbl
        ((pairZ2 1 0 1).tensorCuspLeftSwap (pairZ2 1 0 1) isGrayMonoid_monZ2) = 1 ∧
      (SkeletalZTwo.braiding.bNat (pairZ2 1 0 1).ev (pairZ2 1 0 1).coev).hom.lbl = 1 := by
  decide

/-- Value of `tensorCuspLeftCusps` on the dual pairs of `monZ2`: the cell `(C_A ⊠ B) ∘ (A ⊠ C_B)`
has the sum of the labels `x₂` and `x₁` of the two left cusps, whatever the folds and the
right cusps. -/
theorem lbl_tensorCuspLeftCusps_pairZ2 : ∀ e₁ x₁ y₁ e₂ x₂ y₂ : ZMod 2,
    SkeletalZTwo.Cell.lbl ((pairZ2 e₁ x₁ y₁).tensorCuspLeftCusps (pairZ2 e₂ x₂ y₂)) =
      x₂ + x₁ := by
  decide

/-- Non-example for `tensorCuspLeftCusps`: the cell is not the left cusp of the second pair
alone. With left cusps labelled `1` and `0` it has label `1`, and the second cusp label `0`. -/
theorem lbl_tensorCuspLeftCusps_pairZ2_ne :
    SkeletalZTwo.Cell.lbl ((pairZ2 0 1 1).tensorCuspLeftCusps (pairZ2 0 0 0)) ≠
      SkeletalZTwo.Cell.lbl (pairZ2 0 0 0).cuspLeft.hom := by
  decide

/-- Value of `tensorCuspRightSwap` on the dual pairs of `monZ2`: the inverse interchanger of the
fold `i_A` of the first pair with the fold `e_B` of the second has label `e₁ · e₂`. -/
theorem lbl_tensorCuspRightSwap_pairZ2 : ∀ e₁ x₁ y₁ e₂ x₂ y₂ : ZMod 2,
    SkeletalZTwo.Cell.lbl
        ((pairZ2 e₁ x₁ y₁).tensorCuspRightSwap (pairZ2 e₂ x₂ y₂) isGrayMonoid_monZ2) =
      e₁ * e₂ := by
  decide

/-- Non-example for `tensorCuspRightSwap`: for two pairs with odd folds the cell is not an
identity 2-cell; with one identity fold it has the label `0` of an identity. -/
theorem lbl_tensorCuspRightSwap_pairZ2_odd :
    SkeletalZTwo.Cell.lbl
        ((pairZ2 1 0 1).tensorCuspRightSwap (pairZ2 1 0 1) isGrayMonoid_monZ2) = 1 ∧
      SkeletalZTwo.Cell.lbl
        ((pairZ2 1 0 1).tensorCuspRightSwap (pairZ2 0 0 0) isGrayMonoid_monZ2) = 0 := by
  decide

/-- Value of `tensorCuspRightCusps` on the dual pairs of `monZ2`: the cell
`(B# ⊠ D_A) ∘ (D_B ⊠ A#)`, read towards the identity, has the sum of the labels `y₂` and `y₁`
of the two right cusps, whatever the folds and the left cusps. -/
theorem lbl_tensorCuspRightCusps_pairZ2 : ∀ e₁ x₁ y₁ e₂ x₂ y₂ : ZMod 2,
    SkeletalZTwo.Cell.lbl ((pairZ2 e₁ x₁ y₁).tensorCuspRightCusps (pairZ2 e₂ x₂ y₂)) =
      y₂ + y₁ := by
  decide

/-- Non-example for `tensorCuspRightCusps`: the cell is not the right cusp of the first pair
alone. -/
theorem lbl_tensorCuspRightCusps_pairZ2_ne :
    SkeletalZTwo.Cell.lbl ((pairZ2 0 0 0).tensorCuspRightCusps (pairZ2 0 1 1)) ≠
      SkeletalZTwo.Cell.lbl (pairZ2 0 0 0).cuspRight.hom := by
  decide

/-- Property tying C3 and C4 of the source to C1: for two coherent dual pairs of `monZ2` (cusp
labels `x` and `x + e`), the dual pair of the tensor product, with fold `tensorEv`, left cusp
`tensorCuspLeftSwap` followed by `tensorCuspLeftCusps` and right cusp `tensorCuspRightSwap`
followed by `tensorCuspRightCusps`, is coherent again: the swallowtail equations pass to tensor
products. -/
theorem isCoherent_tensor_pairZ2 (e₁ x₁ e₂ x₂ : ZMod 2) :
    (pairZ2
      (SkeletalZTwo.val ((pairZ2 e₁ x₁ (x₁ + e₁)).tensorEv (pairZ2 e₂ x₂ (x₂ + e₂))
        isGrayMonoid_monZ2))
      (SkeletalZTwo.Cell.lbl ((pairZ2 e₁ x₁ (x₁ + e₁)).tensorCuspLeftSwap
          (pairZ2 e₂ x₂ (x₂ + e₂)) isGrayMonoid_monZ2) +
        SkeletalZTwo.Cell.lbl ((pairZ2 e₁ x₁ (x₁ + e₁)).tensorCuspLeftCusps
          (pairZ2 e₂ x₂ (x₂ + e₂))))
      (SkeletalZTwo.Cell.lbl ((pairZ2 e₁ x₁ (x₁ + e₁)).tensorCuspRightSwap
          (pairZ2 e₂ x₂ (x₂ + e₂)) isGrayMonoid_monZ2) +
        SkeletalZTwo.Cell.lbl ((pairZ2 e₁ x₁ (x₁ + e₁)).tensorCuspRightCusps
          (pairZ2 e₂ x₂ (x₂ + e₂))))).IsCoherent := by
  rw [isCoherent_pairZ2_iff]
  revert e₁ x₁ e₂ x₂
  decide

/-- Without the interchanger the swallowtail equations would not pass to tensor products: for
two coherent pairs with odd folds, the pair of the tensor product with left cusp
`tensorCuspLeftCusps` alone is not coherent. -/
theorem not_isCoherent_tensor_pairZ2_of_no_swap :
    ¬ (pairZ2
      (SkeletalZTwo.val ((pairZ2 1 0 1).tensorEv (pairZ2 1 0 1) isGrayMonoid_monZ2))
      (SkeletalZTwo.Cell.lbl ((pairZ2 1 0 1).tensorCuspLeftCusps (pairZ2 1 0 1)))
      (SkeletalZTwo.Cell.lbl ((pairZ2 1 0 1).tensorCuspRightSwap
          (pairZ2 1 0 1) isGrayMonoid_monZ2) +
        SkeletalZTwo.Cell.lbl ((pairZ2 1 0 1).tensorCuspRightCusps
          (pairZ2 1 0 1)))).IsCoherent := by
  rw [isCoherent_pairZ2_iff]
  decide

open PrepWitness

/-- The invertible 2-cell of `Vec_{ℤ/4}` with scalar `2` between equal 1-cells; its inverse has
scalar `3`. -/
def twoIso {a b : PtZ4} {f g : a ⟶ b} (h : f = g) : f ≅ g where
  hom := ⟨2, fun h' => absurd h h'⟩
  inv := ⟨3, fun h' => absurd h.symm h'⟩
  hom_inv_id := Cell2.ext (by decide : (2 : ZMod 5) * 3 = 1)
  inv_hom_id := Cell2.ext (by decide : (3 : ZMod 5) * 2 = 1)

/-- In `Vec_{ℤ/4}` the two cusp composites of the folds `g` and `-g` are the identity
1-cell. -/
theorem cuspPath_monZ4 (g : ZMod 4) :
    (show ZMod 4 from
        monZ4.leftCuspPath (L := PtZ4.star) (R := PtZ4.star) (g : Cell1) (-g : Cell1)) = 0 ∧
      (show ZMod 4 from
        monZ4.rightCuspPath (L := PtZ4.star) (R := PtZ4.star) (g : Cell1) (-g : Cell1)) = 0 := by
  revert g
  decide

/-- The dual pair of the object of `Vec_{ℤ/4}` with itself whose folds are `e = g` and
`c = -g`, two different 1-cells unless `g + g = 0`, and whose cusps both have scalar `2`. -/
def foldZ4 (g : ZMod 4) : monZ4.DualPair where
  left := PtZ4.star
  right := PtZ4.star
  ev := (g : Cell1)
  coev := (-g : Cell1)
  cuspLeft := twoIso (cuspPath_monZ4 g).1
  cuspRight := twoIso (cuspPath_monZ4 g).2

/-- Values of `tensorCoev` and `tensorEv` in `Vec_{ℤ/4}`, where the two folds of a pair differ:
`tensorCoev` is the sum of the folds `c = -g` of the two pairs and `tensorEv` the sum of the
folds `e = g`; for `g₁ = 1` and `g₂ = 2` these are the 1-cells `1` and `3`. -/
theorem tensorCoev_tensorEv_foldZ4 : ∀ g₁ g₂ : ZMod 4,
    (show ZMod 4 from (foldZ4 g₁).tensorCoev (foldZ4 g₂) isGrayMonoid_monZ4) = -g₂ + -g₁ ∧
      (show ZMod 4 from (foldZ4 g₁).tensorEv (foldZ4 g₂) isGrayMonoid_monZ4) = g₂ + g₁ := by
  decide

/-- Values of the four cusp cells in `Vec_{ℤ/4}`, where 2-cells compose by multiplying scalars
and the interchanger is trivial: the two cells made of cusps have the product `2 · 2 = 4` of the
scalars of the cusps, and the two cells made of an interchanger have scalar `1`. -/
theorem val_tensorCusp_foldZ4 :
    Cell2.val ((foldZ4 1).tensorCuspLeftCusps (foldZ4 2)) = 4 ∧
      Cell2.val ((foldZ4 1).tensorCuspRightCusps (foldZ4 2)) = 4 ∧
      Cell2.val ((foldZ4 1).tensorCuspLeftSwap (foldZ4 2) isGrayMonoid_monZ4) = 1 ∧
      Cell2.val ((foldZ4 1).tensorCuspRightSwap (foldZ4 2) isGrayMonoid_monZ4) = 1 := by
  decide

/-- Values of the 2-cell mates in `Vec_{ℤ/4}`, where tensor product, whiskering and composition
act on scalars by multiplication and structural cells have scalar `1`: a 2-cell and its two mates
have the same scalar, whatever the folds of the pairs and their cusps of scalar `2`. -/
theorem val_mate₂_foldZ4 (g g' : ZMod 4) {u v : PtZ4.star ⟶ PtZ4.star} (x : u ⟶ v) :
    Cell2.val ((foldZ4 g).rightMate₂ (foldZ4 g') (f := u) (g := v) x) = Cell2.val x ∧
      Cell2.val ((foldZ4 g).leftMate₂ (foldZ4 g') (f := u) (g := v) x) = Cell2.val x :=
  ⟨(show 1 * (Cell2.val x * 1) = _ from (eq_one_mul_mul_one' _).symm),
    (show 1 * (Cell2.val x * 1) = _ from (eq_one_mul_mul_one' _).symm)⟩

/-- The right mate of the 2-cell of scalar `3` on the identity, between two pairs with different
folds, has scalar `3`: it is neither an identity nor zero. -/
theorem val_rightMate₂_three :
    Cell2.val ((foldZ4 1).rightMate₂ (foldZ4 2) (f := (0 : Cell1)) (g := (0 : Cell1))
      (Cell2.mk 3 fun h => absurd rfl h)) = 3 := by
  decide

/-- Values of the 2-cell mates in `monZ2`, where composition and tensor product add labels: the
right and the left mate of a 2-cell of label `l` have label `l`, whatever the folds of the pairs
and the labels of their cusps, coherent or not. -/
theorem lbl_mate₂_pairZ2 : ∀ e x y e' u l : ZMod 2,
    SkeletalZTwo.Cell.lbl ((pairZ2 e x y).rightMate₂ (pairZ2 e' x y) (f := u) (g := u) ⟨l, rfl⟩)
        = l ∧
      SkeletalZTwo.Cell.lbl ((pairZ2 e x y).leftMate₂ (pairZ2 e' x y) (f := u) (g := u) ⟨l, rfl⟩)
        = l := by
  decide

/-- The right mate of the non-identity 2-cell of the identity 1-cell is non-identity also for a
pair that is not coherent, here the one with identity folds and cusps labelled `1` and `0`. -/
theorem lbl_rightMate₂_pairZ2_incoherent :
    SkeletalZTwo.Cell.lbl ((pairZ2 0 1 0).rightMate₂ (pairZ2 0 0 0) (f := (0 : ZMod 2))
      (g := (0 : ZMod 2)) ⟨1, rfl⟩) = 1 := by
  decide

section TensorCusp

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : MonoidalBicategory B}
  (hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors) (P Q : M.DualPair)

/-- C3 and C4 of the source are well formed in every Gray monoid, for any two dual pairs
`⟨A, A#⟩` and `⟨B, B#⟩`. The folds `tensorEv` and `tensorCoev` are folds of the objects `A ⊠ B`
and `B# ⊠ A#` (C2: the dual of a tensor product is the product of the duals in the opposite
order), so that their cusp composite is an endomorphism of `A ⊠ B`; this composite is the
source of the cell `tensorCuspLeftSwap`, whose target is the source of `tensorCuspLeftCusps`,
whose target is the identity; and the composite of the two cells is invertible. It is the cusp
`C_{A ⊠ B}`. -/
theorem exists_isIso_tensorCuspLeft :
    ∃ (h₁ : _) (h₂ : _) (h₃ : _),
      IsIso (eqToHom h₁ ≫ P.tensorCuspLeftSwap Q hG ≫ eqToHom h₂ ≫ P.tensorCuspLeftCusps Q ≫
        eqToHom h₃ :
          M.leftCuspPath (P.tensorEv Q hG) (P.tensorCoev Q hG) ⟶
            𝟙 (M.tensorObj P.left Q.left)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [MonoidalBicategory.DualPair.tensorEv, MonoidalBicategory.DualPair.tensorCoev,
      MonoidalBicategory.leftCuspPath, id, hG.lApp, hG.rInvApp, hG.assocInvApp,
      PivotalTwist.tensorHom_comp_id (hG := hG), PivotalTwist.tensorHom_id_comp (hG := hG),
      PivotalTwist.tensorHom_id_id (hG := hG), PivotalTwist.tensorHom_eqToHom_id (hG := hG),
      PivotalTwist.tensorHom_id_eqToHom (hG := hG), PivotalTwist.tensorHom_assoc (hG := hG),
      PivotalTwist.tensorHom_id_tensorObj (hG := hG),
      PivotalTwist.tensorHom_id_tensorObj_right (hG := hG), Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc]
  · simp only [MonoidalBicategory.leftCuspPath, id, hG.lApp, hG.rInvApp, hG.assocInvApp,
      PivotalTwist.tensorHom_comp_id (hG := hG), PivotalTwist.tensorHom_id_comp (hG := hG),
      PivotalTwist.tensorHom_id_id (hG := hG), PivotalTwist.tensorHom_eqToHom_id (hG := hG),
      PivotalTwist.tensorHom_id_eqToHom (hG := hG), PivotalTwist.tensorHom_assoc (hG := hG),
      PivotalTwist.tensorHom_id_tensorObj (hG := hG), Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc, Category.id_comp, Category.comp_id, eqToHom_refl]
  · rw [PivotalTwist.tensorHom_id_id (hG := hG), Category.id_comp]
  · unfold MonoidalBicategory.DualPair.tensorCuspLeftSwap
      MonoidalBicategory.DualPair.tensorCuspLeftCusps
    infer_instance

/-- The right-hand half of `exists_isIso_tensorCuspLeft`: in every Gray monoid the cusp composite
of the folds `tensorEv` and `tensorCoev` on the side of the duals is an endomorphism of
`B# ⊠ A#`, and the cell `tensorCuspRightSwap` followed by `tensorCuspRightCusps` is an
invertible 2-cell from it to the identity. It is the cusp `D_{A ⊠ B}`, read towards the
identity. -/
theorem exists_isIso_tensorCuspRight :
    ∃ (h₁ : _) (h₂ : _) (h₃ : _),
      IsIso (eqToHom h₁ ≫ P.tensorCuspRightSwap Q hG ≫ eqToHom h₂ ≫ P.tensorCuspRightCusps Q ≫
        eqToHom h₃ :
          M.rightCuspPath (P.tensorEv Q hG) (P.tensorCoev Q hG) ⟶
            𝟙 (M.tensorObj Q.right P.right)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [MonoidalBicategory.DualPair.tensorEv, MonoidalBicategory.DualPair.tensorCoev,
      MonoidalBicategory.rightCuspPath, id, hG.rApp, hG.lInvApp, hG.assocApp,
      PivotalTwist.tensorHom_comp_id (hG := hG), PivotalTwist.tensorHom_id_comp (hG := hG),
      PivotalTwist.tensorHom_id_id (hG := hG), PivotalTwist.tensorHom_eqToHom_id (hG := hG),
      PivotalTwist.tensorHom_id_eqToHom (hG := hG), PivotalTwist.tensorHom_assoc (hG := hG),
      PivotalTwist.tensorHom_id_tensorObj (hG := hG), Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc, Category.id_comp, Category.comp_id]
  · simp only [MonoidalBicategory.rightCuspPath, id, hG.rApp, hG.lInvApp, hG.assocApp,
      PivotalTwist.tensorHom_comp_id (hG := hG), PivotalTwist.tensorHom_id_comp (hG := hG),
      PivotalTwist.tensorHom_id_id (hG := hG), PivotalTwist.tensorHom_eqToHom_id (hG := hG),
      PivotalTwist.tensorHom_id_eqToHom (hG := hG), PivotalTwist.tensorHom_assoc (hG := hG),
      PivotalTwist.tensorHom_id_tensorObj (hG := hG), Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc, Category.id_comp, eqToHom_refl]
  · rw [PivotalTwist.tensorHom_id_id (hG := hG), Category.id_comp]
  · unfold MonoidalBicategory.DualPair.tensorCuspRightSwap
      MonoidalBicategory.DualPair.tensorCuspRightCusps
    infer_instance

end TensorCusp

/-- In `monZ2` the cusp composites of the folds of a tensor product are the identity 1-cell, as
the cusps `C_{A ⊠ B}` and `D_{A ⊠ B}` of C4 of the source need. -/
theorem val_tensorCuspPath_pairZ2 : ∀ e₁ x₁ y₁ e₂ x₂ y₂ : ZMod 2,
    SkeletalZTwo.val (monZ2.leftCuspPath
        ((pairZ2 e₁ x₁ y₁).tensorEv (pairZ2 e₂ x₂ y₂) isGrayMonoid_monZ2)
        ((pairZ2 e₁ x₁ y₁).tensorCoev (pairZ2 e₂ x₂ y₂) isGrayMonoid_monZ2)) = 0 ∧
      SkeletalZTwo.val (monZ2.rightCuspPath
        ((pairZ2 e₁ x₁ y₁).tensorEv (pairZ2 e₂ x₂ y₂) isGrayMonoid_monZ2)
        ((pairZ2 e₁ x₁ y₁).tensorCoev (pairZ2 e₂ x₂ y₂) isGrayMonoid_monZ2)) = 0 := by
  decide

/-- In `Vec_{ℤ/4}`, where the two folds of a pair are different 1-cells, the cusp composites of
the folds of a tensor product are the identity 1-cell: `tensorEv` and `tensorCoev` cancel. -/
theorem tensorCuspPath_foldZ4 : ∀ g₁ g₂ : ZMod 4,
    (show ZMod 4 from monZ4.leftCuspPath
        ((foldZ4 g₁).tensorEv (foldZ4 g₂) isGrayMonoid_monZ4)
        ((foldZ4 g₁).tensorCoev (foldZ4 g₂) isGrayMonoid_monZ4)) = 0 ∧
      (show ZMod 4 from monZ4.rightCuspPath
        ((foldZ4 g₁).tensorEv (foldZ4 g₂) isGrayMonoid_monZ4)
        ((foldZ4 g₁).tensorCoev (foldZ4 g₂) isGrayMonoid_monZ4)) = 0 := by
  decide

end TensorFolds

section LineZ4

/-- The object of the line model. -/
structure PtL : Type where
  /-- The point. -/
  star ::

/-- The 1-cells of the line model: `ℤ/4` under addition. -/
def CellL : Type := ZMod 4

instance : AddCommGroup CellL := inferInstanceAs (AddCommGroup (ZMod 4))
instance : DecidableEq CellL := inferInstanceAs (DecidableEq (ZMod 4))
instance : Fintype CellL := inferInstanceAs (Fintype (ZMod 4))

/-- The 2-cells `f ⟶ g` of the line model: the elements of `ZMod 5`, between any two 1-cells. -/
@[ext]
structure Line (f g : CellL) : Type where
  /-- The scalar. -/
  val : ZMod 5

/-- The 2-cells of the line model under multiplication. -/
instance : Category CellL where
  Hom := Line
  id _ := ⟨1⟩
  comp x y := ⟨x.val * y.val⟩
  id_comp x := Line.ext (one_mul x.val)
  comp_id x := Line.ext (mul_one x.val)
  assoc x y z := Line.ext (mul_assoc x.val y.val z.val)

/-- The 2-cell `1` between two 1-cells of the line model, an isomorphism. -/
def lineIso (f g : CellL) : f ≅ g where
  hom := ⟨1⟩
  inv := ⟨1⟩
  hom_inv_id := Line.ext (mul_one 1)
  inv_hom_id := Line.ext (mul_one 1)

/-- Left whiskering in the line model: the identity on scalars. -/
def lineWhiskerL (f : CellL) {g h : CellL} (η : g ⟶ h) : (f + g ⟶ f + h) := Line.mk (Line.val η)

/-- Right whiskering in the line model: the identity on scalars. -/
def lineWhiskerR {f g : CellL} (η : f ⟶ g) (h : CellL) : (f + h ⟶ g + h) := Line.mk (Line.val η)

/-- The line model: one object, 1-cells `ℤ/4` composed by addition, a line `ZMod 5` of 2-cells
between any two 1-cells (so that all 1-cells are isomorphic), whiskering the identity on scalars,
all constraints `1`. -/
instance : Bicategory PtL where
  Hom _ _ := CellL
  id _ := (0 : CellL)
  comp f g := (f + g : CellL)
  whiskerLeft f _ _ η := lineWhiskerL f η
  whiskerRight η h := lineWhiskerR η h
  associator f g h := lineIso _ _
  leftUnitor f := lineIso _ _
  rightUnitor f := lineIso _ _
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := by
    apply Line.ext
    exact eq_one_mul_mul_one' (Line.val η)
  comp_whiskerLeft _ _ _ _ η := by
    apply Line.ext
    exact eq_one_mul_mul_one' (Line.val η)
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := by
    apply Line.ext
    exact eq_one_mul_mul_one' (Line.val η)
  whiskerRight_comp η _ _ := by
    apply Line.ext
    exact eq_one_mul_mul_one' (Line.val η)
  whisker_assoc _ _ _ η _ := by
    apply Line.ext
    exact eq_one_mul_mul_one' (Line.val η)
  whisker_exchange η θ := Line.ext (mul_comm (Line.val θ) (Line.val η))
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance (a b : PtL) : AddCommGroup (a ⟶ b) := inferInstanceAs (AddCommGroup CellL)

variable {a b c d : PtL} {f g h : a ⟶ b}

theorem lval_comp (x : f ⟶ g) (y : g ⟶ h) : Line.val (x ≫ y) = x.val * y.val := rfl
theorem lval_id (f : a ⟶ b) : Line.val (𝟙 f) = 1 := rfl
theorem lval_whiskerLeft (f : c ⟶ a) (x : g ⟶ h) : Line.val (f ◁ x) = x.val := rfl
theorem lval_whiskerRight (x : f ⟶ g) (h : b ⟶ c) : Line.val (x ▷ h) = x.val := rfl
theorem lval_eqToHom (e : f = g) : Line.val (eqToHom e) = 1 := by subst e; rfl
theorem lval_associator_hom (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Line.val (α_ f g h).hom = 1 := rfl
theorem lval_associator_inv (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Line.val (α_ f g h).inv = 1 := rfl
theorem lval_leftUnitor_hom (f : a ⟶ b) : Line.val (λ_ f).hom = 1 := rfl
theorem lval_leftUnitor_inv (f : a ⟶ b) : Line.val (λ_ f).inv = 1 := rfl
theorem lval_rightUnitor_hom (f : a ⟶ b) : Line.val (ρ_ f).hom = 1 := rfl
theorem lval_rightUnitor_inv (f : a ⟶ b) : Line.val (ρ_ f).inv = 1 := rfl

/-- In the line model any two 1-cells `f`, `g` are adjoint, with unit `u` and counit `c`
whenever `u * c = 1`. -/
def adjLine (f : a ⟶ b) (g : b ⟶ a) (u c : ZMod 5) (huc : u * c = 1) : f ⊣ g where
  unit := ⟨u⟩
  counit := ⟨c⟩
  left_triangle := Line.ext (by
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, Iso.trans_hom,
      Iso.refl_hom, whiskerRightIso_hom, lval_id, lval_associator_hom, lval_leftUnitor_hom,
      lval_rightUnitor_inv, lval_comp, lval_whiskerLeft, lval_whiskerRight]
    simp only [one_mul, mul_one]
    exact huc)
  right_triangle := Line.ext (by
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, lval_id, lval_associator_inv,
      lval_leftUnitor_inv, lval_rightUnitor_hom, lval_comp, lval_whiskerLeft, lval_whiskerRight]
    simp only [one_mul, mul_one]
    exact huc)

/-- The value of a mate in the line model: unit, 2-cell and counit multiply. -/
theorem lval_conjugateEquiv {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : l₂ ⟶ l₁) :
    Line.val (conjugateEquiv adj₁ adj₂ α) =
      Line.val adj₂.unit * Line.val α * Line.val adj₁.counit := by
  rw [conjugateEquiv_apply']
  simp only [lval_comp, lval_whiskerLeft, lval_whiskerRight, lval_associator_inv,
    lval_leftUnitor_hom, lval_rightUnitor_inv, one_mul, mul_one, mul_assoc]

/-- The character `χ(g) = 2 ^ g` on the 1-cells of the line model. -/
def chiL (g : CellL) : ZMod 5 := 2 ^ (show ZMod 4 from g).val

theorem chiL_mul_chiL_neg : ∀ g : CellL, chiL g * chiL (-g) = 1 := by decide
theorem chiL_add : ∀ g h : CellL, chiL (g + h) = chiL g * chiL h := by decide
theorem chiL_zero : chiL 0 = 1 := by decide

/-- A planar pivotal structure of the line model: every 1-cell is its own chosen adjoint, with
unit `χ(g)` and counit `χ(g)⁻¹`. -/
def pivLine : PlanarPivotal PtL where
  dual f := f
  adj f := adjLine f f (chiL f) (chiL (-f)) (chiL_mul_chiL_neg f)
  dual_id _ := rfl
  dual_comp f g := add_comm (show CellL from f) g
  unit_id _ := Line.ext (by
    simp only [lval_comp, lval_eqToHom, Bicategory.Adjunction.id, lval_rightUnitor_inv, mul_one,
      adjLine]
    exact chiL_zero)
  counit_id _ := Line.ext (by
    simp only [lval_comp, lval_eqToHom, Bicategory.Adjunction.id, lval_rightUnitor_hom, one_mul,
      adjLine]
    exact (congrArg chiL neg_zero).trans chiL_zero)
  unit_comp f g := Line.ext (by
    simp only [lval_comp, lval_eqToHom, Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit,
      bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left'_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, lval_id,
      lval_associator_hom, lval_associator_inv, lval_leftUnitor_inv, lval_whiskerLeft,
      lval_whiskerRight, mul_one, adjLine]
    rw [one_mul]
    exact chiL_add f g)
  counit_comp f g := Line.ext (by
    simp only [lval_comp, lval_eqToHom, Bicategory.Adjunction.comp,
      Bicategory.Adjunction.compCounit, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.left_iso, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, lval_id, lval_associator_hom, lval_associator_inv,
      lval_leftUnitor_hom, lval_whiskerLeft, lval_whiskerRight, one_mul, adjLine]
    exact (congrArg chiL (neg_add (show CellL from f) g)).trans (chiL_add _ _))
  dual_dual _ := rfl
  mate_eq {_ _ f g} α := by
    rw [Equiv.eq_symm_apply]
    apply Line.ext
    rw [lval_conjugateEquiv, lval_conjugateEquiv]
    simp only [lval_comp, lval_eqToHom, adjLine, one_mul, mul_one]
    linear_combination (Line.val α * chiL g * chiL (-g)) * chiL_mul_chiL_neg f +
      Line.val α * chiL_mul_chiL_neg g

/-- The 1-cell `1 ∈ ℤ/4` of the line model. -/
def oneL : PtL.star ⟶ PtL.star := (1 : ZMod 4)

/-- The unit of the 1-cell `1` in `pivLine` is `χ(1) = 2`, not `1`. -/
theorem val_unit_pivLine_one : Line.val (pivLine.adj oneL).unit = 2 := rfl

/-- The units of a planar pivotal structure of the line model depend on the 1-cell alone. -/
theorem lval_unit_congr (P : PlanarPivotal PtL) {f g : a ⟶ b} (e : f = g) :
    Line.val (P.adj f).unit = Line.val (P.adj g).unit := by
  subst e; rfl

/-- The cusp equation in the line model: unit times counit is `1`. -/
theorem lval_unit_mul_counit {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    Line.val adj.unit * Line.val adj.counit = 1 := by
  have h := congrArg Line.val adj.left_triangle
  simpa only [leftZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, Iso.trans_hom,
    Iso.refl_hom, whiskerRightIso_hom, lval_id, lval_associator_hom, lval_leftUnitor_hom,
    lval_rightUnitor_inv, lval_comp, lval_whiskerLeft, lval_whiskerRight, one_mul, mul_one]
    using h

/-- C3 in value form: for every planar pivotal structure of the line model the units are
multiplicative, `η_{f ≫ g} = η_f · η_g`. -/
theorem planarPivotal_line_unit_comp (P : PlanarPivotal PtL) (f g : PtL.star ⟶ PtL.star) :
    Line.val (P.adj (f ≫ g)).unit = Line.val (P.adj f).unit * Line.val (P.adj g).unit := by
  have h := congrArg Line.val (P.unit_comp f g)
  simpa only [lval_comp, lval_eqToHom, Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit,
    bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, lval_id,
    lval_associator_hom, lval_associator_inv, lval_leftUnitor_inv, lval_whiskerLeft,
    lval_whiskerRight, mul_one, one_mul] using h

/-- C5 in value form: in the line model every 1-cell `f` has an invertible 2-cell to the identity,
and the agreement of its two mates forces the chosen adjoint `f*` to have the unit of `f`:
`η_{f*} = η_f` for every planar pivotal structure. -/
theorem planarPivotal_line_unit_dual (P : PlanarPivotal PtL) (f : PtL.star ⟶ PtL.star) :
    Line.val (P.adj (P.dual f)).unit = Line.val (P.adj f).unit := by
  have hu0 : Line.val (P.adj (𝟙 PtL.star)).unit = 1 := by
    have h := congrArg Line.val (P.unit_id PtL.star)
    simpa only [lval_comp, lval_eqToHom, Bicategory.Adjunction.id, lval_rightUnitor_inv, mul_one]
      using h
  have hc0 : Line.val (P.adj (𝟙 PtL.star)).counit = 1 := by
    have h := congrArg Line.val (P.counit_id PtL.star)
    simpa only [lval_comp, lval_eqToHom, Bicategory.Adjunction.id, lval_rightUnitor_hom, one_mul]
      using h
  have hd0 : Line.val (P.adj (P.dual (𝟙 PtL.star))).unit = 1 :=
    (lval_unit_congr P (P.dual_id PtL.star)).trans hu0
  have hm := P.mate_eq (f := f) (g := 𝟙 PtL.star) ⟨1⟩
  rw [Equiv.eq_symm_apply] at hm
  have hv := congrArg Line.val hm
  rw [lval_conjugateEquiv, lval_conjugateEquiv] at hv
  simp only [lval_comp, lval_eqToHom, hd0, hc0, one_mul, mul_one] at hv
  have hz := lval_unit_mul_counit (P.adj (P.dual f))
  linear_combination Line.val (P.adj f).unit * hz - Line.val (P.adj (P.dual f)).unit * hv

/-- Non-instance: the recipe of `Vec_{ℤ/4}`, chosen adjoint `-g` with unit `χ(g)`, is no planar
pivotal structure of the line model: there the 2-cell `1 : g ⟶ 𝟙` has two mates, which differ. -/
theorem not_exists_planarPivotal_line_neg_chi :
    ¬ ∃ P : PlanarPivotal PtL, ∀ f : PtL.star ⟶ PtL.star,
      P.dual f = -f ∧ Line.val (P.adj f).unit = chiL f := by
  rintro ⟨P, hP⟩
  have h := planarPivotal_line_unit_dual P oneL
  rw [lval_unit_congr P (hP oneL).1, (hP (-oneL)).2, (hP oneL).2] at h
  revert h
  decide

end LineZ4

section CompositeDimension

open IntegerModel

/-- In the bicategory of integers the value of the unit chosen for a 1-cell depends on the 1-cell
alone. -/
theorem val_unit_congr_int (P : PlanarPivotal GModel.{0}) {a b : GModel.{0}} {h h' : a ⟶ b}
    (e : h = h') : IntegerModel.val (P.adj h).unit = IntegerModel.val (P.adj h').unit := by
  subst e; rfl

/-- The dimension of a composite: in the bicategory of integers, where 2-cells compose by
addition, the left planar trace of the identity 2-cell of `f ≫ g` is the sum of those of `f` and
of `g`, for every planar pivotal structure. The chosen adjoint of the composite is the composite
of the chosen adjoints in the opposite order, and the units of `f ≫ g` and of `g* ≫ f*` are
the composites of those of the factors. -/
theorem val_leftTrace_id_comp_int (P : PlanarPivotal GModel.{0}) {a b c : GModel.{0}}
    (f : a ⟶ b) (g : b ⟶ c) :
    IntegerModel.val (P.leftTrace (𝟙 (f ≫ g))) =
      IntegerModel.val (P.leftTrace (𝟙 f)) + IntegerModel.val (P.leftTrace (𝟙 g)) := by
  have hl : ∀ {x y : GModel.{0}} (h : x ⟶ y), IntegerModel.val (P.leftTrace (𝟙 h)) =
      IntegerModel.val (P.adj h).unit - IntegerModel.val (P.adj (P.dual h)).unit := by
    intro x y h
    unfold PlanarPivotal.leftTrace
    rw [IntegerModel.val_comp, IntegerModel.val_comp, IntegerModel.val_comp,
      IntegerModel.val_eqToHom, IntegerModel.val_whiskerRight, val_counit]
    show _ + (0 + (0 + _)) = _
    omega
  have hu : ∀ {x y z : GModel.{0}} (h : x ⟶ y) (k : y ⟶ z),
      IntegerModel.val (P.adj (h ≫ k)).unit =
        IntegerModel.val (P.adj h).unit + IntegerModel.val (P.adj k).unit := by
    intro x y z h k
    have e := congrArg IntegerModel.val (P.unit_comp h k)
    rw [IntegerModel.val_comp, IntegerModel.val_eqToHom, val_comp_unit, add_zero] at e
    exact e
  rw [hl, hl, hl, hu, val_unit_congr_int P (P.dual_comp f g), hu]
  ring

/-- The dimension of a composite on the other side: the right planar trace of the identity
2-cell of `f ≫ g` is the sum of those of `f` and of `g`, for every planar pivotal structure of
the bicategory of integers. -/
theorem val_rightTrace_id_comp_int (P : PlanarPivotal GModel.{0}) {a b c : GModel.{0}}
    (f : a ⟶ b) (g : b ⟶ c) :
    IntegerModel.val (P.rightTrace (𝟙 (f ≫ g))) =
      IntegerModel.val (P.rightTrace (𝟙 f)) + IntegerModel.val (P.rightTrace (𝟙 g)) := by
  have hr : ∀ {x y : GModel.{0}} (h : x ⟶ y), IntegerModel.val (P.rightTrace (𝟙 h)) =
      IntegerModel.val (P.adj (P.dual h)).unit - IntegerModel.val (P.adj h).unit := by
    intro x y h
    unfold PlanarPivotal.rightTrace
    rw [IntegerModel.val_comp, IntegerModel.val_comp, IntegerModel.val_comp,
      IntegerModel.val_eqToHom, IntegerModel.val_whiskerLeft, val_counit]
    show _ + (0 + (0 + _)) = _
    omega
  have hu : ∀ {x y z : GModel.{0}} (h : x ⟶ y) (k : y ⟶ z),
      IntegerModel.val (P.adj (h ≫ k)).unit =
        IntegerModel.val (P.adj h).unit + IntegerModel.val (P.adj k).unit := by
    intro x y z h k
    have e := congrArg IntegerModel.val (P.unit_comp h k)
    rw [IntegerModel.val_comp, IntegerModel.val_eqToHom, val_comp_unit, add_zero] at e
    exact e
  rw [hr, hr, hr, hu, val_unit_congr_int P (P.dual_comp f g), hu]
  ring

end CompositeDimension

open PrepWitness in
/-- In `Vec_{ℤ/4}` the surface twist of the 1-cell `1` is the scalar `4 = χ(2)`, not `1`: the
pivotal units enter it. -/
theorem surfaceTwist_z4_one :
    Cell2.val (MonoidalBicategory.DualPair.surfaceTwist isGrayMonoid_monZ4 mpZ4 pivMonZ4.pair
      pivMonZ4.pair_left pivMonZ4.pair_right_right pivMonZ4.dual_ev oneZ4) = 4 := by
  rfl

open PrepWitness in
/-- The surface twist of the identity is `1`. -/
theorem surfaceTwist_z4_id :
    Cell2.val (MonoidalBicategory.DualPair.surfaceTwist isGrayMonoid_monZ4 mpZ4 pivMonZ4.pair
      pivMonZ4.pair_left pivMonZ4.pair_right_right pivMonZ4.dual_ev (𝟙 PtZ4.star)) = 1 := by
  rfl

section MateValues

open PrepWitness

/-- Values of the right mate in `Vec_{ℤ/4}`: between pairs with folds `g` and `g'` the mate of
the 1-cell `f` is `-g + f + g'`: the coevaluation of the first pair, `f`, and the evaluation of
the second. With the two pairs exchanged it would be `f + g - g'`. -/
theorem rightMate_foldZ4 : ∀ g g' f : ZMod 4,
    (show ZMod 4 from (foldZ4 g).rightMate (foldZ4 g') (f : Cell1)) = f - g + g' := by decide

/-- Values of the left mate in `Vec_{ℤ/4}`: the coevaluation of the first pair, `f`, and the
evaluation of the second. -/
theorem leftMate_foldZ4 : ∀ g g' f : ZMod 4,
    (show ZMod 4 from (foldZ4 g).leftMate (foldZ4 g') (f : Cell1)) = f - g + g' := by decide

/-- The right mate reverses composition in `Vec_{ℤ/4}`: `(f ≫ f')# = f'# ≫ f#`, whatever the
folds of the three pairs. -/
theorem rightMate_comp_foldZ4 : ∀ g g' g'' f f' : ZMod 4,
    (show ZMod 4 from (foldZ4 g).rightMate (foldZ4 g'') ((f + f' : ZMod 4) : Cell1)) =
    (show ZMod 4 from (foldZ4 g').rightMate (foldZ4 g'') (f' : Cell1)) +
      (show ZMod 4 from (foldZ4 g).rightMate (foldZ4 g') (f : Cell1)) := by decide

/-- The planar dual carries left mates to right mates of the dual, for pairs with different
folds. -/
theorem dual_mate_foldZ4 (g g' : ZMod 4) (f : PtZ4.star ⟶ PtZ4.star) :
    mpZ4.dual ((foldZ4 g).leftMate (foldZ4 g') f) = (foldZ4 g').rightMate (foldZ4 g) (mpZ4.dual f) := by
  revert g g' f
  show ∀ (g g' : ZMod 4) (f : Cell1), @Eq Cell1 _ _
  decide

/-- The surface twist for a chosen pair whose cusps have scalar `2`: both cusps enter through
their inverses, scalar `3`, and the units of the planar structure through `χ(-f)` twice, so
`θ_f = 4 χ(-f)²`; without one of the cusps it would be `3 χ(-f)²`, with one cusp in place of its
inverse `χ(-f)²`. -/
theorem surfaceTwist_foldZ4 : ∀ g f : ZMod 4,
    Cell2.val (MonoidalBicategory.DualPair.surfaceTwist isGrayMonoid_monZ4 mpZ4 (fun _ => foldZ4 g)
      (fun _ => rfl) (fun _ => rfl) (fun _ => by exact (add_zero _).symm) (show PtZ4.star ⟶ PtZ4.star from (f : Cell1))) = 4 * chi (-f) * chi (-f) := by
  decide

/-- The surface twist between two different pairs, the first with cusps `2` and the second with
cusps `1`, is `3 χ(-f) χ(g - f)`: the inverse left cusp of the first pair and the inverse right
cusp of the second. -/
theorem surfaceTwistOfMates_fold_pair : ∀ g f : ZMod 4,
    Cell2.val ((foldZ4 g).surfaceTwistOfMates isGrayMonoid_monZ4 pairZ4 (foldZ4 g) pairZ4 rfl rfl rfl rfl mpZ4 (f : Cell1)
      (by revert g f; show ∀ (g : ZMod 4) (f : Cell1), @Eq Cell1 _ _; decide)) = 3 * chi (-f) * chi (g - f) := by
  decide

end MateValues

section Words

open ChaoticSymmetric

/-- Value of `tensorEv` in the Gray monoid with words as 1-cells: for two pairs with evaluations
the letters `1` and `3` it is the word `3 1`, so the evaluation of the inner pair comes first. -/
theorem tensorEv_word :
    FreeMonoid.toList (elt ((WordFoldModel.pair 1 2).tensorEv (WordFoldModel.pair 3 4)
      WordFoldModel.isGrayMonoid)) = [3, 1] :=
  rfl

/-- Value of `tensorCoev` in the Gray monoid with words as 1-cells: for two pairs with
coevaluations the letters `2` and `4` it is the word `4 2`, so the coevaluation of the outer pair
comes first. -/
theorem tensorCoev_word :
    FreeMonoid.toList (elt ((WordFoldModel.pair 1 2).tensorCoev (WordFoldModel.pair 3 4)
      WordFoldModel.isGrayMonoid)) = [4, 2] :=
  rfl

/-- Value of the right mate in the Gray monoid with words as 1-cells: the coevaluation `2` of the
first pair, the 1-cell `5` and the evaluation `3` of the second pair, in this order. -/
theorem rightMate_word :
    FreeMonoid.toList (elt ((WordFoldModel.pair 1 2).rightMate (WordFoldModel.pair 3 4)
      (cell (FreeMonoid.of 5)))) = [2, 5, 3] :=
  rfl

/-- Value of the left mate in the Gray monoid with words as 1-cells: the coevaluation `2` of the
first pair, the 1-cell `5` and the evaluation `3` of the second pair, in this order. -/
theorem leftMate_word :
    FreeMonoid.toList (elt ((WordFoldModel.pair 1 2).leftMate (WordFoldModel.pair 3 4)
      (cell (FreeMonoid.of 5)))) = [2, 5, 3] :=
  rfl

end Words

end CategoryTheory.Bicategory.PivotalSanity
