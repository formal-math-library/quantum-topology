/-
The one-object monoidal bicategory of `ℤ/4`-graded lines over `𝔽₅`, with a pivotal structure
twisted by a character.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.CategoryTheory.Bicategory.Linear.Presemisimple
import Canon.CategoryTheory.Bicategory.Pivotal
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Mathlib.Algebra.Field.ZMod
import Mathlib.CategoryTheory.Simple
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A pivotal monoidal bicategory with one object: `ℤ/4`-graded lines over `𝔽₅`

The bicategory has one object, the elements of `ℤ/4` as 1-morphisms, composed by addition, and a
scalar of `𝔽₅` as 2-morphism between equal 1-morphisms (only zero between different ones).  The
tensor product adds 1-morphisms and multiplies scalars, so this is a Gray monoid.  Its duality
data are twisted by the character `χ(g) = 2 ^ g` of `ℤ/4`, which makes the traces of the pivotal
structure non-trivial scalars.

## Main definitions and results

* `CategoryTheory.Bicategory.DRCopairingExample.monZ4`: the monoidal bicategory;
* `CategoryTheory.Bicategory.DRCopairingExample.isGrayMonoid_monZ4`: it is a Gray monoid;
* `CategoryTheory.Bicategory.DRCopairingExample.pivMonZ4`: its pivotal structure;
* `CategoryTheory.Bicategory.DRCopairingExample.simple_cell`,
  `CategoryTheory.Bicategory.DRCopairingExample.isSimple_star`: every 1-morphism and the object
  are simple.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod TensorProduct

noncomputable section

namespace CategoryTheory.Bicategory.DRCopairingExample

/-- The one object `∗` of `Vec_{ℤ/4}`. -/
structure Pt : Type where
  /-- The point. -/
  star ::

/-- The 1-cells of `Vec_{ℤ/4}`: `ℤ/4` under addition. -/
def Cell1 : Type := ZMod 4

/-- The 1-cells form the group `ℤ/4`. -/
instance : AddCommGroup Cell1 := inferInstanceAs (AddCommGroup (ZMod 4))
/-- Equality of 1-cells is decidable. -/
instance : DecidableEq Cell1 := inferInstanceAs (DecidableEq (ZMod 4))
/-- There are four 1-cells. -/
instance : Fintype Cell1 := inferInstanceAs (Fintype (ZMod 4))

/-- `5` is prime, so `ZMod 5` is the field `𝔽₅`. -/
instance factPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The 2-cells `f ⟶ g` of `Vec_{ℤ/4}`: scalars of `𝔽₅`, zero unless `f = g`. -/
@[ext]
structure Cell2 (f g : Cell1) : Type where
  /-- The scalar. -/
  val : ZMod 5
  eq_zero : f ≠ g → val = 0

/-- The character `χ : ℤ/4 → 𝔽₅ˣ`, `χ(g) = 2 ^ g`. -/
def chi (g : Cell1) : ZMod 5 := 2 ^ (show ZMod 4 from g).val

/-- `χ(g) χ(-g) = 1`. -/
theorem chi_mul_chi_neg : ∀ g : Cell1, chi g * chi (-g) = 1 := by decide

/-- `χ` is a character: `χ(g + h) = χ(g) χ(h)`. -/
theorem chi_add : ∀ g h : Cell1, chi (g + h) = chi g * chi h := by decide

/-- `χ(0) = 1`. -/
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

/-- `x = 1 · (x · 1)` in `𝔽₅`, the scalar form of the whiskering laws. -/
theorem eq_one_mul_mul_one (x : ZMod 5) : x = 1 * (x * 1) := by rw [one_mul, mul_one]

/-- `Vec_{ℤ/4}`: one object, 1-cells `ℤ/4`, 2-cells `Cell2`, all constraints `1`. -/
instance : Bicategory Pt where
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
  id_whiskerLeft η := Cell2.ext (eq_one_mul_mul_one (Cell2.val η))
  comp_whiskerLeft _ _ _ _ η := Cell2.ext (eq_one_mul_mul_one (Cell2.val η))
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := Cell2.ext (eq_one_mul_mul_one (Cell2.val η))
  whiskerRight_comp η _ _ := Cell2.ext (eq_one_mul_mul_one (Cell2.val η))
  whisker_assoc _ _ _ η _ := Cell2.ext (eq_one_mul_mul_one (Cell2.val η))
  whisker_exchange η θ := Cell2.ext (mul_comm (Cell2.val θ) (Cell2.val η))
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- The 1-cells `∗ ⟶ ∗` form the group `ℤ/4`. -/
instance (a b : Pt) : AddCommGroup (a ⟶ b) := inferInstanceAs (AddCommGroup Cell1)

section Vals

variable {a b c d : Pt} {f g h : a ⟶ b}

/-- Vertical composition multiplies scalars. -/
theorem val_comp (x : f ⟶ g) (y : g ⟶ h) : Cell2.val (x ≫ y) = x.val * y.val := rfl
/-- An identity 2-cell has scalar `1`. -/
theorem val_id (f : a ⟶ b) : Cell2.val (𝟙 f) = 1 := rfl
/-- Left whiskering keeps the scalar. -/
theorem val_whiskerLeft (f : c ⟶ a) (x : g ⟶ h) : Cell2.val (f ◁ x) = x.val := rfl
/-- Right whiskering keeps the scalar. -/
theorem val_whiskerRight (x : f ⟶ g) (h : b ⟶ c) : Cell2.val (x ▷ h) = x.val := rfl
/-- A 2-cell `eqToHom` has scalar `1`. -/
theorem val_eqToHom (e : f = g) : Cell2.val (eqToHom e) = 1 := by subst e; rfl
/-- The associator has scalar `1`. -/
theorem val_associator_hom (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Cell2.val (α_ f g h).hom = 1 := rfl
/-- The inverse associator has scalar `1`. -/
theorem val_associator_inv (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Cell2.val (α_ f g h).inv = 1 := rfl
/-- The left unitor has scalar `1`. -/
theorem val_leftUnitor_hom (f : a ⟶ b) : Cell2.val (λ_ f).hom = 1 := rfl
/-- The inverse left unitor has scalar `1`. -/
theorem val_leftUnitor_inv (f : a ⟶ b) : Cell2.val (λ_ f).inv = 1 := rfl
/-- The right unitor has scalar `1`. -/
theorem val_rightUnitor_hom (f : a ⟶ b) : Cell2.val (ρ_ f).hom = 1 := rfl
/-- The inverse right unitor has scalar `1`. -/
theorem val_rightUnitor_inv (f : a ⟶ b) : Cell2.val (ρ_ f).inv = 1 := rfl
/-- The identity 1-cell is `0 ∈ ℤ/4`. -/
theorem id_eq_zero (a : Pt) : 𝟙 a = (0 : a ⟶ a) := rfl

end Vals

/-- `Vec_{ℤ/4}` is a strict 2-category. -/
instance : Bicategory.Strict Pt where
  id_comp := zero_add
  comp_id := add_zero
  assoc := add_assoc
  leftUnitor_eqToIso _ := Iso.ext (Cell2.ext (by rw [eqToIso.hom, val_eqToHom]; rfl))
  rightUnitor_eqToIso _ := Iso.ext (Cell2.ext (by rw [eqToIso.hom, val_eqToHom]; rfl))
  associator_eqToIso _ _ _ := Iso.ext (Cell2.ext (by rw [eqToIso.hom, val_eqToHom]; rfl))

section Linear

variable {f g : Cell1}

/-- The zero 2-cell, scalar `0`. -/
instance : Zero (Cell2 f g) := ⟨⟨0, fun _ => rfl⟩⟩

/-- The sum of 2-cells adds scalars. -/
instance : Add (Cell2 f g) :=
  ⟨fun x y => ⟨x.val + y.val, fun h => by rw [x.eq_zero h, y.eq_zero h, add_zero]⟩⟩

/-- The negative of a 2-cell negates its scalar. -/
instance : Neg (Cell2 f g) := ⟨fun x => ⟨-x.val, fun h => by rw [x.eq_zero h, neg_zero]⟩⟩

/-- The difference of 2-cells subtracts scalars. -/
instance : Sub (Cell2 f g) :=
  ⟨fun x y => ⟨x.val - y.val, fun h => by rw [x.eq_zero h, y.eq_zero h, sub_zero]⟩⟩

/-- Natural multiples of 2-cells. -/
instance : SMul ℕ (Cell2 f g) :=
  ⟨fun n x => ⟨n • x.val, fun h => by rw [x.eq_zero h, smul_zero]⟩⟩

/-- Integer multiples of 2-cells. -/
instance : SMul ℤ (Cell2 f g) :=
  ⟨fun n x => ⟨n • x.val, fun h => by rw [x.eq_zero h, smul_zero]⟩⟩

/-- `𝔽₅`-multiples of 2-cells. -/
instance : SMul (ZMod 5) (Cell2 f g) :=
  ⟨fun r x => ⟨r * x.val, fun h => by rw [x.eq_zero h, mul_zero]⟩⟩

/-- A 2-cell is determined by its scalar. -/
theorem val_injective : Function.Injective (Cell2.val : Cell2 f g → ZMod 5) :=
  fun _ _ h => Cell2.ext h

/-- The 2-cells `f ⟶ g` form an abelian group, a subgroup of `𝔽₅`. -/
instance : AddCommGroup (Cell2 f g) :=
  val_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The scalar of a 2-cell, as an additive map. -/
def valAddHom : Cell2 f g →+ ZMod 5 := ⟨⟨Cell2.val, rfl⟩, fun _ _ => rfl⟩

/-- The 2-cells `f ⟶ g` form an `𝔽₅`-vector space: `𝔽₅` if `f = g`, else `0`. -/
instance : Module (ZMod 5) (Cell2 f g) :=
  val_injective.module (ZMod 5) valAddHom (fun _ _ => rfl)

/-- The scalar of a sum is the sum of the scalars. -/
theorem val_add (x y : Cell2 f g) : (x + y).val = x.val + y.val := rfl

/-- The scalar of `r • x` is `r` times the scalar of `x`. -/
theorem val_smul (r : ZMod 5) (x : Cell2 f g) : (r • x).val = r * x.val := rfl

/-- The scalar of a 2-cell, as an `𝔽₅`-linear map; it is injective. -/
def valLinear : Cell2 f g →ₗ[ZMod 5] ZMod 5 := ⟨⟨Cell2.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- The 2-cells `f ⟶ g` form a finite-dimensional space (of dimension at most `1`). -/
instance : FiniteDimensional (ZMod 5) (Cell2 f g) :=
  FiniteDimensional.of_injective (valLinear (f := f) (g := g)) val_injective

/-- Composition of 2-cells, the product of scalars, is biadditive. -/
instance : Preadditive Cell1 where
  homGroup f g := inferInstanceAs (AddCommGroup (Cell2 f g))
  add_comp _ _ _ _ _ _ := Cell2.ext (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := Cell2.ext (mul_add _ _ _)

/-- Composition of 2-cells is `𝔽₅`-bilinear. -/
instance : Linear (ZMod 5) Cell1 where
  homModule f g := inferInstanceAs (Module (ZMod 5) (Cell2 f g))
  smul_comp _ _ _ _ _ _ := Cell2.ext (mul_assoc _ _ _)
  comp_smul _ _ _ _ _ _ := Cell2.ext (mul_left_comm _ _ _)

/-- The hom category `Hom(∗, ∗)` is preadditive. -/
instance (a b : Pt) : Preadditive (a ⟶ b) := inferInstanceAs (Preadditive Cell1)

/-- The hom category `Hom(∗, ∗)` is `𝔽₅`-linear. -/
instance (a b : Pt) : Linear (ZMod 5) (a ⟶ b) := inferInstanceAs (Linear (ZMod 5) Cell1)

/-- `Vec_{ℤ/4}` over `𝔽₅` is a linear 2-category: Hom-finite, and whiskering, the identity on
scalars, is linear. -/
instance : LocallyLinear (ZMod 5) Pt where
  homFinite _ _ := ⟨fun f g => inferInstanceAs (FiniteDimensional (ZMod 5) (Cell2 f g))⟩
  whiskerLeft_add _ _ _ _ _ := rfl
  whiskerLeft_smul _ _ _ _ _ := rfl
  add_whiskerRight _ _ _ := rfl
  smul_whiskerRight _ _ _ := rfl

end Linear

section Pivotal

variable {a b : Pt}

/-- The unit `η_f = χ(f) : 𝟙 ⟶ f ≫ (-f)`. -/
def unitZ4 (f : a ⟶ b) : 𝟙 a ⟶ f ≫ (-f : b ⟶ a) :=
  Cell2.mk (chi f) (fun h => absurd (add_neg_cancel (show Cell1 from f)).symm h)

/-- The counit `ε_f = χ(-f) = χ(f)⁻¹ : (-f) ≫ f ⟶ 𝟙`. -/
def counitZ4 (f : a ⟶ b) : (-f : b ⟶ a) ≫ f ⟶ 𝟙 b :=
  Cell2.mk (chi (-f)) (fun h => absurd (neg_add_cancel (show Cell1 from f)) h)

/-- The unit of `f ⊣ -f` has scalar `χ(f)`. -/
theorem val_unitZ4 (f : a ⟶ b) : Cell2.val (unitZ4 f) = chi f := rfl
/-- The counit of `f ⊣ -f` has scalar `χ(-f)`. -/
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

end Pivotal

/-- The planar pivotal structure of `Vec_{ℤ/4}`: `g* = -g`, `η_g = χ(g)`, `ε_g = χ(g)⁻¹`. -/
def pivZ4 : PlanarPivotal Pt where
  dual f := -f
  adj f := adjZ4 f
  dual_id _ := neg_zero
  dual_comp f g := neg_add_rev f g
  unit_id _ := Cell2.ext (by
    simp only [val_comp, val_eqToHom, Bicategory.Adjunction.id, val_rightUnitor_inv, mul_one,
      adjZ4, val_unitZ4, id_eq_zero]
    exact chi_zero)
  counit_id _ := Cell2.ext (by
    simp only [val_comp, val_eqToHom, Bicategory.Adjunction.id, val_rightUnitor_hom, one_mul,
      adjZ4, val_counitZ4, id_eq_zero]
    exact (congrArg chi neg_zero).trans chi_zero)
  unit_comp f g := Cell2.ext (by
    simp only [val_comp, val_eqToHom, Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit,
      bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left'_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, val_id,
      val_associator_hom, val_associator_inv, val_leftUnitor_inv, val_whiskerLeft,
      val_whiskerRight, mul_one, adjZ4, val_unitZ4]
    rw [one_mul]
    exact chi_add f g)
  counit_comp f g := Cell2.ext (by
    simp only [val_comp, val_eqToHom, Bicategory.Adjunction.comp,
      Bicategory.Adjunction.compCounit, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.left_iso, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, val_id, val_associator_hom, val_associator_inv,
      val_leftUnitor_hom, val_whiskerLeft, val_whiskerRight, one_mul, adjZ4, val_counitZ4]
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

/-- The structural 2-cell `oneIso` has scalar `1`. -/
theorem val_oneIso_hom {a b : Pt} {f g : a ⟶ b} (h : f = g) : Cell2.val (oneIso h).hom = 1 :=
  rfl

/-- `χ(0 + f) = χ(f)`. -/
theorem chi_zero_add (f : Cell1) : chi (0 + f) = chi f := congrArg chi (zero_add f)
/-- `χ(f + 0) = χ(f)`. -/
theorem chi_add_zero (f : Cell1) : chi (f + 0) = chi f := congrArg chi (add_zero f)

/-- A 2-cell of scalar `1` is an endomorphism: `f ⟶ g` is zero unless `f = g`. -/
theorem eq_of_val_eq_one {a b : Pt} {f g : a ⟶ b} (x : f ⟶ g) (hx : Cell2.val x = 1) : f = g :=
  by_contra fun h => absurd ((Cell2.eq_zero x h).symm.trans hx) (by decide)

/-- An invertible 2-cell of scalar `1` is an `eqToIso`. -/
theorem exists_eq_eqToIso {a b : Pt} {f g : a ⟶ b} (i : f ≅ g) (hi : Cell2.val i.hom = 1) :
    ∃ e, i = eqToIso e :=
  ⟨eq_of_val_eq_one i.hom hi, Iso.ext (Cell2.ext (by rw [hi, eqToIso.hom, val_eqToHom]))⟩

/-- The tensor `(f, g) ↦ f + g`, `(a, b) ↦ a · b`, all constraints `1`. -/
def tensorZ4 : Pt × Pt ⥤ᵖ Pt where
  obj _ := Pt.star
  map f := (f.1 + f.2 : Cell1)
  map₂ {_ _ f g} η := Cell2.mk (Cell2.val η.1 * Cell2.val η.2) (fun h => by
    by_cases h1 : f.1 = g.1
    · rw [Cell2.eq_zero η.2 (fun h2 => h (by rw [h1, h2])), mul_zero]
    · rw [Cell2.eq_zero η.1 h1, zero_mul])
  map₂_id := by intros; exact Cell2.ext (one_mul 1)
  map₂_comp := by intros; exact Cell2.ext (mul_mul_mul_comm _ _ _ _)
  mapId _ := oneIso (add_zero _)
  mapComp f g := oneIso (add_add_add_comm f.1 g.1 f.2 g.2)
  map₂_whisker_left := by intros; exact Cell2.ext (eq_one_mul_mul_one _)
  map₂_whisker_right := by intros; exact Cell2.ext (eq_one_mul_mul_one _)
  map₂_associator := by intros; exact Cell2.ext rfl
  map₂_left_unitor := by intros; exact Cell2.ext rfl
  map₂_right_unitor := by intros; exact Cell2.ext rfl

section Scalar

universe w v u

variable {X : Type u} [Bicategory.{w, v} X]

/-- A homomorphism into `Vec_{ℤ/4}` is *scalar* if its unit and composition cells are `1`. -/
structure IsScalar (F : X ⥤ᵖ Pt) : Prop where
  mapId (x : X) : Cell2.val (F.mapId x).hom = 1
  mapComp {x y z : X} (f : x ⟶ y) (g : y ⟶ z) : Cell2.val (F.mapComp f g).hom = 1

/-- The strong transformation with identity components and naturality cells `1` between two
scalar homomorphisms agreeing on 1-cells and on the scalars of 2-cells. -/
def scalarTrans (F G : X ⥤ᵖ Pt) (hF : IsScalar F) (hG : IsScalar G)
    (hmap : ∀ {x y : X} (f : x ⟶ y), (F.map f : Cell1) = G.map f)
    (hmap₂ : ∀ {x y : X} {f g : x ⟶ y} (η : f ⟶ g),
      Cell2.val (F.map₂ η) = Cell2.val (G.map₂ η)) :
    F ⟶ G where
  app _ := (0 : Cell1)
  naturality f :=
    oneIso (show (F.map f : Cell1) + 0 = 0 + G.map f by rw [add_zero, zero_add, hmap])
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
def scalarEquiv (F G : X ⥤ᵖ Pt) (hF : IsScalar F) (hG : IsScalar G)
    (hmap : ∀ {x y : X} (f : x ⟶ y), (F.map f : Cell1) = G.map f)
    (hmap₂ : ∀ {x y : X} {f g : x ⟶ y} (η : f ⟶ g),
      Cell2.val (F.map₂ η) = Cell2.val (G.map₂ η)) :
    F ≌ G where
  hom := scalarTrans F G hF hG hmap hmap₂
  inv := scalarTrans G F hG hF (fun f => (hmap f).symm) (fun η => (hmap₂ η).symm)
  unit := Pseudofunctor.StrongTrans.isoMk (fun _ => oneIso rfl) (fun _ => Cell2.ext rfl)
  counit := Pseudofunctor.StrongTrans.isoMk (fun _ => oneIso rfl) (fun _ => Cell2.ext rfl)
  left_triangle := by ext; exact Cell2.ext rfl

end Scalar

/-- The tensor product and associator of `Vec_{ℤ/4}`: `a = 1`. -/
def assocZ4 : TensorAssociator Pt where
  tensor := tensorZ4
  associator := scalarEquiv _ _ ⟨fun _ => rfl, fun _ _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl⟩
    (fun _ => add_assoc _ _ _) (fun _ => mul_assoc _ _ _)

/-- The pentagonator `π = 1`. -/
def pentZ4 : Pentagonator assocZ4 where
  app _ _ _ _ := oneIso rfl
  naturality _ _ _ _ := Cell2.ext rfl

/-- The unit `I = ∗` with unitors `l = r = 1`. -/
def unitZ4' : TensorUnit assocZ4 where
  unit := Pt.star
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

/-- `Vec_{ℤ/4}` as a monoidal 2-category, `⊠ = +` on 1-cells, the product on 2-cells. -/
def monZ4 : MonoidalBicategory Pt where
  toTensorAssociator := assocZ4
  pentagonator := pentZ4
  associahedron := fun _ _ _ _ _ => Cell2.ext rfl
  tensorUnit := unitZ4'
  twoUnitors := twoUnitorsZ4
  unitPrism₂ _ _ _ := Cell2.ext rfl
  unitPrism₃ _ _ _ := Cell2.ext rfl

/-- `(Vec_{ℤ/4}, +)` is a Gray monoid: strict, all constraint cells `1`, and `⊠` cubical. -/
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

/-- The dual pair `⟨∗, ∗⟩` of the one object: `e = c = 1_∗`, cusps `1`. -/
def pairZ4 : monZ4.DualPair where
  left := Pt.star
  right := Pt.star
  ev := (0 : Cell1)
  coev := (0 : Cell1)
  cuspLeft := oneIso rfl
  cuspRight := oneIso rfl

/-- `Vec_{ℤ/4}` with `⊠ = +` and `pivZ4` is a monoidal planar pivotal 2-category. -/
def mpZ4 : MonoidalPlanarPivotal Pt monZ4 where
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

/-- `Vec_{ℤ/4}` over `𝔽₅` with `⊠ = +`, the planar pivotal structure `g* = -g`, `η_g = χ(g)`,
`ε_g = χ(g)⁻¹`, and the coherent dual pair `⟨∗, ∗⟩`: a pivotal Gray monoid. -/
def pivMonZ4 : MonoidalPivotal Pt monZ4 isGrayMonoid_monZ4 where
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

/-- Every 1-cell `g : ∗ ⟶ ∗` is a simple object of `Hom(∗, ∗)`: a 2-cell into `g` is an
isomorphism exactly when it is non-zero, since `End(g) = 𝔽₅` is a field. -/
theorem simple_cell {a b : Pt} (f : a ⟶ b) : Simple f where
  mono_isIso_iff_nonzero {_} u _ := by
    constructor
    · intro hiso h0
      obtain ⟨v, hv, -⟩ := hiso.out
      have h1 : u.val * v.val = 1 := congrArg Cell2.val hv
      have h2 : u.val = 0 := congrArg Cell2.val h0
      rw [h2, zero_mul] at h1
      exact zero_ne_one h1
    · intro hu
      have hu' : u.val ≠ 0 := fun h => hu (Cell2.ext h)
      exact ⟨⟨⟨u.val⁻¹, fun h => by rw [u.eq_zero (Ne.symm h), inv_zero]⟩,
        Cell2.ext (mul_inv_cancel₀ hu'), Cell2.ext (inv_mul_cancel₀ hu')⟩⟩

/-- A 1-cell `f : ∗ ⟶ ∗` is an equivalence, with inverse `-f` and unit and counit `1`. -/
def equivOfCell {a b : Pt} (f : a ⟶ b) : Bicategory.Equivalence a b :=
  Equivalence.mkOfAdjointifyCounit (f := f) (g := (-f : b ⟶ a))
    (oneIso (add_neg_cancel (show Cell1 from f)).symm) (oneIso (neg_add_cancel (show Cell1 from f)))

/-- The object `∗` is simple: it is not a zero object, as `𝟙 ∗` is not a zero 1-cell
(`End(𝟙 ∗) = 𝔽₅ ≠ 0`), and every 1-cell into `∗` is an equivalence. -/
theorem isSimple_star : IsSimple Pt.star := by
  refine ⟨fun h => ?_, fun A f _ => Or.inr ⟨equivOfCell f, ⟨Iso.refl _⟩⟩⟩
  have h1 : Cell2.val (𝟙 (𝟙 Pt.star)) = Cell2.val (0 : 𝟙 Pt.star ⟶ 𝟙 Pt.star) :=
    congrArg Cell2.val (h.hom_ext _ _)
  exact (one_ne_zero : (1 : ZMod 5) ≠ 0) h1

/-- `⊠` is `𝔽₅`-linear on 2-cells in its first argument (the hypothesis `hT` of the pairing). -/
theorem tensor_linear_left {a b c d : Pt} {f f' : a ⟶ b} (g : c ⟶ d) :
    IsLinearMap (ZMod 5) fun α : f ⟶ f' =>
      monZ4.tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g) (α ×ₘ 𝟙 g) :=
  ⟨fun _ _ => Cell2.ext (add_mul _ _ _), fun _ _ => Cell2.ext (mul_assoc _ _ _)⟩

end CategoryTheory.Bicategory.DRCopairingExample
