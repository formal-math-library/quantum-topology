/-
Sliding powers of the Serre automorphism along the evaluation and the states.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.IntPowers
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Serre
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.CategoryTheory.Endomorphism

/-!
# Powers of the Serre automorphism and slides

An invertible endomorphism of an object with a dual has a partner on the dual with which it
slides off the evaluation, and off every state whose endomorphism commutes with it.  For fully
dual data this applies to the powers of the Serre automorphism and to the states obtained from
the coevaluation by these powers.

## Main results

* `CobordismLow.nonempty_powOf_add`: powers of an invertible endomorphism add.
* `CobordismLow.nonempty_iso_powOf`: additive families are the powers of their first member.
* `CobordismLow.exists_slide`: the partner of an invertible endomorphism.
* `CobordismLow.FullyDualData.nonempty_evRight_iso_state`,
  `CobordismLow.FullyDualData.nonempty_evLeft_iso_state`: the adjoints of the evaluation as states.
* `CobordismLow.FullyDualData.exists_slide_serrePow`: slides of the powers.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

open Canon Canon.ClassCategory Canon.SymmetricMonoidalBicategoryData

section Powers

variable {B : Type u} [Bicategory.{w, v} B] {X : B}

open IntPowers (iter powOf)

/-- The class of a natural power is the power of the class. -/
theorem cls_iter {f : X ⟶ X} (a : Aut (⟨X⟩ : ClassCategory B)) (h : a.hom = cls f) (n : ℕ) :
    cls (iter f n) = (a ^ n).hom := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    exact (cls_comp _ f).trans (congrArg₂ (· ≫ ·) ih h.symm)

/-- The class of an integral power is the power of the class. -/
theorem cls_powOf {f g : X ⟶ X} (a : Aut (⟨X⟩ : ClassCategory B)) (h : a.hom = cls f)
    (h' : a.inv = cls g) : ∀ n : ℤ, cls (powOf f g n) = (a ^ n).hom
  | .ofNat n => (cls_iter a h n).trans (by rw [Int.ofNat_eq_natCast, zpow_natCast])
  | .negSucc n => (cls_iter a⁻¹ h' (n + 1)).trans (by rw [zpow_negSucc, inv_pow])

/-- Powers of an invertible endomorphism add. -/
theorem nonempty_powOf_add {f g : X ⟶ X} (u : Nonempty (f ≫ g ≅ 𝟙 X))
    (c : Nonempty (g ≫ f ≅ 𝟙 X)) (m n : ℤ) :
    Nonempty (powOf f g m ≫ powOf f g n ≅ powOf f g (m + n)) := by
  obtain ⟨u⟩ := u
  obtain ⟨c⟩ := c
  let a : Aut (⟨X⟩ : ClassCategory B) := ⟨cls f, cls g, cls_eq u, cls_eq c⟩
  refine nonempty_iso ?_
  rw [cls_comp, cls_powOf a rfl rfl, cls_powOf a rfl rfl, cls_powOf a rfl rfl, add_comm m n,
    zpow_add]
  rfl

/-- A family which starts at the identity, adds a step and has first member `f` is that of the
powers of `f`. -/
theorem nonempty_iso_powOf {f g : X ⟶ X} {P : ℤ → (X ⟶ X)} (h₀ : Nonempty (P 0 ≅ 𝟙 X))
    (step : ∀ n, Nonempty (P n ≫ P 1 ≅ P (n + 1))) (u : Nonempty (f ≫ g ≅ 𝟙 X))
    (c : Nonempty (g ≫ f ≅ 𝟙 X)) (w : Nonempty (P 1 ≅ f)) (q : ℤ) :
    Nonempty (P q ≅ powOf f g q) := by
  obtain ⟨w⟩ := w
  induction q using Int.induction_on with
  | zero => exact h₀
  | succ n ih =>
    obtain ⟨i⟩ := ih
    obtain ⟨j⟩ := nonempty_powOf_add u c n 1
    obtain ⟨k⟩ := step n
    exact ⟨k.symm ≪≫ whiskerRightIso i _ ≪≫ whiskerLeftIso _ (w ≪≫ (λ_ f).symm) ≪≫ j⟩
  | pred n ih =>
    obtain ⟨i⟩ := ih
    obtain ⟨j⟩ := nonempty_powOf_add u c (-n) (-1)
    obtain ⟨u⟩ := u
    obtain ⟨k⟩ := step (-n - 1)
    exact ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ u.symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (whiskerLeftIso _ w.symm ≪≫ k ≪≫
        eqToIso (congrArg P (sub_add_cancel _ 1)) ≪≫ i) g ≪≫
        whiskerLeftIso _ (λ_ g).symm ≪≫ j⟩

end Powers

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

open MonoidalCategory in
/-- An invertible endomorphism of an object with a dual has an invertible partner on the dual
with which it slides off the evaluation, and off a state whose endomorphism commutes with it. -/
theorem exists_slide {X : M} (d : DualData X) {f f' : X ⟶ X} (u : Nonempty (f ≫ f' ≅ 𝟙 X))
    (c : Nonempty (f' ≫ f ≅ 𝟙 X)) :
    ∃ g g' : d.dual ⟶ d.dual, Nonempty (g ≫ g' ≅ 𝟙 d.dual) ∧ Nonempty (g' ≫ g ≅ 𝟙 d.dual) ∧
      Nonempty (tensorHom f g ≫ d.ev ≅ d.ev) ∧
        ∀ h : X ⟶ X, Nonempty (h ≫ f ≅ f ≫ h) →
          Nonempty ((d.turnedCoev ≫ tensorHom h (𝟙 d.dual)) ≫ tensorHom f g ≅
            d.turnedCoev ≫ tensorHom h (𝟙 d.dual)) := by
  obtain ⟨u⟩ := u
  obtain ⟨c⟩ := c
  let x : ClassCategory M := ⟨X⟩
  let y : ClassCategory M := ⟨d.dual⟩
  let p : ExactPairing y x := d.exactPairing
  let : HasLeftDual x := ⟨y⟩
  let a : x ⟶ x := cls f
  let a' : x ⟶ x := cls f'
  have hu : a ≫ a' = 𝟙 x := cls_eq u
  have hc : a' ≫ a = 𝟙 x := cls_eq c
  let G : y ⟶ y := ᘁa'
  let G' : y ⟶ y := ᘁa
  have he : x ◁ G ≫ (cls d.ev : x ⊗ y ⟶ 𝟙_ _) = a' ▷ y ≫ cls d.ev :=
    leftAdjointMate_comp_evaluation a'
  have hcoev : (cls d.coev : 𝟙_ _ ⟶ y ⊗ x) ≫ G ▷ x = cls d.coev ≫ y ◁ a' :=
    coevaluation_comp_leftAdjointMate a'
  obtain ⟨g, hg⟩ := Quotient.exists_rep G
  obtain ⟨g', hg'⟩ := Quotient.exists_rep G'
  refine ⟨g, g', nonempty_iso ?_, nonempty_iso ?_, nonempty_iso ?_, fun h ⟨k⟩ => nonempty_iso ?_⟩
  · change cls g ≫ cls g' = 𝟙 y
    rw [show cls g = G from hg, show cls g' = G' from hg', ← comp_leftAdjointMate, hu,
      leftAdjointMate_id]
    rfl
  · change cls g' ≫ cls g = 𝟙 y
    rw [show cls g = G from hg, show cls g' = G' from hg', ← comp_leftAdjointMate, hc,
      leftAdjointMate_id]
    rfl
  · change (a ⊗ₘ cls g) ≫ cls d.ev = (cls d.ev : x ⊗ y ⟶ 𝟙_ _)
    rw [show cls g = G from hg, MonoidalCategory.tensorHom_def, Category.assoc, he,
      ← MonoidalCategory.comp_whiskerRight_assoc, hu, MonoidalCategory.id_whiskerRight,
      Category.id_comp]
  · let b : x ⟶ x := cls h
    let s : 𝟙_ (ClassCategory M) ⟶ x ⊗ y := cls d.coev ≫ (β_ y x).hom
    change (s ≫ b ▷ y) ≫ (a ⊗ₘ cls g) = s ≫ b ▷ y
    have hs : s ≫ x ◁ G = s ≫ a' ▷ y := by
      simp only [s, Category.assoc, ← BraidedCategory.braiding_naturality_left,
        ← BraidedCategory.braiding_naturality_right]
      rw [← Category.assoc, hcoev, Category.assoc]
    have hb : a' ≫ b ≫ a = b := by
      rw [show b ≫ a = a ≫ b from cls_eq k, ← Category.assoc, hc, Category.id_comp]
    rw [show cls g = G from hg, MonoidalCategory.tensorHom_def, Category.assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.whisker_exchange,
      reassoc_of% hs, ← MonoidalCategory.comp_whiskerRight, hb]

namespace FullyDualData

variable (D : FullyDualData M)

/-- The powers of the Serre automorphism. -/
abbrev serrePow (n : ℤ) : D.plus ⟶ D.plus := IntPowers.powOf D.serre D.serreInv n

/-- The coevaluation followed by a power of the Serre automorphism on the object. -/
abbrev state (n : ℤ) : (unit : M) ⟶ tensorObj D.plus D.minus :=
  D.coev ≫ tensorHom (D.serrePow n) (𝟙 D.minus)

/-- The powers of the Serre automorphism add. -/
theorem nonempty_serrePow_add (m n : ℤ) :
    Nonempty (D.serrePow m ≫ D.serrePow n ≅ D.serrePow (m + n)) :=
  nonempty_powOf_add D.nonempty_serre_comp_serreInv D.nonempty_serreInv_comp_serre m n

/-- A power of the Serre automorphism on the object of a state shifts it. -/
theorem nonempty_state_shift (m n : ℤ) :
    Nonempty (D.state m ≫ tensorHom (D.serrePow n) (𝟙 D.minus) ≅ D.state (m + n)) := by
  obtain ⟨i⟩ := D.nonempty_serrePow_add m n
  exact ⟨α_ _ _ _ ≪≫ whiskerLeftIso D.coev (compTensorRight _ _ D.minus ≪≫
    tensorIso i (Iso.refl _))⟩

/-- The right adjoint of the evaluation is the state of the Serre automorphism. -/
theorem nonempty_evRight_iso_state : Nonempty (D.evRight ≅ D.state 1) := by
  obtain ⟨i⟩ := D.nonempty_evRight_iso
  exact ⟨i ≪≫ whiskerLeftIso D.coev (tensorIso (λ_ D.serre).symm (Iso.refl _))⟩

/-- The left adjoint of the evaluation is the state of the inverse of the Serre automorphism. -/
theorem nonempty_evLeft_iso_state : Nonempty (D.evLeft ≅ D.state (-1)) := by
  obtain ⟨i⟩ := D.nonempty_evLeft_iso
  exact ⟨i ≪≫ whiskerLeftIso D.coev (tensorIso (λ_ D.serreInv).symm (Iso.refl _))⟩

/-- Every power of the Serre automorphism has an invertible partner on the dual with which it
slides off the evaluation and off every state. -/
theorem exists_slide_serrePow (n : ℤ) :
    ∃ g g' : D.minus ⟶ D.minus, Nonempty (g ≫ g' ≅ 𝟙 D.minus) ∧ Nonempty (g' ≫ g ≅ 𝟙 D.minus) ∧
      Nonempty (tensorHom (D.serrePow n) g ≫ D.ev ≅ D.ev) ∧
        ∀ m : ℤ, Nonempty (D.state m ≫ tensorHom (D.serrePow n) g ≅ D.state m) := by
  have add := D.nonempty_serrePow_add
  obtain ⟨g, g', hg, hg', he, hs⟩ := exists_slide D.dualData
    (f := D.serrePow n) (f' := D.serrePow (-n))
    (by obtain ⟨i⟩ := add n (-n); exact ⟨i ≪≫ eqToIso (congrArg D.serrePow (add_neg_cancel n))⟩)
    (by obtain ⟨i⟩ := add (-n) n; exact ⟨i ≪≫ eqToIso (congrArg D.serrePow (neg_add_cancel n))⟩)
  refine ⟨g, g', hg, hg', he, fun m => ?_⟩
  obtain ⟨i⟩ := add m n
  obtain ⟨j⟩ := add n m
  obtain ⟨k⟩ := hs (D.serrePow m) ⟨i ≪≫ eqToIso (congrArg D.serrePow (add_comm m n)) ≪≫ j.symm⟩
  obtain ⟨t⟩ := D.nonempty_coev_turn_iso
  exact ⟨whiskerRightIso (whiskerRightIso t.symm _) _ ≪≫ k ≪≫ whiskerRightIso t _⟩

end FullyDualData

end CobordismLow
