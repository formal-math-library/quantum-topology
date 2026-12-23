import Canon.CategoryTheory.Monoidal.Braided.TwoGroup
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.Ring

open CategoryTheory MonoidalCategory

namespace TwoGroupSanity

/-- The squaring map `ℤ → ℤ` is a quadratic map. -/
theorem quadraticMap_int_sq : ∃ Q : QuadraticMap ℤ ℤ ℤ, ∀ n : ℤ, Q n = n ^ 2 :=
  ⟨QuadraticMap.sq, fun n => by simp [pow_two]⟩

/-- Agreement: every `QuadraticMap ℤ A B` satisfies the two defining conditions of Schommer-Pries
§17.1. -/
theorem quadraticMap_source_laws {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (Q : QuadraticMap ℤ A B) (a b c : A) :
    Q (-a) = Q a ∧ Q a + Q b + Q c + Q (a + b + c) = Q (a + b) + Q (b + c) + Q (c + a) := by
  refine ⟨Q.map_neg a, ?_⟩
  rw [← Q.map_add_add_add_map a b c]
  abel

/-- Non-instance: the identity `ℤ → ℤ` (additive, odd) is not a quadratic map. -/
theorem not_quadraticMap_int_id : ¬ ∃ Q : QuadraticMap ℤ ℤ ℤ, ∀ n : ℤ, Q n = n := by
  rintro ⟨Q, hQ⟩
  have h := Q.map_neg (1 : ℤ)
  rw [hQ, hQ] at h
  omega

/-- Agreement (both directions): a map `f : A → B` of abelian groups is a Mathlib
`QuadraticMap ℤ A B` exactly when it satisfies the source's two conditions, `f(a) = f(-a)` and
`f(a) + f(b) + f(c) + f(a+b+c) = f(a+b) + f(b+c) + f(c+a)` (Schommer-Pries §17.1).
Catalogue: qt-def-quadratic-map. -/
theorem quadraticMap_agreement {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A → B) :
    (∃ Q : QuadraticMap ℤ A B, ⇑Q = f) ↔
      (∀ a, f a = f (-a)) ∧
        ∀ a b c, f a + f b + f c + f (a + b + c) = f (a + b) + f (b + c) + f (c + a) := by
  constructor
  · rintro ⟨Q, rfl⟩
    exact ⟨fun a => ((quadraticMap_source_laws Q a a a).1).symm,
      fun a b c => (quadraticMap_source_laws Q a b c).2⟩
  rintro ⟨hneg, hc⟩
  have hadd (x x' y : A) :
      QuadraticMap.polar f (x + x') y = QuadraticMap.polar f x y + QuadraticMap.polar f x' y := by
    refine QuadraticMap.polar_add_left_iff.mpr ?_
    rw [← hc x x' y]
    abel
  let P (y : A) : A →+ B := AddMonoidHom.mk' (fun x => QuadraticMap.polar f x y) fun x x' =>
    hadd x x' y
  have hsmul (n : ℤ) (x y : A) :
      QuadraticMap.polar f (n • x) y = n • QuadraticMap.polar f x y :=
    map_zsmul (P y) n x
  have h0 : f 0 = 0 := by
    have h := hc 0 0 0
    simp only [add_zero] at h
    calc f 0 = f 0 + f 0 + f 0 + f 0 - (f 0 + f 0 + f 0) := by abel
      _ = 0 := by rw [h, sub_self]
  have hself (x : A) : QuadraticMap.polar f x x = (2 : ℤ) • f x := by
    have h := hc x x (-x)
    rw [add_neg_cancel_right, add_neg_cancel, neg_add_cancel, h0, ← hneg] at h
    rw [QuadraticMap.polar, two_smul]
    calc f (x + x) - f x - f x
        = f (x + x) + 0 + 0 - (f x + f x + f x + f x) + f x + f x := by abel
      _ = f x + f x := by rw [← h]; abel
  have hnat (k : ℕ) (x : A) : f ((k : ℤ) • x) = ((k : ℤ) * (k : ℤ)) • f x := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) • x = (k : ℤ) • x + x by push_cast; rw [add_smul, one_smul],
        QuadraticMap.map_add f, ih, hsmul, hself, smul_smul,
        show ((k + 1 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) = (k : ℤ) * k + 1 + k * 2 by push_cast; ring,
        add_smul, add_smul, one_smul]
  have hmul (n : ℤ) (x : A) : f (n • x) = (n * n) • f x := by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · exact hnat k x
    · rw [neg_smul, ← hneg, neg_mul_neg]
      exact hnat k x
  exact ⟨QuadraticMap.ofPolar f hmul hadd hsmul, rfl⟩

open WhiteheadGamma

theorem gamma_neg {A : Type} [AddCommGroup A] (a : A) : gamma a = gamma (-a) := by
  have h : QuotientAddGroup.mk' (relations A) (.of a - .of (-a)) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Or.inl ⟨a, rfl⟩))
  rw [map_sub, sub_eq_zero] at h
  exact h

theorem gamma_cubic {A : Type} [AddCommGroup A] (a b c : A) :
    gamma a + gamma b + gamma c + gamma (a + b + c) =
      gamma (a + b) + gamma (b + c) + gamma (c + a) := by
  have h : QuotientAddGroup.mk' (relations A) (.of a + .of b + .of c + .of (a + b + c) -
      (.of (a + b) + .of (b + c) + .of (c + a))) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Or.inr ⟨a, b, c, rfl⟩))
  rw [map_sub, sub_eq_zero] at h
  simp only [map_add] at h
  exact h

/-- Characterisation (one half): in `Γ(ℤ)`, `γ(n) = n² γ(1)` for every integer `n`. -/
theorem gamma_int (n : ℤ) : gamma n = n ^ 2 • gamma (1 : ℤ) := by
  have h0 : gamma (0 : ℤ) = 0 := by
    have h := gamma_cubic (0 : ℤ) 0 0
    simp only [add_zero] at h
    calc gamma (0 : ℤ) = gamma 0 + gamma 0 + gamma 0 + gamma 0 - (gamma 0 + gamma 0 + gamma 0) := by
          abel
      _ = 0 := by rw [h, sub_self]
  have step (k : ℤ) : gamma (k + 2) = (2 : ℤ) • gamma (k + 1) + (2 : ℤ) • gamma 1 - gamma k := by
    have h := gamma_cubic (k + 1) 1 (-1)
    rw [show k + 1 + 1 + -1 = k + 1 by ring, show (1 : ℤ) + -1 = 0 by norm_num,
      show -1 + (k + 1) = k by ring, show k + 1 + 1 = k + 2 by ring, h0, ← gamma_neg (1 : ℤ),
      add_zero] at h
    rw [eq_sub_iff_add_eq, ← h]
    abel
  have hnat (k : ℕ) : gamma (k : ℤ) = ((k : ℤ) ^ 2) • gamma (1 : ℤ) ∧
      gamma ((k : ℤ) + 1) = ((k : ℤ) + 1) ^ 2 • gamma (1 : ℤ) := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      push_cast
      rw [show (k : ℤ) + 1 + 1 = k + 2 by ring, step, ih.1, ih.2]
      simp only [smul_smul, ← add_smul, ← sub_smul]
      congr 1
      ring
  rcases Int.natAbs_eq n with h | h
  · rw [h]; exact (hnat _).1
  · rw [h, ← gamma_neg, neg_sq]; exact (hnat _).1

/-- The homomorphism `Γ(ℤ) → ℤ` induced by the quadratic map `n ↦ n²`. -/
noncomputable def sqHom : WhiteheadGamma ℤ →+ ℤ :=
  QuotientAddGroup.lift (relations ℤ) (FreeAbelianGroup.lift fun n : ℤ => n ^ 2) <| by
    rw [relations, AddSubgroup.closure_le]
    rintro x (⟨a, rfl⟩ | ⟨a, b, c, rfl⟩)
    · simp
    · simp; ring

theorem sqHom_gamma (n : ℤ) : sqHom (gamma n) = n ^ 2 := by
  simp [sqHom, gamma]

/-- `Γ(ℤ) ≅ ℤ`, by an isomorphism sending the generator `γ(1)` to `1`. -/
theorem gamma_int_equiv : ∃ e : WhiteheadGamma ℤ ≃+ ℤ, e (gamma 1) = 1 := by
  have hgen (x : WhiteheadGamma ℤ) : x = sqHom x • gamma (1 : ℤ) := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    induction y using FreeAbelianGroup.induction_on with
    | zero => simp
    | of n =>
      change gamma n = sqHom (gamma n) • gamma 1
      rw [sqHom_gamma]
      exact gamma_int n
    | neg n ih => rw [QuotientAddGroup.mk_neg, map_neg, neg_smul, ← ih]
    | add y z hy hz => rw [QuotientAddGroup.mk_add, map_add, add_smul, ← hy, ← hz]
  have hinj : Function.Injective sqHom := by
    intro x y hxy
    calc x = sqHom x • gamma (1 : ℤ) := hgen x
      _ = sqHom y • gamma (1 : ℤ) := by rw [hxy]
      _ = y := (hgen y).symm
  have hsurj : Function.Surjective sqHom := fun k => ⟨k • gamma 1, by simp [sqHom_gamma]⟩
  exact ⟨AddEquiv.ofBijective sqHom ⟨hinj, hsurj⟩, (sqHom_gamma 1).trans (one_pow 2)⟩

/-- Characterisation (functoriality): `Γ(-1) = 1`, since `γ(-a) = γ(a)`. -/
theorem map_neg_id (A : Type) [AddCommGroup A] :
    WhiteheadGamma.map (-AddMonoidHom.id A) = AddMonoidHom.id (WhiteheadGamma A) :=
  QuotientAddGroup.addMonoidHom_ext _ <| FreeAbelianGroup.lift_ext _ _ fun a =>
    (gamma_neg a).symm

section SelfBraiding

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The endomorphism `u ⊗ 𝟙` of an object `X` that belongs to an endomorphism `u` of the
unit. -/
def unitAct (u : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X := (λ_ X).inv ≫ u ▷ X ≫ (λ_ X).hom

@[reassoc]
theorem unitAct_naturality (u : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    unitAct u X ≫ f = f ≫ unitAct u Y := by
  simp only [unitAct, Category.assoc, ← leftUnitor_naturality, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc]

theorem unitAct_comp (u v : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    unitAct (u ≫ v) X = unitAct u X ≫ unitAct v X := by
  simp only [unitAct, Category.assoc, comp_whiskerRight, Iso.hom_inv_id_assoc]

theorem unitAct_id (X : C) : unitAct (𝟙 (𝟙_ C)) X = 𝟙 X := by
  simp only [unitAct, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

theorem unitAct_unit (u : 𝟙_ C ⟶ 𝟙_ C) : unitAct u (𝟙_ C) = u := by
  simp only [unitAct, whiskerRight_id, unitors_equal, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, unitors_inv_equal]

theorem unitAct_whiskerRight (u : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    unitAct u X ▷ Y = unitAct u (X ⊗ Y) := by
  simp only [unitAct]
  monoidal

/-- Every endomorphism of an object with an inverse comes from the unit. -/
theorem exists_unitAct_eq (X Y : C) [ExactPairing X Y] [IsIso (η_ X Y)] (f : X ⟶ X) :
    ∃ u : 𝟙_ C ⟶ 𝟙_ C, unitAct u X = f := by
  refine ⟨η_ X Y ≫ f ▷ Y ≫ inv (η_ X Y), ?_⟩
  have h : inv (η_ X Y) ▷ X = (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom ≫ (λ_ X).inv := by
    rw [← cancel_epi (η_ X Y ▷ X), ← comp_whiskerRight, IsIso.hom_inv_id, id_whiskerRight,
      ExactPairing.evaluation_coevaluation_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  simp only [unitAct, comp_whiskerRight, h, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    ExactPairing.evaluation_coevaluation_assoc, rightUnitor_naturality_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- An endomorphism of the unit is determined by what it does on an object with an inverse. -/
theorem unitAct_injective (X Y : C) [ExactPairing X Y] [IsIso (η_ X Y)] {u v : 𝟙_ C ⟶ 𝟙_ C}
    (h : unitAct u X = unitAct v X) : u = v := by
  have h1 : unitAct u (X ⊗ Y) = unitAct v (X ⊗ Y) := by
    rw [← unitAct_whiskerRight, ← unitAct_whiskerRight, h]
  rw [← unitAct_unit u, ← unitAct_unit v, ← cancel_mono (η_ X Y), unitAct_naturality,
    unitAct_naturality, h1]

variable [BraidedCategory C]

theorem whiskerLeft_unitAct (u : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    X ◁ unitAct u Y = unitAct u (X ⊗ Y) := by
  rw [← cancel_mono (β_ X Y).hom, BraidedCategory.braiding_naturality_right,
    unitAct_whiskerRight, ← unitAct_naturality]

/-- If `X` passes across a pair `X ⊗ Y` that has just been created, and is then cancelled
with `Y`, then nothing has changed. -/
theorem coevaluation_braiding_evaluation (X Y : C) [ExactPairing X Y] :
    X ◁ η_ X Y ≫ (α_ X X Y).inv ≫ (β_ X X).inv ▷ Y ≫ (α_ X X Y).hom ≫
      X ◁ ((β_ Y X).inv ≫ ε_ X Y) = 𝟙 (X ⊗ 𝟙_ C) := by
  have h := BraidedCategory.braiding_inv_naturality_right X (η_ X Y)
  rw [BraidedCategory.braiding_tensor_left_inv, braiding_inv_tensorUnit_left] at h
  have h' := h =≫ ((α_ X Y X).hom ≫ X ◁ ε_ X Y)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, ExactPairing.evaluation_coevaluation,
    Iso.hom_inv_id, whiskerLeft_comp] using h'

theorem unitAct_joyalStreetQuadratic [IsGroupoid C] (X Y : C) [ExactPairing X Y] :
    unitAct (joyalStreetQuadratic X Y) (X ⊗ X) = (β_ X X).hom := by
  obtain ⟨w, hw⟩ := exists_unitAct_eq (X ⊗ X) (Y ⊗ Y) (β_ X X).inv
  have h := coevaluation_braiding_evaluation X Y
  rw [← hw, unitAct_whiskerRight, unitAct_naturality_assoc, Iso.inv_hom_id_assoc,
    ← unitAct_naturality_assoc, ← whiskerLeft_comp] at h
  change unitAct w _ ≫ X ◁ joyalStreetQuadratic X Y = _ at h
  rw [← unitAct_unit (joyalStreetQuadratic X Y), whiskerLeft_unitAct, ← unitAct_comp,
    ← unitAct_id] at h
  have h1 : w ≫ joyalStreetQuadratic X Y = 𝟙 _ := unitAct_injective (X ⊗ 𝟙_ C) (𝟙_ C ⊗ Y) h
  rw [← cancel_epi (β_ X X).inv, ← hw, ← unitAct_comp, h1, unitAct_id, hw, Iso.inv_hom_id]

end SelfBraiding

/-- Objects of the skeletal model, a degree in `A`. -/
structure Skel (A M : Type) [AddCommMonoid A] [CommMonoid M] (c : A →+ A →+ Additive Mˣ) where
  /-- The degree. -/
  deg : A

section Monoid

variable {A M : Type} [AddCommMonoid A] [CommMonoid M] {c : A →+ A →+ Additive Mˣ}

/-- Morphisms of the skeletal model, a scalar between objects of equal degree. -/
@[ext] structure SHom (X Y : Skel A M c) where
  /-- The scalar. -/
  val : M
  /-- Source and target have the same degree. -/
  eq : X.deg = Y.deg

/-- Composition multiplies scalars. -/
instance : Category (Skel A M c) where
  Hom X Y := SHom X Y
  id _ := SHom.mk 1 rfl
  comp f g := SHom.mk (SHom.val f * SHom.val g) ((SHom.eq f).trans (SHom.eq g))
  id_comp f := SHom.ext (one_mul (SHom.val f))
  comp_id f := SHom.ext (mul_one (SHom.val f))
  assoc f g h := SHom.ext (mul_assoc (SHom.val f) (SHom.val g) (SHom.val h))

@[ext] lemma hom_ext {X Y : Skel A M c} {f g : X ⟶ Y} (h : SHom.val f = SHom.val g) :
    f = g := SHom.ext h

@[simp] lemma comp_val {X Y Z : Skel A M c} (f : X ⟶ Y) (g : Y ⟶ Z) :
    SHom.val (f ≫ g) = SHom.val f * SHom.val g := rfl

@[simp] lemma id_val (X : Skel A M c) : SHom.val (𝟙 X) = 1 := rfl

/-- `⊗` adds degrees and multiplies scalars; structure isomorphisms are the scalar `1`. -/
instance : MonoidalCategoryStruct (Skel A M c) where
  tensorObj X Y := ⟨X.deg + Y.deg⟩
  whiskerLeft := @fun X _ _ f => SHom.mk (SHom.val f) (congrArg (X.deg + ·) (SHom.eq f))
  whiskerRight := @fun _ _ f Y => SHom.mk (SHom.val f) (congrArg (· + Y.deg) (SHom.eq f))
  tensorHom := @fun _ _ _ _ f g =>
    SHom.mk (SHom.val f * SHom.val g) (congrArg₂ (· + ·) (SHom.eq f) (SHom.eq g))
  tensorUnit := ⟨0⟩
  associator X Y Z := ⟨SHom.mk 1 (add_assoc X.deg Y.deg Z.deg),
    SHom.mk 1 (add_assoc X.deg Y.deg Z.deg).symm, hom_ext (mul_one (1 : M)),
    hom_ext (mul_one (1 : M))⟩
  leftUnitor X := ⟨SHom.mk 1 (zero_add X.deg), SHom.mk 1 (zero_add X.deg).symm,
    hom_ext (mul_one (1 : M)), hom_ext (mul_one (1 : M))⟩
  rightUnitor X := ⟨SHom.mk 1 (add_zero X.deg), SHom.mk 1 (add_zero X.deg).symm,
    hom_ext (mul_one (1 : M)), hom_ext (mul_one (1 : M))⟩

@[simp] lemma tensorObj_deg (X Y : Skel A M c) : (X ⊗ Y).deg = X.deg + Y.deg := rfl
@[simp] lemma tensorUnit_deg : (𝟙_ (Skel A M c)).deg = 0 := rfl
@[simp] lemma tensorHom_val {X₁ Y₁ X₂ Y₂ : Skel A M c} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    SHom.val (f ⊗ₘ g) = SHom.val f * SHom.val g := rfl
@[simp] lemma whiskerLeft_val (X : Skel A M c) {Y₁ Y₂ : Skel A M c} (f : Y₁ ⟶ Y₂) :
    SHom.val (X ◁ f) = SHom.val f := rfl
@[simp] lemma whiskerRight_val {X₁ X₂ : Skel A M c} (f : X₁ ⟶ X₂) (Y : Skel A M c) :
    SHom.val (f ▷ Y) = SHom.val f := rfl
@[simp] lemma associator_hom_val (X Y Z : Skel A M c) : SHom.val (α_ X Y Z).hom = 1 := rfl
@[simp] lemma associator_inv_val (X Y Z : Skel A M c) : SHom.val (α_ X Y Z).inv = 1 := rfl
@[simp] lemma leftUnitor_hom_val (X : Skel A M c) : SHom.val (λ_ X).hom = 1 := rfl
@[simp] lemma leftUnitor_inv_val (X : Skel A M c) : SHom.val (λ_ X).inv = 1 := rfl
@[simp] lemma rightUnitor_hom_val (X : Skel A M c) : SHom.val (ρ_ X).hom = 1 := rfl
@[simp] lemma rightUnitor_inv_val (X : Skel A M c) : SHom.val (ρ_ X).inv = 1 := rfl

/-- The monoidal structure of the skeletal model. -/
instance : MonoidalCategory (Skel A M c) where
  tensorHom_def := by intros; ext; simp
  id_tensorHom_id := by intros; ext; simp
  tensorHom_comp_tensorHom := by intros; ext; simp; ac_rfl
  whiskerLeft_id := by intros; ext; simp
  id_whiskerRight := by intros; ext; simp
  associator_naturality := by intros; ext; simp; ac_rfl
  leftUnitor_naturality := by intros; ext; simp
  rightUnitor_naturality := by intros; ext; simp
  pentagon := by intros; ext; simp
  triangle := by intros; ext; simp

/-- The braiding of the skeletal model is the scalar `c a b`. -/
instance : BraidedCategory (Skel A M c) where
  braiding X Y := ⟨SHom.mk ((c X.deg Y.deg).toMul : M) (add_comm X.deg Y.deg),
    SHom.mk (((c X.deg Y.deg).toMul⁻¹ : Mˣ) : M) (add_comm Y.deg X.deg),
    hom_ext (Units.mul_inv _), hom_ext (Units.inv_mul _)⟩
  braiding_naturality_right X Y Z f := by
    ext; simp only [comp_val, whiskerLeft_val, whiskerRight_val, SHom.eq f]; exact mul_comm _ _
  braiding_naturality_left f Z := by
    ext; simp only [comp_val, whiskerLeft_val, whiskerRight_val, SHom.eq f]; exact mul_comm _ _
  hexagon_forward X Y Z := by ext; simp [toMul_add]
  hexagon_reverse X Y Z := by ext; simp [toMul_add]; exact mul_comm _ _

@[simp] lemma braiding_hom_val (X Y : Skel A M c) :
    SHom.val (β_ X Y).hom = ((c X.deg Y.deg).toMul : M) := rfl

end Monoid

section Group

variable {A M : Type} [AddCommGroup A] [CommMonoid M] {c : A →+ A →+ Additive Mˣ}

/-- The exact pairing `(-n, n)` with coevaluation and evaluation the scalar `1`. -/
instance exactPairingSkel (n : A) : ExactPairing (⟨-n⟩ : Skel A M c) ⟨n⟩ where
  coevaluation' := SHom.mk 1 (neg_add_cancel n).symm
  evaluation' := SHom.mk 1 (add_neg_cancel n)
  coevaluation_evaluation' := by ext; simp
  evaluation_coevaluation' := by ext; simp

/-- On the skeletal model the automorphism that belongs to the object of degree `-n`, and so also
the one that belongs to its dual of degree `n`, is the braiding `c n n`. -/
theorem jsq_val (n : A) :
    SHom.val (joyalStreetQuadratic (⟨-n⟩ : Skel A M c) ⟨n⟩) = ((c n n).toMul : M) := by
  change 1 * ((((c n (-n)).toMul⁻¹ : Mˣ) : M) * 1) = _
  rw [one_mul, mul_one, map_neg, toMul_neg, inv_inv]

theorem deg_out (X : Skel A M c) :
    ((fromSkeleton (Skel A M c)).obj (toSkeleton X)).deg = X.deg :=
  SHom.eq (fromSkeletonToSkeletonIso X).hom

end Group

/-- Positive instance: with scalars in a group and degrees in a group, the skeletal model is a
braided 2-group. -/
theorem isBraidedTwoGroup_skel {A G : Type} [AddCommGroup A] [CommGroup G]
    (c : A →+ A →+ Additive Gˣ) : IsBraidedTwoGroup (Skel A G c) :=
  { all_isIso := fun f => ⟨⟨SHom.mk (SHom.val f)⁻¹ (SHom.eq f).symm,
      hom_ext (mul_inv_cancel _), hom_ext (inv_mul_cancel _)⟩⟩
    exists_tensor_inverse := fun X => ⟨⟨-X.deg⟩,
      ⟨⟨SHom.mk 1 (add_neg_cancel X.deg), SHom.mk 1 (add_neg_cancel X.deg).symm,
        hom_ext (mul_one (1 : G)), hom_ext (mul_one (1 : G))⟩⟩,
      ⟨⟨SHom.mk 1 (neg_add_cancel X.deg), SHom.mk 1 (neg_add_cancel X.deg).symm,
        hom_ext (mul_one (1 : G)), hom_ext (mul_one (1 : G))⟩⟩⟩ }

instance {A G : Type} [AddCommGroup A] [CommGroup G] (c : A →+ A →+ Additive Gˣ) :
    IsBraidedTwoGroup (Skel A G c) :=
  isBraidedTwoGroup_skel c

/-- The bicharacter `(m, n) ↦ ζ^{mn}` of `ℤ`. -/
def bichar {M : Type} [CommMonoid M] (ζ : Mˣ) : ℤ →+ ℤ →+ Additive Mˣ where
  toFun m :=
    { toFun := fun n => Additive.ofMul (ζ ^ (m * n))
      map_zero' := by simp
      map_add' := fun a b => by simp [mul_add, zpow_add] }
  map_zero' := by ext; simp
  map_add' := fun a b => by ext; simp [zpow_add]

theorem bichar_val (k : ZMod 3) (m n : ℤ) :
    (((bichar (toUnits (.ofAdd k)) m n).toMul : (Multiplicative (ZMod 3))ˣ) :
      Multiplicative (ZMod 3)) = .ofAdd (((m * n : ℤ) : ZMod 3) * k) := by
  simp only [bichar, ofMul_zpow, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_zsmul, toMul_ofMul,
    Units.val_zpow_eq_zpow_val, val_toUnits_apply]
  rw [← ofAdd_zsmul, zsmul_eq_mul]

/-- The skeleton of `ℤ`-graded lines with the Koszul sign braiding `(-1)^{mn}`. -/
abbrev SignLines : Type := Skel ℤ ℤˣ (bichar (toUnits (-1 : ℤˣ)))

/-- The skeletal braided 2-group on `ℤ` with braiding `ζ^{mn}`, `ζ` a generator of
`ℤ/3`, where the braiding is not symmetric. -/
abbrev Z3Lines : Type := Skel ℤ (Multiplicative (ZMod 3)) (bichar (toUnits (.ofAdd 1)))

/-- The (skeleton of the) braided monoidal category of `ℤ`-graded lines with the Koszul
sign braiding is a braided 2-group. -/
theorem isBraidedTwoGroup_signLines : IsBraidedTwoGroup SignLines :=
  isBraidedTwoGroup_skel _

/-- Non-instance: with degrees in `ℕ` (no `⊗`-inverse of the degree-one object) the skeletal model
is not a braided 2-group, although every morphism is invertible. -/
theorem not_isBraidedTwoGroup_natDegrees :
    ¬ IsBraidedTwoGroup (Skel ℕ ℤˣ (0 : ℕ →+ ℕ →+ Additive ℤˣˣ)) := by
  intro h
  obtain ⟨Y, ⟨e⟩, -⟩ := IsBraidedTwoGroup.exists_tensor_inverse
    (⟨1⟩ : Skel ℕ ℤˣ (0 : ℕ →+ ℕ →+ Additive ℤˣˣ))
  have := SHom.eq e.hom
  change 1 + Y.deg = 0 at this
  omega

/-- Non-instance: with scalars in the monoid `ℕ` (the morphism `2 : 0 ⟶ 0` is not invertible) the
skeletal model is not a braided 2-group, although every object is `⊗`-invertible. -/
theorem not_isBraidedTwoGroup_natScalars :
    ¬ IsBraidedTwoGroup (Skel ℤ ℕ (0 : ℤ →+ ℤ →+ Additive ℕˣ)) := by
  intro h
  let f : (⟨0⟩ : Skel ℤ ℕ (0 : ℤ →+ ℤ →+ Additive ℕˣ)) ⟶ ⟨0⟩ := SHom.mk 2 rfl
  have hf : IsIso f := IsGroupoid.all_isIso f
  have := congrArg SHom.val (IsIso.hom_inv_id f)
  change 2 * SHom.val (inv f) = 1 at this
  omega

/-- For the odd line (degree `1`) of `ℤ`-graded lines with the Koszul sign, the automorphism of the
unit is `-1`. -/
theorem joyalStreetQuadratic_signLines_one :
    SHom.val (joyalStreetQuadratic (⟨-1⟩ : SignLines) ⟨1⟩) = -1 := by
  rw [jsq_val]
  rfl

/-- For the even line of degree `2` it is `1`. -/
theorem joyalStreetQuadratic_signLines_two :
    SHom.val (joyalStreetQuadratic (⟨-2⟩ : SignLines) ⟨2⟩) = 1 := by
  rw [jsq_val]
  rfl

/-- With the non-symmetric braiding `ζ^{mn}` (`ζ` of order `3`) the value on the object of degree
one is `ζ`, the braiding of the object with itself, and not its inverse `ζ²`. -/
theorem joyalStreetQuadratic_z3Lines_one :
    SHom.val (joyalStreetQuadratic (⟨-1⟩ : Z3Lines) ⟨1⟩) = Multiplicative.ofAdd (1 : ZMod 3) := by
  rw [jsq_val]
  rfl

section Pi

variable {A G : Type} [AddCommGroup A] [CommGroup G] {c : A →+ A →+ Additive Gˣ}

/-- Objects of equal degree are isomorphic, by the scalar `1`. -/
def isoOfDeg {X Y : Skel A G c} (h : X.deg = Y.deg) : X ≅ Y :=
  ⟨SHom.mk 1 h, SHom.mk 1 h.symm, hom_ext (mul_one (1 : G)), hom_ext (mul_one (1 : G))⟩

/-- The degree of a class in `π₂` of the skeletal model. -/
noncomputable def pi2Deg (x : IsBraidedTwoGroup.Pi2 (Skel A G c)) : A :=
  ((fromSkeleton (Skel A G c)).obj x).deg

theorem pi2Deg_toSkeleton (X : Skel A G c) :
    pi2Deg (toSkeleton X : IsBraidedTwoGroup.Pi2 (Skel A G c)) = X.deg :=
  deg_out X

theorem pi2Deg_mul (x y : IsBraidedTwoGroup.Pi2 (Skel A G c)) :
    pi2Deg (x * y) = pi2Deg x + pi2Deg y :=
  deg_out ((fromSkeleton (Skel A G c)).obj x ⊗ (fromSkeleton (Skel A G c)).obj y)

theorem pi2Deg_injective :
    Function.Injective (pi2Deg : IsBraidedTwoGroup.Pi2 (Skel A G c) → A) := fun x y h => by
  rw [← toSkeleton_fromSkeleton_obj (C := Skel A G c) x,
    ← toSkeleton_fromSkeleton_obj (C := Skel A G c) y]
  exact toSkeleton_eq_toSkeleton_iff.2 ⟨isoOfDeg h⟩

/-- `π₂` of the skeletal model is the degree group `A`, written multiplicatively. -/
noncomputable def pi2Equiv : IsBraidedTwoGroup.Pi2 (Skel A G c) ≃* Multiplicative A :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun x => Multiplicative.ofAdd (pi2Deg x)) fun x y => by
      rw [pi2Deg_mul, ofAdd_add])
    ⟨fun x y h => pi2Deg_injective (Multiplicative.ofAdd.injective h),
      fun n => ⟨toSkeleton (⟨n.toAdd⟩ : Skel A G c), by
        change Multiplicative.ofAdd (pi2Deg _) = n
        rw [pi2Deg_toSkeleton, ofAdd_toAdd]⟩⟩

/-- `π₃` of the skeletal model is the scalar group `G`. -/
noncomputable def pi3Equiv : IsBraidedTwoGroup.Pi3 (Skel A G c) ≃* G :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun f => SHom.val (Iso.hom (f : Aut (𝟙_ (Skel A G c))))) fun _ g =>
      mul_comm (SHom.val (Iso.hom (g : Aut (𝟙_ (Skel A G c))))) _)
    ⟨fun _ _ h => Iso.ext (hom_ext h),
      fun u => ⟨(⟨SHom.mk u rfl, SHom.mk u⁻¹ rfl, hom_ext (mul_inv_cancel u),
        hom_ext (inv_mul_cancel u)⟩ : Aut (𝟙_ (Skel A G c))), rfl⟩⟩

end Pi

/-- `π₂` of `ℤ`-graded lines with the Koszul sign is the infinite cyclic group, the class of
the degree-`n` line going to `n`: the group law is addition of degrees and inverses exist. -/
theorem pi2_signLines : ∃ e : IsBraidedTwoGroup.Pi2 SignLines ≃* Multiplicative ℤ,
    ∀ n : ℤ, e (toSkeleton (⟨n⟩ : SignLines)) = Multiplicative.ofAdd n :=
  ⟨pi2Equiv, fun n => congrArg Multiplicative.ofAdd (pi2Deg_toSkeleton (⟨n⟩ : SignLines))⟩

/-- `π₃` of `ℤ`-graded lines with the Koszul sign is `Aut 𝟙 = ℤˣ`, an automorphism going to
its scalar. -/
theorem pi3_signLines : ∃ e : IsBraidedTwoGroup.Pi3 SignLines ≃* ℤˣ,
    ∀ f : IsBraidedTwoGroup.Pi3 SignLines, e f = SHom.val (Iso.hom (f : Aut (𝟙_ SignLines))) :=
  ⟨pi3Equiv, fun _ => rfl⟩

/-- The automorphism that belongs to the unit object with its canonical pairing is the identity. -/
theorem joyalStreetQuadratic_unit {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] : joyalStreetQuadratic (𝟙_ C) (𝟙_ C) = 𝟙 (𝟙_ C) := by
  change (ρ_ (𝟙_ C)).inv ≫ (β_ (𝟙_ C) (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 _
  rw [braiding_inv_tensorUnit_left, Category.assoc, ← unitors_equal, Iso.inv_hom_id,
    Category.comp_id, unitors_equal, Iso.inv_hom_id]

/-- The automorphism does not depend on the exact pairing with a given second object: the left
adjoint mate of the identity carries one pairing's coevaluation and evaluation to the other's. -/
theorem joyalStreetQuadratic_eq_of_pairing {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] {X₁ X₂ Y : C} (p₁ : ExactPairing X₁ Y) (p₂ : ExactPairing X₂ Y) :
    @joyalStreetQuadratic C _ _ _ X₁ Y p₁ = @joyalStreetQuadratic C _ _ _ X₂ Y p₂ := by
  let f : X₁ ⟶ X₂ := @leftAdjointMate C _ _ Y Y ⟨X₂⟩ ⟨X₁⟩ (𝟙 Y)
  have hη : @ExactPairing.coevaluation C _ _ X₁ Y p₁ ≫ f ▷ Y =
      @ExactPairing.coevaluation C _ _ X₂ Y p₂ := by
    have := @coevaluation_comp_leftAdjointMate C _ _ Y Y ⟨X₂⟩ ⟨X₁⟩ (𝟙 Y)
    simpa using this
  have hε : Y ◁ f ≫ @ExactPairing.evaluation C _ _ X₂ Y p₂ =
      @ExactPairing.evaluation C _ _ X₁ Y p₁ := by
    have := @leftAdjointMate_comp_evaluation C _ _ Y Y ⟨X₂⟩ ⟨X₁⟩ (𝟙 Y)
    simpa using this
  unfold joyalStreetQuadratic
  rw [← hε, ← hη, ← BraidedCategory.braiding_inv_naturality_left_assoc]
  simp only [Category.assoc]

/-- On the pairing `(Y, X)` that Mathlib makes from an exact pairing `(X, Y)` the automorphism is
the same as on `(X, Y)`. -/
theorem joyalStreetQuadratic_exactPairing_swap {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] (X Y : C) [ExactPairing X Y] :
    @joyalStreetQuadratic C _ _ _ Y X (BraidedCategory.exactPairing_swap X Y) =
      joyalStreetQuadratic X Y := by
  have h : @joyalStreetQuadratic C _ _ _ Y X (BraidedCategory.exactPairing_swap X Y) =
      (η_ X Y ≫ (β_ Y X).inv) ≫ (β_ X Y).inv ≫ (β_ X Y).hom ≫ ε_ X Y := rfl
  rw [h, joyalStreetQuadratic]
  simp

/-- An object and its dual have the same automorphism of the unit. -/
theorem joyalStreetQuadratic_swap {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] (X Y : C) [ExactPairing X Y] [p : ExactPairing Y X] :
    joyalStreetQuadratic X Y = joyalStreetQuadratic Y X := by
  rw [← joyalStreetQuadratic_exactPairing_swap X Y]
  exact joyalStreetQuadratic_eq_of_pairing _ _

/-- The sign bicharacter `(a, b) ↦ (-1)^{ab}` of `ℤ/2`, valued in `ℤˣ`. -/
def signTwo : ZMod 2 →+ ZMod 2 →+ Additive ℤˣˣ where
  toFun a :=
    { toFun := fun b => Additive.ofMul (toUnits (-1 : ℤˣ) ^ (a.val * b.val))
      map_zero' := by simp
      map_add' := fun b₁ b₂ => by fin_cases a <;> fin_cases b₁ <;> fin_cases b₂ <;> decide }
  map_zero' := by ext b; fin_cases b <;> decide
  map_add' := fun a₁ a₂ => by ext b; fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b <;> decide

/-- The skeleton of `ℤ/2`-graded lines with the Koszul sign braiding (super lines): two
objects, the even line `⟨0⟩ = 𝟙` and the odd line `⟨1⟩`, `Aut 𝟙 = ℤˣ`, braiding `-1` on
`odd ⊗ odd`. -/
abbrev SuperLines : Type := Skel (ZMod 2) ℤˣ signTwo

/-- Positive instance (rank 2): the skeleton of `ℤ/2`-graded lines with the Koszul sign braiding is
a braided 2-group — the braided 2-group of Schommer-Pries's Exercise 19.3 (p. 39) with the
non-trivial quadratic form `q(odd) = -1`. -/
theorem isBraidedTwoGroup_superLines : IsBraidedTwoGroup SuperLines :=
  isBraidedTwoGroup_skel _

/-- Positive instance: the `ζ`-braided skeletal model on `ℤ` (`ζ` of order `3`), a braided 2-group
whose braiding is not symmetric. -/
theorem isBraidedTwoGroup_z3Lines : IsBraidedTwoGroup Z3Lines :=
  isBraidedTwoGroup_skel _

/-- Characterisation: the braiding is an argument of `IsBraidedTwoGroup`. The monoidal category
`Z3Lines` with its braiding `ζ^{mn}` and with Mathlib's reverse braiding `(β_ Y X)⁻¹` is a braided
2-group under each, and the two braidings read `ζ` and `ζ⁻¹ = ζ²` on the object of degree one. -/
theorem isBraidedTwoGroup_z3Lines_reverseBraiding :
    ∃ β β' : BraidedCategory Z3Lines, @IsBraidedTwoGroup Z3Lines _ _ β ∧
      @IsBraidedTwoGroup Z3Lines _ _ β' ∧
      SHom.val (@BraidedCategory.braiding _ _ _ β ⟨1⟩ ⟨1⟩).hom = Multiplicative.ofAdd 1 ∧
      SHom.val (@BraidedCategory.braiding _ _ _ β' ⟨1⟩ ⟨1⟩).hom = Multiplicative.ofAdd 2 :=
  ⟨inferInstance, reverseBraiding Z3Lines, isBraidedTwoGroup_z3Lines,
    @IsBraidedTwoGroup.mk Z3Lines _ _ (reverseBraiding Z3Lines)
      isBraidedTwoGroup_z3Lines.toIsGroupoid isBraidedTwoGroup_z3Lines.exists_tensor_inverse,
    by decide, by decide⟩

/-- The braiding of a braided 2-group need not be symmetric: there is one in which the braiding of
an object with itself is not its own inverse. -/
theorem exists_isBraidedTwoGroup_not_symmetric :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : BraidedCategory C),
      IsBraidedTwoGroup C ∧ ∃ X : C, (β_ X X).hom ≫ (β_ X X).hom ≠ 𝟙 (X ⊗ X) :=
  ⟨Z3Lines, inferInstance, inferInstance, inferInstance, isBraidedTwoGroup_z3Lines, ⟨1⟩,
    fun h => absurd (congrArg SHom.val h) (by decide)⟩

/-- Non-instance (near miss): the discrete monoidal category on the symmetric group `S₃` is a
groupoid in which every object is `⊗`-invertible, but `g ⊗ h ≅ h ⊗ g` fails for the
transpositions `(0 1)` and `(1 2)`, so it carries no braiding and is a braided 2-group under none.
-/
theorem not_isBraidedTwoGroup_discrete_perm :
    IsGroupoid (Discrete (Equiv.Perm (Fin 3))) ∧
      (∀ X : Discrete (Equiv.Perm (Fin 3)), ∃ Y : Discrete (Equiv.Perm (Fin 3)),
        Nonempty (X ⊗ Y ≅ 𝟙_ _) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ _)) ∧
      ¬ ∃ β : BraidedCategory (Discrete (Equiv.Perm (Fin 3))),
        @IsBraidedTwoGroup (Discrete (Equiv.Perm (Fin 3))) _ _ β :=
  ⟨inferInstance, fun X => ⟨⟨X.as⁻¹⟩, ⟨Discrete.eqToIso (mul_inv_cancel X.as)⟩,
      ⟨Discrete.eqToIso (inv_mul_cancel X.as)⟩⟩,
    fun ⟨β, _⟩ => by
      have h := Discrete.eq_of_hom (@BraidedCategory.braiding _ _ _ β
        ⟨Equiv.swap (0 : Fin 3) 1⟩ ⟨Equiv.swap (1 : Fin 3) 2⟩).hom
      change Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 1 2 * Equiv.swap 0 1 at h
      revert h
      decide⟩

/-- `SuperLines` has two non-isomorphic objects — the odd line is not isomorphic to the
unit (it is not the one-object model). -/
theorem superLines_odd_not_iso_unit : IsEmpty ((⟨1⟩ : SuperLines) ≅ 𝟙_ SuperLines) :=
  ⟨fun e => absurd (SHom.eq e.hom) (by decide)⟩

/-- The braiding of `SuperLines` on `odd ⊗ odd` is `-1` (the Koszul sign), so the braided
2-group is not the trivially braided one. -/
theorem superLines_braiding_odd_odd : SHom.val (β_ (⟨1⟩ : SuperLines) ⟨1⟩).hom = -1 := by
  rw [braiding_hom_val]
  decide

/-- The automorphism that belongs to the odd line of `SuperLines` is `-1`. -/
theorem joyalStreetQuadratic_superLines_odd :
    SHom.val (joyalStreetQuadratic (⟨-1⟩ : SuperLines) ⟨1⟩) = -1 := by
  rw [jsq_val]
  decide

/-- `π₂` of `SuperLines` is `ℤ/2`, the class of the degree-`n` line going to `n`. -/
theorem pi2_superLines : ∃ e : IsBraidedTwoGroup.Pi2 SuperLines ≃* Multiplicative (ZMod 2),
    ∀ n : ZMod 2, e (toSkeleton (⟨n⟩ : SuperLines)) = Multiplicative.ofAdd n :=
  ⟨pi2Equiv, fun n => congrArg Multiplicative.ofAdd (pi2Deg_toSkeleton (⟨n⟩ : SuperLines))⟩

end TwoGroupSanity

namespace CategoryTheory.IsBraidedTwoGroup

universe v u

/-- Redundancy: in a braided monoidal category, `X ⊗ Y ≅ 𝟙` gives `Y ⊗ X ≅ 𝟙` through the
braiding `Y ⊗ X ≅ X ⊗ Y`. So the second half of the field `exists_tensor_inverse` of
`IsBraidedTwoGroup` follows from the first. -/
theorem nonempty_tensor_iso_unit_swap {C : Type u}
    [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X Y : C}
    (h : Nonempty (X ⊗ Y ≅ 𝟙_ C)) : Nonempty (Y ⊗ X ≅ 𝟙_ C) :=
  h.map fun e => β_ Y X ≪≫ e

end CategoryTheory.IsBraidedTwoGroup

namespace TwoGroupSanity

/-- Test for the relations presenting `Γ`: in the free abelian group on `ℤ` the element
`[2] - 4 [1]` is a relation, and `[2] - 2 [1]` is not. The two defining relations
force `γ(2) = 2² γ(1) = 4 γ(1)`; the map `[n] ↦ n²` kills every relation and sends `[2] - 2 [1]` to
`4 - 2 = 2 ≠ 0`. No relations at all fails the first half, the whole group fails the second, and
the cubic relation alone (the linear `[n] ↦ n` satisfies it, value `2 - 4 ≠ 0`) fails the first.
Catalogue: qt-def-whitehead-s-functor. -/
theorem relations_int_square_not_linear :
    FreeAbelianGroup.of (2 : ℤ) - (4 : ℤ) • FreeAbelianGroup.of 1 ∈ WhiteheadGamma.relations ℤ ∧
      FreeAbelianGroup.of (2 : ℤ) - (2 : ℤ) • FreeAbelianGroup.of 1 ∉
        WhiteheadGamma.relations ℤ := by
  constructor
  · rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul]
    change WhiteheadGamma.gamma (2 : ℤ) - (4 : ℤ) • WhiteheadGamma.gamma 1 = 0
    rw [gamma_int 2]
    norm_num
  · intro h
    have h0 := congrArg sqHom ((QuotientAddGroup.eq_zero_iff _).2 h)
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul] at h0
    change sqHom (WhiteheadGamma.gamma (2 : ℤ) - (2 : ℤ) • WhiteheadGamma.gamma 1) = sqHom 0 at h0
    rw [map_sub, map_zsmul, sqHom_gamma, sqHom_gamma, map_zero] at h0
    norm_num at h0

/-- Test for the group `Γ(A)`: in `Γ(ℤ/2)` the generator `γ(1)` has order `4`, so `Γ(ℤ/2)` is
not `ℤ/2` (what `ℤ/2 ⊗ ℤ/2` or the symmetric square would give) and not a one-point group. The standard
value is `Γ(ℤ/2) ≅ ℤ/4` (not proved here; only the order of `γ(1)` is shown):
the cubic relation at `a = b = c = 0` gives `γ(0) = 0` and at `a = b = c = 1` gives
`4 γ(1) = 3 γ(0) = 0`; the quadratic map `ℤ/2 → ℤ/4`, `0 ↦ 0`, `1 ↦ 1`, satisfies both
relations and sends `2 γ(1)` to `2 ≠ 0`.
Catalogue: qt-def-whitehead-s-functor. -/
theorem whiteheadGamma_zmod2_order_four :
    addOrderOf (WhiteheadGamma.gamma (1 : ZMod 2)) = 4 := by
  have h0 : WhiteheadGamma.gamma (0 : ZMod 2) = 0 := by
    have h := gamma_cubic (0 : ZMod 2) 0 0
    simp only [add_zero] at h
    calc WhiteheadGamma.gamma (0 : ZMod 2)
        = WhiteheadGamma.gamma 0 + WhiteheadGamma.gamma 0 + WhiteheadGamma.gamma 0 +
            WhiteheadGamma.gamma 0 -
          (WhiteheadGamma.gamma 0 + WhiteheadGamma.gamma 0 + WhiteheadGamma.gamma 0) := by
          abel
      _ = 0 := by rw [h, sub_self]
  have h4 : 2 ^ (1 + 1) • WhiteheadGamma.gamma (1 : ZMod 2) = 0 := by
    have h := gamma_cubic (1 : ZMod 2) 1 1
    rw [show (1 : ZMod 2) + 1 = 0 from rfl, show (0 : ZMod 2) + 1 = 1 from rfl, h0] at h
    calc 2 ^ (1 + 1) • WhiteheadGamma.gamma (1 : ZMod 2)
        = WhiteheadGamma.gamma 1 + WhiteheadGamma.gamma 1 + WhiteheadGamma.gamma 1 +
            WhiteheadGamma.gamma 1 := by
          norm_num
          abel
      _ = 0 := by rw [h]; abel
  have hnot : ¬ 2 ^ 1 • WhiteheadGamma.gamma (1 : ZMod 2) = 0 := by
    let L : WhiteheadGamma (ZMod 2) →+ ZMod 4 :=
      QuotientAddGroup.lift (WhiteheadGamma.relations (ZMod 2))
        (FreeAbelianGroup.lift fun a : ZMod 2 => ((a.val : ℕ) : ZMod 4)) <| by
          rw [WhiteheadGamma.relations, AddSubgroup.closure_le]
          rintro x (⟨a, rfl⟩ | ⟨a, b, c, rfl⟩)
          · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker]
            revert a
            decide
          · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker]
            revert a b c
            decide
    intro h
    have h2 := congrArg L h
    rw [map_nsmul, map_zero] at h2
    revert h2
    decide
  have := addOrderOf_eq_prime_pow hnot h4
  norm_num at this
  exact this

/-- Test for the map `γ : A → Γ(A)`: in `Γ(ℤ)`, `γ(3) = 9 γ(1)` and `γ(3) ≠ 3 γ(1)`. Here `γ(n) = n² γ(1)` and `Γ(ℤ) ≅ ℤ` with `γ(1) ↦ 1` (the map `[n] ↦ n²`), where `9 ≠ 3`. The
zero map fails the second half; a linear `γ` fails the first.
Catalogue: qt-def-whitehead-s-functor. -/
theorem gamma_int_three_nonlinear :
    WhiteheadGamma.gamma (3 : ℤ) = (9 : ℤ) • WhiteheadGamma.gamma (1 : ℤ) ∧
      WhiteheadGamma.gamma (3 : ℤ) ≠ (3 : ℤ) • WhiteheadGamma.gamma (1 : ℤ) := by
  refine ⟨by rw [gamma_int 3]; norm_num, fun h => ?_⟩
  have h3 := congrArg sqHom h
  rw [map_zsmul, sqHom_gamma, sqHom_gamma] at h3
  norm_num at h3

/-- Test for `Γ(f)`: for doubling `f = 2 · id` on `ℤ`, `Γ(f)` sends `γ(1)` to `γ(2) = 4 γ(1)`.
Indeed, `Γ(f)(γ(a)) = γ(f a)` and `γ(2) = 2² γ(1)`. The identity would give `γ(1)`, the
zero map `0`, and a map linear in `f` would give `2 γ(1)`; in `Γ(ℤ) ≅ ℤ` these are `1, 0, 2 ≠ 4`.
Catalogue: qt-def-whitehead-s-functor. -/
theorem map_int_double :
    WhiteheadGamma.map (2 • AddMonoidHom.id ℤ) (WhiteheadGamma.gamma (1 : ℤ)) =
      (4 : ℤ) • WhiteheadGamma.gamma (1 : ℤ) := by
  have h : WhiteheadGamma.map (2 • AddMonoidHom.id ℤ) (WhiteheadGamma.gamma (1 : ℤ)) =
      WhiteheadGamma.gamma (2 : ℤ) := rfl
  rw [h, gamma_int 2]
  norm_num

/-- For the functor `Γ : Ab ⥤ Ab`: on the morphism ⸢multiply by `3`⸣ of `ℤ`, `Γ` gives the
homomorphism of `Γ(ℤ)` sending `γ(1)` to `γ(3) = 9 γ(1)`. Here `γ(3) = 3² γ(1)`; the
identity functor's value would be `3 γ(1)` read through `Γ(ℤ) ≅ ℤ` as `3 ≠ 9`, and a constant
functor's `0` or `γ(1)`.
Catalogue: qt-def-whitehead-s-functor. -/
theorem functor_int_triple :
    (WhiteheadGamma.functor.map (AddCommGrpCat.ofHom (3 • AddMonoidHom.id ℤ))).hom
        (WhiteheadGamma.gamma (1 : ℤ)) = (9 : ℤ) • WhiteheadGamma.gamma (1 : ℤ) := by
  have h : (WhiteheadGamma.functor.map (AddCommGrpCat.ofHom (3 • AddMonoidHom.id ℤ))).hom
      (WhiteheadGamma.gamma (1 : ℤ)) = WhiteheadGamma.gamma (3 : ℤ) := rfl
  rw [h, gamma_int 3]
  norm_num
  rfl

/-- On the `ζ`-braided model the automorphism that belongs to the object of degree `-n` is `ζ^{n²}`.
-/
theorem joyalStreetQuadratic_z3Lines_deg (n : ℤ) :
    SHom.val (joyalStreetQuadratic (⟨-n⟩ : Z3Lines) ⟨n⟩) =
      Multiplicative.ofAdd ((n ^ 2 : ℤ) : ZMod 3) := by
  rw [jsq_val, bichar_val, mul_one, pow_two]

/-- Test for `π₂`: the isomorphism classes of objects of the super lines (`ℤ/2`-graded lines
with the Koszul sign braiding) are exactly two, the even and the odd line. Not proved here; objects
are degrees in `ℤ/2` and objects of different degree have no morphism between them. A one-point
or empty type gives `1` or `0`.
Catalogue: qt-con-joyal-street-description-of-the-whitehead-invariants-of-a-br. -/
theorem pi2_superLines_card : Nat.card (IsBraidedTwoGroup.Pi2 SuperLines) = 2 := by
  rw [Nat.card_congr (pi2Equiv.toEquiv.trans Multiplicative.toAdd), Nat.card_zmod]

/-- Test for `π₃`: the automorphisms of the unit of the `ζ`-braided model are its three scalars
`1, ζ, ζ²` (`ζ` of order `3`). An endomorphism of the unit is a scalar of
`ℤ/3` written multiplicatively, and every scalar is invertible. A one-point type gives `1`.
Catalogue: qt-con-joyal-street-description-of-the-whitehead-invariants-of-a-br. -/
theorem pi3_z3Lines_card : Nat.card (IsBraidedTwoGroup.Pi3 Z3Lines) = 3 := by
  rw [Nat.card_congr (pi3Equiv.toEquiv.trans Multiplicative.toAdd), Nat.card_zmod]

end TwoGroupSanity

namespace TwoGroupSanity

section QuadraticMap

universe v u

open IsBraidedTwoGroup

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

theorem unitAct_braiding_tensor_self {X Y : C} {a d m : 𝟙_ C ⟶ 𝟙_ C}
    (ha : unitAct a (X ⊗ X) = (β_ X X).hom) (hd : unitAct d (Y ⊗ Y) = (β_ Y Y).hom)
    (hm : unitAct m (Y ⊗ X) = (β_ Y X).hom ≫ (β_ X Y).hom) :
    unitAct (a ≫ d ≫ m) ((X ⊗ Y) ⊗ (X ⊗ Y)) = (β_ (X ⊗ Y) (X ⊗ Y)).hom := by
  have key : (β_ (X ⊗ Y) (X ⊗ Y)).hom = unitAct a _ ≫ unitAct d _ ≫
      ((α_ X Y (X ⊗ Y)).hom ≫ X ◁ (α_ Y X Y).inv ≫
        X ◁ (((β_ Y X).hom ≫ (β_ X Y).hom) ▷ Y) ≫ X ◁ (α_ Y X Y).hom ≫
          (α_ X Y (X ⊗ Y)).inv) := by
    rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
      BraidedCategory.braiding_tensor_right_hom, ← ha, ← hd]
    simp only [whiskerLeft_comp, comp_whiskerRight, whiskerLeft_unitAct, unitAct_whiskerRight,
      Category.assoc]
    simp only [← unitAct_naturality_assoc d]
    simp only [← unitAct_naturality_assoc a]
    monoidal
  rw [key, ← hm, unitAct_whiskerRight, whiskerLeft_unitAct, unitAct_comp, unitAct_comp]
  simp only [← unitAct_naturality_assoc m, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id,
    Category.comp_id]

theorem unitAct_doubleBraiding_tensor {X Y Z : C} {m n : 𝟙_ C ⟶ 𝟙_ C}
    (hm : unitAct m (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom)
    (hn : unitAct n (X ⊗ Z) = (β_ X Z).hom ≫ (β_ Z X).hom) :
    unitAct (m ≫ n) (X ⊗ (Y ⊗ Z)) = (β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom := by
  have key : (β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom =
      (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
        Y ◁ ((β_ X Z).hom ≫ (β_ Z X).hom) ≫ (α_ Y X Z).inv ≫ (β_ Y X).hom ▷ Z ≫
          (α_ X Y Z).hom := by
    rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
    simp only [whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [key, ← hn, whiskerLeft_unitAct]
  simp only [← unitAct_naturality_assoc n, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, ← hm, unitAct_whiskerRight, ← unitAct_naturality_assoc,
    Iso.inv_hom_id, Category.comp_id, unitAct_comp, unitAct_naturality]

theorem unitAct_doubleBraiding_swap {X Y : C} {m : 𝟙_ C ⟶ 𝟙_ C}
    (hm : unitAct m (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom) :
    unitAct m (Y ⊗ X) = (β_ Y X).hom ≫ (β_ X Y).hom := by
  rw [← cancel_epi (β_ X Y).hom, ← unitAct_naturality, hm, Category.assoc]

variable [IsBraidedTwoGroup C]

/-- In a braided 2-group the automorphism of the unit that belongs to an object `X` is the braiding
of `X` with itself. -/
theorem joyalStreetQuadratic_whiskerRight (X Y : C) [ExactPairing X Y] :
    joyalStreetQuadratic X Y ▷ (X ⊗ X) =
      (λ_ (X ⊗ X)).hom ≫ (β_ X X).hom ≫ (λ_ (X ⊗ X)).inv := by
  rw [← unitAct_joyalStreetQuadratic X Y, unitAct]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- With the braiding `X ⊗ Y ⟶ Y ⊗ X` in the place of the inverse of the braiding `Y ⊗ X ⟶ X ⊗ Y`,
the same formula gives the inverse automorphism. -/
theorem joyalStreetQuadratic_comp_otherBraiding (X Y : C) [ExactPairing X Y] :
    joyalStreetQuadratic X Y ≫ η_ X Y ≫ (β_ X Y).hom ≫ ε_ X Y = 𝟙 (𝟙_ C) := by
  have h : unitAct (η_ X Y ≫ (β_ X Y).hom ≫ ε_ X Y) (X ⊗ X) = (β_ X X).inv :=
    @unitAct_joyalStreetQuadratic C _ _ (reverseBraiding C) _ X Y _
  refine unitAct_injective (X ⊗ X) (Y ⊗ Y) ?_
  rw [unitAct_comp, h, unitAct_joyalStreetQuadratic, Iso.hom_inv_id, unitAct_id]

theorem exists_unitAct_eq_of_isBraidedTwoGroup (X : C) (f : X ⟶ X) :
    ∃ u : 𝟙_ C ⟶ 𝟙_ C, unitAct u X = f := by
  let _ := rightRigidCategory C
  exact exists_unitAct_eq X (Xᘁ : C) f

theorem unitAct_injective_of_isBraidedTwoGroup (X : C) {u v : 𝟙_ C ⟶ 𝟙_ C}
    (h : unitAct u X = unitAct v X) : u = v := by
  let _ := rightRigidCategory C
  exact unitAct_injective X (Xᘁ : C) h

/-- The quadratic map sends the class of every object `X` to the braiding of `X` with itself. -/
theorem unitAct_quadraticMap (X : C) :
    unitAct (quadraticMap C (toSkeleton X)).hom (X ⊗ X) = (β_ X X).hom := by
  let _ := rightRigidCategory C
  let X' : C := (fromSkeleton C).obj (toSkeleton X)
  let i : X' ≅ X := fromSkeletonToSkeletonIso X
  have h : unitAct (quadraticMap C (toSkeleton X)).hom (X' ⊗ X') = (β_ X' X').hom :=
    unitAct_joyalStreetQuadratic X' (X'ᘁ : C)
  rw [← cancel_epi (i.hom ⊗ₘ i.hom), ← unitAct_naturality, h, BraidedCategory.braiding_naturality]

/-- The quadratic map may be computed from any object `X` of a class and any dual of `X`. -/
theorem quadraticMap_toSkeleton (X Y : C) [ExactPairing X Y] :
    (quadraticMap C (toSkeleton X)).hom = joyalStreetQuadratic X Y :=
  unitAct_injective_of_isBraidedTwoGroup (X ⊗ X) ((unitAct_quadraticMap X).trans
    (unitAct_joyalStreetQuadratic X Y).symm)

/-- The class of an object in `π₂`. -/
def pi2Class {C : Type u} [Category.{v} C] (X : C) : Pi2 C := toSkeleton X

theorem exists_pi2Class {C : Type u} [Category.{v} C] (x : Pi2 C) : ∃ X : C, pi2Class X = x :=
  Quotient.exists_rep x

theorem pi2Class_tensor (X Y : C) : pi2Class (X ⊗ Y) = pi2Class X * pi2Class Y :=
  Skeleton.toSkeleton_tensorObj X Y

/-- The double braiding of two objects, read as an element of `π₃`. -/
theorem exists_doubleBraiding (X Y : C) : ∃ m : Pi3 C,
    unitAct (Iso.hom (m : Aut (𝟙_ C))) (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom := by
  obtain ⟨u, hu⟩ :=
    exists_unitAct_eq_of_isBraidedTwoGroup (X ⊗ Y) ((β_ X Y).hom ≫ (β_ Y X).hom)
  exact ⟨asIso u, hu⟩

/-- The quadratic map on a product differs from the product of its values by the double braiding. -/
theorem quadraticMap_tensor {X Y : C} {m : Pi3 C}
    (hm : unitAct (Iso.hom (m : Aut (𝟙_ C))) (Y ⊗ X) = (β_ Y X).hom ≫ (β_ X Y).hom) :
    quadraticMap C (pi2Class (X ⊗ Y)) =
      m * quadraticMap C (pi2Class Y) * quadraticMap C (pi2Class X) :=
  Iso.ext <| unitAct_injective_of_isBraidedTwoGroup ((X ⊗ Y) ⊗ (X ⊗ Y)) <|
    (unitAct_quadraticMap (X ⊗ Y)).trans
      (unitAct_braiding_tensor_self (unitAct_quadraticMap X) (unitAct_quadraticMap Y) hm).symm

theorem quadraticMap_cubic (x y z : Pi2 C) :
    quadraticMap C x * quadraticMap C y * quadraticMap C z * quadraticMap C (x * y * z) =
      quadraticMap C (x * y) * quadraticMap C (y * z) * quadraticMap C (z * x) := by
  obtain ⟨X, rfl⟩ := exists_pi2Class x
  obtain ⟨Y, rfl⟩ := exists_pi2Class y
  obtain ⟨Z, rfl⟩ := exists_pi2Class z
  obtain ⟨m, hm⟩ := exists_doubleBraiding Y X
  obtain ⟨n, hn⟩ := exists_doubleBraiding Z Y
  obtain ⟨k, hk⟩ := exists_doubleBraiding Z X
  have h : unitAct (Iso.hom (n * k : Aut (𝟙_ C))) (Z ⊗ (X ⊗ Y)) =
      (β_ Z (X ⊗ Y)).hom ≫ (β_ (X ⊗ Y) Z).hom := unitAct_doubleBraiding_tensor hk hn
  simp only [← pi2Class_tensor]
  rw [quadraticMap_tensor (X := X ⊗ Y) (m := (n * k : Pi3 C)) h,
    quadraticMap_tensor hm, quadraticMap_tensor hn,
    quadraticMap_tensor (unitAct_doubleBraiding_swap hk)]
  ac_rfl

theorem quadraticMap_inv (x : Pi2 C) : quadraticMap C x⁻¹ = quadraticMap C x := by
  obtain ⟨X, rfl⟩ := exists_pi2Class x
  let _ := rightRigidCategory C
  have h : (pi2Class X)⁻¹ = pi2Class (Xᘁ : C) := inv_eq_of_mul_eq_one_right <| by
    rw [← pi2Class_tensor]
    exact toSkeleton_eq_toSkeleton_iff.2 ⟨(asIso (η_ X (Xᘁ : C))).symm⟩
  let _ : ExactPairing (Xᘁ : C) X := BraidedCategory.exactPairing_swap X (Xᘁ : C)
  rw [h]
  exact Iso.ext <| (quadraticMap_toSkeleton (Xᘁ : C) X).trans <|
    (joyalStreetQuadratic_swap (Xᘁ : C) X).trans (quadraticMap_toSkeleton X (Xᘁ : C)).symm

/-- The map `q : π₂ → π₃` of a braided 2-group is a quadratic map of abelian groups. -/
theorem exists_quadraticMap_eq :
    ∃ Q : QuadraticMap ℤ (Additive (Pi2 C)) (Additive (Pi3 C)),
      ∀ x : Pi2 C, Q (.ofMul x) = .ofMul (quadraticMap C x) := by
  obtain ⟨Q, hQ⟩ := (quadraticMap_agreement fun x : Additive (Pi2 C) =>
    Additive.ofMul (quadraticMap C x.toMul)).2
      ⟨fun a => congrArg Additive.ofMul (quadraticMap_inv a.toMul).symm,
        fun a b c => congrArg Additive.ofMul (quadraticMap_cubic a.toMul b.toMul c.toMul)⟩
  exact ⟨Q, fun x => congrFun hQ (.ofMul x)⟩

end QuadraticMap

/-- On the skeletal model the quadratic map sends the class of the object of degree `a` to `c a a`.
-/
theorem quadraticMap_val {A G : Type} [AddCommGroup A] [CommGroup G] {c : A →+ A →+ Additive Gˣ}
    (X : Skel A G c) :
    SHom.val (IsBraidedTwoGroup.quadraticMap (Skel A G c) (toSkeleton X)).hom =
      ((c X.deg X.deg).toMul : G) := by
  have h := congrArg SHom.val (unitAct_quadraticMap X)
  simpa only [unitAct, comp_val, leftUnitor_inv_val, leftUnitor_hom_val, whiskerRight_val,
    braiding_hom_val, one_mul, mul_one] using h

/-- On the `ζ`-braided model the class of the object of degree `n` goes to `ζ^{n²}`. -/
theorem quadraticMap_z3Lines (n : ℤ) :
    SHom.val (IsBraidedTwoGroup.quadraticMap Z3Lines (toSkeleton (⟨n⟩ : Z3Lines))).hom =
      Multiplicative.ofAdd ((n ^ 2 : ℤ) : ZMod 3) := by
  rw [quadraticMap_val, bichar_val, mul_one, pow_two]

/-- The quadratic map is no homomorphism: on the `ζ`-braided model the object of degree `2` has the
same value `ζ` as the object of degree `1`, and not its square. -/
theorem quadraticMap_z3Lines_two_not_square :
    SHom.val (IsBraidedTwoGroup.quadraticMap Z3Lines (toSkeleton (⟨2⟩ : Z3Lines))).hom =
        Multiplicative.ofAdd (1 : ZMod 3) ∧
      SHom.val (IsBraidedTwoGroup.quadraticMap Z3Lines (toSkeleton (⟨2⟩ : Z3Lines))).hom ≠
        SHom.val (IsBraidedTwoGroup.quadraticMap Z3Lines (toSkeleton (⟨1⟩ : Z3Lines))).hom *
          SHom.val (IsBraidedTwoGroup.quadraticMap Z3Lines (toSkeleton (⟨1⟩ : Z3Lines))).hom := by
  rw [quadraticMap_z3Lines, quadraticMap_z3Lines]
  exact ⟨by decide, by decide⟩

/-- The quadratic map of the super lines sends the class of the odd line to `-1`. -/
theorem quadraticMap_superLines_odd :
    SHom.val (IsBraidedTwoGroup.quadraticMap SuperLines (toSkeleton (⟨1⟩ : SuperLines))).hom =
      -1 := by
  rw [quadraticMap_val]
  decide

end TwoGroupSanity
