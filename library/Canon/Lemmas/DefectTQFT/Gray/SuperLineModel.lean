import Canon.Lemmas.DefectTQFT.Gray.Builder.DualRealisation
import Canon.Lemmas.DefectTQFT.Gray.SuperLineScalars
import Mathlib.Algebra.Field.Rat

/-!
# A linear Gray category with duals built from even and odd lines

One object, integers as 1- and as 2-morphisms, both composed by addition, and rational numbers as
3-morphisms between 2-morphisms of the same parity, none but zero otherwise. Exchanging two odd
2-morphisms gives a sign, the evaluation and coevaluation of an odd 2-morphism are `-1`, and the
Z of the 1-morphism `f` is the 2-morphism `2 * f`, isomorphic to the straight one but not equal
to it.

## Main definitions

* `DefectTQFT.SuperLines.operations`: the operations.

## Main results

* `DefectTQFT.SuperLines.isLinearGrayCategoryWithDuals_operations`: they form a linear Gray
  category with duals.
-/

noncomputable section

namespace DefectTQFT.SuperLines

open CategoryTheory Bicategory
open scoped GrayOperations.IsCoherent

/-- The operations. -/
def operations : GrayDualOperations.{0, 0, 0, 0} ℚ False where
  Obj := Unit
  Hom₁ _ _ := ℤ
  Hom₂ _ _ := ℤ
  Hom₃ x y := cells x y
  id₁ _ := 0
  comp₁ f g := f + g
  id₂ _ := 0
  comp₂ x y := x + y
  box₂ x y := x + y
  id₃ x := cell (by simp) 1
  comp₃ := LinearMap.mk₂ ℚ (fun φ ψ => ⟨φ.1 * ψ.1, mul_mem_cells φ ψ⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _)) (fun _ _ _ => Subtype.ext (mul_left_comm _ _ _))
  hcomp₃ := LinearMap.mk₂ ℚ (fun φ ψ => ⟨φ.1 * ψ.1, mul_mem_cells_add φ ψ⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _)) (fun _ _ _ => Subtype.ext (mul_left_comm _ _ _))
  box₃ := LinearMap.mk₂ ℚ (fun φ ψ => ⟨φ.1 * ψ.1, mul_mem_cells_add φ ψ⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _)) (fun _ _ _ => Subtype.ext (mul_left_comm _ _ _))
  tensorator x y := cell (by simp [Int.even_sub, Int.even_add]; tauto) (sign (x * y))
  sharp f := -f
  dagger x := -x
  ev x := cell (by simp) (sign x)
  coev x := cell (by simp) (sign x)
  fold f := f
  zorro f := f + f
  straight _ := 0
  zorro_eq f := ⟨neg_neg (G := ℤ) f, (add_assoc (G := ℤ) f (-f) f).symm,
    show (f + f : ℤ) = 0 + f + (-(-f) + 0) by ring⟩
  straight_eq f := ⟨(add_zero (M := ℤ) f).symm, (zero_add (M := ℤ) f).symm, rfl⟩
  triangulator f := cell (by simp) (turn f)

/-- Equal integers are the same 2-morphism. -/
theorem arrow_heq {x y : ℤ} (h : x = y) : HEq x y := heq_of_eq h

theorem val_castSource {a b : operations.Obj} {f g : operations.Hom₁ a b}
    {x x' y : operations.Hom₂ f g} (h : x = x')
    (φ : operations.Hom₃ x y) :
    ((operations.toGrayOperations.castSource h φ) : cells x' y).1 = (φ : cells x y).1 := by
  subst h; rfl

theorem sign_mul_val {x y : ℤ} (φ : cells x y) : sign x * φ.1 = sign y * φ.1 := by
  by_cases h : Even (x - y)
  · rw [sign_congr h]
  · simp [φ.2 h]

theorem split_box (x y : ℤ) : x + y = x + 0 + (0 + y) := by ring

theorem spread_right (x y : ℤ) : x + y + 0 = x + 0 + (y + 0) := by ring

theorem spread_left (x y : ℤ) : 0 + (x + y) = 0 + x + (0 + y) := by ring

theorem even_neg_sub {x y : ℤ} (h : Even (x - y)) : Even (y - x) := by
  rw [show y - x = -(x - y) by ring]
  exact h.neg

theorem even_exchange (x y : ℤ) : Even (0 + y + (x + 0) - (x + 0 + (0 + y))) := by simp [add_comm]

theorem natural_sign {x x' y y' : ℤ} (φ : cells x x') (ψ : cells y y') :
    φ.1 * 1 * (1 * ψ.1) * sign (x' * y') = sign (x * y) * (1 * ψ.1 * (φ.1 * 1)) := by
  by_cases h₁ : Even (x - x')
  · by_cases h₂ : Even (y - y')
    · have h : Even (x' * y' - x * y) := by
        rw [show x' * y' - x * y = -((x - x') * y') - x * (y - y') by ring]
        exact ((h₁.mul_right _).neg).sub (h₂.mul_left _)
      rw [sign_congr h]
      ring
    · simp [ψ.2 h₂]
  · simp [φ.2 h₁]

theorem exchanged_left (y : ℤ) : 0 + y + (0 + 0) = 0 + y := by ring

theorem add_exchanged_left (y : ℤ) : 0 + 0 + (0 + y) = 0 + y := by ring

theorem exchanged_right (x : ℤ) : 0 + 0 + (x + 0) = x + 0 := by ring

theorem add_exchanged_right (x : ℤ) : x + 0 + (0 + 0) = x + 0 := by ring

theorem split_left (x x' y : ℤ) : x + x' + 0 + (0 + y) = x + 0 + (x' + 0 + (0 + y)) := by ring

theorem split_left' (x x' y : ℤ) : 0 + y + (x + x' + 0) = 0 + y + (x + 0) + (x' + 0) := by ring

theorem split_right (x y y' : ℤ) : x + 0 + (0 + (y + y')) = x + 0 + (0 + y) + (0 + y') := by ring

theorem split_right' (x y y' : ℤ) : 0 + (y + y') + (x + 0) = 0 + y + (0 + y' + (x + 0)) := by ring

theorem move_right (x z : ℤ) : x + 0 + 0 + (0 + z) = x + 0 + (0 + (0 + z)) := by ring

theorem move_right' (x z : ℤ) : 0 + z + (x + 0 + 0) = 0 + (0 + z) + (x + 0) := by ring

theorem move_middle (y z : ℤ) : 0 + y + 0 + (0 + z) = 0 + (y + 0 + (0 + z)) := by ring

theorem move_middle' (y z : ℤ) : 0 + z + (0 + y + 0) = 0 + (0 + z + (y + 0)) := by ring

theorem move_back (x y : ℤ) : x + 0 + (0 + y) + 0 = x + 0 + (0 + (y + 0)) := by ring

theorem move_back' (x y : ℤ) : 0 + y + (x + 0) + 0 = 0 + (y + 0) + (x + 0) := by ring

theorem sign_zero_mul (y : ℤ) : sign (0 * y) = 1 := by simp [sign_zero]

theorem sign_mul_zero (x : ℤ) : sign (x * 0) = 1 := by simp [sign_zero]

theorem sign_split_left (x x' y : ℤ) :
    sign ((x + x') * y) = 1 * sign (x' * y) * (sign (x * y) * 1) := by
  rw [add_mul, sign_add]
  ring

theorem sign_split_right (x y y' : ℤ) :
    sign (x * (y + y')) = sign (x * y) * 1 * (1 * sign (x * y')) := by
  rw [mul_add, sign_add]
  ring

theorem sign_move_right (x z : ℤ) : sign ((x + 0) * z) = sign (x * (0 + z)) := by simp

theorem sign_move_middle (y z : ℤ) : sign ((0 + y) * z) = 1 * sign (y * z) := by simp

theorem sign_move_back (x y : ℤ) : sign (x * y) * 1 = sign (x * (y + 0)) := by simp

theorem isCoherent : operations.toGrayOperations.IsCoherent where
  id_comp₁ f := Int.zero_add f
  comp₁_id f := Int.add_zero f
  comp₁_assoc f g h := Int.add_assoc f g h
  id_comp₂ x := Int.zero_add x
  comp₂_id x := Int.add_zero x
  comp₂_assoc x y z := Int.add_assoc x y z
  box₂_eq x y := split_box x y
  box₂_id _ _ := Int.add_zero 0
  box₂_comp_id x y _ := spread_right x y
  box₂_id_comp _ _ _ _ x y := spread_left x y
  box₂_assoc x y z := arrow_heq (Int.add_assoc x y z)
  id_box₂ x := arrow_heq (Int.zero_add x)
  box₂_id₁ x := arrow_heq (Int.add_zero x)
  id_comp₃ φ := Subtype.ext (one_mul _)
  comp₃_id φ := Subtype.ext (mul_one _)
  comp₃_assoc φ ψ χ := Subtype.ext (mul_assoc _ _ _)
  hcomp₃_assoc φ ψ χ := cell_heq (Int.add_assoc _ _ _) (Int.add_assoc _ _ _) (mul_assoc _ _ _)
  id_hcomp₃ φ := cell_heq (Int.zero_add _) (Int.zero_add _) (one_mul _)
  hcomp₃_id φ := cell_heq (Int.add_zero _) (Int.add_zero _) (mul_one _)
  hcomp₃_id_id _ _ := Subtype.ext (one_mul _)
  interchange φ φ' ψ ψ' := Subtype.ext (mul_mul_mul_comm _ _ _ _)
  box₃_eq φ ψ := cell_heq (by exact split_box _ _) (by exact split_box _ _)
    (show (φ.1 : ℚ) * ψ.1 = φ.1 * 1 * (1 * ψ.1) by ring)
  box₃_id_id _ _ := Subtype.ext (one_mul _)
  box₃_comp φ φ' ψ ψ' := Subtype.ext (mul_mul_mul_comm _ _ _ _)
  box₃_hcomp_id φ χ _ := cell_heq (by exact spread_right _ _) (by exact spread_right _ _)
    (show (φ.1 : ℚ) * χ.1 * 1 = φ.1 * 1 * (χ.1 * 1) by ring)
  box₃_id_hcomp _ _ _ _ _ _ _ _ ψ χ :=
    cell_heq (by exact spread_left _ _) (by exact spread_left _ _)
      (show 1 * ((ψ.1 : ℚ) * χ.1) = 1 * ψ.1 * (1 * χ.1) by ring)
  box₃_assoc φ ψ χ := cell_heq (Int.add_assoc _ _ _) (Int.add_assoc _ _ _) (mul_assoc _ _ _)
  id_box₃ φ := cell_heq (Int.zero_add _) (Int.zero_add _) (one_mul _)
  box₃_id₁ φ := cell_heq (Int.add_zero _) (Int.add_zero _) (mul_one _)
  tensorator_invertible x y := ⟨cell (even_exchange x y) (exchangeSign x y),
    Subtype.ext (sign_mul_self _), Subtype.ext (sign_mul_self _)⟩
  tensorator_natural φ ψ := Subtype.ext (natural_sign φ ψ)
  tensorator_id_left _ _ _ y := cell_heq (add_exchanged_left y) (exchanged_left y) (sign_zero_mul y)
  tensorator_id_right x _ := cell_heq (add_exchanged_right x) (exchanged_right x) (sign_mul_zero x)
  tensorator_comp_left x x' y := by
    refine cell_heq (split_left x x' y) (split_left' x x' y) ?_
    refine (sign_split_left x x' y).trans ?_
    refine congrArg₂ (fun s t : ℚ => s * t) rfl (Eq.trans ?_ (val_castSource _ _).symm)
    rfl
  tensorator_comp_right x y y' := by
    refine cell_heq (split_right x y y') (split_right' x y y') ?_
    refine (sign_split_right x y y').trans ?_
    refine congrArg₂ (fun s t : ℚ => s * t) rfl (Eq.trans ?_ (val_castSource _ _).symm)
    rfl
  tensorator_box_left x _ _ _ z := cell_heq (move_right x z) (move_right' x z) (sign_move_right x z)
  tensorator_box_middle _ _ _ y _ _ z :=
    cell_heq (move_middle y z) (move_middle' y z) (sign_move_middle y z)
  tensorator_box_right x _ _ y _ := cell_heq (move_back x y) (move_back' x y) (sign_move_back x y)

instance : Fact operations.toGrayOperations.IsCoherent :=
  ⟨isCoherent⟩

variable {a b c : operations.Obj}

/-- The scalar of a 3-morphism. -/
abbrev val {f g : operations.Hom₁ a b} {x y : f ⟶ g} (φ : x ⟶ y) : ℚ :=
  (φ : cells x y).1

theorem val_eqToHom {f g : operations.Hom₁ a b} {x y : f ⟶ g} (h : x = y) :
    val (eqToHom h) = 1 := by
  subst h; rfl

theorem hom₃_ext {f g : operations.Hom₁ a b} {x y : f ⟶ g} {φ ψ : x ⟶ y} (h : val φ = val ψ) :
    φ = ψ :=
  Subtype.ext h

theorem val_comp {f g : operations.Hom₁ a b} {x y z : f ⟶ g} (φ : x ⟶ y) (ψ : y ⟶ z) :
    val (φ ≫ ψ) = val φ * val ψ :=
  rfl

theorem val_whiskerLeft {f g h : operations.Hom₁ a b} (w : f ⟶ g) {x y : g ⟶ h} (φ : x ⟶ y) :
    val (w ◁ φ) = val φ :=
  one_mul _

theorem val_whiskerRight {f g h : operations.Hom₁ a b} {x y : f ⟶ g} (φ : x ⟶ y) (w : g ⟶ h) :
    val (φ ▷ w) = val φ :=
  mul_one _

/-- The sign of a 2-morphism. -/
def homSign {f g : operations.Hom₁ a b} (x : f ⟶ g) : ℚ :=
  sign x

theorem homSign_mul_self {f g : operations.Hom₁ a b} (x : f ⟶ g) : homSign x * homSign x = 1 :=
  sign_mul_self _

theorem homSign_comp {f g h : operations.Hom₁ a b} (x : f ⟶ g) (y : g ⟶ h) :
    homSign (x ≫ y) = homSign x * homSign y :=
  sign_add _ _

theorem val_ev {f g : operations.Hom₁ a b} (x : f ⟶ g) :
    val (operations.evHom x) = homSign x :=
  rfl

theorem val_coev {f g : operations.Hom₁ a b} (x : f ⟶ g) :
    val (operations.coevHom x) = homSign x :=
  rfl

theorem dagger_add (x y : ℤ) : -(x + y) = -y + -x := by ring

theorem dagger_right (x : ℤ) : -(x + 0) = -x + 0 := by ring

theorem dagger_left (y : ℤ) : -(0 + y) = 0 + -y := by ring

theorem coev_tgt (x y : ℤ) : -(x + y) + (x + y) = -y + (-x + x + y) := by ring

theorem fold_split (f g : ℤ) : f + g = g + (0 + (0 + (f + 0))) := by ring

theorem mem_cells_dagger {x y : ℤ} (φ : cells x y) : φ.1 ∈ cells (-y) (-x) := fun h =>
  φ.2 (by rwa [show -y - -x = x - y by ring] at h)

/-- The mate of a 3-morphism. -/
def mate {f g : operations.Hom₁ a b} {x y : f ⟶ g} (φ : x ⟶ y) :
    operations.daggerHom y ⟶ operations.daggerHom x :=
  (⟨val φ, mem_cells_dagger (φ : cells x y)⟩ : cells _ _)

theorem val_mate {f g : operations.Hom₁ a b} {x y : f ⟶ g} (φ : x ⟶ y) : val (mate φ) = val φ :=
  rfl

theorem homSign_dagger {f g : operations.Hom₁ a b} (x : f ⟶ g) :
    homSign (operations.daggerHom x) = homSign x :=
  sign_neg _

theorem homSign_mul_val {f g : operations.Hom₁ a b} {x y : f ⟶ g} (φ : x ⟶ y) :
    homSign x * val φ = homSign y * val φ :=
  sign_mul_val (φ : cells x y)

theorem hasDualLaws : operations.HasDualLaws where
  dagger_id _ := neg_zero (G := ℤ)
  dagger_comp x y := dagger_add x y
  dagger_dagger x := Int.neg_neg x
  dagger_rmapHom x _ := dagger_right x
  dagger_lmapHom _ _ _ y := dagger_left y
  zigzag_dagger x := hom₃_ext (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_eqToHom, val_ev, val_coev]
    rw [one_mul, homSign_mul_self])
  zigzag x := hom₃_ext (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_eqToHom, val_ev, val_coev]
    rw [one_mul, homSign_mul_self])
  coev_id _ := cell_heq rfl rfl sign_zero
  coev_comp x y := cell_heq rfl (coev_tgt x y) (by
    show homSign (x ≫ y) = val (operations.coevHom y ≫ eqToHom (by simp) ≫
      operations.daggerHom y ◁ operations.coevHom x ▷ y)
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_eqToHom, val_coev, homSign_comp]
    ring)
  slide φ := ⟨mate φ, hom₃_ext (by
      simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_coev, val_mate]
      exact homSign_mul_val φ), hom₃_ext (by
      simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_coev, val_mate, val_eqToHom,
        homSign_dagger]
      erw [val_eqToHom]
      rw [one_mul, mul_one]
      exact (homSign_mul_val φ).symm)⟩
  sharp_sharp f := Int.neg_neg f
  sharp_id _ := neg_zero (G := ℤ)
  fold_id _ := heq_of_eq rfl
  sharp_comp f g := dagger_add f g
  fold_comp f g := heq_of_eq (fold_split f g)

theorem eqToHom_arrow {f g : operations.Hom₁ a b} (h : f = g) :
    (eqToHom h : f ⟶ g) = (0 : ℤ) := by
  subst h; rfl

theorem zorro_int {f e₁ e₂ : ℤ} (h₁ : e₁ = 0) (h₂ : e₂ = 0) :
    f + f = 0 + f + (e₁ + (e₂ + - -f + 0)) := by
  subst h₁ h₂; ring

theorem turn_mul_self (f : ℤ) : turn f * turn f = 1 :=
  sign_mul_self _

theorem turn_loop (f : ℤ) : turn f * sign (f * f) * turn (-f) = 1 := by
  have h := turn_add f (-f)
  rw [add_neg_cancel, mul_neg, sign_neg] at h
  calc turn f * sign (f * f) * turn (-f) = turn f * turn (-f) * sign (f * f) := by ring
    _ = turn 0 := h.symm
    _ = 1 := by simp [turn, sign_zero]

theorem even_double (f : ℤ) : Even (f + f - 0) := by simp

/-- Two 2-morphisms of the same parity are isomorphic by a sign. -/
def signIso {f g : operations.Hom₁ a b} {x y : f ⟶ g} {x' y' : ℤ} (hx : x = x') (hy : y = y')
    (h : Even (x' - y')) (r : ℚ) (hr : r * r = 1) : x ≅ y where
  hom := (⟨r, by subst hx hy; exact mem_cells h r⟩ : cells x y)
  inv := (⟨r, by subst hx hy; exact mem_cells (even_neg_sub h) r⟩ : cells y x)
  hom_inv_id := hom₃_ext hr
  inv_hom_id := hom₃_ext hr

theorem val_heq {f g : operations.Hom₁ a b} {x y x' y' : f ⟶ g} (hx : x = x') (hy : y = y')
    {φ : x ⟶ y} {ψ : x' ⟶ y'} (h : HEq φ ψ) : val φ = val ψ := by
  subst hx hy
  cases h
  rfl

theorem val_inv {f g : operations.Hom₁ a b} {x y : f ⟶ g} (e : x ≅ y)
    (h : val e.hom * val e.hom = 1) : val e.inv = val e.hom := by
  have h' : val e.hom * val e.inv = 1 := congrArg val e.hom_inv_id
  calc val e.inv = val e.hom * val e.hom * val e.inv := by rw [h, one_mul]
    _ = val e.hom * (val e.hom * val e.inv) := mul_assoc _ _ _
    _ = val e.hom := by rw [h', mul_one]

/-- The whiskering data of the operations. -/
abbrev lineData : GrayData.{0, 0, 0, 0} :=
  GrayOperations.IsCoherent.grayData operations.toGrayOperations

/-- The scalar of a 3-morphism of the whiskering data. -/
def scalar {a b : lineData.Obj} {f g : lineData.Hom a b} {x y : f ⟶ g} (φ : x ⟶ y) : ℚ :=
  val (a := a) (b := b) φ

section Scalar

variable {a b c : lineData.Obj} {f g h : lineData.Hom a b}

theorem scalar_comp {x y z : f ⟶ g} (φ : x ⟶ y) (ψ : y ⟶ z) :
    scalar (φ ≫ ψ) = scalar φ * scalar ψ :=
  rfl

theorem scalar_eqToHom {x y : f ⟶ g} (e : x = y) : scalar (eqToHom e) = 1 := by
  subst e; rfl

theorem scalar_whiskerLeft (w : f ⟶ g) {x y : g ⟶ h} (φ : x ⟶ y) : scalar (w ◁ φ) = scalar φ :=
  one_mul _

theorem scalar_whiskerRight {x y : f ⟶ g} (φ : x ⟶ y) (w : g ⟶ h) : scalar (φ ▷ w) = scalar φ :=
  mul_one _

theorem scalar_rmap₂ {x y : f ⟶ g} (φ : x ⟶ y) (w : lineData.Hom b c) :
    scalar (lineData.rmap₂ φ w) = scalar φ :=
  mul_one _

theorem scalar_lmap₂ (w : lineData.Hom c a) {x y : f ⟶ g} (φ : x ⟶ y) :
    scalar (lineData.lmap₂ w φ) = scalar φ :=
  one_mul _

theorem scalar_tens (x : f ⟶ g) {p q : lineData.Hom b c} (y : p ⟶ q) :
    scalar (lineData.tens x y).hom = exchangeSign x y :=
  rfl

theorem scalar_tens_inv (x : f ⟶ g) {p q : lineData.Hom b c} (y : p ⟶ q) :
    scalar (lineData.tens x y).inv = exchangeSign x y :=
  val_inv _ (sign_mul_self _)

end Scalar

theorem val_mate_eq {f g : operations.Hom₁ a b} {x y : f ⟶ g} (φ : x ⟶ y) :
    val ((hasDualLaws.pivotal a b).toRightDuals.mate φ) = val φ := by
  have h₁ : operations.coevHom x ≫ operations.daggerHom x ◁ φ =
      operations.coevHom y ≫ mate φ ▷ y := hom₃_ext (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_coev, val_mate]
    exact homSign_mul_val φ)
  exact congrArg val (unit_comp_eq_iff (hasDualLaws.adjunction x) (hasDualLaws.adjunction y)
    (mate φ) φ |>.1 h₁)

theorem exchange_int {f g e : ℤ} (h : e = 0) :
    sign ((0 + (e + - -g)) * (f + 0)) = sign (f * g) := by
  subst h
  congr 1
  ring

section Loops

variable {a b c : lineData.Obj}

/-- The folds of the operations. -/
abbrev lineFolds : lineData.FoldData := hasDualLaws.foldData

theorem scalar_mate {f g : lineData.Hom a b} {x y : f ⟶ g} (φ : x ⟶ y) :
    scalar ((lineFolds.pivotal a b).toRightDuals.mate φ) = scalar φ :=
  val_mate_eq (a := a) (b := b) φ

theorem scalar_compTriangulator
    (t : ∀ {a b : lineData.Obj} (f : lineData.Hom a b), lineFolds.zorro f ≅ GrayData.straight f)
    (f : lineData.Hom a b) (g : lineData.Hom b c) :
    scalar (lineFolds.compTriangulator t f g) = exchangeSign
      (lineData.lmap f (lineFolds.ev g)) (lineData.rmap (lineFolds.fold f) g) *
        (scalar (t g).hom * scalar (t f).hom) := by
  unfold GrayData.FoldData.compTriangulator
  simp only [scalar_comp, scalar_eqToHom, scalar_whiskerLeft, scalar_whiskerRight,
    scalar_tens_inv, scalar_lmap₂, scalar_rmap₂, one_mul, mul_one]

theorem scalar_twistLoop
    (t : ∀ {a b : lineData.Obj} (f : lineData.Hom a b), lineFolds.zorro f ≅ GrayData.straight f)
    (f : lineData.Hom a b) :
    scalar (lineFolds.twistLoop t f) = scalar (t f).inv *
      (exchangeSign (lineFolds.fold f) (lineFolds.fold f) *
        scalar (t (lineFolds.sharp f)).inv) := by
  unfold GrayData.FoldData.twistLoop
  simp only [scalar_comp, scalar_eqToHom, scalar_whiskerLeft, scalar_whiskerRight,
    scalar_tens, scalar_lmap₂, scalar_rmap₂, scalar_mate, one_mul, mul_one]

end Loops

theorem hasTriangulatorLaws :
    GrayDualOperations.HasTriangulatorLaws (O := operations) hasDualLaws where
  zorro_eq f := zorro_int (eqToHom_arrow _) (eqToHom_arrow _)
  straight_eq f := (eqToHom_arrow _).symm
  exists_iso f :=
    ⟨signIso (zorro_int (eqToHom_arrow _) (eqToHom_arrow _)).symm (eqToHom_arrow _) (even_double f)
      (turn f) (turn_mul_self f),
      cell_heq (zorro_int (eqToHom_arrow _) (eqToHom_arrow _)).symm (eqToHom_arrow _) rfl⟩
  triangulator_id _ := cell_heq (Int.add_zero 0) rfl (show turn 0 = 1 by simp [turn, sign_zero])
  triangulator_comp t ht {a b c} f g := by
    have hv : ∀ {a b : operations.Obj} (f : operations.Hom₁ a b), scalar (t f).hom = turn f :=
      fun f => val_heq (zorro_int (eqToHom_arrow _) (eqToHom_arrow _)).symm (eqToHom_arrow _) (ht f)
    apply hom₃_ext
    refine (hv _).trans ?_
    show _ = scalar (hasDualLaws.foldData.compTriangulator t f g)
    refine Eq.trans ?_ (scalar_compTriangulator t f g).symm
    refine (turn_add f g).trans ?_
    refine Eq.trans ?_ (congrArg₂ (fun r s : ℚ => r * s)
      (exchange_int (f := f) (g := g) (eqToHom_arrow _)).symm
      (congrArg₂ (fun r s : ℚ => r * s) (hv g).symm (hv f).symm))
    ring
  untwist t ht {a b} f := by
    have hv : ∀ {a b : operations.Obj} (f : operations.Hom₁ a b), scalar (t f).hom = turn f :=
      fun f => val_heq (zorro_int (eqToHom_arrow _) (eqToHom_arrow _)).symm (eqToHom_arrow _) (ht f)
    have hi : ∀ {a b : operations.Obj} (f : operations.Hom₁ a b), scalar (t f).inv = turn f :=
      fun f => (val_inv _ (by rw [show val (t f).hom = turn f from hv f]
                              exact turn_mul_self _)).trans (hv f)
    apply hom₃_ext
    show scalar (hasDualLaws.foldData.twistLoop t f) = 1
    refine (scalar_twistLoop t f).trans ?_
    refine (congrArg₂ (fun r s : ℚ => r * s) (hi f) (congrArg₂ (fun r s : ℚ => r * s) rfl
      (hi (hasDualLaws.foldData.sharp f)))).trans ?_
    exact (mul_assoc _ _ _).symm.trans (turn_loop f)

/-- The operations of the even and odd lines form a linear Gray category with duals. -/
theorem isLinearGrayCategoryWithDuals_operations : operations.IsLinearGrayCategoryWithDuals :=
  hasTriangulatorLaws.isLinearGrayCategoryWithDuals

end DefectTQFT.SuperLines

end
