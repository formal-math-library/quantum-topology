import Canon.CategoryTheory.Monoidal.DavydovYetter.FormalDeformation
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.ZMod.Basic

noncomputable section

universe v u

open CategoryTheory MonoidalCategory Finset

namespace CategoryTheory.MonoidalCategory.FormalDeformationSanity

/-- An object of the skeletal category of simple `A`-graded lines over `k`. -/
structure GLine (A : Type) (k : Type) where
  /-- The degree. -/
  deg : A

namespace GLine

variable {A : Type} {k : Type} [CommRing k]

/-- The scalars allowed from degree `x` to degree `y` (`k` if equal, else `0`). -/
def homSpace (x y : GLine A k) : AddSubgroup k where
  carrier := {c | x.deg ≠ y.deg → c = 0}
  add_mem' {a b} ha hb h := by rw [ha h, hb h, add_zero]
  zero_mem' _ := rfl
  neg_mem' {a} ha h := by rw [ha h, neg_zero]

instance : Category (GLine A k) where
  Hom x y := homSpace x y
  id _ := ⟨1, fun h => absurd rfl h⟩
  comp {x y z} f g := ⟨f.1 * g.1, fun h => by
    by_cases hxy : x.deg = y.deg
    · rw [g.2 fun e => h (hxy.trans e), mul_zero]
    · rw [f.2 hxy, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

theorem hom_ext {x y : GLine A k} {f g : x ⟶ y} (h : f.1 = g.1) : f = g := Subtype.ext h

theorem hom_val_eq {x y : GLine A k} {f g : x ⟶ y} (h : f = g) : f.1 = g.1 := h ▸ rfl

@[simp] theorem comp_val {x y z : GLine A k} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).1 = f.1 * g.1 := rfl

@[simp] theorem id_val (x : GLine A k) : (𝟙 x : x ⟶ x).1 = 1 := rfl

instance (x y : GLine A k) : AddCommGroup (x ⟶ y) := inferInstanceAs (AddCommGroup (homSpace x y))

@[simp] theorem hom_add_val {x y : GLine A k} (f g : x ⟶ y) : (f + g).1 = f.1 + g.1 := rfl

@[simp] theorem hom_zero_val (x y : GLine A k) : (0 : x ⟶ y).1 = 0 := rfl

instance : Preadditive (GLine A k) where
  add_comp _ _ _ f f' g := hom_ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := hom_ext (mul_add f.1 g.1 g'.1)

theorem hom_sum_val {x y : GLine A k} {ι : Type} (s : Finset ι) (f : ι → (x ⟶ y)) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 :=
  map_sum (homSpace x y).subtype f s

/-- The isomorphism, with scalar `1`, between two lines of the same degree. -/
def isoOfDeg {x y : GLine A k} (h : x.deg = y.deg) : x ≅ y where
  hom := ⟨1, fun h' => absurd h h'⟩
  inv := ⟨1, fun h' => absurd h.symm h'⟩
  hom_inv_id := hom_ext (mul_one 1)
  inv_hom_id := hom_ext (mul_one 1)

variable [AddCommGroup A]

instance : MonoidalCategoryStruct (GLine A k) where
  tensorObj x y := ⟨x.deg + y.deg⟩
  whiskerLeft x {_ _} g := ⟨g.1, fun h => g.2 fun e => h (congrArg (x.deg + ·) e)⟩
  whiskerRight {_ _} f y := ⟨f.1, fun h => f.2 fun e => h (congrArg (· + y.deg) e)⟩
  tensorHom {x x' _ _} f g := ⟨f.1 * g.1, fun h => by
    by_cases hx : x.deg = x'.deg
    · rw [g.2 fun e => h (congrArg₂ (· + ·) hx e), mul_zero]
    · rw [f.2 hx, zero_mul]⟩
  tensorUnit := ⟨0⟩
  associator x y z := isoOfDeg (add_assoc x.deg y.deg z.deg)
  leftUnitor x := isoOfDeg (zero_add x.deg)
  rightUnitor x := isoOfDeg (add_zero x.deg)

@[simp] theorem tensorObj_deg (x y : GLine A k) : (x ⊗ y).deg = x.deg + y.deg := rfl
@[simp] theorem whiskerLeft_val (x : GLine A k) {y y' : GLine A k} (g : y ⟶ y') :
    (x ◁ g).1 = g.1 := rfl
@[simp] theorem whiskerRight_val {x x' : GLine A k} (f : x ⟶ x') (y : GLine A k) :
    (f ▷ y).1 = f.1 := rfl
@[simp] theorem tensorHom_val {x x' y y' : GLine A k} (f : x ⟶ x') (g : y ⟶ y') :
    (f ⊗ₘ g).1 = f.1 * g.1 := rfl
@[simp] theorem assoc_hom_val (x y z : GLine A k) : (α_ x y z).hom.1 = 1 := rfl
@[simp] theorem assoc_inv_val (x y z : GLine A k) : (α_ x y z).inv.1 = 1 := rfl
@[simp] theorem leftUnitor_hom_val (x : GLine A k) : (λ_ x).hom.1 = 1 := rfl
@[simp] theorem rightUnitor_hom_val (x : GLine A k) : (ρ_ x).hom.1 = 1 := rfl

instance : MonoidalCategory (GLine A k) where
  tensorHom_def := by
    intros; apply hom_ext; simp only [comp_val, tensorHom_val, whiskerLeft_val, whiskerRight_val]
  id_tensorHom_id := by
    intros; apply hom_ext; simp only [id_val, tensorHom_val]; ring
  tensorHom_comp_tensorHom := by
    intros; apply hom_ext; simp only [comp_val, tensorHom_val]; ring
  whiskerLeft_id := by intros; apply hom_ext; simp only [id_val, whiskerLeft_val]
  id_whiskerRight := by intros; apply hom_ext; simp only [id_val, whiskerRight_val]
  associator_naturality := by
    intros; apply hom_ext; simp only [comp_val, tensorHom_val, assoc_hom_val]; ring
  leftUnitor_naturality := by
    intros; apply hom_ext
    simp only [comp_val, leftUnitor_hom_val, whiskerLeft_val]; ring
  rightUnitor_naturality := by
    intros; apply hom_ext
    simp only [comp_val, rightUnitor_hom_val, whiskerRight_val]; ring
  pentagon := by
    intros; apply hom_ext
    simp only [comp_val, assoc_hom_val, whiskerLeft_val, whiskerRight_val]; ring
  triangle := by
    intros; apply hom_ext
    simp only [comp_val, assoc_hom_val, whiskerLeft_val, whiskerRight_val, leftUnitor_hom_val,
      rightUnitor_hom_val]; ring

instance : MonoidalPreadditive (GLine A k) where
  whiskerLeft_zero := by intros; apply hom_ext; rfl
  zero_whiskerRight := by intros; apply hom_ext; rfl
  whiskerLeft_add := by intros; apply hom_ext; rfl
  add_whiskerRight := by intros; apply hom_ext; rfl

end GLine

theorem sum_antidiagonal_one {M : Type} [AddCommMonoid M] (f : ℕ × ℕ → M) :
    ∑ p ∈ antidiagonal 1, f p = f (0, 1) + f (1, 0) := by
  rw [Finset.Nat.sum_antidiagonal_succ (n := 0)]
  simp

theorem coeff_mul_mul {R : Type} [CommSemiring R] (n : ℕ) (φ ψ χ : PowerSeries R) :
    PowerSeries.coeff n (φ * (ψ * χ)) = ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2,
      PowerSeries.coeff p.1 φ * (PowerSeries.coeff q.1 ψ * PowerSeries.coeff q.2 χ) := by
  rw [PowerSeries.coeff_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [PowerSeries.coeff_mul, mul_sum]

theorem constantCoeff_inv {k : Type} [CommRing k] (v : (PowerSeries k)ˣ)
    (hv : PowerSeries.constantCoeff (v : PowerSeries k) = 1) :
    PowerSeries.constantCoeff (↑v⁻¹ : PowerSeries k) = 1 := by
  have := congrArg (⇑(PowerSeries.constantCoeff (R := k))) v.mul_inv
  rwa [map_mul, map_one, hv, one_mul] at this

/-- The coboundary `G(x,y) G(x+y,z) G(y,z)⁻¹ G(x,y+z)⁻¹` of a `2`-cochain. -/
def cobd {A : Type} [AddCommGroup A] {M : Type} [CommGroup M] (G : A → A → M) (x y z : A) : M :=
  G x y * G (x + y) z * (G y z)⁻¹ * (G x (y + z))⁻¹

theorem cobd_cocycle {A : Type} [AddCommGroup A] {M : Type} [CommGroup M] (G : A → A → M)
    (x y z w : A) :
    cobd G x y z * (cobd G x (y + z) w * cobd G y z w) =
      cobd G (x + y) z w * cobd G x y (z + w) := by
  apply Additive.ofMul.injective
  simp only [cobd, ofMul_mul, ofMul_inv, add_assoc]
  abel

theorem cobd_gauge {A : Type} [AddCommGroup A] {M : Type} [CommGroup M] (G : A → A → M)
    (x y z : A) : G x y * (G (x + y) z * 1) = cobd G x y z * (G y z * G x (y + z)) := by
  apply Additive.ofMul.injective
  simp only [cobd, ofMul_mul, ofMul_inv, ofMul_one]
  abel

theorem constantCoeff_cobd {A : Type} [AddCommGroup A] {k : Type} [CommRing k]
    (G : A → A → (PowerSeries k)ˣ) (h : ∀ x y, PowerSeries.constantCoeff (G x y : PowerSeries k) = 1)
    (x y z : A) : PowerSeries.constantCoeff (cobd G x y z).val = 1 := by
  simp only [cobd, Units.val_mul, map_mul, h, constantCoeff_inv, mul_one]

/-- The unit `1 + h` of `ℚ[[h]]`. -/
def onePlusX : (PowerSeries ℚ)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff (φ := 1 + PowerSeries.X)).mpr (by simp) |>.unit

theorem val_onePlusX : (onePlusX : PowerSeries ℚ) = 1 + PowerSeries.X := IsUnit.unit_spec _

theorem coeff_one_inv_onePlusX : PowerSeries.coeff 1 (↑onePlusX⁻¹ : PowerSeries ℚ) = -1 := by
  have h := congrArg (⇑(PowerSeries.coeff (R := ℚ) 1)) onePlusX.mul_inv
  have h0 : PowerSeries.coeff 0 (↑onePlusX⁻¹ : PowerSeries ℚ) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_inv _ (by simp [val_onePlusX])
  have c0 : PowerSeries.coeff 0 (1 + PowerSeries.X : PowerSeries ℚ) = 1 := by
    simp
  have c1 : PowerSeries.coeff 1 (1 + PowerSeries.X : PowerSeries ℚ) = 1 := by
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X]
  have c1' : PowerSeries.coeff 1 (1 : PowerSeries ℚ) = 0 := by simp [PowerSeries.coeff_one]
  simp only [PowerSeries.coeff_mul, sum_antidiagonal_one] at h
  rw [val_onePlusX, h0, c0, c1, c1'] at h
  linear_combination h

/-- The twist series on `ℤ/2`, `1 + h` on degrees with `x + y = 1`, else `1`. -/
def G2 (x y : ZMod 2) : (PowerSeries ℚ)ˣ := if x + y = 1 then onePlusX else 1

theorem constantCoeff_G2 (x y : ZMod 2) :
    PowerSeries.constantCoeff (G2 x y : PowerSeries ℚ) = 1 := by
  unfold G2; split_ifs <;> simp [val_onePlusX]

theorem cocycle_G2 (x y z w : ZMod 2) :
    (cobd G2 x y z).val * ((cobd G2 x (y + z) w).val *
      (cobd G2 y z w).val) =
    (cobd G2 (x + y) z w).val * (cobd G2 x y (z + w)).val := by
  simpa only [Units.val_mul] using congrArg Units.val (cobd_cocycle G2 x y z w)

/-- The trilinear form `x₁ y₂ z₃` on `ℤ³`, in `ℚ`. -/
def tri (x y z : ℤ × ℤ × ℤ) : ℚ := ((x.1 * y.2.1 * z.2.2 : ℤ) : ℚ)

/-- The series `exp(h x₁ y₂ z₃)`. -/
def expSeries (x y z : ℤ × ℤ × ℤ) : PowerSeries ℚ :=
  PowerSeries.rescale (tri x y z) (PowerSeries.exp ℚ)

theorem expSeries_cocycle (x y z w : ℤ × ℤ × ℤ) :
    expSeries x y z * (expSeries x (y + z) w * expSeries y z w) =
      expSeries (x + y) z w * expSeries x y (z + w) := by
  have : tri x y z + (tri x (y + z) w + tri y z w) = tri (x + y) z w + tri x y (z + w) := by
    simp only [tri, Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  simp only [expSeries, PowerSeries.exp_mul_exp_eq_exp_add, this]

theorem constantCoeff_expSeries (x y z : ℤ × ℤ × ℤ) :
    PowerSeries.constantCoeff (expSeries x y z) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, expSeries, PowerSeries.coeff_rescale,
    pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_exp]

theorem coeff_one_expSeries (x y z : ℤ × ℤ × ℤ) :
    PowerSeries.coeff 1 (expSeries x y z) = tri x y z := by
  rw [expSeries, PowerSeries.coeff_rescale, pow_one, PowerSeries.coeff_exp]
  simp

section Models

variable {A : Type} [AddCommGroup A] {k : Type} [CommRing k]

open GLine

/-- The formal associator on graded lines with scalar series `Φ x y z`; the pentagon is
the cocycle identity of `Φ` in `k[[h]]`. -/
def ofSeries (Φ : A → A → A → PowerSeries k)
    (h0 : ∀ x y z, PowerSeries.constantCoeff (Φ x y z) = 1)
    (hΦ : ∀ x y z w, Φ x y z * (Φ x (y + z) w * Φ y z w) = Φ (x + y) z w * Φ x y (z + w)) :
    FormalAssociator (GLine A k) where
  a n x y z := ⟨PowerSeries.coeff n (Φ x.deg y.deg z.deg), fun h => absurd (add_assoc _ _ _) h⟩
  a_zero x y z := hom_ext ((PowerSeries.coeff_zero_eq_constantCoeff_apply
    (Φ x.deg y.deg z.deg)).trans (h0 x.deg y.deg z.deg))
  naturality := by
    intro n x x' y y' z z' f g h
    apply hom_ext
    simp only [comp_val, tensorHom_val]
    by_cases hx : x.deg = x'.deg
    · by_cases hy : y.deg = y'.deg
      · by_cases hz : z.deg = z'.deg
        · rw [hx, hy, hz]; ring
        · rw [h.2 hz]; ring
      · rw [g.2 hy]; ring
    · rw [f.2 hx]; ring
  pentagon n x y z w := by
    apply hom_ext
    simp only [hom_sum_val, comp_val, whiskerLeft_val, whiskerRight_val, tensorObj_deg]
    have := congrArg (⇑(PowerSeries.coeff (R := k) n)) (hΦ x.deg y.deg z.deg w.deg)
    rwa [coeff_mul_mul, PowerSeries.coeff_mul] at this

@[simp] theorem ofSeries_val (Φ : A → A → A → PowerSeries k) (h0) (hΦ) (n : ℕ)
    (x y z : GLine A k) :
    ((ofSeries Φ h0 hΦ).a n x y z).1 = PowerSeries.coeff n (Φ x.deg y.deg z.deg) := rfl

/-- The twist on graded lines with scalar series `G x y`. -/
def twistOfSeries (G : A → A → PowerSeries k)
    (h0 : ∀ x y, PowerSeries.constantCoeff (G x y) = 1) : FormalTwist (GLine A k) where
  g n x y := ⟨PowerSeries.coeff n (G x.deg y.deg), fun h => absurd rfl h⟩
  g_zero x y := hom_ext ((PowerSeries.coeff_zero_eq_constantCoeff_apply
    (G x.deg y.deg)).trans (h0 x.deg y.deg))
  naturality := by
    intro n x x' y y' f f'
    apply hom_ext
    simp only [comp_val, tensorHom_val]
    by_cases hx : x.deg = x'.deg
    · by_cases hy : y.deg = y'.deg
      · rw [hx, hy]; ring
      · rw [f'.2 hy]; ring
    · rw [f.2 hx]; ring

@[simp] theorem twistOfSeries_val (G : A → A → PowerSeries k) (h0) (n : ℕ) (x y : GLine A k) :
    ((twistOfSeries G h0).g n x y).1 = PowerSeries.coeff n (G x.deg y.deg) := rfl

end Models

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- The identity twist `g_h = 1`. -/
def idTwist : FormalTwist C where
  g
    | 0, X, Y => 𝟙 (X ⊗ Y)
    | _ + 1, _, _ => 0
  g_zero _ _ := rfl
  naturality n := by
    cases n with
    | zero => intros; simp
    | succ n => intros; simp

omit [MonoidalPreadditive C] in
@[simp] theorem idTwist_g_zero (X Y : C) : (idTwist C).g 0 X Y = 𝟙 (X ⊗ Y) := rfl
omit [MonoidalPreadditive C] in
@[simp] theorem idTwist_g_succ (n : ℕ) (X Y : C) : (idTwist C).g (n + 1) X Y = 0 := rfl

/-- `Vec_{ℤ/2}` lines with the coboundary associator of the twist `G2`. -/
def assocZ2 : FormalAssociator (GLine (ZMod 2) ℚ) :=
  ofSeries (fun x y z => (cobd G2 x y z).val) (constantCoeff_cobd G2 constantCoeff_G2)
    cocycle_G2

/-- The twist `g = 1 + h [x + y = 1]` on `Vec_{ℤ/2}` lines. -/
def twistZ2 : FormalTwist (GLine (ZMod 2) ℚ) :=
  twistOfSeries (fun x y => (G2 x y : PowerSeries ℚ)) constantCoeff_G2

/-- `Vec_{ℤ³}` lines with the associator `exp(h x₁ y₂ z₃)`. -/
def expAssoc : FormalAssociator (GLine (ℤ × ℤ × ℤ) ℚ) :=
  ofSeries expSeries constantCoeff_expSeries expSeries_cocycle

section Props

variable {A : Type} [AddCommGroup A] {k : Type} [CommRing k]

open GLine

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Agreement (Kitaev's gauge directions): each coefficient of a formal twist is a natural
endomorphism of Mathlib's tensor functor `tensor C`.
Catalogue: qt-def-trivial-formal-deformation. -/
theorem exists_natTrans_twist (t : FormalTwist C) (n : ℕ) :
    ∃ η : tensor C ⟶ tensor C, ∀ X Y : C, η.app (X, Y) = t.g n X Y :=
  ⟨{ app := fun p => t.g n p.1 p.2
     naturality := fun _ _ f => t.naturality n f.1 f.2 }, fun _ _ => rfl⟩

omit [MonoidalPreadditive C] in
/-- Agreement: each coefficient of a formal associator is a natural transformation
`leftAssocTensor C ⟶ rightAssocTensor C`, the type of `InfinitesimalDeformation.assoc`.
Catalogue: qt-def-formal-deformation-of-the-associativity-constraint. -/
theorem exists_natTrans_associator (a : FormalAssociator C) (n : ℕ) :
    ∃ η : leftAssocTensor C ⟶ rightAssocTensor C, ∀ X Y Z : C, η.app (X, Y, Z) = a.a n X Y Z :=
  ⟨{ app := fun p => a.a n p.1 p.2.1 p.2.2
     naturality := fun _ _ f => a.naturality n f.1 f.2.1 f.2.2 }, fun _ _ _ => rfl⟩

/-- Degenerate: the constant series is trivial, by the identity twist.
Catalogue: qt-def-trivial-formal-deformation. -/
theorem isTrivial_constant : (FormalAssociator.constant C).IsTrivial := by
  refine ⟨idTwist C, fun n X Y Z => ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    refine (sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_).trans
      (sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_).symm
    all_goals
      obtain ⟨i, j⟩ := p
      obtain ⟨l, m⟩ := q
      rw [mem_antidiagonal] at hp hq
      dsimp only at hp hq ⊢
      rcases i with _ | i <;> rcases l with _ | l <;> rcases m with _ | m <;>
        first | omega | simp

/-- Degenerate: the first-order class of the constant series is zero.
Catalogue: qt-def-formal-deformation-of-the-associativity-constraint. -/
theorem firstOrderClass_constant : (FormalAssociator.constant C).firstOrderClass = 0 := by
  funext X
  simp [FormalAssociator.firstOrderClass]
  exact Limits.comp_zero

/-- The constant series on lines has scalar series `1` (not `1 + h`).
Catalogue: qt-def-formal-deformation-of-the-associativity-constraint. -/
theorem constant_val (n : ℕ) (x y z : GLine A k) :
    ((FormalAssociator.constant (GLine A k)).a n x y z).1 = PowerSeries.coeff n 1 := by
  cases n with
  | zero => simp [PowerSeries.coeff_one]
  | succ n => simp [PowerSeries.coeff_one]

/-- On `Vec_{ℤ/2}` lines the constant series at degrees `(1,0,0)` is `1`.
Catalogue: qt-def-formal-deformation-of-the-associativity-constraint. -/
theorem constant_series_z2 (n : ℕ) :
    ((FormalAssociator.constant (GLine (ZMod 2) ℚ)).a n ⟨1⟩ ⟨0⟩ ⟨0⟩).1 =
      PowerSeries.coeff n (1 : PowerSeries ℚ) :=
  constant_val n _ _ _

/-- Characterisation, easiest instance: on lines the first-order coefficients of any formal
associator satisfy the additive `3`-cocycle identity (the pentagon at order `1`).
Catalogue: qt-def-formal-deformation-of-the-associativity-constraint. -/
theorem firstOrder_cocycle_lines (a : FormalAssociator (GLine A k)) (x y z w : GLine A k) :
    (a.a 1 x y z).1 + (a.a 1 x (y ⊗ z) w).1 + (a.a 1 y z w).1 =
      (a.a 1 (x ⊗ y) z w).1 + (a.a 1 x y (z ⊗ w)).1 := by
  have := hom_val_eq (a.pentagon 1 x y z w)
  simp only [sum_antidiagonal_one, Finset.Nat.antidiagonal_zero, sum_singleton, hom_add_val,
    comp_val, whiskerLeft_val, whiskerRight_val, FormalAssociator.a_zero,
    assoc_hom_val, one_mul, mul_one] at this
  linear_combination this

/-- Characterisation, easiest instance: on lines the order-`1` gauge equation is
`a'₁ + g₁(xy, z) + g₁(x, y) = g₁(x, yz) + g₁(y, z) + a₁`.
Catalogue: qt-def-trivial-formal-deformation. -/
theorem isGaugeFrom_one {t : FormalTwist (GLine A k)} {a a' : FormalAssociator (GLine A k)}
    (h : t.IsGaugeFrom a a') (x y z : GLine A k) :
    (a'.a 1 x y z).1 + (t.g 1 (x ⊗ y) z).1 + (t.g 1 x y).1 =
      (t.g 1 x (y ⊗ z)).1 + (t.g 1 y z).1 + (a.a 1 x y z).1 := by
  have := hom_val_eq (h 1 x y z)
  simp only [sum_antidiagonal_one, Finset.Nat.antidiagonal_zero, sum_singleton, hom_add_val,
    comp_val, whiskerLeft_val, whiskerRight_val, FormalTwist.g_zero,
    FormalAssociator.a_zero, id_val, assoc_hom_val, one_mul, mul_one] at this
  linear_combination this

/-- Characterisation, easiest instance, in degrees: with `s = x + y` and `r = y + z`,
`a'₁(x,y,z) + g₁(s, z) + g₁(x, y) = g₁(x, r) + g₁(y, z) + a₁(x,y,z)`.
Catalogue: qt-def-trivial-formal-deformation. -/
theorem isGaugeFrom_one_deg {t : FormalTwist (GLine A k)} {a a' : FormalAssociator (GLine A k)}
    (h : t.IsGaugeFrom a a') (x y z s r : A) (hs : x + y = s) (hr : y + z = r) :
    (a'.a 1 ⟨x⟩ ⟨y⟩ ⟨z⟩).1 + (t.g 1 ⟨s⟩ ⟨z⟩).1 + (t.g 1 ⟨x⟩ ⟨y⟩).1 =
      (t.g 1 ⟨x⟩ ⟨r⟩).1 + (t.g 1 ⟨y⟩ ⟨z⟩).1 + (a.a 1 ⟨x⟩ ⟨y⟩ ⟨z⟩).1 := by
  subst hs hr
  exact isGaugeFrom_one h ⟨x⟩ ⟨y⟩ ⟨z⟩

/-- Series models: the twist `G` is a gauge from the associator `Φ` to the constant one when
`G(x,y) G(x+y,z) = Φ(x,y,z) G(y,z) G(x,y+z)`.
Catalogue: qt-def-trivial-formal-deformation. -/
theorem isGaugeFrom_ofSeries (G : A → A → PowerSeries k)
    (hG0 : ∀ x y, PowerSeries.constantCoeff (G x y) = 1) (Φ : A → A → A → PowerSeries k)
    (hΦ0 : ∀ x y z, PowerSeries.constantCoeff (Φ x y z) = 1)
    (hΦ : ∀ x y z w, Φ x y z * (Φ x (y + z) w * Φ y z w) = Φ (x + y) z w * Φ x y (z + w))
    (hgauge : ∀ x y z, G x y * (G (x + y) z * 1) = Φ x y z * (G y z * G x (y + z))) :
    (twistOfSeries G hG0).IsGaugeFrom (ofSeries Φ hΦ0 hΦ) (FormalAssociator.constant _) := by
  intro n x y z
  apply hom_ext
  simp only [hom_sum_val, comp_val, whiskerLeft_val, whiskerRight_val, twistOfSeries_val,
    ofSeries_val, constant_val, tensorObj_deg]
  have := congrArg (⇑(PowerSeries.coeff (R := k) n)) (hgauge x.deg y.deg z.deg)
  rwa [coeff_mul_mul, coeff_mul_mul] at this

end Props

open GLine

/-- The twist `1 + h [x + y = 1]` on `Vec_{ℤ/2}` lines is a gauge from its coboundary
associator to the constant one.
Catalogue: qt-def-trivial-formal-deformation. -/
theorem isGaugeFrom_twistZ2 :
    twistZ2.IsGaugeFrom assocZ2 (FormalAssociator.constant _) :=
  isGaugeFrom_ofSeries (fun x y => (G2 x y : PowerSeries ℚ)) constantCoeff_G2
    (fun x y z => (cobd G2 x y z).val) (constantCoeff_cobd G2 constantCoeff_G2)
    cocycle_G2 fun x y z => by
      simpa only [Units.val_mul, Units.val_one] using congrArg Units.val (cobd_gauge G2 x y z)

/-- The coboundary associator on `Vec_{ℤ/2}` lines is trivial.
Catalogue: qt-def-trivial-formal-deformation. -/
theorem isTrivial_assocZ2 : assocZ2.IsTrivial := ⟨twistZ2, isGaugeFrom_twistZ2⟩

/-- The trivial associator on `Vec_{ℤ/2}` lines is not constant: at degrees `(1,0,0)`
its series is `1 + h`.
Catalogue: qt-def-formal-deformation-of-the-associativity-constraint. -/
theorem assocZ2_series_100 (n : ℕ) :
    (assocZ2.a n ⟨1⟩ ⟨0⟩ ⟨0⟩).1 = PowerSeries.coeff n (1 + PowerSeries.X : PowerSeries ℚ) := by
  have h : cobd G2 1 0 0 = onePlusX := by simp +decide [cobd, G2]
  show PowerSeries.coeff n (cobd G2 1 0 0).val = _
  rw [h, val_onePlusX]

/-- The first-order class of the coboundary associator at degrees `(0,0,1)` is `-1`
(the series there is `1/(1 + h)`).
Catalogue: qt-def-formal-deformation-of-the-associativity-constraint. -/
theorem firstOrderClass_assocZ2 :
    (assocZ2.firstOrderClass ![(⟨0⟩ : GLine (ZMod 2) ℚ), ⟨0⟩, ⟨1⟩]).1 = -1 := by
  have h : cobd G2 0 0 1 = onePlusX⁻¹ := by simp +decide [cobd, G2]
  show (1 : ℚ) * PowerSeries.coeff 1 (cobd G2 0 0 1).val = -1
  rw [h, one_mul, coeff_one_inv_onePlusX]

/-- Non-instance: the twist `1 + h [x + y = 1]` does not carry the constant series to itself
(at order `1`, degrees `(1,0,0)`: `2 ≠ 1`).
Catalogue: qt-def-trivial-formal-deformation. -/
theorem not_isGaugeFrom_twistZ2_constant :
    ¬ twistZ2.IsGaugeFrom (FormalAssociator.constant _) (FormalAssociator.constant _) := by
  intro h
  have e := isGaugeFrom_one_deg h 1 0 0 1 0 (add_zero 1) (add_zero 0)
  have h10 : (twistZ2.g 1 ⟨1⟩ ⟨0⟩).1 = 1 := by
    show PowerSeries.coeff 1 (G2 1 0 : PowerSeries ℚ) = 1
    rw [show G2 1 0 = onePlusX by simp +decide [G2], val_onePlusX]
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X]
  have h00 : (twistZ2.g 1 ⟨0⟩ ⟨0⟩).1 = 0 := by
    show PowerSeries.coeff 1 (G2 0 0 : PowerSeries ℚ) = 0
    rw [show G2 0 0 = 1 by simp +decide [G2], Units.val_one]
    simp [PowerSeries.coeff_one]
  have hc : ((FormalAssociator.constant (GLine (ZMod 2) ℚ)).a 1 ⟨1⟩ ⟨0⟩ ⟨0⟩).1 = 0 := rfl
  rw [hc, h10, h00] at e
  norm_num at e

/-- Separating non-instance: on `Vec_{ℤ³}` lines the associator `exp(h x₁ y₂ z₃)` is a formal
deformation that is not trivial: the alternating sum over the orderings of `e₁, e₂, e₃` of the
order-`1` gauge equation gives `1 = 0`.
Catalogue: qt-def-trivial-formal-deformation. -/
theorem not_isTrivial_expAssoc : ¬ expAssoc.IsTrivial := by
  rintro ⟨t, ht⟩
  obtain ⟨G, hG⟩ : ∃ G : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℚ, ∀ x y, (t.g 1 ⟨x⟩ ⟨y⟩).1 = G x y :=
    ⟨fun x y => (t.g 1 ⟨x⟩ ⟨y⟩).1, fun _ _ => rfl⟩
  have key : ∀ x y z s r : ℤ × ℤ × ℤ, x + y = s → y + z = r →
      G s z + G x y = G x r + G y z + tri x y z := by
    intro x y z s r hs hr
    have h := isGaugeFrom_one_deg ht x y z s r hs hr
    have hc : ((FormalAssociator.constant (GLine (ℤ × ℤ × ℤ) ℚ)).a 1 ⟨x⟩ ⟨y⟩ ⟨z⟩).1 = 0 := rfl
    have ha : (expAssoc.a 1 ⟨x⟩ ⟨y⟩ ⟨z⟩).1 = tri x y z := coeff_one_expSeries x y z
    rw [hc, ha] at h
    simp only [hG] at h
    linear_combination h
  have e1 := key (1, 0, 0) (0, 1, 0) (0, 0, 1) (1, 1, 0) (0, 1, 1) (by decide) (by decide)
  have e2 := key (0, 1, 0) (1, 0, 0) (0, 0, 1) (1, 1, 0) (1, 0, 1) (by decide) (by decide)
  have e3 := key (1, 0, 0) (0, 0, 1) (0, 1, 0) (1, 0, 1) (0, 1, 1) (by decide) (by decide)
  have e4 := key (0, 0, 1) (0, 1, 0) (1, 0, 0) (0, 1, 1) (1, 1, 0) (by decide) (by decide)
  have e5 := key (0, 1, 0) (0, 0, 1) (1, 0, 0) (0, 1, 1) (1, 0, 1) (by decide) (by decide)
  have e6 := key (0, 0, 1) (1, 0, 0) (0, 1, 0) (1, 0, 1) (1, 1, 0) (by decide) (by decide)
  have t1 : tri (1, 0, 0) (0, 1, 0) (0, 0, 1) = 1 := by simp [tri]
  have t2 : tri (0, 1, 0) (1, 0, 0) (0, 0, 1) = 0 := by simp [tri]
  have t3 : tri (1, 0, 0) (0, 0, 1) (0, 1, 0) = 0 := by simp [tri]
  have t4 : tri (0, 0, 1) (0, 1, 0) (1, 0, 0) = 0 := by simp [tri]
  have t5 : tri (0, 1, 0) (0, 0, 1) (1, 0, 0) = 0 := by simp [tri]
  have t6 : tri (0, 0, 1) (1, 0, 0) (0, 1, 0) = 0 := by simp [tri]
  have : (1 : ℚ) = 0 := by
    linear_combination -e1 + e2 + e3 + e4 - e5 - e6 - t1 + t2 + t3 + t4 - t5 - t6
  exact one_ne_zero this

/-- The first-order class of `exp(h x₁ y₂ z₃)` at `(e₁, e₂, e₃)` is `1`.
Catalogue: qt-def-formal-deformation-of-the-associativity-constraint. -/
theorem firstOrderClass_expAssoc :
    (expAssoc.firstOrderClass ![(⟨(1, 0, 0)⟩ : GLine (ℤ × ℤ × ℤ) ℚ), ⟨(0, 1, 0)⟩,
      ⟨(0, 0, 1)⟩]).1 = 1 := by
  show (1 : ℚ) * PowerSeries.coeff 1 (expSeries (1, 0, 0) (0, 1, 0) (0, 0, 1)) = 1
  rw [coeff_one_expSeries, one_mul]
  simp [tri]

end CategoryTheory.MonoidalCategory.FormalDeformationSanity

