import Canon.CategoryTheory.Monoidal.Fusion.PointedBraided.Bicharacter

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

attribute [local instance] CategoryTheory.GrFGModuleCat.instMonoidalCategory
  CategoryTheory.GrFGModuleCat.instRigidCategory

namespace GrFGModuleCat

section Toric

variable (k : Type u) [Field k]

/-- The sign `(−1)^{a b'}` of the toric-code bicharacter on `ℤ/2 × ℤ/2`, at `x = (a, b)` and
`y = (a', b')`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.4, formula (8.10).
Catalogue: qt-con-braided-category-c-from-a-bicharacter-representing-a-quadrat. -/
def toricSign (x y : ZMod 2 × ZMod 2) : kˣ := (-1) ^ (x.1.val * y.2.val)

theorem toricSign_add_right (x y z : ZMod 2 × ZMod 2) :
    toricSign k x (y + z) = toricSign k x y * toricSign k x z := by
  have h2 : (-1 : kˣ) ^ 2 = 1 := neg_one_sq
  simp only [toricSign, ← pow_add]
  rw [pow_eq_pow_mod _ h2, eq_comm, pow_eq_pow_mod _ h2]
  congr 1
  revert x y z
  decide

theorem toricSign_add_left (x y z : ZMod 2 × ZMod 2) :
    toricSign k (x + y) z = toricSign k x z * toricSign k y z := by
  have h2 : (-1 : kˣ) ^ 2 = 1 := neg_one_sq
  simp only [toricSign, ← pow_add]
  rw [pow_eq_pow_mod _ h2, eq_comm, pow_eq_pow_mod _ h2]
  congr 1
  revert x y z
  decide

theorem toricSign_zero_right (x : ZMod 2 × ZMod 2) : toricSign k x 0 = 1 := by
  have h := toricSign_add_right k x 0 0
  rw [add_zero] at h
  exact (mul_left_cancel ((mul_one _).trans h)).symm

theorem toricSign_zero_left (y : ZMod 2 × ZMod 2) : toricSign k 0 y = 1 := by
  have h := toricSign_add_left k 0 0 y
  rw [add_zero] at h
  exact (mul_left_cancel ((mul_one _).trans h)).symm

/-- The toric-code bicharacter on `ℤ/2 × ℤ/2`: `β((a, b), (a', b')) = (−1)^{a b'}`. Its quadratic
form `β(x, x) = (−1)^{ab}` has the values `1, 1, 1, −1` (the twists of `1, e, m, ε`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.4, formula (8.10).
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pp. 90–91.
Catalogue: qt-con-braided-category-c-from-a-bicharacter-representing-a-quadrat. -/
def toricBichar : AddChar (ZMod 2 × ZMod 2) (AddChar (ZMod 2 × ZMod 2) kˣ) where
  toFun x :=
    { toFun := fun y => toricSign k x y
      map_zero_eq_one' := toricSign_zero_right k x
      map_add_eq_mul' := fun y z => toricSign_add_right k x y z }
  map_zero_eq_one' := AddChar.ext _ _ fun y => by
    rw [AddChar.one_apply]
    exact toricSign_zero_left k y
  map_add_eq_mul' x x' := AddChar.ext _ _ fun y => by
    rw [AddChar.mul_apply]
    exact toricSign_add_left k x x' y

theorem toricBichar_apply (x y : ZMod 2 × ZMod 2) : toricBichar k x y = toricSign k x y := rfl

/-- The toric code as a category: finite-dimensional `ℤ/2 × ℤ/2`-graded `k`-vector spaces, named so
that it can carry the braiding and twist of `toricBichar k` as instances.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pp. 90–91.
Catalogue: qt-con-braided-category-c-from-a-bicharacter-representing-a-quadrat. -/
def ToricCode : Type (u + 1) := GrFGModuleCat k (Multiplicative (ZMod 2 × ZMod 2))

instance : Category (ToricCode k) :=
  inferInstanceAs (Category (GrFGModuleCat k (Multiplicative (ZMod 2 × ZMod 2))))

instance : MonoidalCategory (ToricCode k) :=
  inferInstanceAs (MonoidalCategory (GrFGModuleCat k (Multiplicative (ZMod 2 × ZMod 2))))

instance : Preadditive (ToricCode k) :=
  inferInstanceAs (Preadditive (GrFGModuleCat k (Multiplicative (ZMod 2 × ZMod 2))))

instance : Linear k (ToricCode k) :=
  inferInstanceAs (Linear k (GrFGModuleCat k (Multiplicative (ZMod 2 × ZMod 2))))

instance : MonoidalPreadditive (ToricCode k) :=
  inferInstanceAs (MonoidalPreadditive (GrFGModuleCat k (Multiplicative (ZMod 2 × ZMod 2))))

instance : MonoidalLinear k (ToricCode k) :=
  inferInstanceAs (MonoidalLinear k (GrFGModuleCat k (Multiplicative (ZMod 2 × ZMod 2))))

instance : RigidCategory (ToricCode k) :=
  inferInstanceAs (RigidCategory (GrFGModuleCat k (Multiplicative (ZMod 2 × ZMod 2))))

/-- The braiding of the toric code: `c(x ⊗ y) = (−1)^{a b'} y ⊗ x` for `x`, `y` homogeneous of
degrees `(a, b)`, `(a', b')`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1 (ii), p. 91.
Catalogue: qt-con-braided-category-c-from-a-bicharacter-representing-a-quadrat. -/
instance : BraidedCategory (ToricCode k) := bicharBraided (toricBichar k)

/-- The twist of the toric code: `θ = (−1)^{ab}` in degree `(a, b)`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §2.11.5, formula (26),
p. 18.
Catalogue: qt-con-braided-category-c-from-a-bicharacter-representing-a-quadrat. -/
instance : BalancedCategory (ToricCode k) := bicharBalanced (toricBichar k)

/-- Catalogue: qt-con-braided-category-c-from-a-bicharacter-representing-a-quadrat. -/
instance : Abelian (ToricCode k) :=
  inferInstanceAs (Abelian (GrFGModuleCat k (Multiplicative (ZMod 2 × ZMod 2))))

/-- Catalogue: qt-con-braided-category-c-from-a-bicharacter-representing-a-quadrat. -/
instance : Limits.HasFiniteBiproducts (ToricCode k) :=
  inferInstanceAs
    (Limits.HasFiniteBiproducts (GrFGModuleCat k (Multiplicative (ZMod 2 × ZMod 2))))

end Toric

section ZModThree

variable {k : Type u} [Field k]

/-- The value `ζ^{ab}` of the bicharacter of `ℤ/3` attached to a cube root of unity `ζ`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.4, formula (8.10).
Catalogue: qt-con-braided-category-c-from-a-bicharacter-representing-a-quadrat. -/
def zmodThreePow (ζ : kˣ) (a b : ZMod 3) : kˣ := ζ ^ (a.val * b.val)

theorem zmodThreePow_add_right {ζ : kˣ} (hζ : ζ ^ 3 = 1) (a b c : ZMod 3) :
    zmodThreePow ζ a (b + c) = zmodThreePow ζ a b * zmodThreePow ζ a c := by
  simp only [zmodThreePow, ← pow_add]
  rw [pow_eq_pow_mod _ hζ, eq_comm, pow_eq_pow_mod _ hζ]
  congr 1
  revert a b c
  decide

theorem zmodThreePow_add_left {ζ : kˣ} (hζ : ζ ^ 3 = 1) (a b c : ZMod 3) :
    zmodThreePow ζ (a + b) c = zmodThreePow ζ a c * zmodThreePow ζ b c := by
  simp only [zmodThreePow, ← pow_add]
  rw [pow_eq_pow_mod _ hζ, eq_comm, pow_eq_pow_mod _ hζ]
  congr 1
  revert a b c
  decide

/-- The bicharacter `β(a, b) = ζ^{ab}` of `ℤ/3`, for a cube root of unity `ζ`. Its quadratic form
is `q(a) = ζ^{a²}`: `q(0) = 1`, `q(1) = q(2) = ζ`. The tangle functor for `ℤ/3`-graded vector
spaces with a quadratic form is `C_β` for this `β` at `ζ = e^{2πi/3}`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.4, formula (8.10).
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pp. 90–91.
Catalogue: qt-con-braided-category-c-from-a-bicharacter-representing-a-quadrat. -/
def zmodThreeBichar (ζ : kˣ) (hζ : ζ ^ 3 = 1) : AddChar (ZMod 3) (AddChar (ZMod 3) kˣ) where
  toFun a :=
    { toFun := fun b => zmodThreePow ζ a b
      map_zero_eq_one' := by
        simp only [zmodThreePow, ZMod.val_zero, mul_zero, pow_zero]
      map_add_eq_mul' := fun b c => zmodThreePow_add_right hζ a b c }
  map_zero_eq_one' := AddChar.ext _ _ fun b => by
    rw [AddChar.one_apply]
    show zmodThreePow ζ 0 b = 1
    simp only [zmodThreePow, ZMod.val_zero, zero_mul, pow_zero]
  map_add_eq_mul' a a' := AddChar.ext _ _ fun b => by
    rw [AddChar.mul_apply]
    exact zmodThreePow_add_left hζ a a' b

theorem zmodThreeBichar_apply (ζ : kˣ) (hζ : ζ ^ 3 = 1) (a b : ZMod 3) :
    zmodThreeBichar ζ hζ a b = zmodThreePow ζ a b := rfl

end ZModThree

end GrFGModuleCat

end CategoryTheory
