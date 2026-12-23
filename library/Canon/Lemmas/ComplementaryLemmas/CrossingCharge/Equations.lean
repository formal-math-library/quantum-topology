/-
The symmetric monoidal bicategory of a function of charges.
-/
import Canon.Lemmas.ComplementaryLemmas.CrossingCharge.Twist
import Canon.Lemmas.ComplementaryLemmas.CrossingCharge.Unbiased
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The symmetric monoidal bicategory of a function of charges

The unbiased semistrict operations of a pairing `c` and a function `F` of charges induce a symmetric
monoidal bicategory: the hexagonators are the failures of `F` to be additive on the charges of the
two crossings, and the counit of the braiding at `(a, b)` is `F(q) + F(-q)`, with `q` the charge of
the crossing of `a` and `b`.

* `ComplementaryLemmas.CrossingCharge.equations`: these cells satisfy the axioms.
* `ComplementaryLemmas.CrossingCharge.xVal_hexR`, `xVal_hexS`, `xVal_swap`: they are the values of the
  cells `X^{σ,σ'}` at transpositions.
* `ComplementaryLemmas.CrossingCharge.planePairing`, `square`: the vectors of the plane, with the oriented
  area as charge of a crossing.
* `ComplementaryLemmas.CrossingCharge.outerPairing`, `determinant`: vectors with four coordinates. The
  charge of one crossing is a matrix with determinant `0`, that of two crossings need not be.
-/

universe u v w

open CategoryTheory Bicategory CategoryTheory.Bicategory.DiscDeloop Supplements
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.CrossingCharge

variable {G : Type u} {A : Type w} {B : Type v} [AddCommMonoid G] [AddCommGroup A]
  [AddCommGroup B] (c : G →+ G →+ B) (F : ZeroHom B A)

/-- The charge of `b` moving past `a`. -/
def crossing (a b : G) : B := c b a - c a b

theorem crossing_add_left (a b d : G) :
    crossing c (a + b) d = crossing c a d + crossing c b d := by
  simp only [crossing, map_add, AddMonoidHom.add_apply]
  abel

theorem crossing_add_right (a b d : G) :
    crossing c a (b + d) = crossing c a b + crossing c a d := by
  simp only [crossing, map_add, AddMonoidHom.add_apply]
  abel

/-- The hexagonator `R`. -/
def hexRVal (a b d : G) : A := -defect F (crossing c a b) (crossing c a d)

/-- The hexagonator `S`. -/
def hexSVal (a b d : G) : A := -defect F (crossing c b d) (crossing c a d)

/-- The full twist. -/
def twistVal (a b : G) : A := F (crossing c a b) + F (crossing c b a)

theorem defect_crossing (a b : G) :
    defect F (crossing c a b) (crossing c b a) = twistVal c F a b := by
  rw [defect, twistVal, crossing, crossing, sub_add_sub_cancel, sub_self, map_zero, sub_zero]

theorem equations : Equations (twistVal c F) (hexRVal c F) (hexSVal c F) where
  oneThree a b d e := by
    have h := defect_assoc F (crossing c a b) (crossing c a d) (crossing c a e)
    simp only [hexRVal, crossing_add_right]
    rw [← neg_add, ← neg_add, neg_inj, add_comm (defect F _ _), ← h, add_comm]
  threeOne a b d e := by
    have h := defect_assoc F (crossing c d e) (crossing c b e) (crossing c a e)
    simp only [hexSVal, crossing_add_left]
    rw [← neg_add, ← neg_add, neg_inj, add_comm (crossing c a e), add_comm (defect F _ _), ← h,
      add_comm, add_comm (crossing c b e)]
  twoTwo a b d e := by
    simp only [hexSVal, hexRVal, crossing_add_left, crossing_add_right, defect]
    rw [add_comm (crossing c b d) (crossing c a d), add_comm (crossing c b e) (crossing c a e),
      add_add_add_comm (crossing c a d), add_comm (crossing c b d + _)]
    abel
  breen a b d := by
    simp only [hexSVal, hexRVal]
    rw [defect_comm F (crossing c a d), defect_comm F (crossing c a d)]
  compatR a b d := by
    simp only [hexSVal, hexRVal, twistVal, crossing_add_left, crossing_add_right, defect]
    rw [add_comm (crossing c d a)]
    abel
  compatS a b d := by
    simp only [hexSVal, hexRVal, twistVal, crossing_add_left, crossing_add_right, defect]
    rw [add_comm (crossing c b d)]
    abel
  symmetric a b := add_comm _ _

theorem charge_swap (x : Fin 2 → G) :
    charge c (Equiv.swap 0 1) x = crossing c (x 0) (x 1) := by
  simp [charge, pairSum, Fin.sum_univ_two, crossing]

theorem xVal_swap (x y : DiscDeloop G A) :
    xVal c F (Equiv.swap 0 1) (Equiv.swap 0 1) ![x, y] = twistVal c F x.pt y.pt := by
  rw [← defect_crossing, xVal, charge_swap, charge_swap]
  rfl

theorem xVal_hexR (x y z : DiscDeloop G A) :
    xVal c F (finSumFinEquiv.permCongr (Equiv.sumCongr (Equiv.swap 0 1) 1) :
          Equiv.Perm (Fin (2 + 1)))
        (finSumFinEquiv.permCongr (Equiv.sumCongr 1 (Equiv.swap 0 1)) : Equiv.Perm (Fin (1 + 2)))
        ![x, y, z] = defect F (crossing c x.pt y.pt) (crossing c x.pt z.pt) :=
  congrArg₂ (defect F)
    ((charge_sum_right (n := 2) (k := 1) c (Equiv.swap 0 1) _).trans (charge_swap c _))
    ((charge_sum_left (k := 1) (n := 2) c (Equiv.swap 0 1) _).trans (charge_swap c _))

theorem xVal_hexS (x y z : DiscDeloop G A) :
    xVal c F (finSumFinEquiv.permCongr (Equiv.sumCongr 1 (Equiv.swap 0 1)) :
          Equiv.Perm (Fin (1 + 2)))
        (finSumFinEquiv.permCongr (Equiv.sumCongr (Equiv.swap 0 1) 1) : Equiv.Perm (Fin (2 + 1)))
        ![x, y, z] = defect F (crossing c y.pt z.pt) (crossing c x.pt z.pt) :=
  congrArg₂ (defect F)
    ((charge_sum_left (k := 1) (n := 2) c (Equiv.swap 0 1) _).trans (charge_swap c _))
    ((charge_sum_right (n := 2) (k := 1) c (Equiv.swap 0 1) _).trans (charge_swap c _))

theorem xVal_swap_swap (x : Fin (2 + 2) → DiscDeloop G A) :
    xVal c F (finSumFinEquiv.permCongr (Equiv.sumCongr (Equiv.swap 0 1) 1))
        (finSumFinEquiv.permCongr (Equiv.sumCongr 1 (Equiv.swap 0 1))) x =
      defect F (crossing c (x 0).pt (x 1).pt) (crossing c (x 2).pt (x 3).pt) := by
  rw [xVal, charge_sum_right, charge_sum_left, charge_swap, charge_swap]
  rfl

theorem tensorPow_pair (x y : DiscDeloop G A) :
    (tensorAssociator G A).tensorObj x y =
      tensorPow (tensorAssociator G A) (tensorUnit G A) ![x, y] :=
  DiscDeloop.ext (by simp [tensorPow_pt, Fin.sum_univ_two])

theorem tensorPow_pair_swap (x y : DiscDeloop G A) :
    (tensorAssociator G A).tensorObj y x =
      tensorPow (tensorAssociator G A) (tensorUnit G A) (![x, y] ∘ Equiv.swap 0 1) :=
  DiscDeloop.ext (by rw [tensorPow_comp, tensorPow_pt]; simp [Fin.sum_univ_two, add_comm])

section Plane

/-- The pairing of the plane that gives the crossing of two vectors the area between them as
charge. -/
def planePairing : ℤ × ℤ →+ ℤ × ℤ →+ ℤ :=
  (AddMonoidHom.mul.comp (AddMonoidHom.snd ℤ ℤ)).compl₂ (AddMonoidHom.fst ℤ ℤ)

/-- The square of an integer. -/
def square : ZeroHom ℤ ℤ := ⟨fun n => n ^ 2, rfl⟩

/-- The oriented area of two vectors. -/
abbrev area (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - x.2 * y.1

theorem crossing_planePairing (x y : ℤ × ℤ) : crossing planePairing x y = area x y := by
  change y.2 * x.1 - x.2 * y.1 = _
  rw [mul_comm y.2]

theorem defect_square (a b : ℤ) : defect square a b = -(2 * a * b) := by
  change a ^ 2 + b ^ 2 - (a + b) ^ 2 = _
  ring

end Plane

section Rank

/-- The matrix of products of the coordinates of two vectors. -/
def outerPairing : (Fin 4 → ℤ) →+ (Fin 4 → ℤ) →+ Matrix (Fin 4) (Fin 4) ℤ :=
  AddMonoidHom.mk' (fun a => (vecMulVecBilin ℤ ℤ a).toAddMonoidHom) fun a b => by
    rw [map_add]; rfl

/-- The determinant. -/
def determinant : ZeroHom (Matrix (Fin 4) (Fin 4) ℤ) ℤ := ⟨Matrix.det, Matrix.det_zero⟩

theorem determinant_crossing (a b : Fin 4 → ℤ) : determinant (crossing outerPairing a b) = 0 := by
  change (Matrix.vecMulVec b a - Matrix.vecMulVec a b).det = 0
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.vecMulVec_apply]
  ring

theorem defect_determinant : defect determinant
    (crossing outerPairing (Pi.single 0 1) (Pi.single 1 1))
    (crossing outerPairing (Pi.single 2 1) (Pi.single 3 1)) = -1 := by
  rw [defect, determinant_crossing, determinant_crossing]
  change 0 + 0 - Matrix.det (n := Fin 4) (Matrix.vecMulVec _ _ - Matrix.vecMulVec _ _ +
    (Matrix.vecMulVec _ _ - Matrix.vecMulVec _ _)) = -1
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.vecMulVec_apply, Fin.succAbove,
    Pi.single_apply]

/-- A function of charges that vanishes on single crossings induces only trivial hexagonators. -/
theorem hexRVal_eq_zero {F : ZeroHom B A} (hF : ∀ a b, F (crossing c a b) = 0) (a b d : G) :
    hexRVal c F a b d = 0 := by
  rw [hexRVal, defect, ← crossing_add_right, hF, hF, hF, add_zero, sub_zero, neg_zero]

theorem hexSVal_eq_zero {F : ZeroHom B A} (hF : ∀ a b, F (crossing c a b) = 0) (a b d : G) :
    hexSVal c F a b d = 0 := by
  rw [hexSVal, defect, ← crossing_add_left, hF, hF, hF, add_zero, sub_zero, neg_zero]

theorem twistVal_eq_zero {F : ZeroHom B A} (hF : ∀ a b, F (crossing c a b) = 0) (a b : G) :
    twistVal c F a b = 0 := by
  rw [twistVal, hF, hF, add_zero]

end Rank

end ComplementaryLemmas.CrossingCharge
