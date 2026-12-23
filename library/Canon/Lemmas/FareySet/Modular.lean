import Canon.Lemmas.FareySet.Polygon
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Order.WithBot
import Mathlib.Order.Circular
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# The Farey set of the modular curves

The universal cover of a surface `S` uniformised by a subgroup of finite index of the modular
group is the upper half plane, and the punctures of `S` lift to the rational points of its
boundary circle, the rational numbers together with a point at infinity. A cusp is given by
homogeneous coordinates, an integer vector `(p, q)` other than zero, which stands for the
quotient `p / q`; the matrices of determinant one act on the cusps through their action on the
homogeneous coordinates, and they preserve the determinant `det u v = u.1 * v.2 - u.2 * v.1` of
two vectors. The cyclic order of three cusps is read on the signs of the three determinants of
their homogeneous coordinates, so that it is preserved by the action.

## Main definitions

* `FareySet.Modular.Cusp`: the rational numbers with a point at infinity.
* `FareySet.Modular.ofVec`, `FareySet.Modular.vec`: the cusp with given homogeneous coordinates,
  and the primitive homogeneous coordinates of a cusp.
* `FareySet.Modular.det`: the determinant of two integer vectors.
* `FareySet.Modular.act`: the action of a matrix on the integer vectors, and the action of the
  modular group on the cusps.
* `FareySet.Modular.sanov`: the matrices congruent to the identity modulo `2` with diagonal
  entries congruent to `1` modulo `4`, the fundamental group of the sphere with three punctures.

## Main results

* `FareySet.Modular.ofVec_eq_ofVec_iff`: two vectors give the same cusp exactly when their
  determinant vanishes.
* `FareySet.Modular.sbtw_ofVec_iff`: three cusps are in counterclockwise order exactly when the
  product of the three determinants of their homogeneous coordinates is positive.
* `FareySet.Modular.smul_ofVec`: the action on the cusps in homogeneous coordinates.
* `FareySet.Modular.isFareyAction_sanov`: the cusps with the action of the fundamental group of
  the sphere with three punctures form a Farey set: the action preserves the cyclic order, a
  matrix other than the identity fixes at most one cusp, and no matrix other than the identity
  has finite order.
* `FareySet.Modular.isFareyAction_iff`: a subgroup of the modular group acts on the cusps as a
  Farey action exactly when it has no element of finite order other than the identity.
* `FareySet.Modular.isFareyAction_Gamma`: the principal congruence subgroups of level at least
  `3` act on the cusps as Farey actions.
-/

namespace FareySet

namespace Modular

open scoped MatrixGroups

/-- The cusps of the universal cover of the modular curves: the rational numbers with a point at
infinity, in their order on the boundary circle of the upper half plane. -/
def Cusp : Type := WithTop ℚ

instance : LinearOrder Cusp := inferInstanceAs (LinearOrder (WithTop ℚ))

instance : CircularOrder Cusp := LinearOrder.toCircularOrder Cusp

/-- The cyclic order of the cusps is the one obtained by closing up the linear order. -/
theorem sbtw_iff {a b c : Cusp} :
    sbtw a b c ↔ a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b :=
  Iff.rfl

/-- The rational cusp `r`. -/
def ofRat (r : ℚ) : Cusp := ((r : ℚ) : WithTop ℚ)

/-- The cusp at infinity. -/
def infty : Cusp := (⊤ : WithTop ℚ)

/-- The rational cusps are ordered as the rational numbers. -/
theorem ofRat_lt_ofRat {r s : ℚ} : ofRat r < ofRat s ↔ r < s :=
  WithTop.coe_lt_coe

/-- The cusp at infinity comes after every rational cusp. -/
theorem ofRat_lt_infty (r : ℚ) : ofRat r < infty :=
  WithTop.coe_lt_top r

/-- Nothing comes after the cusp at infinity. -/
theorem not_infty_lt (x : Cusp) : ¬ infty < x :=
  not_top_lt (α := WithTop ℚ)

/-- Different rational numbers give different cusps. -/
theorem ofRat_injective : Function.Injective ofRat :=
  fun _ _ h => WithTop.coe_injective h

/-- A rational cusp is not the cusp at infinity. -/
theorem ofRat_ne_infty (r : ℚ) : ofRat r ≠ infty :=
  WithTop.coe_ne_top

/-- The determinant of two integer vectors. -/
def det (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

/-- The cusp with homogeneous coordinates `u`: the quotient of the two coordinates, and the point
at infinity when the second coordinate vanishes. -/
def ofVec (u : ℤ × ℤ) : Cusp :=
  if u.2 = 0 then infty else ofRat ((u.1 : ℚ) / (u.2 : ℚ))

/-- The primitive homogeneous coordinates of a cusp with nonnegative second coordinate. -/
def vec (x : Cusp) : ℤ × ℤ :=
  WithTop.recTopCoe (C := fun _ => ℤ × ℤ) (1, 0) (fun r : ℚ => (r.num, (r.den : ℤ))) x

/-- The determinant changes sign when the two vectors are exchanged. -/
theorem det_swap (u v : ℤ × ℤ) : det v u = -det u v := by
  simp only [det]
  ring

/-- The determinant of a vector with itself vanishes. -/
theorem det_self (u : ℤ × ℤ) : det u u = 0 := by
  simp only [det]
  ring

/-- A vector with vanishing second coordinate gives the cusp at infinity. -/
theorem ofVec_of_eq_zero {u : ℤ × ℤ} (h : u.2 = 0) : ofVec u = infty := by
  simp [ofVec, h]

/-- A vector with nonzero second coordinate gives the cusp of the quotient of its coordinates. -/
theorem ofVec_of_ne_zero {u : ℤ × ℤ} (h : u.2 ≠ 0) :
    ofVec u = ofRat ((u.1 : ℚ) / (u.2 : ℚ)) := by
  simp [ofVec, h]

/-- The homogeneous coordinates of the cusp at infinity. -/
theorem vec_infty : vec infty = (1, 0) := rfl

/-- The homogeneous coordinates of a rational cusp: numerator and denominator. -/
theorem vec_ofRat (r : ℚ) : vec (ofRat r) = (r.num, (r.den : ℤ)) := rfl

/-- Every cusp is the cusp at infinity or a rational cusp. -/
theorem cusp_cases {P : Cusp → Prop} (hp : P infty) (hv : ∀ r, P (ofRat r)) (x : Cusp) : P x :=
  WithTop.recTopCoe (C := fun x : WithTop ℚ => P x) hp hv x

/-- A cusp is the cusp of its primitive homogeneous coordinates. -/
theorem ofVec_vec (x : Cusp) : ofVec (vec x) = x := by
  induction x using cusp_cases with
  | hp => rw [vec_infty, ofVec_of_eq_zero rfl]
  | hv r =>
    have h : ((r.den : ℤ) : ℤ) ≠ 0 := by exact_mod_cast r.den_nz
    rw [vec_ofRat, ofVec_of_ne_zero h]
    congr 1
    exact_mod_cast Rat.num_div_den r

/-- The homogeneous coordinates of a cusp do not both vanish. -/
theorem vec_ne_zero (x : Cusp) : vec x ≠ 0 := by
  induction x using cusp_cases with
  | hp => simp [vec_infty]
  | hv r =>
    rw [vec_ofRat]
    simp only [ne_eq, Prod.mk_eq_zero, not_and]
    intro _ h
    exact r.den_nz (by exact_mod_cast h)

/-- The primitive homogeneous coordinates of a cusp are coprime. -/
theorem isCoprime_vec (x : Cusp) : IsCoprime (vec x).1 (vec x).2 := by
  induction x using cusp_cases with
  | hp =>
    rw [vec_infty]
    exact isCoprime_one_left
  | hv r =>
    rw [vec_ofRat]
    exact Rat.isCoprime_num_den r

/-- A nonzero vector with vanishing second coordinate has nonzero first coordinate. -/
theorem fst_ne_zero_of_snd_eq_zero {u : ℤ × ℤ} (hu : u ≠ 0) (h : u.2 = 0) : u.1 ≠ 0 := by
  intro h1
  exact hu (Prod.ext h1 h)

/-- For two vectors with nonzero second coordinate, the order of the cusps is read on the sign of
the determinant. -/
theorem ofVec_lt_ofVec_iff {u v : ℤ × ℤ} (hu : u.2 ≠ 0) (hv : v.2 ≠ 0) :
    ofVec u < ofVec v ↔ det u v * (u.2 * v.2) < 0 := by
  rw [ofVec_of_ne_zero hu, ofVec_of_ne_zero hv, ofRat_lt_ofRat]
  have hu' : (u.2 : ℚ) ≠ 0 := by exact_mod_cast hu
  have hv' : (v.2 : ℚ) ≠ 0 := by exact_mod_cast hv
  have h : (u.1 : ℚ) / u.2 - v.1 / v.2 = ((det u v : ℤ) : ℚ) / ((u.2 * v.2 : ℤ) : ℚ) := by
    simp only [det]
    push_cast
    field_simp
  rw [← sub_neg, h, div_neg_iff, ← mul_neg_iff]
  exact_mod_cast Iff.rfl

/-- Two nonzero vectors give the same cusp exactly when their determinant vanishes. -/
theorem ofVec_eq_ofVec_iff {u v : ℤ × ℤ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ofVec u = ofVec v ↔ det u v = 0 := by
  by_cases h1 : u.2 = 0 <;> by_cases h2 : v.2 = 0
  · rw [ofVec_of_eq_zero h1, ofVec_of_eq_zero h2]
    simp [det, h1, h2]
  · rw [ofVec_of_eq_zero h1, ofVec_of_ne_zero h2]
    have := fst_ne_zero_of_snd_eq_zero hu h1
    simp [det, h1, h2, this, (ofRat_ne_infty _).symm]
  · rw [ofVec_of_ne_zero h1, ofVec_of_eq_zero h2]
    have := fst_ne_zero_of_snd_eq_zero hv h2
    simp [det, h1, h2, this, ofRat_ne_infty]
  · rw [ofVec_of_ne_zero h1, ofVec_of_ne_zero h2, ofRat_injective.eq_iff]
    have hu' : (u.2 : ℚ) ≠ 0 := by exact_mod_cast h1
    have hv' : (v.2 : ℚ) ≠ 0 := by exact_mod_cast h2
    rw [div_eq_div_iff hu' hv']
    simp only [det]
    constructor
    · intro h
      have : ((u.1 * v.2 : ℤ) : ℚ) = ((v.1 * u.2 : ℤ) : ℚ) := by push_cast; exact h
      have := Int.cast_injective this
      linarith
    · intro h
      have : u.1 * v.2 = v.1 * u.2 := by linarith
      exact_mod_cast this

/-- Three rational numbers are in cyclic order exactly when the product of their successive
differences is positive. -/
theorem pos_cyclic_iff (x y z : ℚ) :
    0 < (x - y) * (y - z) * (z - x) ↔ x < y ∧ y < z ∨ y < z ∧ z < x ∨ z < x ∧ x < y := by
  simp only [mul_pos_iff, mul_neg_iff, sub_pos, sub_neg]
  constructor <;> intro h <;> grind

/-- For a vector with nonzero second coordinate and a vector with vanishing second coordinate,
the first cusp comes before the second, the point at infinity. -/
theorem ofVec_lt_ofVec_of_eq_zero {u v : ℤ × ℤ} (hu : u.2 ≠ 0) (hv : v.2 = 0) :
    ofVec u < ofVec v := by
  rw [ofVec_of_ne_zero hu, ofVec_of_eq_zero hv]
  exact ofRat_lt_infty _

/-- No cusp comes after the cusp of a vector with vanishing second coordinate. -/
theorem not_ofVec_lt_of_eq_zero {u : ℤ × ℤ} (hu : u.2 = 0) (x : Cusp) : ¬ ofVec u < x := by
  rw [ofVec_of_eq_zero hu]
  exact not_infty_lt x

/-- The cyclic order of three cusps is read on the signs of the determinants of their homogeneous
coordinates. -/
theorem sbtw_ofVec_iff {u v w : ℤ × ℤ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    sbtw (ofVec u) (ofVec v) (ofVec w) ↔ 0 < det u v * det v w * det w u := by
  rw [sbtw_iff]
  by_cases h1 : u.2 = 0 <;> by_cases h2 : v.2 = 0 <;> by_cases h3 : w.2 = 0
  · have : det u v = 0 := by simp [det, h1, h2]
    simp [this, not_ofVec_lt_of_eq_zero h1, not_ofVec_lt_of_eq_zero h2]
  · have : det u v = 0 := by simp [det, h1, h2]
    simp [this, not_ofVec_lt_of_eq_zero h1, not_ofVec_lt_of_eq_zero h2]
  · have : det w u = 0 := by simp [det, h1, h3]
    simp [this, not_ofVec_lt_of_eq_zero h1, not_ofVec_lt_of_eq_zero h3]
  · -- only `u` is at infinity
    have hu1 := fst_ne_zero_of_snd_eq_zero hu h1
    simp only [not_ofVec_lt_of_eq_zero h1, false_and, and_false, or_false, false_or,
      ofVec_lt_ofVec_of_eq_zero h3 h1, and_true, ofVec_lt_ofVec_iff h2 h3]
    have e : det u v * det v w * det w u = -(det v w * (v.2 * w.2)) * u.1 ^ 2 := by
      simp only [det, h1]
      ring
    rw [e, mul_pos_iff_of_pos_right (by positivity), neg_pos]
  · have : det v w = 0 := by simp [det, h2, h3]
    simp [this, not_ofVec_lt_of_eq_zero h2, not_ofVec_lt_of_eq_zero h3]
  · -- only `v` is at infinity
    have hv1 := fst_ne_zero_of_snd_eq_zero hv h2
    simp only [not_ofVec_lt_of_eq_zero h2, false_and, and_false, false_or,
      ofVec_lt_ofVec_of_eq_zero h1 h2, and_true, ofVec_lt_ofVec_iff h3 h1]
    have e : det u v * det v w * det w u = -(det w u * (w.2 * u.2)) * v.1 ^ 2 := by
      simp only [det, h2]
      ring
    rw [e, mul_pos_iff_of_pos_right (by positivity), neg_pos]
  · -- only `w` is at infinity
    have hw1 := fst_ne_zero_of_snd_eq_zero hw h3
    simp only [not_ofVec_lt_of_eq_zero h3, false_and, and_false, or_false,
      ofVec_lt_ofVec_of_eq_zero h2 h3, and_true, ofVec_lt_ofVec_iff h1 h2]
    have e : det u v * det v w * det w u = -(det u v * (u.2 * v.2)) * w.1 ^ 2 := by
      simp only [det, h3]
      ring
    rw [e, mul_pos_iff_of_pos_right (by positivity), neg_pos]
  · -- three rational cusps
    rw [ofVec_of_ne_zero h1, ofVec_of_ne_zero h2, ofVec_of_ne_zero h3, ofRat_lt_ofRat,
      ofRat_lt_ofRat, ofRat_lt_ofRat, ← pos_cyclic_iff]
    have hu' : (u.2 : ℚ) ≠ 0 := by exact_mod_cast h1
    have hv' : (v.2 : ℚ) ≠ 0 := by exact_mod_cast h2
    have hw' : (w.2 : ℚ) ≠ 0 := by exact_mod_cast h3
    have e : ((det u v * det v w * det w u : ℤ) : ℚ) =
        ((u.1 : ℚ) / u.2 - v.1 / v.2) * (v.1 / v.2 - w.1 / w.2) * (w.1 / w.2 - u.1 / u.2) *
          ((u.2 : ℚ) * v.2 * w.2) ^ 2 := by
      simp only [det]
      push_cast
      field_simp
    have hpos : (0 : ℚ) < ((u.2 : ℚ) * v.2 * w.2) ^ 2 := by positivity
    rw [← mul_pos_iff_of_pos_right hpos, ← e]
    exact_mod_cast Iff.rfl

/-! ### The action of the modular group -/

/-- The image of an integer vector under a matrix. -/
def act (g : SL(2, ℤ)) (u : ℤ × ℤ) : ℤ × ℤ :=
  (g 0 0 * u.1 + g 0 1 * u.2, g 1 0 * u.1 + g 1 1 * u.2)

/-- A matrix of determinant one preserves the determinant of two vectors. -/
theorem det_act (g : SL(2, ℤ)) (u v : ℤ × ℤ) : det (act g u) (act g v) = det u v := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  simp only [det, act]
  linear_combination (u.1 * v.2 - u.2 * v.1) * h

/-- The identity matrix fixes every vector. -/
theorem act_one (u : ℤ × ℤ) : act 1 u = u := by
  simp [act]

/-- The image under a product of matrices is the image of the image. -/
theorem act_mul (g h : SL(2, ℤ)) (u : ℤ × ℤ) : act (g * h) u = act g (act h u) := by
  simp only [act, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> ring

/-- A matrix maps the zero vector to itself. -/
theorem act_zero (g : SL(2, ℤ)) : act g 0 = 0 := by
  simp [act]

/-- A matrix of determinant one maps nonzero vectors to nonzero vectors. -/
theorem act_ne_zero (g : SL(2, ℤ)) {u : ℤ × ℤ} (hu : u ≠ 0) : act g u ≠ 0 := by
  intro h
  apply hu
  have h1 : act g⁻¹ (act g u) = u := by rw [← act_mul, inv_mul_cancel, act_one]
  rw [← h1, h, act_zero]

/-- The matrix acts on the cusps through their homogeneous coordinates. -/
theorem ofVec_act_congr (g : SL(2, ℤ)) {u v : ℤ × ℤ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ofVec u = ofVec v) : ofVec (act g u) = ofVec (act g v) := by
  rw [ofVec_eq_ofVec_iff (act_ne_zero g hu) (act_ne_zero g hv), det_act]
  exact (ofVec_eq_ofVec_iff hu hv).mp h

/-- The modular group acts on the cusps by fractional linear transformations. -/
instance : MulAction SL(2, ℤ) Cusp where
  smul g x := ofVec (act g (vec x))
  one_smul x := by
    change ofVec (act 1 (vec x)) = x
    rw [act_one, ofVec_vec]
  mul_smul g h x := by
    change ofVec (act (g * h) (vec x)) = ofVec (act g (vec (ofVec (act h (vec x)))))
    rw [act_mul]
    exact ofVec_act_congr g (act_ne_zero h (vec_ne_zero x)) (vec_ne_zero _) (ofVec_vec _).symm

/-- The action of a matrix on a cusp, through its primitive homogeneous coordinates. -/
theorem smul_def (g : SL(2, ℤ)) (x : Cusp) : g • x = ofVec (act g (vec x)) :=
  rfl

/-- A matrix maps the cusp with homogeneous coordinates `u` to the cusp whose homogeneous
coordinates are the image of `u`. -/
theorem smul_ofVec (g : SL(2, ℤ)) {u : ℤ × ℤ} (hu : u ≠ 0) : g • ofVec u = ofVec (act g u) :=
  ofVec_act_congr g (vec_ne_zero _) hu (ofVec_vec _)

/-- The modular group preserves the cyclic order of the cusps. -/
theorem sbtw_smul_iff (g : SL(2, ℤ)) (x y z : Cusp) :
    sbtw (g • x) (g • y) (g • z) ↔ sbtw x y z := by
  have hx := vec_ne_zero x
  have hy := vec_ne_zero y
  have hz := vec_ne_zero z
  rw [← ofVec_vec x, ← ofVec_vec y, ← ofVec_vec z, smul_ofVec g hx, smul_ofVec g hy,
    smul_ofVec g hz, sbtw_ofVec_iff (act_ne_zero g hx) (act_ne_zero g hy) (act_ne_zero g hz),
    sbtw_ofVec_iff hx hy hz, det_act, det_act, det_act]

/-- A matrix of determinant one maps vectors with coprime coordinates to vectors with coprime
coordinates. -/
theorem isCoprime_act (g : SL(2, ℤ)) {u : ℤ × ℤ} (h : IsCoprime u.1 u.2) :
    IsCoprime (act g u).1 (act g u).2 := by
  obtain ⟨r, s, hrs⟩ := h
  have hd := g.det_coe
  rw [Matrix.det_fin_two] at hd
  refine ⟨r * g 1 1 - s * g 1 0, -r * g 0 1 + s * g 0 0, ?_⟩
  simp only [act]
  linear_combination (r * u.1 + s * u.2) * hd + hrs

/-- Two vectors with coprime coordinates and vanishing determinant are equal or opposite. -/
theorem eq_or_eq_neg_of_det_eq_zero {u w : ℤ × ℤ} (hu : IsCoprime u.1 u.2)
    (hw : IsCoprime w.1 w.2) (h : det w u = 0) : w = u ∨ w = -u := by
  obtain ⟨r, s, hrs⟩ := hu
  obtain ⟨r', s', hrs'⟩ := hw
  simp only [det] at h
  have h1 : w.1 = (r * w.1 + s * w.2) * u.1 := by linear_combination (-w.1) * hrs + s * h
  have h2 : w.2 = (r * w.1 + s * w.2) * u.2 := by linear_combination (-w.2) * hrs - r * h
  have h3 : u.1 = (r' * u.1 + s' * u.2) * w.1 := by linear_combination (-u.1) * hrs' - s' * h
  have h4 : u.2 = (r' * u.1 + s' * u.2) * w.2 := by linear_combination (-u.2) * hrs' + r' * h
  have h5 : (r * w.1 + s * w.2) * (r' * u.1 + s' * u.2) = 1 := by
    linear_combination hrs - r * h3 - s * h4
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h5 with h6 | h6
  · left
    rw [h6] at h1 h2
    exact Prod.ext (by linarith) (by linarith)
  · right
    rw [h6] at h1 h2
    exact Prod.ext (by simp; linarith) (by simp; linarith)

/-! ### The fundamental group of the sphere with three punctures -/

/-- The subgroup of the modular group of the matrices that are congruent to the identity modulo
`2` and whose diagonal entries are congruent to `1` modulo `4`. It maps isomorphically onto the
image of the congruence subgroup of level two in the projective modular group, which is the
fundamental group of the sphere with three punctures. -/
def sanov : Subgroup SL(2, ℤ) where
  carrier := {g | (4 : ℤ) ∣ g 0 0 - 1 ∧ (2 : ℤ) ∣ g 0 1 ∧ (2 : ℤ) ∣ g 1 0 ∧ (4 : ℤ) ∣ g 1 1 - 1}
  mul_mem' := by
    rintro g h ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩, ⟨d', hd'⟩⟩
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    refine ⟨⟨a * h 0 0 + a' + b * c', ?_⟩, ⟨g 0 0 * b' + b * h 1 1, ?_⟩,
      ⟨c * h 0 0 + g 1 1 * c', ?_⟩, ⟨d * h 1 1 + d' + c * b', ?_⟩⟩
    · linear_combination h 0 0 * ha + ha' + h 1 0 * hb + 2 * b * hc'
    · linear_combination g 0 0 * hb' + h 1 1 * hb
    · linear_combination h 0 0 * hc + g 1 1 * hc'
    · linear_combination h 1 1 * hd + hd' + h 0 1 * hc + 2 * c * hb'
  one_mem' := by
    simp
  inv_mem' := by
    rintro g ⟨ha, hb, hc, hd⟩
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, dvd_neg]
    exact ⟨hd, hb, hc, ha⟩

/-- Membership in the subgroup. -/
theorem mem_sanov {g : SL(2, ℤ)} :
    g ∈ sanov ↔ (4 : ℤ) ∣ g 0 0 - 1 ∧ (2 : ℤ) ∣ g 0 1 ∧ (2 : ℤ) ∣ g 1 0 ∧ (4 : ℤ) ∣ g 1 1 - 1 :=
  Iff.rfl

/-- A matrix of determinant one that fixes two different cusps is the identity or its
opposite. -/
theorem eq_one_or_eq_neg_one_of_smul_eq (g : SL(2, ℤ)) {a b : Cusp} (hab : a ≠ b)
    (ha : g • a = a) (hb : g • b = b) :
    ((g 0 0 = 1 ∧ g 1 1 = 1) ∨ (g 0 0 = -1 ∧ g 1 1 = -1)) ∧ g 0 1 = 0 ∧ g 1 0 = 0 := by
  have hu := vec_ne_zero a
  have hv := vec_ne_zero b
  have hdet : det (vec a) (vec b) ≠ 0 := by
    intro h
    apply hab
    rw [← ofVec_vec a, ← ofVec_vec b]
    exact (ofVec_eq_ofVec_iff hu hv).mpr h
  have h1 : det (act g (vec a)) (vec a) = 0 := by
    rw [← ofVec_eq_ofVec_iff (act_ne_zero g hu) hu, ← smul_ofVec g hu, ofVec_vec, ha]
  have h2 : det (act g (vec b)) (vec b) = 0 := by
    rw [← ofVec_eq_ofVec_iff (act_ne_zero g hv) hv, ← smul_ofVec g hv, ofVec_vec, hb]
  have e1 := eq_or_eq_neg_of_det_eq_zero (isCoprime_vec a) (isCoprime_act g (isCoprime_vec a)) h1
  have e2 := eq_or_eq_neg_of_det_eq_zero (isCoprime_vec b) (isCoprime_act g (isCoprime_vec b)) h2
  have hd := det_act g (vec a) (vec b)
  -- the two signs agree
  have key : ∀ ε : ℤ, act g (vec a) = (ε * (vec a).1, ε * (vec a).2) →
      act g (vec b) = (ε * (vec b).1, ε * (vec b).2) →
      g 0 0 = ε ∧ g 1 1 = ε ∧ g 0 1 = 0 ∧ g 1 0 = 0 := by
    intro ε ea eb
    simp only [act, Prod.mk.injEq] at ea eb
    simp only [det] at hdet
    obtain ⟨ea1, ea2⟩ := ea
    obtain ⟨eb1, eb2⟩ := eb
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : (g 0 0 - ε) * ((vec a).1 * (vec b).2 - (vec a).2 * (vec b).1) = 0 := by
        linear_combination (vec b).2 * ea1 - (vec a).2 * eb1
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hdet
    · have : (g 1 1 - ε) * ((vec a).1 * (vec b).2 - (vec a).2 * (vec b).1) = 0 := by
        linear_combination (vec a).1 * eb2 - (vec b).1 * ea2
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hdet
    · have : g 0 1 * ((vec a).1 * (vec b).2 - (vec a).2 * (vec b).1) = 0 := by
        linear_combination (vec a).1 * eb1 - (vec b).1 * ea1
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hdet
    · have : g 1 0 * ((vec a).1 * (vec b).2 - (vec a).2 * (vec b).1) = 0 := by
        linear_combination (vec b).2 * ea2 - (vec a).2 * eb2
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hdet
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
  · obtain ⟨k1, k2, k3, k4⟩ := key 1 (by rw [e1]; simp) (by rw [e2]; simp)
    exact ⟨Or.inl ⟨k1, k2⟩, k3, k4⟩
  · exfalso
    rw [e1, e2] at hd
    simp only [det, Prod.fst_neg, Prod.snd_neg] at hd hdet
    apply hdet
    linarith
  · exfalso
    rw [e1, e2] at hd
    simp only [det, Prod.fst_neg, Prod.snd_neg] at hd hdet
    apply hdet
    linarith
  · obtain ⟨k1, k2, k3, k4⟩ := key (-1) (by rw [e1]; exact Prod.ext (by simp) (by simp))
      (by rw [e2]; exact Prod.ext (by simp) (by simp))
    exact ⟨Or.inr ⟨k1, k2⟩, k3, k4⟩

/-! ### Powers of a matrix of determinant one -/

/-- The coefficients of the powers of a matrix of determinant one and trace `t` on the matrix
and the identity: `A ^ (n + 1) = powCoeff t (n + 1) • A - powCoeff t n • 1`. -/
def powCoeff (t : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => t * powCoeff t (n + 1) - powCoeff t n

/-- When the trace is at least `2` in absolute value, the coefficients grow strictly in absolute
value. -/
theorem abs_powCoeff_lt {t : ℤ} (ht : 2 ≤ |t|) (n : ℕ) :
    |powCoeff t n| < |powCoeff t (n + 1)| := by
  induction n with
  | zero => simp [powCoeff]
  | succ n ih =>
    have h1 : powCoeff t (n + 2) = t * powCoeff t (n + 1) - powCoeff t n := rfl
    have h2 : |t * powCoeff t (n + 1)| - |powCoeff t n| ≤ |powCoeff t (n + 2)| := by
      rw [h1]
      exact abs_sub_abs_le_abs_sub _ _
    rw [abs_mul] at h2
    have h3 : 2 * |powCoeff t (n + 1)| ≤ |t| * |powCoeff t (n + 1)| :=
      mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    linarith

/-- The square of a matrix of determinant one, by the Cayley-Hamilton relation. -/
theorem mul_self_eq (g : SL(2, ℤ)) :
    (g : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ) =
      (g 0 0 + g 1 1) • (g : Matrix (Fin 2) (Fin 2) ℤ) - 1 := by
  have hd := g.det_coe
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.one_apply_eq, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, sub_zero] <;>
    first | ring1 | linear_combination (-1 : ℤ) * hd

/-- The powers of a matrix of determinant one. -/
theorem pow_succ_eq (g : SL(2, ℤ)) (n : ℕ) :
    (g : Matrix (Fin 2) (Fin 2) ℤ) ^ (n + 1) =
      powCoeff (g 0 0 + g 1 1) (n + 1) • (g : Matrix (Fin 2) (Fin 2) ℤ) -
        powCoeff (g 0 0 + g 1 1) n • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  induction n with
  | zero => simp [powCoeff]
  | succ n ih =>
    rw [pow_succ, ih, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, mul_self_eq]
    have h1 : powCoeff (g 0 0 + g 1 1) (n + 2) =
        (g 0 0 + g 1 1) * powCoeff (g 0 0 + g 1 1) (n + 1) - powCoeff (g 0 0 + g 1 1) n := rfl
    rw [h1]
    module

/-- A matrix of determinant one and of finite order whose trace is at least `2` in absolute
value is diagonal. -/
theorem offDiag_eq_zero_of_pow_eq_one (g : SL(2, ℤ)) (ht : 2 ≤ |g 0 0 + g 1 1|) {n : ℕ}
    (hn : n ≠ 0) (h : g ^ n = 1) : g 0 1 = 0 ∧ g 1 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h1 : (g : Matrix (Fin 2) (Fin 2) ℤ) ^ (m + 1) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_pow, h, Matrix.SpecialLinearGroup.coe_one]
  rw [pow_succ_eq] at h1
  have hs : powCoeff (g 0 0 + g 1 1) (m + 1) ≠ 0 := by
    have := abs_powCoeff_lt ht m
    intro h0
    rw [h0, abs_zero] at this
    exact absurd this (not_lt.mpr (abs_nonneg _))
  have e01 := congrFun (congrFun h1 0) 1
  have e10 := congrFun (congrFun h1 1) 0
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ne_eq, zero_ne_one, one_ne_zero,
    not_false_eq_true, Matrix.one_apply_ne, mul_zero, sub_zero, mul_eq_zero] at e01 e10
  exact ⟨e01.resolve_left hs, e10.resolve_left hs⟩

/-- A matrix of determinant one with the entries of the identity is the identity. -/
theorem eq_one_of_apply {g : SL(2, ℤ)} (h00 : g 0 0 = 1) (h01 : g 0 1 = 0) (h10 : g 1 0 = 0)
    (h11 : g 1 1 = 1) : g = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- The cusps of the upper half plane, with the action of the fundamental group of the sphere
with three punctures, form a Farey set. -/
instance isFareyAction_sanov : IsFareyAction sanov Cusp where
  btw_smul g a b c h := by
    rw [btw_iff_not_sbtw] at h ⊢
    exact fun h' => h ((sbtw_smul_iff (g : SL(2, ℤ)) c b a).mp h')
  eq_one_of_smul_eq g a b hab ha hb := by
    obtain ⟨hdiag, h01, h10⟩ := eq_one_or_eq_neg_one_of_smul_eq (g : SL(2, ℤ)) hab ha hb
    obtain ⟨⟨k, hk⟩, -, -, -⟩ := mem_sanov.mp g.2
    rcases hdiag with ⟨h00, h11⟩ | ⟨h00, h11⟩
    · exact Subtype.ext (eq_one_of_apply h00 h01 h10 h11)
    · omega
  eq_one_of_pow_eq_one g n hn h := by
    obtain ⟨⟨k, hk⟩, -, -, ⟨l, hl⟩⟩ := mem_sanov.mp g.2
    have ht : 2 ≤ |(g : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1| := by
      rw [le_abs]
      omega
    have h' : (g : SL(2, ℤ)) ^ n = 1 := by
      rw [← Subgroup.coe_pow, h, Subgroup.coe_one]
    obtain ⟨h01, h10⟩ := offDiag_eq_zero_of_pow_eq_one (g : SL(2, ℤ)) ht hn h'
    have hd := (g : SL(2, ℤ)).det_coe
    rw [Matrix.det_fin_two, h01, zero_mul, sub_zero] at hd
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨h00, h11⟩ | ⟨h00, h11⟩
    · exact Subtype.ext (eq_one_of_apply h00 h01 h10 h11)
    · omega

/-! ### Two matrices -/

/-- The translation by `2`, the matrix with rows `(1, 2)` and `(0, 1)`. -/
def translation : SL(2, ℤ) :=
  ⟨!![1, 2; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The translation by `2` belongs to the fundamental group of the sphere with three
punctures. -/
theorem translation_mem : translation ∈ sanov := by
  rw [mem_sanov]
  simp [translation]

/-- The translation by `2` fixes the cusp at infinity. -/
theorem translation_smul_infty : translation • infty = infty := by
  rw [smul_def, vec_infty]
  exact ofVec_of_eq_zero (by simp [act, translation])

/-- The translation by `2` adds `2` to the rational cusps. -/
theorem translation_smul_ofRat (r : ℚ) : translation • ofRat r = ofRat (r + 2) := by
  have hden : ((r.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hden' : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_nz
  have h : act translation (r.num, (r.den : ℤ)) = (r.num + 2 * r.den, (r.den : ℤ)) := by
    simp [act, translation]
  rw [smul_def, vec_ofRat, h, ofVec_of_ne_zero hden']
  congr 1
  push_cast
  rw [add_div, mul_div_assoc, div_self (by exact_mod_cast hden), mul_one]
  congr 1
  exact Rat.num_div_den r

/-- The rotation of order four, the matrix with rows `(0, -1)` and `(1, 0)`. -/
def rotation : SL(2, ℤ) :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The rotation has order four. -/
theorem rotation_pow_four : rotation ^ 4 = 1 := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_pow]
  fin_cases i <;> fin_cases j <;>
    simp [rotation, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- The rotation is not the identity. -/
theorem rotation_ne_one : rotation ≠ 1 := by
  intro h
  have h2 := congrArg (fun g : SL(2, ℤ) => g 0 0) h
  simp [rotation] at h2

/-! ### Homogeneous coordinates up to sign -/

/-- Opposite vectors give the same cusp. -/
theorem ofVec_neg (u : ℤ × ℤ) : ofVec (-u) = ofVec u := by
  by_cases h : u.2 = 0
  · rw [ofVec_of_eq_zero h, ofVec_of_eq_zero (by simpa using h)]
  · rw [ofVec_of_ne_zero h, ofVec_of_ne_zero (by simpa using h)]
    congr 1
    simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    rw [neg_div_neg_eq]

/-- The determinant changes sign with its first vector. -/
theorem det_neg_left (u v : ℤ × ℤ) : det (-u) v = -det u v := by
  simp only [det, Prod.fst_neg, Prod.snd_neg]
  ring

/-- The determinant changes sign with its second vector. -/
theorem det_neg_right (u v : ℤ × ℤ) : det u (-v) = -det u v := by
  simp only [det, Prod.fst_neg, Prod.snd_neg]
  ring

/-- A vector with coprime coordinates is not zero. -/
theorem ne_zero_of_isCoprime {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) : u ≠ 0 := by
  intro h
  rw [h] at hu
  exact not_isCoprime_zero_zero hu

/-- A vector with coprime coordinates is, up to sign, the primitive homogeneous coordinates of its
cusp. -/
theorem vec_ofVec {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) :
    vec (ofVec u) = u ∨ vec (ofVec u) = -u := by
  refine eq_or_eq_neg_of_det_eq_zero hu (isCoprime_vec _) ?_
  exact (ofVec_eq_ofVec_iff (vec_ne_zero _) (ne_zero_of_isCoprime hu)).mp (ofVec_vec _)

/-- The determinant of the primitive homogeneous coordinates of two cusps, up to sign, from any
homogeneous coordinates with coprime entries. -/
theorem abs_det_vec_ofVec {u v : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (hv : IsCoprime v.1 v.2) :
    |det (vec (ofVec u)) (vec (ofVec v))| = |det u v| := by
  rcases vec_ofVec hu with h1 | h1 <;> rcases vec_ofVec hv with h2 | h2 <;>
    simp [h1, h2, det_neg_left, det_neg_right]

/-- The modular group preserves, up to sign, the determinant of the primitive homogeneous
coordinates of two cusps. -/
theorem abs_det_vec_smul (g : SL(2, ℤ)) (x y : Cusp) :
    |det (vec (g • x)) (vec (g • y))| = |det (vec x) (vec y)| := by
  rw [smul_def, smul_def, abs_det_vec_ofVec (isCoprime_act g (isCoprime_vec x))
    (isCoprime_act g (isCoprime_vec y)), det_act]

/-- The primitive homogeneous coordinates of the image of a cusp are, up to sign, the image of
its primitive homogeneous coordinates. -/
theorem vec_smul (g : SL(2, ℤ)) (x : Cusp) :
    vec (g • x) = act g (vec x) ∨ vec (g • x) = -act g (vec x) :=
  vec_ofVec (isCoprime_act g (isCoprime_vec x))

/-- The cyclic order of three cusps is read on the determinants of their primitive homogeneous
coordinates. -/
theorem sbtw_iff_det (a b c : Cusp) :
    sbtw a b c ↔ 0 < det (vec a) (vec b) * det (vec b) (vec c) * det (vec c) (vec a) := by
  rw [← sbtw_ofVec_iff (vec_ne_zero a) (vec_ne_zero b) (vec_ne_zero c), ofVec_vec, ofVec_vec,
    ofVec_vec]

/-! ### Torsion free subgroups of the modular group -/

/-- A subgroup of the modular group acts on the cusps as a Farey action exactly when it has no
element of finite order other than the identity: these are the fundamental groups of the surfaces
uniformised by the subgroups of the modular group. -/
theorem isFareyAction_iff (Γ : Subgroup SL(2, ℤ)) :
    IsFareyAction Γ Cusp ↔ ∀ (g : Γ) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1 := by
  refine ⟨fun h g n hn hg => h.eq_one_of_pow_eq_one g n hn hg, fun h => ⟨?_, ?_, h⟩⟩
  · intro g a b c habc
    rw [btw_iff_not_sbtw] at habc ⊢
    exact fun h' => habc ((sbtw_smul_iff (g : SL(2, ℤ)) c b a).mp h')
  · intro g a b hab ha hb
    obtain ⟨hdiag, h01, h10⟩ := eq_one_or_eq_neg_one_of_smul_eq (g : SL(2, ℤ)) hab ha hb
    rcases hdiag with ⟨h00, h11⟩ | ⟨h00, h11⟩
    · exact Subtype.ext (eq_one_of_apply h00 h01 h10 h11)
    · have h2 : g ^ 2 = 1 := by
        apply Subtype.ext
        rw [Subgroup.coe_pow, Subgroup.coe_one]
        ext i j
        rw [Matrix.SpecialLinearGroup.coe_pow]
        fin_cases i <;> fin_cases j <;>
          simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11]
      have h1 := h g 2 (by norm_num) h2
      rw [h1] at h00
      simp at h00

/-- The principal congruence subgroups of level at least `3` have no element of finite order
other than the identity. -/
theorem eq_one_of_mem_Gamma_of_pow_eq_one {N : ℕ} (hN : 3 ≤ N) {g : SL(2, ℤ)}
    (hg : g ∈ CongruenceSubgroup.Gamma N) {n : ℕ} (hn : n ≠ 0) (h : g ^ n = 1) : g = 1 := by
  rw [CongruenceSubgroup.Gamma_mem] at hg
  obtain ⟨h00, h01, h10, h11⟩ := hg
  have hN' : (3 : ℤ) ≤ N := by exact_mod_cast hN
  obtain ⟨a, ha⟩ : (N : ℤ) ∣ g 0 0 - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h00, sub_self]
  obtain ⟨d, hd⟩ : (N : ℤ) ∣ g 1 1 - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h11, sub_self]
  obtain ⟨b, hb⟩ : (N : ℤ) ∣ g 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h01
  obtain ⟨c, hc⟩ : (N : ℤ) ∣ g 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h10
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  by_cases ht : 2 ≤ |g 0 0 + g 1 1|
  · obtain ⟨e01, e10⟩ := offDiag_eq_zero_of_pow_eq_one g ht hn h
    rw [e01, zero_mul, sub_zero] at hdet
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨e00, e11⟩ | ⟨e00, e11⟩
    · exact eq_one_of_apply e00 e01 e10 e11
    · rw [e00] at ha
      have h2 : (N : ℤ) ∣ 2 := ⟨-a, by linear_combination (-1 : ℤ) * ha⟩
      have h3 := Int.le_of_dvd (by norm_num) h2
      omega
  · exfalso
    have e1 : (N : ℤ) * ((a + d) + N * (a * d - b * c)) = 0 := by
      linear_combination hdet - (g 1 1) * ha - (1 + N * a) * hd + (g 1 0) * hb + (N * b) * hc
    have e2 : (a + d) + N * (a * d - b * c) = 0 := by
      rcases mul_eq_zero.mp e1 with h0 | h0
      · omega
      · exact h0
    have e3 : g 0 0 + g 1 1 - 2 = -(N * N * (a * d - b * c)) := by
      linear_combination ha + hd + N * e2
    rw [not_le, abs_lt] at ht
    rcases le_or_gt (a * d - b * c) 0 with hX | hX
    · nlinarith
    · nlinarith

/-- The principal congruence subgroups of level at least `3` act on the cusps as Farey actions:
they are the fundamental groups of the modular curves of these levels. -/
instance isFareyAction_Gamma (N : ℕ) : IsFareyAction (CongruenceSubgroup.Gamma (N + 3)) Cusp := by
  rw [isFareyAction_iff]
  intro g n hn hg
  have h' : (g : SL(2, ℤ)) ^ n = 1 := by
    rw [← Subgroup.coe_pow, hg, Subgroup.coe_one]
  exact Subtype.ext (eq_one_of_mem_Gamma_of_pow_eq_one (by omega) g.2 hn h')

end Modular

end FareySet
