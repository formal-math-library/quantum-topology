import Canon.AlgebraicTopology.TQFT.SymmetryType.Basic
import Canon.Lemmas.SymmetryType.PinCircle
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup

/-!
# Tests for `PinCTildePlus` and `PinCTildeMinus`

Classes of the quotient are written `[g, z]` for `g` in the Pin group and `z` in the circle.  The
tests determine when two classes agree (`cls_eq_cls`: only the diagonal `(-1, -1)` is killed),
the product (`cls_mul_cls_of_even`, `cls_mul_cls_of_odd`), the action of lifts of reflections on
the circle, and the squares of these lifts: `1` in `Pin^{c̃+}_n` and `[1, -1] ≠ 1` in
`Pin^{c̃-}_n`.  `Pin^{c̃+}_0` is the circle.

The last two sections are about the Pin group inside.  It is the group of the elements of
Clifford norm `±1` of Mathlib's Lipschitz group (`mem_iff_mem_lipschitzGroup`,
`plus_mem_lipschitzGroup_iff`); for the form `-∑ xᵢ²` the norm is `1` and the group is Mathlib's
`pinGroup` (`minus_mem_pinGroup_iff`).  In dimension one there is the circle and one more coset,
whose elements square to `[1, -1]` in `Pin^{c̃-}_1` and to `1` in `Pin^{c̃+}_1`.
-/

noncomputable section

namespace PinCTildeSanity

open CliffordAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}

/-- The class `[g, z]` of the pair `(g, z)`. -/
def cls (g : pinGroupOfUnitVectors Q) (z : Circle) : PinCTilde Q :=
  QuotientGroup.mk ⟨z, g⟩

/-- The class `[1, z]` of a unit complex number. -/
def circ (z : Circle) : PinCTilde Q := cls 1 z

/-- The kernel element `-1` of the Pin group. -/
def negOne : pinGroupOfUnitVectors Q := ⟨-1, Subgroup.subset_closure (Or.inl rfl)⟩

/-- The element of the Clifford algebra that underlies an element of the Pin group. -/
abbrev val (g : pinGroupOfUnitVectors Q) : CliffordAlgebra Q :=
  ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)

/-- A class is a lift of a hyperplane reflection when it is `[g, 1]` for an element `g` of the
Pin group that is a vector `v` of square `±1`. -/
def IsReflectionLift (x : PinCTilde Q) : Prop :=
  ∃ (g : pinGroupOfUnitVectors Q) (v : V), val g = ι Q v ∧ (Q v = 1 ∨ Q v = -1) ∧ x = cls g 1

/-- The element of the Pin group given by a vector of square `±1`. -/
def vec (v : V) (h : Q v = 1 ∨ Q v = -1) : pinGroupOfUnitVectors Q :=
  ⟨⟨ι Q v, algebraMap ℝ _ (Q v) * ι Q v, by
      rw [Algebra.commutes, ← mul_assoc, ι_sq_scalar, ← map_mul]
      rcases h with h | h <;> rw [h] <;> norm_num, by
      rw [mul_assoc, ι_sq_scalar, ← map_mul]
      rcases h with h | h <;> rw [h] <;> norm_num⟩,
    Subgroup.subset_closure (Or.inr ⟨v, rfl, h⟩)⟩

theorem isReflectionLift_vec (v : V) (h : Q v = 1 ∨ Q v = -1) :
    IsReflectionLift (cls (vec v h) 1 : PinCTilde Q) :=
  ⟨vec v h, v, rfl, h, rfl⟩

theorem negOne_ne_one : (negOne : pinGroupOfUnitVectors Q) ≠ 1 := fun h =>
  PinCircle.neg_ne_self (1 : (CliffordAlgebra Q)ˣ) (congrArg val h)

theorem negOne_mul_self : (negOne : pinGroupOfUnitVectors Q) * negOne = 1 :=
  Subtype.ext (show (-1 : (CliffordAlgebra Q)ˣ) * -1 = 1 by rw [neg_mul_neg, one_mul])

theorem negOne_comm (g : pinGroupOfUnitVectors Q) : negOne * g = g * negOne :=
  Subtype.ext (Units.ext (show (-1 : CliffordAlgebra Q) * val g = val g * -1 by
    rw [neg_one_mul, mul_neg_one]))

theorem pinTwist_of_even (g : pinGroupOfUnitVectors Q) (hg : involute (val g) = val g) :
    pinTwist Q g = 1 := by
  classical
  change (if involute (val g) = val g then (1 : MulAut Circle) else MulEquiv.inv Circle) = 1
  rw [if_pos hg]

theorem pinTwist_of_odd (g : pinGroupOfUnitVectors Q) (hg : involute (val g) = -val g) :
    pinTwist Q g = MulEquiv.inv Circle := by
  classical
  change (if involute (val g) = val g then (1 : MulAut Circle) else MulEquiv.inv Circle) = _
  rw [if_neg (fun h => PinCircle.neg_ne_self _ (hg.symm.trans h))]

theorem pinTwist_negOne : pinTwist Q negOne = 1 :=
  pinTwist_of_even _ (show involute (-1 : CliffordAlgebra Q) = -1 by rw [map_neg, map_one])

/-- The diagonal element `(-1, -1)`. -/
def diag : Circle ⋊[pinTwist Q] pinGroupOfUnitVectors Q := ⟨-1, negOne⟩

theorem diag_mul_self : (diag : Circle ⋊[pinTwist Q] pinGroupOfUnitVectors Q) * diag = 1 := by
  ext
  · simp only [diag, SemidirectProduct.mul_left, PinCircle.mulAut_neg_one, neg_mul_neg, one_mul,
      SemidirectProduct.one_left]
  · simp only [diag, SemidirectProduct.mul_right, SemidirectProduct.one_right, negOne_mul_self]

theorem diag_comm (a : Circle ⋊[pinTwist Q] pinGroupOfUnitVectors Q) : diag * a = a * diag := by
  ext
  · simp only [diag, SemidirectProduct.mul_left, PinCircle.mulAut_neg_one, pinTwist_negOne,
      MulAut.one_apply, neg_one_mul, mul_neg_one]
  · simp only [diag, SemidirectProduct.mul_right, negOne_comm]

/-! ### The quotient of the semidirect product by the diagonal `{±1}` -/

/-- Two pairs have the same class exactly when they are equal or differ by the diagonal
`(-1, -1)`. -/
theorem cls_eq_cls {g h : pinGroupOfUnitVectors Q} {z w : Circle} :
    (cls g z : PinCTilde Q) = cls h w ↔ (g = h ∧ z = w) ∨ (h = g * negOne ∧ w = -z) := by
  refine (PinCircle.mk_eq_mk_iff_of_central diag_comm diag_mul_self _ _).trans
    (or_congr ⟨fun e => ?_, fun e => ?_⟩ ⟨fun e => ?_, fun e => ?_⟩)
  · exact ⟨congrArg SemidirectProduct.right e, congrArg SemidirectProduct.left e⟩
  · rw [e.1, e.2]
  · have h1 := congrArg SemidirectProduct.right e
    have h2 := congrArg SemidirectProduct.left e
    simp only [diag, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      PinCircle.mulAut_neg_one, mul_neg_one] at h1 h2
    exact ⟨h1, h2⟩
  · ext
    · simp only [diag, SemidirectProduct.mul_left, PinCircle.mulAut_neg_one, mul_neg_one, e.2]
    · simp only [diag, SemidirectProduct.mul_right, e.1]

/-- Every element is a class `[g, z]`. -/
theorem cls_surjective :
    Function.Surjective fun p : pinGroupOfUnitVectors Q × Circle => (cls p.1 p.2 : PinCTilde Q) :=
  fun x => QuotientGroup.induction_on x fun a => ⟨(a.right, a.left), rfl⟩

/-- The kernel of the quotient map is exactly the diagonal `{(1, 1), (-1, -1)}`. -/
theorem cls_eq_one_iff {g : pinGroupOfUnitVectors Q} {z : Circle} :
    (cls g z : PinCTilde Q) = 1 ↔ (g = 1 ∧ z = 1) ∨ (g = negOne ∧ z = -1) := by
  rw [eq_comm, show (1 : PinCTilde Q) = cls 1 1 from rfl, cls_eq_cls, one_mul]
  exact or_congr ⟨fun e => ⟨e.1.symm, e.2.symm⟩, fun e => ⟨e.1.symm, e.2.symm⟩⟩ Iff.rfl

/-- The kernel element `-1` of the Pin group alone survives: it becomes `-1` of the circle. -/
theorem cls_negOne_one : (cls negOne 1 : PinCTilde Q) = circ (-1) :=
  cls_eq_cls.mpr (Or.inr ⟨negOne_mul_self.symm, rfl⟩)

/-- `-1` of the circle is not killed. -/
theorem circ_neg_one_ne_one : (circ (-1) : PinCTilde Q) ≠ 1 := fun h => by
  rcases cls_eq_one_iff.mp h with ⟨-, h1⟩ | ⟨h1, -⟩
  · exact PinCircle.circle_neg_one_ne_one h1
  · exact negOne_ne_one h1.symm

/-- The circle embeds. -/
theorem circ_injective : Function.Injective (circ : Circle → PinCTilde Q) := fun z w h => by
  rcases cls_eq_cls.mp h with ⟨-, h1⟩ | ⟨h1, -⟩
  · exact h1
  · exact absurd ((one_mul _).symm.trans h1.symm) negOne_ne_one

/-! ### The product -/

theorem cls_mul_cls (g h : pinGroupOfUnitVectors Q) (z w : Circle) :
    (cls g z : PinCTilde Q) * cls h w = cls (g * h) (z * pinTwist Q g w) := rfl

/-- `[g, z][h, w] = [gh, zw]` when `g` is even, that is, lies over a rotation. -/
theorem cls_mul_cls_of_even (g h : pinGroupOfUnitVectors Q) (z w : Circle)
    (hg : involute (val g) = val g) : (cls g z : PinCTilde Q) * cls h w = cls (g * h) (z * w) := by
  rw [cls_mul_cls, pinTwist_of_even g hg, MulAut.one_apply]

/-- `[g, z][h, w] = [gh, zw⁻¹]` when `g` is odd, that is, lies over determinant `-1`. -/
theorem cls_mul_cls_of_odd (g h : pinGroupOfUnitVectors Q) (z w : Circle)
    (hg : involute (val g) = -val g) :
    (cls g z : PinCTilde Q) * cls h w = cls (g * h) (z * w⁻¹) := by
  rw [cls_mul_cls, pinTwist_of_odd g hg, MulEquiv.inv_apply]

theorem involute_val_one : involute (val (1 : pinGroupOfUnitVectors Q)) = val 1 := by
  simp only [val, OneMemClass.coe_one, Units.val_one, map_one]

/-- The circle is a subgroup. -/
theorem circ_mul (z w : Circle) : (circ (z * w) : PinCTilde Q) = circ z * circ w := by
  rw [circ, circ, circ, cls_mul_cls_of_even 1 1 z w involute_val_one, one_mul]

/-- A lift of a reflection acts on the circle by inversion. -/
theorem IsReflectionLift.conj {x : PinCTilde Q} (hx : IsReflectionLift x) (z : Circle) :
    x * circ z * x⁻¹ = circ z⁻¹ := by
  obtain ⟨g, v, hg, -, rfl⟩ := hx
  have hodd : involute (val g) = -val g := by rw [hg, involute_ι]
  rw [mul_inv_eq_iff_eq_mul, circ, circ, cls_mul_cls_of_odd g 1 1 z hodd,
    cls_mul_cls_of_even 1 g z⁻¹ 1 involute_val_one, one_mul, mul_one, one_mul, mul_one]

/-- A product of two lifts of reflections, which lies over a rotation, commutes with the
circle. -/
theorem IsReflectionLift.mul_conj {x y : PinCTilde Q} (hx : IsReflectionLift x)
    (hy : IsReflectionLift y) (z : Circle) : x * y * circ z * (x * y)⁻¹ = circ z := by
  have h : x * y * circ z * (x * y)⁻¹ = x * (y * circ z * y⁻¹) * x⁻¹ := by group
  rw [h, hy.conj z, hx.conj, inv_inv]

/-- A lift of a reflection does not commute with `i = exp (π i / 2)` of the circle. -/
theorem IsReflectionLift.not_comm {x : PinCTilde Q} (hx : IsReflectionLift x) :
    x * circ (Circle.exp (Real.pi / 2)) ≠ circ (Circle.exp (Real.pi / 2)) * x := fun h => by
  have h1 := hx.conj (Circle.exp (Real.pi / 2))
  rw [h, mul_inv_cancel_right] at h1
  have h2 := circ_injective h1
  refine Circle.exp_pi_ne_one ?_
  rw [show Real.pi = Real.pi / 2 + Real.pi / 2 by ring, Circle.exp_add]
  nth_rewrite 1 [h2]
  exact inv_mul_cancel _

/-- The square of a lift of the reflection in `v` is `1` when `v² = 1`, and `[-1, 1] = [1, -1]`
when `v² = -1`. -/
theorem cls_mul_self_of_vector {g : pinGroupOfUnitVectors Q} {v : V} (hg : val g = ι Q v) :
    (Q v = 1 → (cls g 1 : PinCTilde Q) * cls g 1 = 1) ∧
      (Q v = -1 → (cls g 1 : PinCTilde Q) * cls g 1 = circ (-1)) := by
  have hodd : involute (val g) = -val g := by rw [hg, involute_ι]
  have hsq : val (g * g) = algebraMap ℝ _ (Q v) := by
    rw [← ι_sq_scalar, ← hg]; rfl
  rw [cls_mul_cls_of_odd g g 1 1 hodd, inv_one, mul_one]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : g * g = 1 := Subtype.ext (Units.ext (by
      rw [show ((((g * g : pinGroupOfUnitVectors Q) : (CliffordAlgebra Q)ˣ)) : CliffordAlgebra Q)
        = val (g * g) from rfl, hsq, h, map_one]; rfl))
    rw [this]; rfl
  · have : g * g = negOne := Subtype.ext (Units.ext (by
      rw [show ((((g * g : pinGroupOfUnitVectors Q) : (CliffordAlgebra Q)ˣ)) : CliffordAlgebra Q)
        = val (g * g) from rfl, hsq, h, map_neg, map_one]; rfl))
    rw [this, cls_negOne_one]

/-- Without vectors of square `±1` the Pin group is `{1, -1}`. -/
theorem eq_one_or_eq_negOne (hQ : ∀ v, Q v ≠ 1 ∧ Q v ≠ -1) (g : pinGroupOfUnitVectors Q) :
    g = 1 ∨ g = negOne := by
  have key : (g : (CliffordAlgebra Q)ˣ) = 1 ∨ (g : (CliffordAlgebra Q)ˣ) = -1 :=
    PinCircle.eq_one_or_eq_neg_one_of_mem_closure (fun u hu => by
      rcases hu with rfl | ⟨v, -, hv | hv⟩
      exacts [Or.inr rfl, absurd hv (hQ v).1, absurd hv (hQ v).2]) g.2
  rcases key with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-! ### `Pin^{c̃+}_n`: the form is `∑ xᵢ²`, so lifts of reflections square to `1` -/

theorem plusForm_nonneg (n : ℕ) (v : Fin n → ℝ) :
    0 ≤ QuadraticMap.weightedSumSquares ℝ (fun _ : Fin n => (1 : ℝ)) v := by
  rw [QuadraticMap.weightedSumSquares_apply]
  exact Finset.sum_nonneg fun i _ => by rw [one_smul]; exact mul_self_nonneg _

theorem plusForm_single (n : ℕ) (i : Fin n) :
    QuadraticMap.weightedSumSquares ℝ (fun _ : Fin n => (1 : ℝ)) (Pi.single i 1) = 1 := by
  simp [QuadraticMap.weightedSumSquares_apply, Pi.single_apply]

/-- In `Pin^{c̃+}_n` every lift of a reflection squares to `1`. -/
theorem plus_reflection_mul_self (n : ℕ) (x : PinCTildePlus n) (hx : IsReflectionLift x) :
    x * x = 1 := by
  obtain ⟨g, v, hg, hv, rfl⟩ := hx
  rcases hv with hv | hv
  · exact (cls_mul_self_of_vector hg).1 hv
  · have h := plusForm_nonneg n v
    rw [hv] at h
    norm_num at h

/-- In `Pin^{c̃+}_n` a lift of a reflection acts on the circle by inversion. -/
theorem plus_reflection_conj (n : ℕ) (x : PinCTildePlus n) (hx : IsReflectionLift x)
    (z : Circle) : x * circ z * x⁻¹ = circ z⁻¹ :=
  hx.conj z

/-- In `Pin^{c̃+}_n` a product of two lifts of reflections commutes with the circle. -/
theorem plus_rotation_conj (n : ℕ) (x y : PinCTildePlus n) (hx : IsReflectionLift x)
    (hy : IsReflectionLift y) (z : Circle) : x * y * circ z * (x * y)⁻¹ = circ z :=
  hx.mul_conj hy z

/-- For `n ≥ 1` there are lifts of reflections in `Pin^{c̃+}_n`: one for each coordinate
vector. -/
theorem plus_exists_reflection (n : ℕ) (i : Fin n) : ∃ x : PinCTildePlus n, IsReflectionLift x :=
  ⟨_, isReflectionLift_vec (Pi.single i 1) (Or.inl (plusForm_single n i))⟩

/-- `Pin^{c̃+}_n` is not commutative for `n ≥ 1`. -/
theorem plus_not_commutative (n : ℕ) (i : Fin n) : ∃ x y : PinCTildePlus n, x * y ≠ y * x := by
  obtain ⟨x, hx⟩ := plus_exists_reflection n i
  exact ⟨x, _, hx.not_comm⟩

/-- The circle embeds in `Pin^{c̃+}_n`, and its `-1` is the class of the kernel element `-1` of
`Pin⁺_n`. -/
theorem plus_circ_injective (n : ℕ) :
    Function.Injective (circ : Circle → PinCTildePlus n) ∧
      (cls negOne 1 : PinCTildePlus n) = circ (-1) :=
  ⟨circ_injective, cls_negOne_one⟩

/-- In `Pin^{c̃+}_n` a class `[g, z]` is trivial exactly for the pairs `(1, 1)` and
`(-1, -1)`. -/
theorem plus_cls_eq_one_iff (n : ℕ)
    (g : pinGroupOfUnitVectors (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ)))
    (z : Circle) :
    (cls g z : PinCTildePlus n) = 1 ↔ (g = 1 ∧ z = 1) ∨ (g = negOne ∧ z = -1) :=
  cls_eq_one_iff

/-- `Pin^{c̃+}_0` is the circle: `Pin⁺_0 = {±1}`, and `[-1, z] = [1, -z]`. -/
theorem plus_zero_circ_bijective : Function.Bijective (circ : Circle → PinCTildePlus 0) := by
  refine ⟨circ_injective, fun x => ?_⟩
  obtain ⟨⟨g, z⟩, rfl⟩ := cls_surjective x
  have hg := eq_one_or_eq_negOne (Q := QuadraticMap.weightedSumSquares ℝ fun _ : Fin 0 => (1 : ℝ))
    (fun v => by
      rw [Subsingleton.elim v 0, map_zero]
      exact ⟨zero_ne_one, by norm_num⟩) g
  rcases hg with rfl | rfl
  · exact ⟨z, rfl⟩
  · exact ⟨-z, cls_eq_cls.mpr (Or.inr ⟨(one_mul _).symm, (neg_neg z).symm⟩)⟩

/-! ### `Pin^{c̃-}_n`: the form is `-∑ xᵢ²`, so lifts of reflections square to `-1` -/

theorem minusForm_nonpos (n : ℕ) (v : Fin n → ℝ) :
    QuadraticMap.weightedSumSquares ℝ (fun _ : Fin n => (-1 : ℝ)) v ≤ 0 := by
  rw [QuadraticMap.weightedSumSquares_apply]
  exact Finset.sum_nonpos fun i _ => by
    rw [neg_smul, one_smul, neg_nonpos]; exact mul_self_nonneg _

theorem minusForm_single (n : ℕ) (i : Fin n) :
    QuadraticMap.weightedSumSquares ℝ (fun _ : Fin n => (-1 : ℝ)) (Pi.single i 1) = -1 := by
  simp [QuadraticMap.weightedSumSquares_apply, Pi.single_apply]

/-- In `Pin^{c̃-}_n` every lift of a reflection squares to the class of `-1`, which is not `1`. -/
theorem minus_reflection_mul_self (n : ℕ) (x : PinCTildeMinus n) (hx : IsReflectionLift x) :
    x * x = circ (-1) ∧ x * x ≠ 1 := by
  obtain ⟨g, v, hg, hv, rfl⟩ := hx
  rcases hv with hv | hv
  · have h := minusForm_nonpos n v
    rw [hv] at h
    norm_num at h
  · have h := (cls_mul_self_of_vector hg).2 hv
    exact ⟨h, fun h1 => circ_neg_one_ne_one (h.symm.trans h1)⟩

/-- In `Pin^{c̃-}_n` a lift of a reflection acts on the circle by inversion. -/
theorem minus_reflection_conj (n : ℕ) (x : PinCTildeMinus n) (hx : IsReflectionLift x)
    (z : Circle) : x * circ z * x⁻¹ = circ z⁻¹ :=
  hx.conj z

/-- In `Pin^{c̃-}_n` a product of two lifts of reflections commutes with the circle. -/
theorem minus_rotation_conj (n : ℕ) (x y : PinCTildeMinus n) (hx : IsReflectionLift x)
    (hy : IsReflectionLift y) (z : Circle) : x * y * circ z * (x * y)⁻¹ = circ z :=
  hx.mul_conj hy z

/-- For `n ≥ 1` there are lifts of reflections in `Pin^{c̃-}_n`: one for each coordinate
vector. -/
theorem minus_exists_reflection (n : ℕ) (i : Fin n) :
    ∃ x : PinCTildeMinus n, IsReflectionLift x :=
  ⟨_, isReflectionLift_vec (Pi.single i 1) (Or.inr (minusForm_single n i))⟩

/-- `Pin^{c̃-}_n` is not commutative for `n ≥ 1`. -/
theorem minus_not_commutative (n : ℕ) (i : Fin n) :
    ∃ x y : PinCTildeMinus n, x * y ≠ y * x := by
  obtain ⟨x, hx⟩ := minus_exists_reflection n i
  exact ⟨x, _, hx.not_comm⟩

/-- The circle embeds in `Pin^{c̃-}_n`, and its `-1` is the class of the kernel element `-1` of
`Pin⁻_n`. -/
theorem minus_circ_injective (n : ℕ) :
    Function.Injective (circ : Circle → PinCTildeMinus n) ∧
      (cls negOne 1 : PinCTildeMinus n) = circ (-1) :=
  ⟨circ_injective, cls_negOne_one⟩

/-- In `Pin^{c̃-}_n` a class `[g, z]` is trivial exactly for the pairs `(1, 1)` and
`(-1, -1)`. -/
theorem minus_cls_eq_one_iff (n : ℕ)
    (g : pinGroupOfUnitVectors (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (-1 : ℝ)))
    (z : Circle) :
    (cls g z : PinCTildeMinus n) = 1 ↔ (g = 1 ∧ z = 1) ∨ (g = negOne ∧ z = -1) :=
  cls_eq_one_iff

/-! ### The Pin group itself: Clifford norm, Mathlib's Lipschitz group and `pinGroup` -/

/-- The Clifford norm `star g * g` of a vector `v` is `-Q v`. -/
theorem star_ι_mul_ι (v : V) : star (ι Q v) * ι Q v = algebraMap ℝ _ (-Q v) := by
  rw [star_ι, neg_mul, ι_sq_scalar, map_neg]

/-- Every element of the Pin group has Clifford norm `1` or `-1`: `star g * g = ±1`, where `star`
is the Clifford conjugation. -/
theorem star_val_mul_val (g : pinGroupOfUnitVectors Q) :
    star (val g) * val g = 1 ∨ star (val g) * val g = -1 := by
  obtain ⟨u, hu⟩ := g
  change star (u : CliffordAlgebra Q) * u = 1 ∨ star (u : CliffordAlgebra Q) * u = -1
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    rcases hu with rfl | ⟨v, hv, hQ | hQ⟩
    · left; simp
    · right; rw [hv, star_ι_mul_ι, hQ]; simp
    · left; rw [hv, star_ι_mul_ι, hQ]; simp
  | one => left; simp
  | mul a b _ _ ha hb =>
    have h : star ((a * b : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        (a * b : (CliffordAlgebra Q)ˣ) =
          star (b : CliffordAlgebra Q) * (star (a : CliffordAlgebra Q) * a) * b := by
      rw [Units.val_mul, star_mul]; noncomm_ring
    rw [h]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha] <;> simp [hb]
  | inv a _ ha =>
    have key : ∀ ε : CliffordAlgebra Q, ε * ε = 1 → (∀ x, ε * x = x * ε) → star ε = ε →
        star (a : CliffordAlgebra Q) * a = ε →
        star ((a⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          (a⁻¹ : (CliffordAlgebra Q)ˣ) = ε := by
      intro ε hε hc hs h
      have h1 : ((a⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
          ε * star (a : CliffordAlgebra Q) := by
        have : (ε * star (a : CliffordAlgebra Q)) * a = 1 := by rw [mul_assoc, h, hε]
        exact Units.inv_eq_of_mul_eq_one_left this
      rw [h1, star_mul, star_star, hs]
      have h2 : (a : CliffordAlgebra Q) * (ε * star (a : CliffordAlgebra Q)) = 1 := by
        rw [← h1]; exact Units.mul_inv a
      calc (a : CliffordAlgebra Q) * ε * (ε * star (a : CliffordAlgebra Q))
          = ε * ((a : CliffordAlgebra Q) * (ε * star (a : CliffordAlgebra Q))) := by
            rw [← hc a]; noncomm_ring
        _ = ε := by rw [h2, mul_one]
    rcases ha with ha | ha
    · left; exact key 1 (one_mul 1) (fun x => by rw [one_mul, mul_one]) (star_one _) ha
    · right; exact key (-1) (by simp) (fun x => by simp) (by simp) ha

/-- Without vectors of square `1`, every element of the Pin group has Clifford norm `1`. -/
theorem star_val_mul_val_of_ne_one (hQ : ∀ v, Q v ≠ 1) (g : pinGroupOfUnitVectors Q) :
    star (val g) * val g = 1 := by
  obtain ⟨u, hu⟩ := g
  change star (u : CliffordAlgebra Q) * u = 1
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    rcases hu with rfl | ⟨v, hv, hv1 | hv1⟩
    · simp
    · exact absurd hv1 (hQ v)
    · rw [hv, star_ι_mul_ι, hv1]; simp
  | one => simp
  | mul a b _ _ ha hb =>
    have h : star ((a * b : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        (a * b : (CliffordAlgebra Q)ˣ) =
          star (b : CliffordAlgebra Q) * (star (a : CliffordAlgebra Q) * a) * b := by
      rw [Units.val_mul, star_mul]; noncomm_ring
    rw [h, ha, mul_one, hb]
  | inv a _ ha =>
    have h1 : ((a⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = star (a : CliffordAlgebra Q) :=
      Units.inv_eq_of_mul_eq_one_left ha
    rw [h1, star_star, ← h1]
    exact Units.mul_inv a

/-- As soon as there is a vector of square `±1`, the Pin group lies in Mathlib's Lipschitz group,
the group generated by the invertible vectors. -/
theorem le_lipschitzGroup (e : V) (he : Q e = 1 ∨ Q e = -1) :
    pinGroupOfUnitVectors Q ≤ lipschitzGroup Q := by
  refine (Subgroup.closure_le _).2 ?_
  rintro u (rfl | ⟨v, hv, -⟩)
  · rcases he with h | h
    · have h1 : ((vec e (Or.inl h) : pinGroupOfUnitVectors Q) : (CliffordAlgebra Q)ˣ) *
          ((vec (-e) (Or.inl (by rw [QuadraticMap.map_neg, h])) : pinGroupOfUnitVectors Q) :
            (CliffordAlgebra Q)ˣ) = -1 :=
        Units.ext (by
          change ι Q e * ι Q (-e) = -1
          rw [map_neg, mul_neg, ι_sq_scalar, h, map_one])
      rw [← h1]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨_, rfl⟩)
        (Subgroup.subset_closure ⟨_, rfl⟩)
    · have h1 : ((vec e (Or.inr h) : pinGroupOfUnitVectors Q) : (CliffordAlgebra Q)ˣ) *
          ((vec e (Or.inr h) : pinGroupOfUnitVectors Q) : (CliffordAlgebra Q)ˣ) = -1 :=
        Units.ext (by
          change ι Q e * ι Q e = -1
          rw [ι_sq_scalar, h, map_neg, map_one])
      rw [← h1]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨_, rfl⟩)
        (Subgroup.subset_closure ⟨_, rfl⟩)
  · exact Subgroup.subset_closure ⟨v, hv.symm⟩

/-- An element of Mathlib's Lipschitz group is a positive multiple of an element of the Pin
group: an invertible vector is a positive multiple of a vector of square `±1`. -/
theorem exists_smul_of_mem_lipschitzGroup {u : (CliffordAlgebra Q)ˣ} (hu : u ∈ lipschitzGroup Q) :
    ∃ (r : ℝ) (p : pinGroupOfUnitVectors Q), 0 < r ∧ (u : CliffordAlgebra Q) = r • val p := by
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨v, hv⟩ := hu
    have hv' : ι Q v = (u : CliffordAlgebra Q) := hv
    have hne : Q v ≠ 0 := fun h0 => by
      have h1 : ((u * u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 0 := by
        rw [Units.val_mul, ← hv', ι_sq_scalar, h0, map_zero]
      exact Units.ne_zero _ h1
    set r : ℝ := Real.sqrt |Q v| with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 (abs_pos.2 hne)
    have hrr : r * r = |Q v| := Real.mul_self_sqrt (abs_nonneg _)
    have hw : Q (r⁻¹ • v) = 1 ∨ Q (r⁻¹ • v) = -1 := by
      rw [QuadraticMap.map_smul, smul_eq_mul, ← mul_inv, hrr]
      rcases abs_cases (Q v) with ⟨h, -⟩ | ⟨h, -⟩
      · left; rw [h, inv_mul_cancel₀ hne]
      · right; rw [h, inv_neg, neg_mul, inv_mul_cancel₀ hne]
    refine ⟨r, vec (r⁻¹ • v) hw, hr0, ?_⟩
    change (u : CliffordAlgebra Q) = r • ι Q (r⁻¹ • v)
    rw [map_smul, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, hv']
  | one => exact ⟨1, 1, one_pos, by rw [one_smul]; rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨r, p, hr, hp⟩ := ha
    obtain ⟨s, q, hs, hq⟩ := hb
    refine ⟨r * s, p * q, mul_pos hr hs, ?_⟩
    rw [Units.val_mul, hp, hq, smul_mul_smul_comm]
    rfl
  | inv a _ ha =>
    obtain ⟨r, p, hr, hp⟩ := ha
    refine ⟨r⁻¹, p⁻¹, inv_pos.2 hr, ?_⟩
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hp, smul_mul_smul_comm, mul_inv_cancel₀ hr.ne', one_smul]
    exact Units.mul_inv p.1

/-- **The Pin group is the group of the elements of Clifford norm `±1` of the Lipschitz group**,
as soon as there is a vector of square `±1`. -/
theorem mem_iff_mem_lipschitzGroup (e : V) (he : Q e = 1 ∨ Q e = -1)
    (u : (CliffordAlgebra Q)ˣ) :
    u ∈ pinGroupOfUnitVectors Q ↔ u ∈ lipschitzGroup Q ∧
      (star (u : CliffordAlgebra Q) * u = 1 ∨ star (u : CliffordAlgebra Q) * u = -1) := by
  refine ⟨fun hu => ⟨le_lipschitzGroup e he hu, star_val_mul_val ⟨u, hu⟩⟩, ?_⟩
  rintro ⟨hl, hn⟩
  obtain ⟨r, p, hr, hp⟩ := exists_smul_of_mem_lipschitzGroup hl
  have h1 : star (u : CliffordAlgebra Q) * u = (r * r) • (star (val p) * val p) := by
    rw [hp, CliffordAlgebra.star_smul, smul_mul_smul_comm]
  have h2 : (r * r) • (1 : CliffordAlgebra Q) = 1 ∨ (r * r) • (1 : CliffordAlgebra Q) = -1 := by
    rw [h1] at hn
    rcases star_val_mul_val p with hp1 | hp1 <;> rw [hp1] at hn
    · exact hn
    · rw [smul_neg] at hn
      rcases hn with hn | hn
      · exact Or.inr (neg_eq_iff_eq_neg.1 hn)
      · exact Or.inl (neg_injective hn)
  have h3 : r * r = 1 := by
    rcases h2 with h2 | h2
    · exact (algebraMap ℝ (CliffordAlgebra Q)).injective (by
        rw [Algebra.algebraMap_eq_smul_one, h2, map_one])
    · have h4 : r * r = -1 := (algebraMap ℝ (CliffordAlgebra Q)).injective (by
        rw [Algebra.algebraMap_eq_smul_one, h2, map_neg, map_one])
      nlinarith
  have h4 : r = 1 := by nlinarith
  have h5 : u = p.1 := Units.ext (by rw [hp, h4, one_smul])
  rw [h5]
  exact p.2

/-- Every element of the Pin group that represents a class of `Pin^{c̃-}_n` has Clifford norm
`1`.  The group generated by all the invertible vectors, the Lipschitz group, fails this. -/
theorem minus_star_val_mul_val (n : ℕ)
    (g : pinGroupOfUnitVectors (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (-1 : ℝ)))
    (z : Circle) (x : PinCTildeMinus n) (_ : x = cls g z) : star (val g) * val g = 1 :=
  star_val_mul_val_of_ne_one (fun v h => by
    have h0 := minusForm_nonpos n v
    rw [h] at h0
    norm_num at h0) g

/-- **The Pin group of `Pin^{c̃-}_n` is Mathlib's `pinGroup`** of the form `-∑ xᵢ²`, for `n ≥ 1`:
the elements of the Clifford algebra that represent the classes of `Pin^{c̃-}_n` are those of
Mathlib's Pin group, the elements of the Lipschitz group of Clifford norm `1`. -/
theorem minus_mem_pinGroup_iff (n : ℕ) (i : Fin n)
    (a : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (-1 : ℝ))) :
    a ∈ pinGroup (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (-1 : ℝ)) ↔
      ∃ (x : PinCTildeMinus n) (g : pinGroupOfUnitVectors _) (z : Circle),
        x = cls g z ∧ val g = a := by
  constructor
  · intro ha
    obtain ⟨⟨u, hu, rfl⟩, hun⟩ := pinGroup.mem_iff.1 ha
    have hmem := (mem_iff_mem_lipschitzGroup _ (Or.inr (minusForm_single n i)) u).2
      ⟨hu, Or.inl (Unitary.mem_iff.1 hun).1⟩
    exact ⟨cls ⟨u, hmem⟩ 1, ⟨u, hmem⟩, 1, rfl, rfl⟩
  · rintro ⟨x, g, z, hx, rfl⟩
    have hnorm := minus_star_val_mul_val n g z x hx
    refine pinGroup.units_mem_iff.2
      ⟨le_lipschitzGroup _ (Or.inr (minusForm_single n i)) g.2, Unitary.mem_iff.2 ⟨hnorm, ?_⟩⟩
    have h1 : ((g.1⁻¹ : (CliffordAlgebra _)ˣ) : CliffordAlgebra _) = star (val g) :=
      Units.inv_eq_of_mul_eq_one_left hnorm
    rw [← h1]
    exact Units.mul_inv g.1

/-- **The Pin group of `Pin^{c̃+}_n`** is the group of the elements of Clifford norm `±1` of
Mathlib's Lipschitz group of the form `∑ xᵢ²`, for `n ≥ 1`: these are the units of the Clifford
algebra that represent the classes of `Pin^{c̃+}_n`. -/
theorem plus_mem_lipschitzGroup_iff (n : ℕ) (i : Fin n)
    (u : (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ)))ˣ) :
    (u ∈ lipschitzGroup (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ)) ∧
      (star u.1 * u.1 = 1 ∨ star u.1 * u.1 = -1)) ↔
      ∃ (x : PinCTildePlus n) (g : pinGroupOfUnitVectors _) (z : Circle),
        x = cls g z ∧ g.1 = u := by
  rw [← mem_iff_mem_lipschitzGroup _ (Or.inl (plusForm_single n i)) u]
  exact ⟨fun hu => ⟨cls ⟨u, hu⟩ 1, ⟨u, hu⟩, 1, rfl, rfl⟩, fun ⟨_, g, _, _, hg⟩ => hg ▸ g.2⟩

/-- Mathlib's `pinGroup` of the form `∑ xᵢ²` is the part of Clifford norm `1` of the Pin group of
`Pin^{c̃+}_n`, for `n ≥ 1`; the vectors of square `1` have Clifford norm `-1`. -/
theorem plus_mem_pinGroup_iff (n : ℕ) (i : Fin n)
    (a : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ))) :
    a ∈ pinGroup (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ)) ↔
      ∃ (x : PinCTildePlus n) (g : pinGroupOfUnitVectors _) (z : Circle),
        x = cls g z ∧ val g = a ∧ star a * a = 1 := by
  constructor
  · intro ha
    obtain ⟨⟨u, hu, rfl⟩, hun⟩ := pinGroup.mem_iff.1 ha
    have hnorm := (Unitary.mem_iff.1 hun).1
    have hmem := (mem_iff_mem_lipschitzGroup _ (Or.inl (plusForm_single n i)) u).2
      ⟨hu, Or.inl hnorm⟩
    exact ⟨cls ⟨u, hmem⟩ 1, ⟨u, hmem⟩, 1, rfl, rfl, hnorm⟩
  · rintro ⟨x, g, z, -, rfl, hnorm⟩
    refine pinGroup.units_mem_iff.2
      ⟨le_lipschitzGroup _ (Or.inl (plusForm_single n i)) g.2, Unitary.mem_iff.2 ⟨hnorm, ?_⟩⟩
    have h1 : ((g.1⁻¹ : (CliffordAlgebra _)ˣ) : CliffordAlgebra _) = star (val g) :=
      Units.inv_eq_of_mul_eq_one_left hnorm
    rw [← h1]
    exact Units.mul_inv g.1

/-! ### Dimension one: `Pin^{c̃±}_1` is the circle and one more coset of it -/

/-- If `e` and `-e` are the only vectors of square `±1`, the Pin group is `{1, e, -1, -e}`. -/
theorem eq_one_or_eq_vec (e : V) (he : Q e = 1 ∨ Q e = -1)
    (hv : ∀ v, Q v = 1 ∨ Q v = -1 → v = e ∨ v = -e) (g : pinGroupOfUnitVectors Q) :
    g = 1 ∨ g = vec e he ∨ g = negOne ∨ g = negOne * vec e he := by
  set E : (CliffordAlgebra Q)ˣ := (vec e he).1 with hE
  have hEE : E * E = 1 ∨ E * E = -1 := by
    rcases he with h | h
    · left; exact Units.ext (by change ι Q e * ι Q e = 1; rw [ι_sq_scalar, h, map_one])
    · right; exact Units.ext (by change ι Q e * ι Q e = -1; rw [ι_sq_scalar, h, map_neg, map_one])
  have key : (g : (CliffordAlgebra Q)ˣ) = 1 ∨ (g : (CliffordAlgebra Q)ˣ) = E ∨
      (g : (CliffordAlgebra Q)ˣ) = -1 ∨ (g : (CliffordAlgebra Q)ˣ) = -E := by
    obtain ⟨u, hu⟩ := g
    change u = 1 ∨ u = E ∨ u = -1 ∨ u = -E
    induction hu using Subgroup.closure_induction with
    | mem u hu =>
      rcases hu with rfl | ⟨v, hv1, hv2⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases hv v hv2 with rfl | rfl
        · exact Or.inr (Or.inl (Units.ext hv1))
        · exact Or.inr (Or.inr (Or.inr (Units.ext (by
            rw [hv1, map_neg]; rfl))))
    | one => exact Or.inl rfl
    | mul a b _ _ ha hb =>
      rcases hEE with h | h <;> rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl <;> simp [h]
    | inv a _ ha =>
      have hinv : E⁻¹ = E ∨ E⁻¹ = -E := by
        rcases hEE with h | h
        · left; exact inv_eq_of_mul_eq_one_right h
        · right; exact inv_eq_of_mul_eq_one_right (by rw [mul_neg, h, neg_neg])
      rcases hinv with h | h <;> rcases ha with rfl | rfl | rfl | rfl <;> simp [h]
  rcases key with h | h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Subtype.ext (by
      rw [h]; change -E = (-1 : (CliffordAlgebra Q)ˣ) * E; rw [neg_one_mul]))))

/-- If `e` and `-e` are the only vectors of square `±1`, every class is `[1, z]` or `[e, z]`:
`[-1, z] = [1, -z]` and `[-e, z] = [e, -z]`. -/
theorem eq_circ_or_eq_cls_vec (e : V) (he : Q e = 1 ∨ Q e = -1)
    (hv : ∀ v, Q v = 1 ∨ Q v = -1 → v = e ∨ v = -e) (x : PinCTilde Q) :
    (∃ z, x = circ z) ∨ ∃ z, x = cls (vec e he) z := by
  obtain ⟨⟨g, z⟩, rfl⟩ := cls_surjective x
  rcases eq_one_or_eq_vec e he hv g with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨z, rfl⟩
  · exact Or.inr ⟨z, rfl⟩
  · exact Or.inl ⟨-z, cls_eq_cls.mpr (Or.inr ⟨negOne_mul_self.symm, rfl⟩)⟩
  · refine Or.inr ⟨-z, cls_eq_cls.mpr (Or.inr ⟨?_, rfl⟩)⟩
    rw [negOne_comm, mul_assoc, negOne_mul_self, mul_one]

/-- The classes `[v, z]` of a vector of square `±1` are outside the circle. -/
theorem cls_vec_ne_circ (v : V) (h : Q v = 1 ∨ Q v = -1) (z w : Circle) :
    (cls (vec v h) z : PinCTilde Q) ≠ circ w := fun hx => by
  have hne : (-1 : CliffordAlgebra Q) ≠ 1 := fun h1 =>
    negOne_ne_one (Q := Q) (Subtype.ext (Units.ext h1))
  have hodd : involute (ι Q v) = -ι Q v := involute_ι v
  rcases cls_eq_cls.mp hx with ⟨h1, -⟩ | ⟨h1, -⟩
  · have h2 : ι Q v = 1 := congrArg val h1
    rw [h2, map_one] at hodd
    exact hne hodd.symm
  · have h2 : (1 : CliffordAlgebra Q) = ι Q v * -1 := congrArg val h1
    rw [mul_neg_one] at h2
    rw [← h2, ← neg_eq_iff_eq_neg.2 h2, map_neg, map_one] at hodd
    exact hne hodd

/-- The square of `[v, z]` is `1` when `v² = 1`, and `[1, -1]` when `v² = -1`. -/
theorem cls_vec_mul_self (v : V) (h : Q v = 1 ∨ Q v = -1) (z : Circle) :
    (Q v = 1 → (cls (vec v h) z : PinCTilde Q) * cls (vec v h) z = 1) ∧
      (Q v = -1 → (cls (vec v h) z : PinCTilde Q) * cls (vec v h) z = circ (-1)) := by
  have hodd : involute (val (vec v h)) = -val (vec v h) := involute_ι v
  have h1 : (cls (vec v h) z : PinCTilde Q) * cls (vec v h) z =
      cls (vec v h) 1 * cls (vec v h) 1 := by
    rw [cls_mul_cls_of_odd _ _ z z hodd, cls_mul_cls_of_odd _ _ 1 1 hodd, mul_inv_cancel,
      inv_one, mul_one]
  rw [h1]
  exact cls_mul_self_of_vector rfl

/-- The vectors of square `±1` of the form `-x²` on the line are the two unit vectors. -/
theorem minusForm_one_eq (v : Fin 1 → ℝ)
    (h : QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 1 => (-1 : ℝ)) v = 1 ∨
      QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 1 => (-1 : ℝ)) v = -1) :
    v = Pi.single 0 1 ∨ v = -Pi.single 0 1 := by
  have h1 : QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 1 => (-1 : ℝ)) v = -(v 0 * v 0) := by
    simp [QuadraticMap.weightedSumSquares_apply]
  rw [h1] at h
  have h2 : v 0 = 1 ∨ v 0 = -1 := by
    rcases h with h | h
    · nlinarith [mul_self_nonneg (v 0)]
    · exact mul_self_eq_one_iff.1 (by linarith)
  rcases h2 with h2 | h2
  · left; funext i; rw [Subsingleton.elim i 0, h2]; simp
  · right; funext i; rw [Subsingleton.elim i 0, h2]; simp

/-- The vectors of square `±1` of the form `x²` on the line are the two unit vectors. -/
theorem plusForm_one_eq (v : Fin 1 → ℝ)
    (h : QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 1 => (1 : ℝ)) v = 1 ∨
      QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 1 => (1 : ℝ)) v = -1) :
    v = Pi.single 0 1 ∨ v = -Pi.single 0 1 := by
  have h1 : QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 1 => (1 : ℝ)) v = v 0 * v 0 := by
    simp [QuadraticMap.weightedSumSquares_apply]
  rw [h1] at h
  have h2 : v 0 = 1 ∨ v 0 = -1 := by
    rcases h with h | h
    · exact mul_self_eq_one_iff.1 h
    · nlinarith [mul_self_nonneg (v 0)]
  rcases h2 with h2 | h2
  · left; funext i; rw [Subsingleton.elim i 0, h2]; simp
  · right; funext i; rw [Subsingleton.elim i 0, h2]; simp

/-- The unit vector `e` of the line with the form `-x²`, as an element of `Pin⁻_1`. -/
def minusUnit :
    pinGroupOfUnitVectors (QuadraticMap.weightedSumSquares ℝ fun _ : Fin 1 => (-1 : ℝ)) :=
  vec (Pi.single (0 : Fin 1) (1 : ℝ)) (Or.inr (minusForm_single 1 0))

/-- The unit vector `e` of the line with the form `x²`, as an element of `Pin⁺_1`. -/
def plusUnit :
    pinGroupOfUnitVectors (QuadraticMap.weightedSumSquares ℝ fun _ : Fin 1 => (1 : ℝ)) :=
  vec (Pi.single (0 : Fin 1) (1 : ℝ)) (Or.inl (plusForm_single 1 0))

/-- `Pin^{c̃-}_1` is the circle and its coset by the unit vector `e`: the Pin group inside is
`Pin⁻_1 = {1, e, -1, -e}`, a double cover of `O_1 = {1, -1}`. -/
theorem minus_one_eq_circ_or_eq_cls (x : PinCTildeMinus 1) :
    (∃ z, x = circ z) ∨ ∃ z, x = cls minusUnit z :=
  eq_circ_or_eq_cls_vec _ _ minusForm_one_eq x

/-- In `Pin^{c̃-}_1` the coset of the unit vector is not the circle. -/
theorem minus_one_cls_ne_circ (z w : Circle) : (cls minusUnit z : PinCTildeMinus 1) ≠ circ w :=
  cls_vec_ne_circ _ _ z w

/-- In `Pin^{c̃-}_1` every element outside the circle squares to `[1, -1]`: `Pin⁻_1` is cyclic of
order four. -/
theorem minus_one_cls_mul_self (z : Circle) :
    (cls minusUnit z : PinCTildeMinus 1) * cls minusUnit z = circ (-1) :=
  (cls_vec_mul_self _ _ z).2 (minusForm_single 1 0)

/-- `Pin^{c̃+}_1` is the circle and its coset by the unit vector `e`: the Pin group inside is
`Pin⁺_1 = {1, e, -1, -e}`, a double cover of `O_1 = {1, -1}`. -/
theorem plus_one_eq_circ_or_eq_cls (x : PinCTildePlus 1) :
    (∃ z, x = circ z) ∨ ∃ z, x = cls plusUnit z :=
  eq_circ_or_eq_cls_vec _ _ plusForm_one_eq x

/-- In `Pin^{c̃+}_1` the coset of the unit vector is not the circle. -/
theorem plus_one_cls_ne_circ (z w : Circle) : (cls plusUnit z : PinCTildePlus 1) ≠ circ w :=
  cls_vec_ne_circ _ _ z w

/-- In `Pin^{c̃+}_1` every element outside the circle squares to `1`: `Pin⁺_1` is the Klein
four-group. -/
theorem plus_one_cls_mul_self (z : Circle) :
    (cls plusUnit z : PinCTildePlus 1) * cls plusUnit z = 1 :=
  (cls_vec_mul_self _ _ z).1 (plusForm_single 1 0)

end PinCTildeSanity

end
