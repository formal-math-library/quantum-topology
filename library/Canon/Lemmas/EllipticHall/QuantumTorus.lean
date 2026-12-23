/-
The representation of the specialised elliptic Hall algebra by the quantum torus.
-/
import Canon.EllipticHall.Basic
import Canon.Lemmas.EllipticHall.EmptyTriangle
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Module.LinearMap.End

/-!
# The quantum torus representation

The rule `u_x ↦ (s^(-d) - s^d)⁻¹ X^x`, with `d` the degree of `x` and
`X^x X^y = s^(det x y) X^(x+y)`, respects the relations of `EllipticHall.DiagonalAlgebra s`; so does
any family multiplying as the shifts `X^x` do.
-/

noncomputable section

namespace EllipticHall

variable {K : Type*} [Field K]

/-- The operator `X^x` on functions on the lattice: translation by `x` twisted by `s^(det x p)`. -/
def torusShift (s : Kˣ) (x : ℤ × ℤ) : Module.End K (ℤ × ℤ → K) where
  toFun f p := ((s ^ det x p : Kˣ) : K) * f (p - x)
  map_add' f g := by funext p; simp [mul_add]
  map_smul' c f := by funext p; simp [mul_left_comm]

/-- The product of two shifts. -/
theorem torusShift_mul (s : Kˣ) (x y : ℤ × ℤ) :
    torusShift s x * torusShift s y = ((s ^ det x y : Kˣ) : K) • torusShift s (x + y) := by
  refine LinearMap.ext fun f => funext fun p => ?_
  have h : det x p + det y (p - x) = det x y + det (x + y) p := by
    simp only [det, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    ring
  simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, torusShift,
    LinearMap.coe_mk, AddHom.coe_mk, ← mul_assoc, ← Units.val_mul, ← zpow_add, h, sub_sub]

/-- The commutator of two shifts. -/
theorem torusShift_commutator (s : Kˣ) (x y : ℤ × ℤ) :
    torusShift s y * torusShift s x - torusShift s x * torusShift s y =
      (((s ^ (-det x y) : Kˣ) : K) - ((s ^ det x y : Kˣ) : K)) • torusShift s (x + y) := by
  have h : det y x = -det x y := by simp only [det]; ring
  rw [torusShift_mul, torusShift_mul, h, add_comm y x]
  exact (sub_smul _ _ (torusShift s (x + y))).symm

/-- No shift is zero. -/
theorem torusShift_ne_zero (s : Kˣ) (x : ℤ × ℤ) : torusShift s x ≠ 0 := by
  intro h
  have h1 := congrFun (LinearMap.congr_fun h fun _ => (1 : K)) 0
  simp [torusShift, zpow_ne_zero, s.ne_zero] at h1

section

variable {R : Type*} [CommRing R]

/-- The difference `s^n - s^(-n)`. -/
def qDiff (s : Rˣ) (n : ℤ) : R :=
  ((s ^ n : Rˣ) : R) - ((s ^ (-n) : Rˣ) : R)

/-- The difference changes sign with the exponent. -/
theorem qDiff_neg (s : Rˣ) (n : ℤ) : qDiff s (-n) = -qDiff s n := by
  simp [qDiff]

/-- The balanced quantum integer times `s - s⁻¹`. -/
theorem qDiff_one_mul_qInt (s : Rˣ) (n : ℕ) :
    qDiff s 1 * QuantumGroup.qInt s n = qDiff s n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [qDiff, QuantumGroup.qInt]
  have hsgn : Int.sign (n : ℤ) = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hn)
  have h1 : ∀ k : ℕ, qDiff s 1 * ((s ^ ((n : ℤ) - 1 - 2 * (k : ℤ)) : Rˣ) : R) =
      ((s ^ ((n : ℤ) - 2 * (k : ℤ)) : Rˣ) : R) -
        ((s ^ ((n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) : Rˣ) : R) := by
    intro k
    rw [qDiff, sub_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    push_cast
    ring_nf
  rw [QuantumGroup.qInt, hsgn, Int.natAbs_natCast, Int.cast_one, one_mul, Finset.mul_sum,
    Finset.sum_congr rfl fun k _ => h1 k,
    Finset.sum_range_sub' fun k : ℕ => ((s ^ ((n : ℤ) - 2 * (k : ℤ)) : Rˣ) : R), qDiff]
  push_cast
  ring_nf

end

/-- The scalar of a generator in the representation. -/
def torusScalar (s : Kˣ) (x : ℤ × ℤ) : K :=
  (qDiff s (-(deg x : ℤ)))⁻¹

/-- A family with `T_x T_y = s^(det x y) T_(x+y)` gives a representation of the specialised
algebra by `u_x ↦ (s^(-d) - s^d)⁻¹ T_x`, if no positive power `s^(2n)` is `1`. -/
theorem exists_representation_of_shifts {A : Type*} [Ring A] [Algebra K A] (s : Kˣ)
    (hs : ∀ n : ℕ, 0 < n → qDiff s n ≠ 0) (T : ℤ × ℤ → A)
    (hT : ∀ x y, T x * T y = ((s ^ det x y : Kˣ) : K) • T (x + y)) :
    ∃ φ : DiagonalAlgebra s →ₐ[K] A,
      ∀ x : Index, φ (DiagonalAlgebra.u s x) = torusScalar s x • T x := by
  have hcomm : ∀ x y : ℤ × ℤ, T y * T x - T x * T y =
      (((s ^ (-det x y) : Kˣ) : K) - ((s ^ det x y : Kˣ) : K)) • T (x + y) := fun x y => by
    rw [hT, hT, show det y x = -det x y by simp only [det]; ring, add_comm y x]
    exact (sub_smul _ _ (T (x + y))).symm
  refine ⟨RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K fun x : Index => torusScalar s x • T x, ?_⟩, fun x =>
      (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)⟩
  intro a b h
  induction h using IsHallRelation.elim with
  | collinear x y h =>
    have h' : det (y : ℤ × ℤ) x = 0 := by
      simp only [det] at h ⊢
      linarith
    simp only [map_mul, gen, FreeAlgebra.lift_ι_apply, smul_mul_smul_comm, hT, h, h',
      zpow_zero, Units.val_one, one_smul]
    rw [mul_comm, add_comm]
  | triangle x y z hx h hz =>
    simp only [map_sub, map_mul, map_smul, diagonalTerm, gen, FreeAlgebra.lift_ι_apply,
      smul_mul_smul_comm, mul_comm (torusScalar s (y : ℤ × ℤ))]
    refine ((smul_sub _ _ _).symm.trans ?_)
    rw [hcomm, smul_smul, smul_smul, smul_smul, ← hz]
    congr 1
    have hc := h.deg_cases hx
    rw [← hz] at hc
    have hz0 := hs _ (deg_pos z.2)
    have hy0 := hs _ (deg_pos y.2)
    have h10 : qDiff s 1 ≠ 0 := by exact_mod_cast hs 1 one_pos
    have hD : (((s ^ (-det x.1 y.1) : Kˣ) : K) - ((s ^ det x.1 y.1 : Kˣ) : K)) =
        -((Int.sign (det x.1 y.1) : K) * qDiff s ((det x.1 y.1).natAbs : ℤ)) := by
      have h0 : (((s ^ (-det x.1 y.1) : Kˣ) : K) - ((s ^ det x.1 y.1 : Kˣ) : K)) =
          -qDiff s (det x.1 y.1) := by simp [qDiff]
      rw [h0]
      rcases lt_or_gt_of_ne h.1 with hn | hn
      · rw [Int.sign_eq_neg_one_of_neg hn, Int.ofNat_natAbs_of_nonpos hn.le, qDiff_neg]
        simp
      · rw [Int.sign_eq_one_of_pos hn, Int.natAbs_of_nonneg hn.le]
        simp
    have hq := qDiff_one_mul_qInt s (deg (z : ℤ × ℤ))
    simp only [torusScalar, qDiff_neg, hx, Nat.cast_one, hD]
    rcases hc with ⟨hy, hz'⟩ | ⟨hz', hy⟩
    · simp only [hy, Nat.cast_one] at hy0 ⊢
      rw [← hz'] at *
      field_simp
      rw [← hq]
      ring
    · simp only [hz', Nat.cast_one] at hz0 hq ⊢
      have hone : QuantumGroup.qInt s 1 = 1 := by simp [QuantumGroup.qInt]
      simp only [hone, ← hy]
      field_simp

/-- **The quantum torus represents the specialised algebra.** If no positive power `s^(2n)` is
`1`, the rule `u_x ↦ (s^(-d) - s^d)⁻¹ X^x` is a homomorphism. -/
theorem exists_torusRepresentation (s : Kˣ) (hs : ∀ n : ℕ, 0 < n → qDiff s n ≠ 0) :
    ∃ φ : DiagonalAlgebra s →ₐ[K] Module.End K (ℤ × ℤ → K),
      ∀ x : Index, φ (DiagonalAlgebra.u s x) = torusScalar s x • torusShift s x :=
  exists_representation_of_shifts s hs (torusShift s) (torusShift_mul s)

end EllipticHall
