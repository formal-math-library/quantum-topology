import Canon.BMW.GenericRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Rat

/-!
# Tests of the generic ground ring

* The equation `λ⁻¹ - λ = z (δ - 1)` holds.
* The universal property: parameters `λ`, `δ` (units) and `z` with the equation in a commutative
  ring are the images of `λ`, `δ`, `z` under exactly one ring homomorphism.
* Examples: the parameters of the Kauffman bracket at `A = 2` over `ℚ`, so `z ≠ 0`, `δ ≠ 1`,
  `λ ≠ λ⁻¹`, and the ring has characteristic zero; parameters with `δ = 1`, so `δ` is no function
  of `λ` alone.
-/

namespace BWMAlgebra.GenericRing

namespace GenericRingSanity

open MvPolynomial

/-- The equation of the source. -/
theorem lam_inv_sub_lam :
    ((lam⁻¹ : GenericRingˣ) : GenericRing) - lam = z * ((delta : GenericRing) - 1) := by
  show mk (X 1) - mk (X 0) = mk (X 4) * (mk (X 2) - 1)
  rw [← map_one mk, ← map_sub, ← map_sub, ← map_mul]
  exact mk_eq_of_mem (Ideal.subset_span (by simp))

/-- Parameters with the equation in any commutative ring come from the generic ones by exactly
one ring homomorphism. -/
theorem existsUnique_ringHom {R : Type*} [CommRing R] (l d : Rˣ) (w : R)
    (h : ((l⁻¹ : Rˣ) : R) - l = w * ((d : R) - 1)) :
    ∃! f : GenericRing →+* R, f lam = l ∧ f delta = d ∧ f z = w := by
  let v : Fin 5 → R := ![(l : R), ((l⁻¹ : Rˣ) : R), (d : R), ((d⁻¹ : Rˣ) : R), w]
  have hker : ∀ p ∈ genericIdeal, eval₂Hom (Int.castRingHom R) v p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ (map_zero _) (fun a b _ _ ha hb => ?_)
      (fun a b _ hb => ?_) hp
    · rintro q (rfl | rfl | rfl)
      · simp [v]
      · simp [v]
      · simp [v, ← h]
    · rw [map_add, ha, hb, add_zero]
    · rw [smul_eq_mul, map_mul, hb, mul_zero]
  refine ⟨Ideal.Quotient.lift genericIdeal _ hker, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (Ideal.Quotient.lift_mk _ _ hker).trans (eval₂Hom_X' _ _ _)
  · exact (Ideal.Quotient.lift_mk _ _ hker).trans (eval₂Hom_X' _ _ _)
  · exact (Ideal.Quotient.lift_mk _ _ hker).trans (eval₂Hom_X' _ _ _)
  · rintro f ⟨h₁, h₂, h₃⟩
    refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_)
    have h₄ : f ((lam⁻¹ : GenericRingˣ) : GenericRing) = ((l⁻¹ : Rˣ) : R) :=
      left_inv_eq_right_inv (a := (l : R))
        (by rw [← h₁, ← map_mul, Units.inv_mul, map_one]) l.mul_inv
    have h₅ : f ((delta⁻¹ : GenericRingˣ) : GenericRing) = ((d⁻¹ : Rˣ) : R) :=
      left_inv_eq_right_inv (a := (d : R))
        (by rw [← h₂, ← map_mul, Units.inv_mul, map_one]) d.mul_inv
    simp only [RingHom.coe_comp, Function.comp_apply, Ideal.Quotient.lift_mk, eval₂Hom_X']
    fin_cases i
    exacts [h₁, h₄, h₂, h₅, h₃]

/-- The parameters of the Kauffman bracket at `A = 2`: `λ = -8`, `δ = -17/4`, `z = -3/2`. -/
theorem exists_bracket_point :
    ∃ f : GenericRing →+* ℚ, f lam = -8 ∧ f delta = -17 / 4 ∧ f z = -3 / 2 :=
  (existsUnique_ringHom (Units.mk0 (-8 : ℚ) (by norm_num)) (Units.mk0 (-17 / 4) (by norm_num))
    (-3 / 2) (by show (-8 : ℚ)⁻¹ - -8 = _; norm_num)).exists

/-- In the generic ring `z ≠ 0`, `δ ≠ 1`, `λ` is not its inverse, and no nonzero integer is
zero. -/
theorem nondegenerate :
    z ≠ 0 ∧ (delta : GenericRing) ≠ 1 ∧
      (lam : GenericRing) ≠ ((lam⁻¹ : GenericRingˣ) : GenericRing) ∧
      Function.Injective (Int.cast : ℤ → GenericRing) := by
  obtain ⟨f, h₁, h₂, h₃⟩ := exists_bracket_point
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun a b h => ?_⟩
  · rw [h, map_zero] at h₃; norm_num at h₃
  · rw [h, map_one] at h₂; norm_num at h₂
  · have h4 := congrArg f (congrArg (fun x => x * (lam : GenericRing)) h)
    simp only [Units.inv_mul, map_one, map_mul, h₁] at h4
    norm_num at h4
  · have := congrArg f h
    simpa using this

/-- The value `δ = 1` occurs, with `λ = 1` and any `z`: `δ` is no function of `λ` alone, and `z`
is free there. -/
theorem exists_delta_one (w : ℚ) :
    ∃ f : GenericRing →+* ℚ, f lam = 1 ∧ f delta = 1 ∧ f z = w :=
  (existsUnique_ringHom (1 : ℚˣ) 1 w (by simp)).exists

end GenericRingSanity

end BWMAlgebra.GenericRing
