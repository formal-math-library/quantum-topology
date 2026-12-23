import Canon.Lemmas.ComplementaryLemmas.DirectImage.FormalAdjoint
import Canon.Lemmas.ComplementaryLemmas.DirectImage.LineAdjoint

/-!
# The volume forms on the affine line

For a polynomial `g` the anti-automorphism of the differential operators on the line that fixes
functions and takes `∂` to `-∂ + g` is the formal adjoint of a volume form only if `g = 0`: the form
would be a multiple of `exp(-∫ g) dx`.
-/

noncomputable section

open Polynomial MulOpposite ComplementaryLemmas.LineAdjoint

namespace ComplementaryLemmas.DirectImage

variable {k : Type*} [Field k]

/-- The coordinate of the line and its derivation are dual. -/
theorem line_dual (i j : Unit) : (fun _ : Unit => (derivative' : Derivation k k[X] k[X])) i
    ((fun _ : Unit => (X : k[X])) j) = if i = j then 1 else 0 := by
  simp

/-- A derivation of polynomials which kills the variable is zero. -/
theorem line_eq_zero (θ : Derivation k k[X] k[X])
    (h : ∀ i, θ ((fun _ : Unit => (X : k[X])) i) = 0) : θ = 0 :=
  derivation_ext (by simpa using h ())

variable [CharZero k]

/-- Of the anti-automorphisms `∂ ↦ -∂ + g` only `∂ ↦ -∂` belongs to a volume form on the line. -/
theorem isFormalAdjoint_shiftedAdjoint_iff (g : k[X]) :
    IsFormalAdjoint (shiftedAdjoint g) ↔ g = 0 := by
  have h0 : IsFormalAdjoint (shiftedAdjoint (0 : k[X])) :=
    isFormalAdjoint_of_coordinates line_dual line_eq_zero _
      (fun a => shiftedAdjoint_of_mul 0 a _ fun _ => rfl) fun _ => by
        refine (shiftedAdjoint_dOp (0 : k[X])).trans ?_
        rw [map_zero, add_zero]
  refine ⟨fun h => ?_, by rintro rfl; exact h0⟩
  obtain ⟨u, hu⟩ := h0.exists_unit h (fun a => shiftedAdjoint_of_mul 0 a _ fun _ => rfl)
    fun a => shiftedAdjoint_of_mul g a _ fun _ => rfl
  have h1 := congrArg (fun P => P.1 1) (hu (dOp k))
  rw [shiftedAdjoint_dOp, shiftedAdjoint_dOp] at h1
  change (u : k[X]) * (-derivative 1 + g * 1) =
    -derivative ((u : k[X]) * 1) + 0 * ((u : k[X]) * 1) at h1
  obtain ⟨c, -, hcu⟩ := isUnit_iff.1 u.isUnit
  have h2 : derivative (u : k[X]) = 0 := by rw [← hcu, derivative_C]
  have h3 : (u : k[X]) * g = 0 := by simpa [h2] using h1
  exact (mul_eq_zero.1 h3).resolve_left u.ne_zero

/-- On the line the formal adjoint of every volume form takes `∂` to `-∂`. -/
theorem IsFormalAdjoint.apply_dOp {t : (Algebra.diffOp k k[X])ᵐᵒᵖ ≃ₐ[k] Algebra.diffOp k k[X]}
    (h : IsFormalAdjoint t) (ht : ∀ a, t (op (funOp k a)) = funOp k a) :
    t (op (dOp k)) = -dOp k := by
  obtain ⟨u, hu⟩ := h.exists_unit ((isFormalAdjoint_shiftedAdjoint_iff (0 : k[X])).2 rfl) ht
    fun a => shiftedAdjoint_of_mul 0 a _ fun _ => rfl
  obtain ⟨c, hc, hcu⟩ := isUnit_iff.1 u.isUnit
  refine Subtype.ext (LinearMap.ext fun p => ?_)
  have h1 := congrArg (fun P => P.1 p) (hu (dOp k))
  rw [shiftedAdjoint_dOp, map_zero, add_zero] at h1
  change (u : k[X]) * -derivative p = (t (op (dOp k))).1 (u * p) at h1
  rw [← hcu, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul] at h1
  exact (smul_right_injective _ hc.ne_zero h1).symm

end ComplementaryLemmas.DirectImage
