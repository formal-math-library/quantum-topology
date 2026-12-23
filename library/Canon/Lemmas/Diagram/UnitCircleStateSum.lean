import Canon.Diagram.TuraevGenus.Bracket
import Canon.Lemmas.Diagram.CircleCount
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The bracket with value one on a circle, as a sum over sets of crossings

* `LinkPoly.algebraMap_unitCircleBracket`: the image of the bracket in a field, as a sum over the
  sets of crossings that get the `B`-smoothing.
* `LinkPoly.algebraMap_loopValue_ne_zero`: `δ` is not zero in the field of fractions.
-/

open LaurentPolynomial

namespace LinkPoly

open Diagram

/-- A non-empty diagram has at least one circle in every state. -/
theorem numCircles_pos {D : PD} (hD : 0 < D.numCrossings ∨ 0 < D.loops) (s : D.State) :
    0 < D.numCircles s := by
  rw [PD.numCircles_eq]
  rcases hD with h | h
  · have : Nonempty (Quotient (StateCircles.circleSetoid D.edge (D.smooth s))) :=
      ⟨Quotient.mk'' (⟨0, h⟩, 0)⟩
    have : 0 < StateCircles.numCircles D.edge (D.smooth s) := Nat.card_pos
    omega
  · omega

/-- The variable `A` is not zero in the field of fractions. -/
theorem algebraMap_T_ne_zero :
    algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1) ≠ 0 :=
  ((isUnit_T 1).map _).ne_zero

/-- In the field of fractions the image of `T n` is the `n`-th power of the image of `T 1`. -/
theorem algebraMap_T_eq_zpow (n : ℤ) :
    algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T n) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1) ^ n := by
  have h0 := algebraMap_T_ne_zero
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [T_add, map_mul, ih, zpow_add_one₀ h0]
  | pred i ih =>
    rw [eq_comm, ← mul_left_inj' h0, ← zpow_add_one₀ h0, sub_add_cancel, ← ih, ← map_mul, ← T_add,
      sub_add_cancel]

/-- The value `δ = -A ^ 2 - A ^ (-2)` of a circle is not zero in the field of fractions. -/
theorem algebraMap_loopValue_ne_zero :
    algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (-T 2 - T (-2)) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  intro h
  have h1 : (-T 2 - T (-2) : ℤ[T;T⁻¹]).coeff 2 = 0 := by rw [h]; rfl
  simp only [T, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg,
    AddMonoidAlgebra.coeff_single, Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply,
    Finsupp.single_apply] at h1
  norm_num at h1

/-- The image of the bracket in the field of fractions, summed over the sets `U` of crossings
with the `B`-smoothing: `∑ A ^ (n - 2 |U|) δ ^ (c - 1)`. -/
theorem algebraMap_unitCircleBracket {D : PD} (hD : 0 < D.numCrossings ∨ 0 < D.loops) :
    algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (unitCircleBracket D) =
      ∑ U : Finset D.Crossing,
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1) ^
            ((D.numCrossings : ℤ) - 2 * U.card) *
          algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (-T 2 - T (-2)) ^
            ((D.numCircles (fun c => decide (c ∈ U)) : ℤ) - 1) := by
  rw [unitCircleBracket, map_sum]
  refine Finset.sum_bij' (fun s _ => Finset.univ.filter fun c => s c = true)
    (fun U _ c => decide (c ∈ U)) (by simp) (by simp) ?_ ?_ ?_
  · intro s _; funext c; simp
  · intro U _; ext c; simp
  · intro s _
    have hs : (fun c => decide (c ∈ Finset.univ.filter fun c => s c = true)) = s := by
      funext c; simp
    rw [hs, map_mul, map_pow, algebraMap_T_eq_zpow, ← zpow_natCast]
    congr 1
    · congr 1
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.Crossing))
        (fun c => s c = true)
      simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
      omega
    · congr 1
      have := numCircles_pos hD s
      omega

end LinkPoly
