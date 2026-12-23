import Canon.Lemmas.Braid.Homological.BoundaryTwist
import Canon.Lemmas.Braid.Homological.Winding

/-!
# The total winding number of the twist about the boundary

The twist about the boundary of the disc, `Braid.boundaryTwist`, is the end of the family of the
twists by the angles from `0` to `2 π`, along which the marked points turn rigidly once around
the origin.  Each difference of two marked points turns once, so the total winding number of the
twist is `n (n - 1)` for `n` marked points: the exponent sum of the full twist of the braid group
on `n` strands.

## Main results

* `Braid.logChange_pairProd_turn`: the change of the logarithm of the product over the pairs of
  points along one rigid turn.
* `Braid.discWinding_boundaryTwist`: the total winding number of the twist about the boundary.
-/

open Metric Real

namespace Braid

/-- Along the rigid rotations of the plane about the origin by the angles from `0` to `2 π`, the
logarithm of the product over the ordered pairs of distinct points of a finite set with `n`
points changes by `n (n - 1)` times `2 π i`: every difference turns once. -/
theorem logChange_pairProd_turn (S : Finset ℂ) :
    Complex.logChange (fun s : unitInterval =>
        pairProd S fun z => z * Complex.exp (2 * π * Complex.I * s)) =
      ((S.card : ℤ) * (S.card - 1) : ℤ) * (2 * π * Complex.I) := by
  have h1 : (fun s : unitInterval => pairProd S fun z => z * Complex.exp (2 * π * Complex.I * s)) =
      fun s : unitInterval => ∏ x ∈ S.offDiag,
        ((x.1 - x.2) * Complex.exp (2 * π * Complex.I * s)) := by
    funext s
    exact Finset.prod_congr rfl fun x _ => (sub_mul _ _ _).symm
  have hc : Continuous fun s : unitInterval => Complex.exp (2 * π * Complex.I * s) := by
    fun_prop
  rw [h1, Complex.logChange_prod S.offDiag
    (fun x (s : unitInterval) => (x.1 - x.2) * Complex.exp (2 * π * Complex.I * s))
    (fun x _ => continuous_const.mul hc)
    (fun x hx s => mul_ne_zero (sub_ne_zero.2 (Finset.mem_offDiag.1 hx).2.2)
      (Complex.exp_ne_zero _))]
  have h2 : ∀ x ∈ S.offDiag, Complex.logChange
      (fun s : unitInterval => (x.1 - x.2) * Complex.exp (2 * π * Complex.I * s)) =
        2 * π * Complex.I := fun x hx => by
    rw [Complex.logChange_const_mul (sub_ne_zero.2 (Finset.mem_offDiag.1 hx).2.2) hc
      fun s => Complex.exp_ne_zero _, Complex.logChange_exp_two_pi]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.offDiag_card, nsmul_eq_mul]
  congr 1
  have h3 : S.card ≤ S.card * S.card := Nat.le_mul_self _
  push_cast [Nat.cast_sub h3]
  ring

/-- The total winding number of the twist about the boundary of the disc with `n` marked points
is `n (n - 1)`, the exponent sum of the full twist of the braid group on `n` strands: along the
twists by the angles from `0` to `2 π`, each of the `n (n - 1) / 2` pairs of marked points turns
once. -/
theorem discWinding_boundaryTwist (P : Finset (ball (0 : ℂ) 1)) {r : ℝ} (hr : r < 1)
    (hP : ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r) :
    discWinding P (QuotientGroup.mk (boundaryTwist P hr hP)) =
      Multiplicative.ofAdd ((P.card : ℤ) * (P.card - 1)) := by
  have hnorm : ∀ (s : unitInterval) (z : ℂ),
      ‖z * Complex.exp ((2 * π * (s : ℝ) * collarProfile r ‖z‖ : ℝ) * Complex.I)‖ = ‖z‖ :=
    fun s z => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine discWinding_mk_of_family (boundaryTwist P hr hP)
    (Φ := fun q : unitInterval × ℂ =>
      q.2 * Complex.exp ((2 * π * (q.1 : ℝ) * collarProfile r ‖q.2‖ : ℝ) * Complex.I))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold collarProfile
    fun_prop
  · intro s z hz
    exact (hnorm s z).le.trans hz
  · intro s z _ z' _ h
    have hn : ‖z‖ = ‖z'‖ := by
      have h1 := congrArg norm h
      simpa only [hnorm] using h1
    simp only [hn] at h
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) h
  · intro s z hz
    simp [hz, collarProfile_one]
  · intro z _
    simp
  · intro z
    show (z : ℂ) * _ = (collarTwist r z : ℂ)
    rw [collarTwist_apply]
    simp
  · have h1 : (fun s : unitInterval => pairProd (punctureFinset P) fun z =>
        z * Complex.exp ((2 * π * (s : ℝ) * collarProfile r ‖z‖ : ℝ) * Complex.I)) =
        fun s : unitInterval => pairProd (punctureFinset P) fun z =>
          z * Complex.exp (2 * π * Complex.I * s) := by
      funext s
      refine pairProd_congr fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hx
      simp only [Function.Embedding.coeFn_mk]
      rw [collarProfile_of_le hr (hP p hp)]
      congr 2
      push_cast
      ring
    rw [h1, logChange_pairProd_turn, punctureFinset, Finset.card_map]

end Braid
