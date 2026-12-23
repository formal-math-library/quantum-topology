/-
The coloured Jones function of a framed link in the variable `q ^ (1 / 4)`, from braids whose
generators close to negative crossings.
-/
import Canon.Lemmas.ColoredJones.ColouredMirror
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.ColoredJones.LinkUniqueness

/-!
# The coloured Jones function in the variable `q ^ (1 / 4)`

Garoufalidis and Lê read the coloured Jones function of a framed link off a braid as a Laurent
polynomial in `q ^ (1 / 4)`, and by their values for the two trefoils the generators of the braid
close to negative crossings.  In `ColoredJones.IsColoredJonesFunction` the generators close to
positive crossings and the variable is `T = q ^ (-1 / 4)`.  The two readings agree for every
braid, and the statements that use the coloured Jones function take from it what is the same in
both: its value at the inverse of `q ^ (1 / 4)`, or its absolute value at a complex number of
absolute value `1`.

## Main results

* `ColoredJones.isColoredJonesFunction_iff_forall_invert_eq`: for every braid whose closure, with
  negative crossings for the generators, is the link, the coloured Jones function at `T⁻¹` is the
  quantum trace of the braid.
* `ColoredJones.IsColoredJonesFunction.eval₂_inv_eq`: its value at `s⁻¹` is the quantum trace of
  the braid at `q ^ (1 / 4) = s`.
* `ColoredJones.IsColoredJonesFunction.norm_eval₂_eq`: at a complex number of absolute value `1`
  it has the absolute value of the quantum trace of the braid.
* `ColoredJones.IsColoredJonesFunction.sum_sq_norm_eval₂_eq_quantumTrace`: so the sum of squares in
  the formula for the Turaev–Viro invariants of link complements is the same for the quantum trace.
-/

open LaurentPolynomial
open scoped Real

namespace ColoredJones

variable {p m : ℕ} {L K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p}
  {β : List (Fin (m - 1) × Bool)} {c : Fin m → Fin p} {J : (Fin p → ℕ) → ℤ[T;T⁻¹]}

/-- Exchanging the generators of a braid with their inverses replaces `T` by `T⁻¹` in its quantum
trace with colours that are constant along the components of the closure. -/
theorem quantumTraceB_mirror_of_sameCycle
    (hc : ∀ k k', c k = c k' ↔ (Braid.strandPerm β).SameCycle k k') (n : Fin p → ℕ) :
    quantumTraceB (β.map fun x => (x.1, !x.2)) (fun k => n (c k)) =
      invert (quantumTraceB β fun k => n (c k)) := by
  refine quantumTraceB_mirror β ?_
  rw [colourAfter_eq_comp_toPerm, ← Braid.strandPerm_eq_toPerm_inv]
  exact funext fun k => congrArg n ((hc _ _).2 ⟨1, by rw [zpow_one]⟩).symm

/-- **The coloured Jones function in the variable `q ^ (1 / 4)`.**  Let the framed link `L` be
isotopic to the closure `K` of a braid `β`, with the blackboard framing, where the generators of
`β` close to negative crossings.  A function `J` is the coloured Jones function of `L` exactly when
at `T⁻¹ = q ^ (1 / 4)` its value at any colours of the components is the quantum trace of `β`, each
strand with the colour of its component. -/
theorem isColoredJonesFunction_iff_forall_invert_eq
    (hK : Braid.IsClosedBraid (β.map fun x => (x.1, !x.2)) K.toLink) (hb : K.IsBlackboard)
    (hi : K.IsotopicB L) (hc : ∀ k k', c k = c k' ↔ (Braid.strandPerm β).SameCycle k k')
    (hp : ∀ k : Fin m, ∃ t : ℝ, K.toFun (c k) t = !₂[(m : ℝ) - k, 0, 0]) :
    IsColoredJonesFunction L J ↔
      ∀ n, invert (J n) = quantumTraceB β fun k => n (c k) := by
  have h : IsColoredJonesFunction L fun n => invert (quantumTraceB β fun k => n (c k)) :=
    ⟨m, _, K, c, hK, hb, hi, by rwa [Braid.ClosedBraid.strandPerm_map_not], hp,
      fun n => (quantumTraceB_mirror_of_sameCycle hc n).symm⟩
  refine ⟨fun hJ n => ?_, fun hJ => ?_⟩
  · rw [hJ.unique h]
    exact invert.symm_apply_apply _
  · convert h using 2 with n
    rw [← hJ n]
    exact (invert.symm_apply_apply _).symm

/-- The value of the coloured Jones function of `L` at `T = s⁻¹` is the value of the quantum trace
at `q ^ (1 / 4) = s` of every braid `β` whose closure is `L`, with negative crossings for the
generators and the blackboard framing.  So a statement that takes the coloured Jones function at
`s⁻¹`, for a fourth root `s` of `q`, speaks of the function in the variable `q ^ (1 / 4)`. -/
theorem IsColoredJonesFunction.eval₂_inv_eq (hJ : IsColoredJonesFunction L J)
    (hK : Braid.IsClosedBraid (β.map fun x => (x.1, !x.2)) K.toLink) (hb : K.IsBlackboard)
    (hi : K.IsotopicB L) (hc : ∀ k k', c k = c k' ↔ (Braid.strandPerm β).SameCycle k k')
    (hp : ∀ k : Fin m, ∃ t : ℝ, K.toFun (c k) t = !₂[(m : ℝ) - k, 0, 0]) {R : Type*} [CommRing R]
    (s : Rˣ) (n : Fin p → ℕ) :
    eval₂ (Int.castRingHom R) s⁻¹ (J n) =
      eval₂ (Int.castRingHom R) s (quantumTraceB β fun k => n (c k)) := by
  rw [← (isColoredJonesFunction_iff_forall_invert_eq hK hb hi hc hp).1 hJ n, eval₂_invert]

/-- **Absolute values do not depend on the sign of the crossings.**  At a complex number `z` of
absolute value `1` the coloured Jones function of `L` has the same absolute value as the quantum
trace at `q ^ (1 / 4) = z` of every braid `β` whose closure is `L`, with negative crossings for the
generators and the blackboard framing. -/
theorem IsColoredJonesFunction.norm_eval₂_eq (hJ : IsColoredJonesFunction L J)
    (hK : Braid.IsClosedBraid (β.map fun x => (x.1, !x.2)) K.toLink) (hb : K.IsBlackboard)
    (hi : K.IsotopicB L) (hc : ∀ k k', c k = c k' ↔ (Braid.strandPerm β).SameCycle k k')
    (hp : ∀ k : Fin m, ∃ t : ℝ, K.toFun (c k) t = !₂[(m : ℝ) - k, 0, 0]) {z : ℂˣ}
    (hz : ‖(z : ℂ)‖ = 1) (n : Fin p → ℕ) :
    ‖eval₂ (Int.castRingHom ℂ) z (J n)‖ =
      ‖eval₂ (Int.castRingHom ℂ) z (quantumTraceB β fun k => n (c k))‖ := by
  have h : z⁻¹ = Units.map (starRingEnd ℂ : ℂ →* ℂ) z := by
    ext
    rw [Units.val_inv_eq_inv_val, Units.coe_map]
    exact Complex.inv_eq_conj hz
  rw [← hJ.eval₂_inv_eq hK hb hi hc hp z n, h, norm_eval₂_conj]

/-- **The sum in the formula for the Turaev–Viro invariants of link complements.**  At
`A = exp (πi/r)` the sum of `|J_i(A)| ^ 2` over the colours `i ∈ {1, …, N}ᵖ`, which
`TuraevViro.invariant_linkComplement_eq_sum_sq_coloredJones` takes of the coloured Jones function
`J` of `L`, is the same sum for the quantum trace at `q ^ (1 / 4) = A` of every braid `β` whose
closure is `L`, with negative crossings for the generators and the blackboard framing. -/
theorem IsColoredJonesFunction.sum_sq_norm_eval₂_eq_quantumTrace (hJ : IsColoredJonesFunction L J)
    (hK : Braid.IsClosedBraid (β.map fun x => (x.1, !x.2)) K.toLink) (hb : K.IsBlackboard)
    (hi : K.IsotopicB L) (hc : ∀ k k', c k = c k' ↔ (Braid.strandPerm β).SameCycle k k')
    (hp : ∀ k : Fin m, ∃ t : ℝ, K.toFun (c k) t = !₂[(m : ℝ) - k, 0, 0]) (r N : ℕ) :
    ∑ i ∈ Fintype.piFinset fun _ : Fin p => Finset.Icc 1 N,
        ‖eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) (J i)‖ ^ 2 =
      ∑ i ∈ Fintype.piFinset fun _ : Fin p => Finset.Icc 1 N,
        ‖eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _))
          (quantumTraceB β fun k => i (c k))‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hJ.norm_eval₂_eq hK hb hi hc hp _ i]
  rw [Units.val_mk0, show (π * Complex.I / r : ℂ) = (π / r : ℝ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

end ColoredJones
