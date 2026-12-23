/-
The printed factor in the value of a lens space looks like a misprint: as we read it, it fails in Lean for the Dedekind sum.
-/
import Canon.Aarhus.Proofs.RationalSurgery.Final
import Canon.Lemmas.Links2.PlumbingLMO.Pairing

/-!
# The factor of a lens space

The value of the Århus integral on the lens space `L(p, q)` has the factor `exp (-s(q, p) θ / 4)`
with the Dedekind sum `s`.  With `exp (-s(q, p) θ / 48)` in its place the formula fails for
`L(3, 1)`, where `s(1, 3) = 1 / 18`.

* `Checks.PrintedLensFactor.not_forall_isValue_eq`
-/

open Aarhus Jacobi
open scoped Manifold

noncomputable section

namespace Checks.PrintedLensFactor

/-- The pairing of a lens space is a unit. -/
theorem isUnit_lensPairing (p : ℕ) : IsUnit (lensPairing p) :=
  isUnit_of_mul_isUnit_left <| (lensPairing_mul_wheelsPairing_one p).symm ▸ isUnit_wheelsPairing _

/-- The exponentials of different multiples of `θ` are different. -/
theorem thetaExp_injective : Function.Injective thetaExp := fun a b h => by
  refine sub_eq_zero.1 (Published2.PlumbingLMO.eq_zero_of_thetaExp ?_)
  rw [sub_eq_add_neg, thetaExp_add, h, ← thetaExp_add, add_neg_cancel, thetaExp_zero,
    GradedCompletion.component_one, if_neg one_ne_zero]

theorem dedekindSum_one_three : dedekindSum 1 3 = 1 / 18 := by
  norm_num [dedekindSum, Int.sawtooth, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

/-- **Our reading of the factor `exp (-s(q, p) θ / 48)` with `s` as the Dedekind sum fails in Lean**: the value of the
Århus integral on the result of surgery on the unknot with coefficient `p / q` is not always
`⟨Ω, Ω⁻¹ Ω_{x/p}⟩` times this factor. -/
theorem not_forall_isValue_eq :
    ¬ ∀ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K.toSphere)
      (M : BordismB.ClosedOrientedManifold 3) (p : ℕ) (q : ℤ) (z : Space.Completed ℂ),
      K.IsUnknot → 1 ≤ p → IsCoprime (p : ℤ) q → T.IsZeroFramed →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
          (fun _ => q) M.orientation →
        IsValue M z → z = lensPairing p * thetaExp (-(dedekindSum q p : ℂ) / 48) := fun h => by
  obtain ⟨hex, -, -, -, hlens, -⟩ := integral_rationalSurgery_proved
  have hU : Knot.unknot.IsUnknot := Knot.Link.IsotopicB.refl _
  have hc : IsCoprime ((3 : ℕ) : ℤ) 1 := isCoprime_one_right
  obtain ⟨T, M, hT, hM, -, z, hz⟩ := hex Knot.unknot 3 1 (by norm_num) hc
  have h3 := thetaExp_injective <| (isUnit_lensPairing 3).mul_left_cancel <|
    (h _ T M 3 1 z hU (by norm_num) hc hT hM hz).symm.trans
      (hlens _ T M 3 1 z hU (by norm_num) hc hT hM hz)
  rw [dedekindSum_one_three] at h3
  norm_num at h3

end Checks.PrintedLensFactor

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
