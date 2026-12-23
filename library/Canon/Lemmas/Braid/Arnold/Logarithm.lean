import Canon.Braid.Arnold
import Canon.Lemmas.SingularCohomology.EvalLoop

/-!
# Arnold's classes and logarithms

The value of Arnold's class `ω_ij` on a loop of configurations is the number of turns of the point
`z_i` around the point `z_j`: along the loop `log (z_i - z_j)` changes by `2πi` times this value.

## Main results

* `AlgebraicTopology.evalLoop_circle_eq_fundamentalGroupEquiv`: the generator of `H¹(S¹; ℤ)`
  counts turns.
* `Braid.two_pi_I_mul_evalLoop_arnoldClass_eq_sub`
-/

open AlgebraicTopology Complex

/-- The generator of `H¹(S¹; ℤ)` takes on a loop the integer that belongs to the loop in the
fundamental group of the circle. -/
theorem AlgebraicTopology.evalLoop_circle_eq_fundamentalGroupEquiv {x : Circle} (δ : Path x x) :
    singularCohomologyB.evalLoop ℤ ℤ δ ((singularCohomologyOneCircle ℤ ℤ).symm 1) =
      (Circle.fundamentalGroupEquiv x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))).toAdd := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let q := PathConnectedSpace.somePath x (Circle.exp 0)
  rw [singularCohomologyB.evalLoop_eq_equivHom (Circle.exp 0) _ δ q,
    ← Circle.fundamentalGroupEquiv_mulEquivOfPath q]
  obtain ⟨n, hn⟩ := (Circle.fundamentalGroupEquiv (Circle.exp 0)).symm.surjective
    (FundamentalGroup.fundamentalGroupMulEquivOfPath q
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)))
  have h1 : n = Multiplicative.ofAdd 1 ^ n.toAdd := by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  rw [← hn, MulEquiv.apply_symm_apply]
  conv_lhs => rw [h1, map_zpow, ofMul_zpow, map_zsmul, ← singularCohomologyOneCircle_apply,
    LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

namespace Braid

/-- **Arnold's class counts turns.**  Along a loop of configurations a continuous branch of
`log (z_i - z_j)` changes by `2πi` times the value of the class `ω_ij`. -/
theorem two_pi_I_mul_evalLoop_arnoldClass_eq_sub {n : ℕ} {i j : Fin n} (h : i ≠ j)
    {z : TopCat.configurationSpace (Fin n) ℂ} (p : Path z z) (L : C(unitInterval, ℂ))
    (hL : ∀ t, exp (L t) = (p t).1 i - (p t).1 j) :
    2 * Real.pi * I * (singularCohomologyB.evalLoop ℤ ℤ p (arnoldClass i j) : ℂ) = L 1 - L 0 := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 ((hL 1).trans (by rw [p.target, ← p.source, hL 0]))
  rw [arnoldClass, dif_neg h, puncturedPlaneClass_eq, singularCohomologyB.evalLoop_map,
    singularCohomologyB.evalLoop_map, evalLoop_circle_eq_fundamentalGroupEquiv,
    (Circle.fundamentalGroupEquiv_apply_eq_iff _ ⟨fun t => (L t).im, by fun_prop⟩ (fun t => ?_)
      k).2 ?_, toAdd_ofAdd, hk]
  · ring
  · simp [hk, mul_comm]
  · refine Subtype.ext ?_
    show (Circle.exp (L t).im : ℂ) = ((p t).1 i - (p t).1 j) / ‖(p t).1 i - (p t).1 j‖
    rw [← hL, norm_exp, Circle.coe_exp, ofReal_exp, ← exp_sub]
    congr 1
    exact eq_sub_of_add_eq' (re_add_im _)

end Braid
