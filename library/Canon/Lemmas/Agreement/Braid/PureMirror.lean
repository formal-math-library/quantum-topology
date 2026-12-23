import Canon.Braid.PlaneConfiguration
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.ConfigurationSpace.PureFundamentalGroup

/-!
# A pure braid and its mirror image

The full twist of two strands is not homotopic to its complex conjugate, which is the full twist
in the other direction.

## Main results

* `RefAgreement.Braid.exists_conj_loop_not_homotopic`: a loop of ordered pairs of points whose
  complex conjugate has another class.
-/

open Function MulOpposite unitInterval

namespace RefAgreement.Braid

/-- Some loop of two ordered points of the plane is not homotopic to its complex conjugate. -/
theorem exists_conj_loop_not_homotopic :
    ∃ a a' : Path (_root_.Braid.orderedBase 2) (_root_.Braid.orderedBase 2),
      (∀ t k, (a' t).1 k = starRingEnd ℂ ((a t).1 k)) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a) ≠
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a') := by
  let j : Fin (2 - 1) := 0
  let a : Path (_root_.Braid.orderedBase 2) (_root_.Braid.orderedBase 2) :=
    { toFun := fun t => ⟨_root_.Braid.halfTwistPoints j (2 * (t : ℝ)),
        _root_.Braid.halfTwistPoints_injective j _⟩
      continuous_toFun := UnorderedConfigurationSpace.continuous_tuple fun k => by
        show Continuous fun t : I => _root_.Braid.halfTwistPoints j (2 * (t : ℝ)) k
        unfold _root_.Braid.halfTwistPoints; split_ifs <;> fun_prop
      source' := Subtype.ext (funext fun k => by
        fin_cases k <;>
          norm_num [j, _root_.Braid.halfTwistPoints, _root_.Braid.orderedBase, _root_.Braid.slot])
      target' := Subtype.ext (funext fun k => by
        have e : (Real.pi : ℂ) * (2 * (1 : ℝ) : ℝ) * Complex.I =
            2 * Real.pi * Complex.I := by push_cast; ring
        simp only [Set.Icc.coe_one, _root_.Braid.halfTwistPoints, e, Complex.exp_two_pi_mul_I]
        fin_cases k <;> norm_num [j, _root_.Braid.orderedBase, _root_.Braid.slot]) }
  refine ⟨a, a.symm, fun t k => ?_, fun h => ?_⟩
  · show _root_.Braid.halfTwistPoints j (2 * ((σ t : I) : ℝ)) k =
      starRingEnd ℂ (_root_.Braid.halfTwistPoints j (2 * (t : ℝ)) k)
    have he : starRingEnd ℂ (Complex.exp (Real.pi * (2 * (t : ℝ) : ℝ) * Complex.I)) =
        Complex.exp (Real.pi * (2 * ((σ t : I) : ℝ) : ℝ) * Complex.I) := by
      rw [← Complex.exp_conj, coe_symm_eq, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-1, ?_⟩
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    unfold _root_.Braid.halfTwistPoints
    split_ifs <;>
      simp only [← he, _root_.Braid.slot, map_ofNat, map_natCast, map_add, map_sub, map_mul,
        map_div₀, map_one]
  set g : FundamentalGroup (UnorderedConfigurationSpace (Fin 2) ℂ) (_root_.Braid.planeBase 2) :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (_root_.Braid.halfTwistLoop j)) with hg
  have hmap : FundamentalGroup.map (_root_.Braid.forgetOrder 2) (_root_.Braid.orderedBase 2)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)) = g * g := by
    refine congrArg FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.mk_map _ _).symm.trans (congrArg Path.Homotopic.Quotient.mk ?_ :
        _ = Path.Homotopic.Quotient.mk
          ((_root_.Braid.halfTwistLoop j).trans (_root_.Braid.halfTwistLoop j))))
    refine Path.ext (funext fun t => ?_)
    refine Eq.trans ?_ (Path.trans_apply _ _ t).symm
    split_ifs with ht
    · rfl
    · refine UnorderedConfigurationSpace.mk_eq_mk_iff.2 ⟨Equiv.swap 0 1, funext fun k => ?_⟩
      show _root_.Braid.halfTwistPoints j (2 * (t : ℝ) - 1) k =
        _root_.Braid.halfTwistPoints j (2 * (t : ℝ)) (Equiv.swap 0 1 k)
      have he : Complex.exp (Real.pi * (2 * (t : ℝ) - 1 : ℝ) * Complex.I) =
          -Complex.exp (Real.pi * (2 * (t : ℝ) : ℝ) * Complex.I) := by
        have e : (Real.pi : ℂ) * (2 * (t : ℝ) - 1 : ℝ) * Complex.I =
            Real.pi * (2 * (t : ℝ) : ℝ) * Complex.I - Real.pi * Complex.I := by push_cast; ring
        rw [e, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
      unfold _root_.Braid.halfTwistPoints
      rw [he]
      fin_cases k
      all_goals simp [j, _root_.Braid.slot]
      all_goals ring
  have h4 : g * g = (g * g)⁻¹ := by
    have h' : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a) =
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a))⁻¹ := h
    have e := (congrArg (FundamentalGroup.map (_root_.Braid.forgetOrder 2)
      (_root_.Braid.orderedBase 2)) h').trans (map_inv _ _)
    rw [hmap] at e
    exact e
  obtain ⟨φ, ψ, hφ, -, -, hσ⟩ := ConfigurationSpace.exists_pure_hom_bijective_natTuple 2
  have hj := hσ j (_root_.Braid.halfTwistLoop j) fun t =>
    ⟨⟨_root_.Braid.halfTwistPoints j t, _root_.Braid.halfTwistPoints_injective j t⟩, rfl,
      fun k => by
        show _root_.Braid.halfTwistPoints j t k = ConfigurationSpace.halfTurnPoint j k t
        rw [_root_.Braid.halfTwistPoints, ConfigurationSpace.halfTurnPoint, _root_.Braid.slot,
          _root_.Braid.slot]
        split_ifs <;> ring⟩
  change φ (_root_.Braid.BraidGroup.σ j) = op g at hj
  have h1 : g * g * (g * g) = 1 := by
    nth_rewrite 1 [h4]
    rw [inv_mul_cancel]
  have h2 : (_root_.Braid.BraidGroup.σ j : _root_.Braid.BraidGroup 2) ^ (4 : ℤ) =
      _root_.Braid.BraidGroup.σ j ^ (0 : ℤ) := by
    refine hφ.1 ?_
    rw [zpow_zero, map_one, map_zpow, hj]
    refine (zpow_natCast (op g) 4).trans ?_
    rw [← op_pow, ← op_one]
    exact congrArg op (show g ^ 4 = 1 by rw [pow_succ, pow_three, ← h1]; group)
  exact absurd (_root_.Braid.BraidGroup.σ_zpow_injective j h2) (by norm_num)

end RefAgreement.Braid
