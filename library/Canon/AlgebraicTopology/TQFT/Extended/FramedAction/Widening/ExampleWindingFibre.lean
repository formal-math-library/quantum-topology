import Canon.AlgebraicTopology.TQFT.Extended.FramedAction.CoherentAction
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

namespace WindingFibreExample

/-- The integers are homeomorphic to the fibre `exp⁻¹(1) = 2πℤ` of the universal cover of the
circle, by `n ↦ 2πn`: both spaces are discrete, the second because `exp` is a covering map. -/
noncomputable def intFibreHomeomorph : ℤ ≃ₜ {t : ℝ // Circle.exp t = 1} :=
  haveI : DiscreteTopology {t : ℝ // Circle.exp t = 1} := (Circle.isCoveringMap_exp 1).1
  { toFun := fun n => ⟨n * (2 * Real.pi), Circle.exp_eq_one.2 ⟨n, rfl⟩⟩
    invFun := fun t => (Circle.exp_eq_one.1 t.2).choose
    left_inv := fun n => by
      have h := (Circle.exp_eq_one.1 (Circle.exp_eq_one.2 ⟨n, rfl⟩)).choose_spec
      have h' : ((n : ℝ)) = (Circle.exp_eq_one.1 (Circle.exp_eq_one.2 ⟨n, rfl⟩)).choose :=
        mul_right_cancel₀ Real.two_pi_pos.ne' h
      exact (Int.cast_injective h').symm
    right_inv := fun t => Subtype.ext (Circle.exp_eq_one.1 t.2).choose_spec.symm
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

/-- The coherent action of the loop space `ΩS¹` (based at `1`) on the integers: the fibration is
the universal cover `exp : ℝ → S¹`, whose homotopy lifting property is that of a covering map,
and the fibre `2πℤ` over `1` is identified with `ℤ` by `n ↦ 2πn`. A loop acts on `ℤ` by adding
its winding number. -/
noncomputable def windingAction : CoherentLoopAction.{0, 0, 0} Circle 1 ℤ where
  Total := ℝ
  proj := Circle.exp
  lift _ _ f F hF := ⟨Circle.isCoveringMap_exp.liftHomotopy F f hF,
    fun q => congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts F f hF) q,
    Circle.isCoveringMap_exp.liftHomotopy_zero F f hF⟩
  fibreEquiv := intFibreHomeomorph.toHomotopyEquiv

/-- The identification of the fibre sends the integer `n` to the real number `2πn`; in
particular `0` and `1` go to the two distinct points `0` and `2π` of the fibre, so the fibre is
not a single point. -/
theorem windingAction_fibreEquiv (n : ℤ) :
    @Eq ℝ (windingAction.fibreEquiv.toFun n).1 (n * (2 * Real.pi)) ∧
      windingAction.fibreEquiv.toFun 0 ≠ windingAction.fibreEquiv.toFun 1 := by
  refine ⟨rfl, fun h => ?_⟩
  have h' : ((0 : ℤ) : ℝ) * (2 * Real.pi) = ((1 : ℤ) : ℝ) * (2 * Real.pi) :=
    congrArg Subtype.val h
  simp only [Int.cast_zero, zero_mul, Int.cast_one, one_mul] at h'
  exact Real.two_pi_pos.ne h'

/-- The winding action has no homotopy fixed points: the exponential `ℝ → S¹` has no continuous
section (a section `s` would make `s(e^{it}) - t` a continuous function with values in `2πℤ`
that drops by `2π` over `[0, 2π]`). The trivial action of `ΩS¹` on `ℤ`, the product
`S¹ × ℤ → S¹`, has the constant sections; so this action is not the trivial one. -/
theorem isEmpty_homotopyFixedPoints_windingAction :
    IsEmpty windingAction.HomotopyFixedPoints := by
  refine ⟨fun p => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : C(Circle, ℝ), ∀ z, Circle.exp (s z) = z := ⟨p.1, p.2⟩
  have hs' : ∀ t : ℝ, ∃ m : ℤ, s (Circle.exp t) - t = m * (2 * Real.pi) := fun t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hs (Circle.exp t))
    exact ⟨m, by rw [hm]; ring⟩
  have hgc : Continuous fun t : ℝ => s (Circle.exp t) - t := by fun_prop
  have h2π : s (Circle.exp (2 * Real.pi)) - 2 * Real.pi = s (Circle.exp 0) - 0 - 2 * Real.pi := by
    rw [show Circle.exp (2 * Real.pi) = Circle.exp 0 by simp]
    ring
  have hmem : s (Circle.exp 0) - 0 - Real.pi ∈ Set.Icc
      (s (Circle.exp (2 * Real.pi)) - 2 * Real.pi) (s (Circle.exp 0) - 0) := by
    rw [h2π]
    constructor <;> linarith [Real.pi_pos]
  obtain ⟨t, -, ht⟩ :=
    intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hgc.continuousOn hmem
  obtain ⟨m, hm⟩ := hs' t
  obtain ⟨m₀, hm₀⟩ := hs' 0
  have ht' : s (Circle.exp t) - t = s (Circle.exp 0) - 0 - Real.pi := ht
  have key : ((2 * (m₀ - m) - 1 : ℤ) : ℝ) * Real.pi = 0 := by
    push_cast
    linear_combination hm - hm₀ - ht'
  have h0 : ((2 * (m₀ - m) - 1 : ℤ) : ℝ) = 0 :=
    (mul_eq_zero.1 key).resolve_right Real.pi_ne_zero
  have h1 : (2 * (m₀ - m) - 1 : ℤ) = 0 := by exact_mod_cast h0
  omega

end WindingFibreExample
