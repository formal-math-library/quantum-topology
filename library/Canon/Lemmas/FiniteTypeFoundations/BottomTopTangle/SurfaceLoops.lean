/-
The windings of the based loops of the standard surface.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Presents
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Windings
import Canon.Lemmas.FiniteTypeFoundations.Topology.LoopWinding

/-!
# The based loops of `F_g` against the dual functionals

The loop `αᵢ` winds once around the core of handle `i` and along no handle; the loop `βᵢ` winds
around no core and once backwards along handle `i`, as the meridian and parallel classes do.

## Main results

* `FiniteTypeFoundations.Windings.core_alphaLoop`, `along_alphaLoop`, `core_betaLoop`,
  `along_betaLoop`.
-/

open Set Topology
open scoped unitInterval Real

noncomputable section

namespace FiniteTypeFoundations.Windings

open HandleTwist

variable {g : ℕ}

/-- The winding of the class of a loop is read off from a lift of the loop to the line. -/
theorem winding_loopClassInt (f : C(standardSurface g, Circle)) {x : standardSurface g}
    (γ : Path x x) (L : C(I, ℝ)) (hL : ∀ t, Circle.exp (L t) = f (γ t)) (k : ℤ)
    (hk : L 1 = L 0 + k * (2 * π)) : winding f (loopClassInt γ) = k := by
  show (Hurewicz.circleHomologyOneEquiv _) (firstHomologyMap f (Hurewicz.loopClass _ _
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))) = k
  rw [firstHomologyMap]
  erw [Hurewicz.loopClass_map, Hurewicz.circleHomologyOneEquiv_loopClass]
  exact congrArg Multiplicative.toAdd
    ((Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map f.continuous) L hL k).2 hk)

/-- The angle along a handle is `1` on the square. -/
theorem alongMap_of_flat (i : Fin g) {x : standardSurface g} (h : (x : Space) 2 = 0) :
    alongMap i x = 1 := by
  show (if _ then _ else _) = _
  split_ifs with hd
  · have hpos := radius_pos (i := i) hd
    have hr : radius i (x : Space) = |handleCoord g i x| := by
      rw [radius, h, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    rw [hr] at hpos
    rw [angle, hr]
    rcases le_total 0 (handleCoord g i x) with h0 | h0
    · rw [abs_of_nonneg h0] at hpos ⊢
      rw [div_self hpos.ne', show π * (1 + 1) = 2 * π by ring, Circle.exp_two_pi]
    · rw [abs_of_nonpos h0] at hpos ⊢
      rw [div_neg, div_self (by linarith), add_neg_cancel, mul_zero, Circle.exp_zero]
  · rfl

theorem handleCoord_handleTubePoint (k : Fin g) (t θ : ℝ) :
    handleCoord g k (handleTubePoint k t θ) = (1 / 4 + Real.sin θ / 12) * Real.cos (π * t) := by
  rw [handleTubePoint, handleCoord_handlePoint, sub_self, add_zero]

theorem radius_handleTubePoint (k : Fin g) (t θ : ℝ) :
    radius k (handleTubePoint k t θ) = 1 / 4 + Real.sin θ / 12 := by
  have := Real.neg_one_le_sin θ
  rw [radius, handleCoord_handleTubePoint]
  show √(_ + ((1 / 4 + Real.sin θ / 12) * Real.sin (π * t)) ^ 2) = _
  rw [show ((1 / 4 + Real.sin θ / 12) * Real.cos (π * t)) ^ 2 +
      ((1 / 4 + Real.sin θ / 12) * Real.sin (π * t)) ^ 2 = (1 / 4 + Real.sin θ / 12) ^ 2 by
    linear_combination (1 / 4 + Real.sin θ / 12) ^ 2 * Real.sin_sq_add_cos_sq (π * t),
    Real.sqrt_sq (by linarith)]

theorem abs_handleCoord_handleTubePoint_le (k : Fin g) (t θ : ℝ) :
    |handleCoord g k (handleTubePoint k t θ)| ≤ 1 / 3 := by
  have hs := abs_le.1 (Real.abs_sin_le_one θ)
  rw [handleCoord_handleTubePoint, abs_mul, abs_of_nonneg (by linarith)]
  nlinarith [Real.abs_cos_le_one (π * t), abs_nonneg (Real.cos (π * t))]

/-- The angle around the core `k` winds once along `αᵢ` for `k = i` and else not. -/
theorem core_alphaLoop (k i : Fin g) :
    winding (angleMap k) (loopClassInt (alphaLoop i)) = if k = i then 1 else 0 := by
  rw [alphaLoop, loopClassInt_conj]
  split_ifs with h
  · subst h
    refine winding_loopClassInt _ _ ⟨fun t => 2 * π * (t : ℝ) - π / 2, by fun_prop⟩
      (fun t => ?_) 1 (by simp; ring)
    have hp : position k (handleTubePoint k ((1 : I) : ℝ) (2 * π * (t : ℝ))) =
        ((1 / 12 : ℝ) : ℂ) * Complex.exp (((2 * π * (t : ℝ) - π / 2 : ℝ) : ℂ) * Complex.I) := by
      apply Complex.ext
      · show radius k _ - 1 / 4 = _
        rw [radius_handleTubePoint, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
          Real.cos_sub_pi_div_two]
        ring
      · show -(Real.cos (2 * π * (t : ℝ)) / 12) = _
        rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_sub_pi_div_two]
        ring
    apply Subtype.ext
    show (Circle.exp (2 * π * (t : ℝ) - π / 2) : ℂ) =
      position k (handleTubePoint k ((1 : I) : ℝ) (2 * π * (t : ℝ))) /
        ‖position k (handleTubePoint k ((1 : I) : ℝ) (2 * π * (t : ℝ)))‖
    rw [Circle.coe_exp, hp, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one]
    norm_num
  · have hpos : Continuous fun t : I => position k (footCircle i t : Space) := by
      refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_)
      · exact ((((continuous_handleCoord k).comp (continuous_subtype_val.comp (footCircle i).continuous)).pow 2).add
          (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp (continuous_subtype_val.comp (footCircle i).continuous)).pow 2)).sqrt.sub
            continuous_const
      · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp (continuous_subtype_val.comp (footCircle i).continuous)
    have hre : ∀ t, 0 < (position k (footCircle i t : Space)).re := fun t => by
      show 0 < radius k (handleTubePoint i ((1 : I) : ℝ) (2 * π * (t : ℝ))) - 1 / 4
      linarith [quarter_lt_radius h (abs_handleCoord_handleTubePoint_le i ((1 : I) : ℝ)
        (2 * π * (t : ℝ)))]
    refine winding_loopClassInt _ _ ⟨fun t => (position k (footCircle i t : Space)).arg, ?_⟩
      (fun t => ?_) 0 ?_
    · exact continuous_iff_continuousAt.2 fun t => ContinuousAt.comp
        (f := fun t : I => position k (footCircle i t : Space))
        (Complex.continuousAt_arg (Or.inl (hre t))) hpos.continuousAt
    · apply Subtype.ext
      show (Circle.exp (position k (footCircle i t : Space)).arg : ℂ) = _
      rw [Circle.coe_exp, angleMap_apply, eq_div_iff (by
        simp [position_ne_zero k (footCircle i t)]), mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I _
    · simp

/-- `αᵢ` does not wind along any handle. -/
theorem along_alphaLoop (k i : Fin g) : winding (alongMap k) (loopClassInt (alphaLoop i)) = 0 := by
  rw [alphaLoop, loopClassInt_conj]
  refine winding_loopClassInt _ _ (ContinuousMap.const I 0) (fun t => ?_) 0 (by simp)
  rw [ContinuousMap.const_apply, Circle.exp_zero, alongMap_of_flat]
  show (1 / 4 + Real.sin (2 * π * (t : ℝ)) / 12) * Real.sin (π * ((1 : I) : ℝ)) = 0
  simp

/-- The loop `βᵢ` stays in front of every core. -/
theorem betaLoop_apply_one_neg (i : Fin g) (s : I) : (betaLoop i s : Space) 1 < 0 := by
  have ha : ∀ right t, (footApproach i right t : Space) 1 < 0 := fun right t => by
    show -1 + (t : ℝ) * (11 / 12) < 0
    linarith [t.2.2]
  have hh : ∀ t, (handleParallel i t : Space) 1 < 0 := fun t => by
    show -(Real.cos 0 / 12) < 0
    rw [Real.cos_zero]
    norm_num
  simp only [betaLoop, Path.trans_apply, Path.symm_apply]
  split_ifs
  · exact ha true _
  · exact hh _
  · exact ha false _

/-- `βᵢ` winds around no core. -/
theorem core_betaLoop (k i : Fin g) : winding (angleMap k) (loopClassInt (betaLoop i)) = 0 := by
  have hpos : Continuous fun t : I => position k (betaLoop i t : Space) := by
    refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_)
    · exact ((((continuous_handleCoord k).comp (continuous_subtype_val.comp (betaLoop i).continuous)).pow 2).add
        (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp (continuous_subtype_val.comp (betaLoop i).continuous)).pow 2)).sqrt.sub
          continuous_const
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp (continuous_subtype_val.comp (betaLoop i).continuous)
  refine winding_loopClassInt _ _ ⟨fun t => (position k (betaLoop i t : Space)).arg, ?_⟩
    (fun t => ?_) 0 ?_
  · exact continuous_iff_continuousAt.2 fun t => ContinuousAt.comp
      (f := fun t : I => position k (betaLoop i t : Space))
      (Complex.continuousAt_arg (Or.inr (show (position k (betaLoop i t : Space)).im ≠ 0 from
        (betaLoop_apply_one_neg i t).ne))) hpos.continuousAt
  · apply Subtype.ext
    show (Circle.exp (position k (betaLoop i t : Space)).arg : ℂ) = _
    rw [Circle.coe_exp, angleMap_apply, eq_div_iff (by
      simp [position_ne_zero k (betaLoop i t)]), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I _
  · simp

/-- `βᵢ` winds once backwards along handle `i`, and along no other. -/
theorem along_betaLoop (k i : Fin g) :
    winding (alongMap k) (loopClassInt (betaLoop i)) = if k = i then -1 else 0 := by
  let c : ℝ := if k = i then 1 else 0
  let P : Path (c * (2 * π)) (0 : ℝ) :=
    { toFun := fun t => c * (π * (1 + Real.cos (π * (t : ℝ))))
      continuous_toFun := by fun_prop
      source' := by simp only [Set.Icc.coe_zero, mul_zero, Real.cos_zero]; ring
      target' := by simp }
  have hflat : ∀ (m : ℤ) (x : standardSurface g), (x : Space) 2 = 0 →
      Circle.exp ((m : ℝ) * (2 * π)) = alongMap k x := fun m x h => by
    rw [Circle.exp_int_mul_two_pi, alongMap_of_flat k h]
  refine winding_loopClassInt _ _ (((Path.refl _).trans P).trans (Path.refl 0)).toContinuousMap
    (fun s => ?_) _ (by simp [c]; split_ifs <;> simp)
  simp only [betaLoop, Path.coe_toContinuousMap, Path.trans_apply, Path.symm_apply,
    Function.comp_apply]
  split_ifs
  · show Circle.exp (c * (2 * π)) = _
    rw [show c = (((if k = i then 1 else 0) : ℤ) : ℝ) by simp [c]]
    exact hflat _ _ rfl
  · show Circle.exp (c * (π * (1 + Real.cos (π * _)))) = alongMap k _
    rcases eq_or_ne k i with rfl | h
    · simp only [c, ↓reduceIte, one_mul]
      refine Eq.trans ?_ (if_pos ?_).symm
      · show _ = Circle.exp (angle k (handleTubePoint k _ 0))
        rw [angle, radius_handleTubePoint, handleCoord_handleTubePoint, Real.sin_zero]
        norm_num
      · show coreDistSq g k (handleTubePoint k _ 0) = _
        rw [coreDistSq_eq, radius_handleTubePoint]
        show _ + (-(Real.cos 0 / 12)) ^ 2 = _
        rw [Real.sin_zero, Real.cos_zero]
        norm_num
    · simp only [c, if_neg h, zero_mul, Circle.exp_zero]
      exact (alongMap_of_ne h (abs_handleCoord_handleTubePoint_le i _ 0)).symm
  · show Circle.exp (0 : ℝ) = _
    simpa using hflat 0 _ rfl

end FiniteTypeFoundations.Windings

end
