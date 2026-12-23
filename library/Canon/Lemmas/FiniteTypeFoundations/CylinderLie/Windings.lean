/-
Maps from the standard surface to the circle that are dual to the meridians and the parallels.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.TwistWinding

/-!
# Windings dual to the meridians and parallels

The angle around the core of handle `i` winds once along the meridian of that handle and not
along the other meridians or any parallel.  The angle along that handle, made constant outside
its tube, winds once backwards along its parallel and not along the others.  So the classes of
the meridians and parallels have a dual system of functionals.

## Main results

* `FiniteTypeFoundations.Windings.core_meridianClass`, `core_parallelClass`,
  `along_meridianClass`, `along_parallelClass`: the values of the functionals on the classes.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations.Windings

open HandleTwist

variable {g : ℕ}

/-- The winding along a map to the circle, as a functional on first homology. -/
def winding (f : C(standardSurface g, Circle)) :
    firstHomology (standardSurface g) →ₗ[ℤ] ℤ :=
  (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))).toLinearMap ∘ₗ
    firstHomologyMap f

/-- The winding along a loop can be read off from a lift of the loop to the line. -/
theorem winding_loopHomology (f : C(standardSurface g, Circle)) {γ : ℝ → Space}
    {hc : Continuous γ} {hmem : ∀ t, γ t ∈ standardSurface g} {hp : γ (2 * Real.pi) = γ 0}
    (L : ℝ → ℝ) (hL : Continuous L)
    (hLf : ∀ s ∈ Icc 0 (2 * Real.pi), Circle.exp (L s) = f ⟨γ s, hmem s⟩) (k : ℤ)
    (hk : L (2 * Real.pi) = L 0 + k * (2 * Real.pi)) :
    winding f (loopHomology γ hc hmem hp) = k := by
  let p : Path (⟨γ 0, hmem 0⟩ : standardSurface g) ⟨γ 0, hmem 0⟩ :=
    { toFun := fun t => ⟨γ (2 * Real.pi * (t : ℝ)), hmem _⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simpa using hp }
  show (Hurewicz.circleHomologyOneEquiv _) ((firstHomologyMap f) (Hurewicz.loopClass _ _
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))))) = k
  rw [firstHomologyMap]
  erw [Hurewicz.loopClass_map, Hurewicz.circleHomologyOneEquiv_loopClass]
  let Γ : C(I, ℝ) := ⟨fun t => L (2 * Real.pi * (t : ℝ)), hL.comp (by fun_prop)⟩
  have h := (Circle.fundamentalGroupEquiv_apply_eq_iff (p.map f.continuous) Γ
    (fun t => hLf _ ⟨by have := t.2.1; positivity, by nlinarith [t.2.2, Real.pi_pos]⟩) k).2
    (by simpa [Γ] using hk)
  exact congrArg Multiplicative.toAdd h

theorem angleMap_apply (i : Fin g) (x : standardSurface g) :
    ((angleMap i x : Circle) : ℂ) = position i x / ‖position i x‖ :=
  rfl

/-- Where the position is to the right of the core, the angle has a continuous lift. -/
theorem winding_angleMap_eq_zero (i : Fin g) {γ : ℝ → Space} {hc : Continuous γ}
    {hmem : ∀ t, γ t ∈ standardSurface g} {hp : γ (2 * Real.pi) = γ 0}
    (h : ∀ t, 1 / 4 < radius i (γ t)) : winding (angleMap i) (loopHomology γ hc hmem hp) = 0 := by
  have hpos : Continuous fun t => position i (γ t) := by
    refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_)
    · refine (Real.continuous_sqrt.comp (Continuous.add ?_ ?_)).sub continuous_const
      · exact ((continuous_handleCoord i).comp hc).pow 2
      · exact ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp hc).pow 2
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp hc
  refine winding_loopHomology (angleMap i) (fun t => (position i (γ t)).arg) ?_
    (fun t _ => ?_) 0 (by simp [hp])
  · rw [continuous_iff_continuousAt]
    intro t
    exact ContinuousAt.comp (f := fun t => position i (γ t))
      (Complex.continuousAt_arg (Or.inl (by show 0 < radius i (γ t) - 1 / 4; linarith [h t])))
      hpos.continuousAt
  · apply Subtype.ext
    rw [Circle.coe_exp, angleMap_apply, eq_div_iff (by
      simp [position_ne_zero i ⟨γ t, hmem t⟩]), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I _

theorem abs_handleCoord_meridianPoint (i : Fin g) (θ : ℝ) :
    handleCoord g i (meridianPoint i θ) = 0 := by
  rw [meridianPoint, handleCoord_handlePoint, sub_self, add_zero]

theorem abs_handleCoord_parallelPoint (i : Fin g) (φ : ℝ) :
    |handleCoord g i (parallelPoint i φ)| ≤ 1 / 3 := by
  rw [parallelPoint, handleCoord_handlePoint, sub_self, add_zero, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith [Real.abs_cos_le_one φ]

theorem quarter_lt_radius {i j : Fin g} (hij : i ≠ j) {q : Space}
    (h : |handleCoord g j q| ≤ 1 / 3) : 1 / 4 < radius i q := by
  have h1 := one_le_abs_handleCoord_add hij q
  have h2 : |handleCoord g i q| ≤ radius i q :=
    Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  linarith

theorem radius_meridianPoint (i : Fin g) (θ : ℝ) :
    radius i (meridianPoint i θ) = 1 / 4 + Real.cos θ / 12 := by
  have := Real.neg_one_le_cos θ
  rw [radius, abs_handleCoord_meridianPoint]
  show √((0 : ℝ) ^ 2 + (1 / 4 + Real.cos θ / 12) ^ 2) = _
  rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith)]

/-- The angle around the core winds once along the meridian of that handle only. -/
theorem core_meridianClass (i j : Fin g) :
    winding (angleMap i) (meridianClass j) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    refine winding_loopHomology (angleMap i) (fun t => t) continuous_id (fun t _ => ?_) 1 (by simp)
    have hp : position i (meridianPoint i t) =
        ((1 / 12 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      apply Complex.ext
      · show radius i (meridianPoint i t) - 1 / 4 = _
        rw [radius_meridianPoint, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        ring
      · show Real.sin t / 12 = _
        rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        ring
    apply Subtype.ext
    rw [angleMap_apply, Circle.coe_exp, hp, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real, mul_one]
    norm_num
  · exact winding_angleMap_eq_zero i fun t =>
      quarter_lt_radius h (by rw [abs_handleCoord_meridianPoint]; norm_num)

/-- The angle around the core does not wind along the parallels. -/
theorem core_parallelClass (i j : Fin g) : winding (angleMap i) (parallelClass j) = 0 := by
  by_cases h : i = j
  · subst h
    refine winding_loopHomology (angleMap i) (parallelAngle i) (continuous_parallelAngle i)
      (fun t _ => exp_parallelAngle i t) 0 ?_
    simp [parallelAngle, parallelPoint]
  · exact winding_angleMap_eq_zero i fun t =>
      quarter_lt_radius h (abs_handleCoord_parallelPoint j t)

/-- The angle along handle `i` on its tube, and `1` elsewhere. -/
def alongMap (i : Fin g) : C(standardSurface g, Circle) := by
  refine ⟨fun x => if coreDistSq g i x = (1 / 12) ^ 2 then Circle.exp (angle i x) else 1, ?_⟩
  let A : Set (standardSurface g) := {x | coreDistSq g i x = (1 / 12) ^ 2}
  let B : Set (standardSurface g) :=
    {x | (x : Space) 2 = 0} ∪ ⋃ (j : Fin g) (_ : j ≠ i), {x | coreDistSq g j x = (1 / 12) ^ 2}
  have hz : Continuous fun x : standardSurface g => (x : Space) 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val
  have hd : ∀ j, Continuous fun x : standardSurface g => coreDistSq g j x :=
    fun j => (continuous_coreDistSq j).comp continuous_subtype_val
  have hA : IsClosed A := isClosed_eq (hd i) continuous_const
  have hB : IsClosed B := (isClosed_eq hz continuous_const).union
    (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
      isClosed_eq (hd j) continuous_const)
  have hcov : A ∪ B = univ := eq_univ_of_forall fun x => by
    rcases x.2.2.2.2 with ⟨h, -⟩ | ⟨j, hj⟩
    · exact Or.inr (Or.inl h)
    · by_cases hji : j = i
      · subst hji; exact Or.inl hj
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩))
  have hone : ∀ x ∈ B, (if coreDistSq g i x = (1 / 12) ^ 2 then Circle.exp (angle i x)
      else 1) = 1 := fun x hx => by
    split_ifs with h
    · rcases hx with hx | hx
      · have hr : radius i (x : Space) = |handleCoord g i x| := by
          rw [radius, show (x : Space) 2 = 0 from hx, zero_pow two_ne_zero, add_zero,
            Real.sqrt_sq_eq_abs]
        have hpos := radius_pos (i := i) h
        rw [angle, hr]
        rcases le_total 0 (handleCoord g i x) with h0 | h0
        · rw [abs_of_nonneg h0, div_self (by rw [hr, abs_of_nonneg h0] at hpos; exact hpos.ne'),
            show Real.pi * (1 + 1) = 2 * Real.pi by ring, Circle.exp_two_pi]
        · rw [abs_of_nonpos h0, div_neg, div_self (by
            rw [hr, abs_of_nonpos h0] at hpos; linarith), add_neg_cancel, mul_zero, Circle.exp_zero]
      · obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 hx
        exact absurd hj (lt_coreDistSq_of_ne hji
          (by linarith [abs_handleCoord_le_of_coreDistSq_le h.le] :
            |handleCoord g i x| < 1 / 2)).ne'
    · rfl
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr hone) hA hB
  refine ContinuousOn.congr (f := fun x : standardSurface g => Circle.exp (angle i x)) ?_
    fun x hx => if_pos hx
  refine Circle.exp.continuous.comp_continuousOn ?_
  refine continuousOn_const.mul (continuousOn_const.add (ContinuousOn.div ?_ ?_ ?_))
  · exact ((continuous_handleCoord i).comp continuous_subtype_val).continuousOn
  · exact ((((continuous_handleCoord i).comp continuous_subtype_val).pow 2).add
      (hz.pow 2)).sqrt.continuousOn
  · exact fun x hx => (radius_pos hx).ne'

theorem alongMap_of_ne {i j : Fin g} (hij : i ≠ j) {x : standardSurface g}
    (h : |handleCoord g j x| ≤ 1 / 3) : alongMap i x = 1 :=
  if_neg (lt_coreDistSq_of_ne (q := (x : Space)) hij (by linarith)).ne'

/-- The angle along handle `i` does not wind along the meridians. -/
theorem along_meridianClass (i j : Fin g) : winding (alongMap i) (meridianClass j) = 0 := by
  by_cases h : i = j
  · subst h
    refine winding_loopHomology (alongMap i) (fun _ => Real.pi) continuous_const
      (fun t _ => ?_) 0 (by simp)
    have hd : coreDistSq g i (meridianPoint i t) = (1 / 12) ^ 2 := by
      rw [coreDistSq_eq, radius_meridianPoint]
      show (1 / 4 + Real.cos t / 12 - 1 / 4) ^ 2 + (Real.sin t / 12) ^ 2 = _
      linear_combination (1 / 144 : ℝ) * Real.sin_sq_add_cos_sq t
    refine Eq.trans ?_ (if_pos hd).symm
    rw [angle, abs_handleCoord_meridianPoint, zero_div, add_zero, mul_one]
  · refine winding_loopHomology (alongMap i) (fun _ => 0) continuous_const (fun t _ => ?_) 0
      (by simp)
    rw [Circle.exp_zero, alongMap_of_ne h]
    show |handleCoord g j (meridianPoint j t)| ≤ _
    rw [abs_handleCoord_meridianPoint]
    norm_num

/-- The lift of the angle along handle `i` on its parallel. -/
def alongAngle (φ : ℝ) : ℝ :=
  if φ ≤ Real.pi then Real.pi * (1 + Real.cos φ) else 0

/-- The angle along handle `i` winds once backwards along its parallel, and only there. -/
theorem along_parallelClass (i j : Fin g) :
    winding (alongMap i) (parallelClass j) = if i = j then -1 else 0 := by
  split_ifs with h
  · subst h
    refine winding_loopHomology (alongMap i) alongAngle
      (Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
        fun t ht => by rw [ht, Real.cos_pi]; ring) (fun t ht => ?_) (-1) ?_
    · by_cases hs : t ≤ Real.pi
      · obtain ⟨-, hr, hy⟩ :=
          parallelAngle_upper i (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 hs)
        have hd : coreDistSq g i (parallelPoint i t) = (1 / 12) ^ 2 := by
          rw [coreDistSq_eq, hr, hy]; norm_num
        refine Eq.trans ?_ (if_pos hd).symm
        show Circle.exp (alongAngle t) = Circle.exp (angle i (parallelPoint i t)); rw [alongAngle, if_pos hs, angle, hr, parallelPoint, handleCoord_handlePoint, sub_self,
          add_zero]
        congr 1
        ring
      · rw [alongAngle, if_neg hs, Circle.exp_zero]
        by_cases hd : coreDistSq g i (parallelPoint i t) = (1 / 12) ^ 2
        · have hsin : Real.sin t ≤ 0 := by
            have := Real.sin_nonneg_of_nonneg_of_le_pi (x := t - Real.pi) (by linarith)
              (by linarith [ht.2])
            rw [Real.sin_sub_pi] at this
            linarith
          have hz : (parallelPoint i t) 2 = 0 := max_eq_left (by linarith)
          refine Eq.trans ?_ (if_pos hd).symm
          rw [angle, radius, hz, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
          rcases lt_trichotomy (handleCoord g i (parallelPoint i t)) 0 with h0 | h0 | h0
          · rw [abs_of_neg h0, div_neg, div_self h0.ne, add_neg_cancel, mul_zero, Circle.exp_zero]
          · exfalso
            rw [coreDistSq, h0, hz] at hd
            norm_num at hd
            nlinarith [sq_nonneg ((parallelPoint i t) 1)]
          · rw [abs_of_pos h0, div_self h0.ne', show Real.pi * (1 + 1) = 2 * Real.pi by ring,
              Circle.exp_two_pi]
        · exact (if_neg hd).symm
    · simp [alongAngle, Real.pi_pos.le]
      rw [if_neg (by linarith [Real.pi_pos])]
      ring
  · refine winding_loopHomology (alongMap i) (fun _ => 0) continuous_const (fun t _ => ?_) 0
      (by simp)
    rw [Circle.exp_zero, alongMap_of_ne h]
    exact abs_handleCoord_parallelPoint j t

end FiniteTypeFoundations.Windings

end
