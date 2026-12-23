/-
The axes of the pants under a shell move.
-/
import Canon.Bridge.Proofs.CGP.State.Pants.Velocities

/-!
# The axes under a shell move

A shell move about a point of the first axis keeps the first axis in the upper half of the plane
`y = 0` and fixes the vertical ray above the point. The vector `(0, -1, 0)`, which frames the
ribbons of the pants, is turned on both at most into the plane, and there onto the left of a
ribbon that runs towards negative first coordinate or upwards.

## Main definitions

* `CGP.PantsMoves.SeenFromLeft T ν`: a ribbon of velocity `T` in the plane `y = 0` framed by `ν`
  shows its left to the viewer at negative second coordinate.

## Main results

* `CGP.PantsMoves.seenFromLeft_axis`, `CGP.PantsMoves.seenFromLeft_vertical`.
-/

noncomputable section

open Real Filter Set
open scoped ContDiff Topology InnerProductSpace

namespace CGP.PantsMoves

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The velocity `T` lies in the plane `y = 0` and the normal `ν` points to negative second
coordinate, or lies in the plane on the left of `T`, the first coordinate being to the right and
the third upwards. -/
def SeenFromLeft (T ν : E3) : Prop :=
  T 1 = 0 ∧ (ν 1 < 0 ∨ ν 1 = 0 ∧ 0 < T 0 * ν 2 - T 2 * ν 0)

private theorem cos_side (t : ℝ) :
    0 < cos (smoothTransition t * π / 2) ∨ smoothTransition t = 1 := by
  rcases (smoothTransition.le_one t).eq_or_lt with h | h
  · exact Or.inr h
  refine Or.inl (cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;>
    nlinarith [smoothTransition.nonneg t, Real.pi_pos]

private theorem boost_sq (t : ℝ) : 0 < 1 - (3 * smoothTransition t / 5) ^ 2 := by
  nlinarith [smoothTransition.nonneg t, smoothTransition.le_one t]

private theorem turnFamily_sideValue (t : ℝ) {x : ℝ} (hx : x ^ 2 = 1) :
    turnFamily t !₂[x, 0, 0] =
      !₂[x * √(1 - (3 * smoothTransition t / 5) ^ 2), 0, 3 * smoothTransition t / 5] := by
  rw [turnFamily_side t hx 0]
  ext i
  fin_cases i <;> simp

private theorem turnFamily_topValue (t : ℝ) : turnFamily t !₂[0, 0, 1] = !₂[0, 0, 1] := by
  rw [turnFamily_top t 0]
  have hκ := stretchFactor_pos t
  have ha : 0 < 1 + smoothTransition t := by linarith [smoothTransition.nonneg t]
  have hτ : (0 : ℝ) ≤ 3 * smoothTransition t / 5 := by linarith [smoothTransition.nonneg t]
  have hL : √((1 + smoothTransition t) ^ 2 * stretchFactor t ^ 2) =
      (1 + smoothTransition t) * stretchFactor t := by
    rw [← mul_pow, sqrt_sq (by positivity)]
  ext i
  fin_cases i <;> simp [hL]
  rw [inv_mul_eq_iff_eq_mul₀ (by positivity), mul_one]


variable {c : E3} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
include hf

private theorem contDiffAt_shellMove {p : E3} (hp : p ≠ c) :
    ContDiffAt ℝ ∞ (Canon.shellMove c turnFamily f) p := by
  have hs : ContDiffAt ℝ ∞ (fun q : E3 ↦ q - c) p := contDiffAt_id.sub contDiffAt_const
  exact contDiffAt_const.add (ContDiffAt.comp (f := fun q : E3 ↦ (f (‖q - c‖ ^ 2), q - c)) p
    (contDiffAt_turnFamily _ _ (sub_ne_zero.2 hp))
    ((hf.contDiffAt.comp p (hs.norm_sq ℝ)).prodMk hs))

/-- The image of the vector `(0, 1, 0)` under a shell move at a point of the plane is that of the
member of the family there. -/
private theorem fderiv_shellMove_normal {u v : E3} (hu : ‖u‖ = 1) (hu1 : u 1 = 0) {s : ℝ}
    (hs : 0 < s)
    (hv : HasDerivAt (fun ε : ℝ ↦ turnFamily (f (s ^ 2)) (u + ε • EuclideanSpace.single 1 1)) v 0) :
    fderiv ℝ (Canon.shellMove c turnFamily f) (c + s • u) (EuclideanSpace.single 1 1) = v := by
  set e : E3 := EuclideanSpace.single 1 1
  have hsu : s • u ≠ 0 := smul_ne_zero hs.ne' (norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero))
  set F : ℝ × E3 → E3 := fun z ↦ turnFamily z.1 z.2
  have hF : HasFDerivAt F (fderiv ℝ F (f (s ^ 2), s • u)) (f (s ^ 2), s • u) :=
    ((contDiffAt_turnFamily _ _ hsu).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun ε : ℝ ↦ s • u + ε • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (s • u)
  have h₁ : fderiv ℝ F (f (s ^ 2), s • u) (0, e) = v := by
    have hp := hF.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (f (s ^ 2))).prodMk hline) (by simp)
    have hq : HasDerivAt (fun ε : ℝ ↦ s • turnFamily (f (s ^ 2)) (u + (s⁻¹ * ε) • e)) v 0 := by
      have := (hv.scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_mul s⁻¹) (by simp)).const_smul s
      rw [mul_one, smul_smul, mul_inv_cancel₀ hs.ne', one_smul] at this
      exact this
    refine (hp.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_)).unique hq
    show s • turnFamily (f (s ^ 2)) (u + (s⁻¹ * ε) • e) = turnFamily (f (s ^ 2)) (s • u + ε • e)
    rw [← turnFamily_smul hs, smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have hg : HasDerivAt (fun ε : ℝ ↦ f (s ^ 2 + ε ^ 2)) 0 0 :=
    ((hf.differentiable (by simp) _).hasDerivAt.comp_of_eq (0 : ℝ)
      (((hasDerivAt_id' (0 : ℝ)).pow 2).const_add (s ^ 2)) rfl).congr_deriv (by simp)
  have hn : ∀ ε : ℝ, ‖c + (s • u + ε • e) - c‖ ^ 2 = s ^ 2 + ε ^ 2 := fun ε ↦ by
    have hu2 : u 0 ^ 2 + u 2 ^ 2 = 1 := by
      have h := SphereAdaptor.norm_eq_one_iff.1 hu
      rw [hu1] at h
      linarith
    rw [add_sub_cancel_left, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [e, hu1, mul_pow]
    linear_combination s ^ 2 * hu2
  have hcurve := (hF.comp_hasDerivAt_of_eq (0 : ℝ) (hg.prodMk hline) (by simp)).const_add c
  rw [h₁] at hcurve
  have hS : HasDerivAt (fun ε : ℝ ↦ Canon.shellMove c turnFamily f (c + (s • u + ε • e))) v 0 :=
    hcurve.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ by
      show Canon.shellMove c turnFamily f (c + (s • u + ε • e)) = c + F (_, _)
      rw [Canon.shellMove, hn, add_sub_cancel_left])
  have hp : c + s • u ≠ c := fun h ↦ hsu (by simpa using h)
  exact (((contDiffAt_shellMove hf hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (hline.const_add c) (by simp)).unique hS

/-- A shell move about a point of the first axis keeps the axis in the upper half plane, lifts it
where the move is not the identity, and keeps a ribbon that runs along it towards negative first
coordinate seen from the left. -/
theorem seenFromLeft_axis (hc₁ : c 1 = 0) (hc₂ : c 2 = 0) {d : ℝ} (hd : d ≠ 0) :
    Canon.shellMove c turnFamily f (c + d • EuclideanSpace.single 0 1) 1 = 0 ∧
      0 ≤ Canon.shellMove c turnFamily f (c + d • EuclideanSpace.single 0 1) 2 ∧
      (0 < f (d ^ 2) → 0 < Canon.shellMove c turnFamily f (c + d • EuclideanSpace.single 0 1) 2) ∧
      SeenFromLeft
        (-fderiv ℝ (Canon.shellMove c turnFamily f) (c + d • EuclideanSpace.single 0 1)
          (EuclideanSpace.single 0 1))
        (-fderiv ℝ (Canon.shellMove c turnFamily f) (c + d • EuclideanSpace.single 0 1)
          (EuclideanSpace.single 1 1)) := by
  set S := Canon.shellMove c turnFamily f
  set e₀ : E3 := EuclideanSpace.single 0 1
  have hval : ∀ x : ℝ, x ≠ 0 → S (c + x • e₀) = c + |x| •
      !₂[x / |x| * √(1 - (3 * smoothTransition (f (x ^ 2)) / 5) ^ 2), 0,
        3 * smoothTransition (f (x ^ 2)) / 5] := fun x hx ↦ by
    have hax : 0 < |x| := abs_pos.2 hx
    have hsq : (x / |x|) ^ 2 = 1 := by rw [div_pow, sq_abs, div_self (pow_ne_zero _ hx)]
    rw [← turnFamily_sideValue _ hsq, ← turnFamily_smul hax,
      show |x| • (!₂[x / |x|, 0, 0] : E3) = x • e₀ by
        ext i
        fin_cases i <;> simp [e₀, mul_div_cancel₀ _ hax.ne']]
    rw [show S (c + x • e₀) = c + turnFamily (f (‖x • e₀‖ ^ 2)) (x • e₀) from
      Canon.shellMove_add _, norm_smul, show ‖e₀‖ = 1 by simp [e₀], mul_one, Real.norm_eq_abs,
      sq_abs]
  have had : 0 < |d| := abs_pos.2 hd
  set σ := smoothTransition (f (d ^ 2)) with hσ
  set b := √(1 - (3 * σ / 5) ^ 2) with hb
  set x₀ := d / |d| with hx₀d
  have hx₀ : x₀ ^ 2 = 1 := by rw [div_pow, sq_abs, div_self (pow_ne_zero _ hd)]
  refine ⟨by simp [hval d hd, hc₁], ?_, fun h ↦ ?_, ?_⟩
  · simp [hval d hd, hc₂]
    exact mul_nonneg had.le (by linarith [smoothTransition.nonneg (f (d ^ 2))])
  · simp [hval d hd, hc₂]
    exact mul_pos had (by linarith [smoothTransition.pos_of_pos h])
  -- the velocity
  set p := c + d • e₀
  have hp : p ≠ c := fun h ↦ smul_ne_zero hd (by simp [e₀]) (add_eq_left.1 h)
  set D := fderiv ℝ S p e₀
  have hD : HasDerivAt (fun x : ℝ ↦ S (c + x • e₀) - c) D d := by
    have hl : HasDerivAt (fun x : ℝ ↦ c + x • e₀) e₀ d := by
      simpa using ((hasDerivAt_id d).smul_const e₀).const_add c
    exact (((contDiffAt_shellMove hf hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      d hl rfl).sub_const c
  have hD1 : D 1 = 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (S (c + x • e₀) - c) 1) (D 1) d :=
      ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt d hD
    refine h1.unique ((hasDerivAt_const d (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [eventually_ne_nhds hd] with x hx
    simp [hval x hx]
  have hrad : x₀ * b * D 0 + 3 * σ / 5 * D 2 = x₀ := by
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ⟪S p - c, D⟫_ℝ) d := by
      refine hD.norm_sq.congr_of_eventuallyEq ?_
      filter_upwards with x
      rw [Canon.norm_shellMove_sub norm_turnFamily, add_sub_cancel_left, norm_smul,
        show ‖e₀‖ = 1 by simp [e₀], mul_one, Real.norm_eq_abs, sq_abs]
    have h3 := h2.unique (hasDerivAt_pow 2 d)
    rw [hval d hd, add_sub_cancel_left] at h3
    simp [PiLp.inner_apply, Fin.sum_univ_three, ← hσ, ← hb, ← hx₀d] at h3
    have h4 : |d| * (x₀ * b * D 0 + 3 * σ / 5 * D 2) = |d| * x₀ := by
      rw [show |d| * x₀ = d from mul_div_cancel₀ _ had.ne']
      linear_combination h3
    exact mul_left_cancel₀ had.ne' h4
  -- the normal
  have hu : ‖(!₂[x₀, 0, 0] : E3)‖ = 1 := SphereAdaptor.norm_eq_one_iff.2 (by simp [hx₀])
  have hν : fderiv ℝ S p (EuclideanSpace.single 1 1) =
      !₂[-(x₀ * b * (3 * σ / 5 * ((1 + σ) * sin (σ * π / 2)))), b * ((1 + σ) * cos (σ * π / 2)),
        (1 + σ) * sin (σ * π / 2) * (1 - (3 * σ / 5) ^ 2)] := by
    rw [show p = c + |d| • !₂[x₀, 0, 0] by
      simp only [p]
      congr 1
      ext i
      fin_cases i <;> simp [e₀, hx₀d, mul_div_cancel₀ _ had.ne']]
    refine fderiv_shellMove_normal hf hu (by simp) had ?_
    rw [sq_abs]
    refine ((hasDerivAt_turnFamily_side (f (d ^ 2)) hx₀).congr_of_eventuallyEq
      (Eventually.of_forall fun ε ↦ congrArg (turnFamily _) ?_))
    ext i
    fin_cases i <;> simp
  refine ⟨by simp [hD1], ?_⟩
  rw [hν]
  rcases cos_side (f (d ^ 2)) with h | h
  · left
    simp
    exact mul_pos (sqrt_pos.2 (boost_sq _)) (mul_pos (by linarith [smoothTransition.nonneg (f (d ^ 2))]) h)
  · right
    have hb' : b = 4 / 5 := by
      rw [hb, ← hσ] at *
      rw [h, sqrt_eq_iff_eq_sq] <;> norm_num
    rw [← hσ] at h
    rw [h, hb'] at hrad ⊢
    simp
    refine lt_of_lt_of_le (show (0 : ℝ) < 8 / 5 by norm_num) (le_of_eq ?_)
    have h5 : D 0 * (4 / 5) + x₀ * D 2 * (3 / 5) = 1 := by
      linear_combination x₀ * hrad + (1 - 4 / 5 * D 0) * hx₀
    norm_num
    linear_combination -(8 / 5 : ℝ) * h5

/-- A shell move about a point of the first axis fixes the vertical ray above the point and keeps a
ribbon that runs upwards on it seen from the left. -/
theorem seenFromLeft_vertical {d : ℝ} (hd : 0 < d) :
    Canon.shellMove c turnFamily f (c + d • EuclideanSpace.single 2 1) =
        c + d • EuclideanSpace.single 2 1 ∧
      SeenFromLeft (EuclideanSpace.single 2 1)
        (-fderiv ℝ (Canon.shellMove c turnFamily f) (c + d • EuclideanSpace.single 2 1)
          (EuclideanSpace.single 1 1)) := by
  have he : (EuclideanSpace.single 2 1 : E3) = !₂[0, 0, 1] := by
    ext i
    fin_cases i <;> simp
  have hn : ‖(!₂[0, 0, 1] : E3)‖ = 1 := SphereAdaptor.norm_eq_one_iff.2 (by simp)
  rw [he]
  refine ⟨?_, by simp, ?_⟩
  · rw [Canon.shellMove_add, turnFamily_smul hd, turnFamily_topValue]
  set t := f (d ^ 2)
  rw [fderiv_shellMove_normal hf hn (by simp) hd
    ((hasDerivAt_turnFamily_top t).congr_of_eventuallyEq
      (Eventually.of_forall fun ε ↦ congrArg (turnFamily t) (by
        ext i
        fin_cases i <;> simp)))]
  have hσ := smoothTransition.nonneg t
  have ha : 0 < 1 + smoothTransition t := by linarith
  have hk : 0 < √(1 - (3 * smoothTransition t / 5) ^ 2) /
      ((1 + smoothTransition t) * stretchFactor t * (1 + 3 * smoothTransition t / 5)) :=
    div_pos (sqrt_pos.2 (boost_sq t)) (mul_pos (mul_pos ha (stretchFactor_pos t)) (by linarith))
  rcases cos_side t with h | h
  · left
    simp
    exact mul_pos hk (mul_pos ha h)
  · right
    rw [h, mul_one] at hk
    rw [h]
    simp
    exact hk

end CGP.PantsMoves

end
