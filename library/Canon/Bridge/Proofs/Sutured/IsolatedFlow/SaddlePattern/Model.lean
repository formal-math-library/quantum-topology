/-
The model of three saddles in a box about the two arcs into one.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Profiles
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Strip

/-!
# Three saddles in a box

In the box the linear saddle `(u, -v, 0)` is changed by a shift of width `ε` to the field
`(ε speed(u/ε), lift(u/ε) - v, 0)`, with saddles at `u = -ε, 0, ε` on `v = 0`.  A quadratic height
with a great weight on the potential increases along it, and a cut-off glues it to any height
above it.

## Main definitions

* `Canon.Sutured.StripModel.bound`, `cutOff`, `shift`, `height`, `glue`

## Main results

* `Canon.Sutured.StripModel.shift_add`
* `Canon.Sutured.StripModel.exists_weight_height`
* `Canon.Sutured.StripModel.fderiv_glue_nonpos`
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff
open Canon.Sutured.SheetFlow

namespace Canon.Sutured.StripModel

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable (a b σ δ ε A : ℝ)

/-- A bound for the second coordinate in the box. -/
def bound : ℝ := max a (-b) + δ

/-- A cut-off of the interval `[c, d]` with margin `η`. -/
def plateau (c d η x : ℝ) : ℝ :=
  smoothTransition ((d + η - x) / η) * smoothTransition ((x - c + η) / η)

/-- A cut-off of the box in its second and last coordinate. -/
def cutOff (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  plateau (b - δ) (a + δ) δ (p 1) * plateau (-σ) σ σ (p 2)

/-- The change of the linear saddle. -/
def shift (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  cutOff a b σ δ p •
    point (ε * speed (p 0 / ε) - p 0) (lift (3 * bound a b δ) (p 0 / ε)) 0

/-- A height that increases along the changed saddle. -/
def height (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  A * potential (p 0 / ε) + lift (3 * bound a b δ) (p 0 / ε) * p 1 - p 1 ^ 2 / 2

/-- The weight with which the height of the model is taken. -/
def glue (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  plateau (-(σ / 2)) (σ / 2) (σ / 2) (p 0) * cutOff a b σ δ p

variable {a b σ δ ε A}

/-- The cut-off of an interval is smooth. -/
theorem contDiff_plateau (c d η : ℝ) : ContDiff ℝ ∞ (plateau c d η) :=
  (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const η)).mul
    (smoothTransition.contDiff.comp (((contDiff_id.sub contDiff_const).add
        contDiff_const).div_const η))

/-- On the interval the cut-off is one. -/
theorem plateau_eq_one {c d η x : ℝ} (hη : 0 < η) (hx : x ∈ Icc c d) : plateau c d η x = 1 := by
  rw [plateau, smoothTransition.one_of_one_le, smoothTransition.one_of_one_le, one_mul] <;>
    rw [le_div_iff₀ hη] <;> linarith [hx.1, hx.2]

/-- Beyond the margin the cut-off is zero. -/
theorem plateau_eq_zero {c d η x : ℝ} (hη : 0 < η) (hx : x ∉ Ioo (c - η) (d + η)) :
    plateau c d η x = 0 := by
  rcases not_and_or.1 hx with h | h
  · rw [plateau, smoothTransition.zero_of_nonpos (x := (x - c + η) / η)
      (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h]) hη.le), mul_zero]
  · rw [plateau, smoothTransition.zero_of_nonpos (x := (d + η - x) / η)
      (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h]) hη.le), zero_mul]

/-- The cut-off is between zero and one. -/
theorem plateau_mem (c d η x : ℝ) : plateau c d η x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

/-- Right of the middle the cut-off does not increase, left of it it does not decrease. -/
theorem mul_deriv_plateau_nonpos {d η : ℝ} (hd : 0 < d) (hη : 0 < η) (x : ℝ) :
    x * deriv (plateau (-d) d η) x ≤ 0 := by
  have hanti : Antitone fun t => smoothTransition ((d + η - t) / η) := fun t t' h =>
    smoothTransition.monotone (by gcongr)
  have hmono : Monotone fun t => smoothTransition ((t - -d + η) / η) := fun t t' h =>
    smoothTransition.monotone (by gcongr)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have he : plateau (-d) d η =ᶠ[𝓝 x] fun t => smoothTransition ((t - -d + η) / η) := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      rw [plateau, smoothTransition.one_of_one_le (x := (d + η - t) / η)
        (by rw [le_div_iff₀ hη]; linarith [mem_Iio.1 ht]), one_mul]
    rw [he.deriv_eq]
    exact mul_nonpos_of_nonpos_of_nonneg hx.le hmono.deriv_nonneg
  · simp
  · have he : plateau (-d) d η =ᶠ[𝓝 x] fun t => smoothTransition ((d + η - t) / η) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      rw [plateau, smoothTransition.one_of_one_le (x := (t - -d + η) / η)
        (by rw [le_div_iff₀ hη]; linarith [mem_Ioi.1 ht]), mul_one]
    rw [he.deriv_eq]
    exact mul_nonpos_of_nonneg_of_nonpos hx.le hanti.deriv_nonpos

private theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun p : E3 => p i :=
  (contDiff_piLp 2).1 contDiff_id i

/-- The cut-off of the box is smooth. -/
theorem contDiff_cutOff : ContDiff ℝ ∞ (cutOff a b σ δ) :=
  ((contDiff_plateau _ _ _).comp (contDiff_coord 1)).mul
    ((contDiff_plateau _ _ _).comp (contDiff_coord 2))

/-- In the box the cut-off is one. -/
theorem cutOff_eq_one (hσ : 0 < σ) (hδ : 0 < δ) {p : EuclideanSpace ℝ (Fin 3)}
    (hv : b - δ ≤ p 1) (hv' : p 1 ≤ a + δ) (hw : |p 2| ≤ σ) : cutOff a b σ δ p = 1 := by
  rw [cutOff, plateau_eq_one hδ ⟨hv, hv'⟩, plateau_eq_one hσ (abs_le.1 hw), one_mul]

/-- The cut-off is zero unless the last two coordinates are in twice the box. -/
theorem cutOff_eq_zero (hσ : 0 < σ) (hδ : 0 < δ) {p : EuclideanSpace ℝ (Fin 3)}
    (h : ¬(b - 2 * δ ≤ p 1 ∧ p 1 ≤ a + 2 * δ ∧ |p 2| ≤ 2 * σ)) : cutOff a b σ δ p = 0 := by
  by_contra hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
  have e1 : p 1 ∈ Ioo (b - δ - δ) (a + δ + δ) := by_contra fun hn => h1 (plateau_eq_zero hδ hn)
  have e2 : p 2 ∈ Ioo (-σ - σ) (σ + σ) := by_contra fun hn => h2 (plateau_eq_zero hσ hn)
  exact h ⟨by linarith [e1.1], by linarith [e1.2],
    abs_le.2 ⟨by linarith [e2.1], by linarith [e2.2]⟩⟩

/-- The change is smooth. -/
theorem contDiff_shift : ContDiff ℝ ∞ (shift a b σ δ ε) :=
  contDiff_cutOff.smul (contDiff_point
    ((contDiff_const.mul (contDiff_speed.comp ((contDiff_coord 0).div_const ε))).sub
      (contDiff_coord 0))
    ((contDiff_lift _).comp ((contDiff_coord 0).div_const ε)) contDiff_const)

/-- Two widths away from the middle nothing is changed. -/
theorem shift_eq_zero_of_le (hε : 0 < ε) {p : EuclideanSpace ℝ (Fin 3)} (h : 2 * ε ≤ |p 0|) :
    shift a b σ δ ε p = 0 := by
  have h2 : 2 ≤ |p 0 / ε| := by rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]; exact h
  have e1 : ε * speed (p 0 / ε) - p 0 = 0 := by
    rw [speed_eq_far h2, mul_div_cancel₀ _ hε.ne', sub_self]
  have e2 : lift (3 * bound a b δ) (p 0 / ε) = 0 :=
    lift_eq_zero _ (le_abs.2 (Or.inl (by linarith)))
  rw [shift, e1, e2]
  ext i
  fin_cases i <;> simp

/-- Outside twice the box nothing is changed. -/
theorem shift_eq_zero (hσ : 0 < σ) (hδ : 0 < δ) (hε : 0 < ε) (hεσ : ε ≤ σ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ stripBox a b (2 * σ) (2 * δ)) :
    shift a b σ δ ε p = 0 := by
  by_cases h : 2 * ε ≤ |p 0|
  · exact shift_eq_zero_of_le hε h
  · rw [shift, cutOff_eq_zero hσ hδ fun h' => hp ⟨by linarith [not_le.1 h], h'⟩, zero_smul]

/-- On the plane in the box the changed field has the model's form. -/
theorem shift_add (hσ : 0 < σ) (hδ : 0 < δ) {p : EuclideanSpace ℝ (Fin 3)} (hv : b - δ ≤ p 1)
    (hv' : p 1 ≤ a + δ) (hw : p 2 = 0) :
    point (p 0) (-(p 1)) 0 + shift a b σ δ ε p =
      point (ε * speed (p 0 / ε)) (lift (3 * bound a b δ) (p 0 / ε) - p 1) 0 := by
  rw [shift, cutOff_eq_one hσ hδ hv hv' (by simp [hw, hσ.le]), one_smul]
  ext i
  fin_cases i <;> simp <;> ring

/-- The height of the model is smooth. -/
theorem contDiff_height : ContDiff ℝ ∞ (height a b δ ε A) :=
  ((contDiff_const.mul (contDiff_potential.comp ((contDiff_coord 0).div_const ε))).add
    (((contDiff_lift _).comp ((contDiff_coord 0).div_const ε)).mul (contDiff_coord 1))).sub
      (((contDiff_coord 1).pow 2).div_const 2)

/-- **For a great weight the height of the model increases along it**, off the three saddles. -/
theorem exists_weight_height (hab : 0 < bound a b δ) :
    ∃ A : ℝ, ∀ ε > 0, ∀ p : EuclideanSpace ℝ (Fin 3), |p 1| ≤ bound a b δ →
      ¬((p 0 = 0 ∨ p 0 = ε ∨ p 0 = -ε) ∧ p 1 = 0) →
        0 < fderiv ℝ (height a b δ ε A) p
          (point (ε * speed (p 0 / ε)) (lift (3 * bound a b δ) (p 0 / ε) - p 1) 0) := by
  obtain ⟨A, hA⟩ := exists_weight hab
  refine ⟨A, fun ε hε p hp hne => ?_⟩
  set L := lift (3 * bound a b δ)
  set ξ := p 0 / ε
  set S := speed ξ
  have hne' : ¬((ξ = 0 ∨ ξ = 1 ∨ ξ = -1) ∧ p 1 = 0) := by
    rintro ⟨h, h'⟩
    refine hne ⟨?_, h'⟩
    have : p 0 = ξ * ε := (div_mul_cancel₀ _ hε.ne').symm
    rcases h with h | h | h <;> rw [this, h] <;> simp
  have hline : HasDerivAt (fun t : ℝ => point (p 0 + t * (ε * S)) (p 1 + t * (L ξ - p 1)) (p 2))
      (point (ε * S) (L ξ - p 1) 0) 0 := by
    have hpi : HasDerivAt (fun t => ![p 0 + t * (ε * S), p 1 + t * (L ξ - p 1), p 2])
        ![ε * S, L ξ - p 1, 0] 0 := hasDerivAt_pi.2 fun i => by
      fin_cases i
      · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ε * S)).const_add (p 0)
      · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (L ξ - p 1)).const_add (p 1)
      · exact hasDerivAt_const (0 : ℝ) (p 2)
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi
  have hξ : HasDerivAt (fun t : ℝ => (p 0 + t * (ε * S)) / ε) S 0 :=
    ((((hasDerivAt_id (0 : ℝ)).mul_const (ε * S)).const_add (p 0)).div_const ε).congr_deriv
      (by field_simp)
  have hv : HasDerivAt (fun t : ℝ => p 1 + t * (L ξ - p 1)) (L ξ - p 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (L ξ - p 1)).const_add (p 1)
  have hP := ((hasDerivAt_potential _).comp (0 : ℝ) hξ).const_mul A
  have hL := ((((contDiff_lift (3 * bound a b δ)).differentiable (by simp)) _).hasDerivAt.comp
    (0 : ℝ) hξ).mul hv
  have h2 := (hv.fun_pow 2).div_const 2
  have hall := (hP.add hL).sub h2
  have key : fderiv ℝ (height a b δ ε A) p (point (ε * S) (L ξ - p 1) 0) =
      A * S ^ 2 + (L ξ - p 1) ^ 2 + deriv L ξ * p 1 * S := by
    refine ((((contDiff_height (A := A) (ε := ε)).differentiable (by simp)) p).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hline (by simp [point_eta])).unique ?_
    refine (hall.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [height, L]
    · simp [ξ, S, L]
      ring
  rw [key]
  exact hA ξ (p 1) hp hne'

/-- The weight is smooth. -/
theorem contDiff_glue : ContDiff ℝ ∞ (glue a b σ δ) :=
  ((contDiff_plateau _ _ _).comp (contDiff_coord 0)).mul contDiff_cutOff

/-- The weight is between zero and one. -/
theorem glue_mem (p : EuclideanSpace ℝ (Fin 3)) : glue a b σ δ p ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := plateau_mem (-(σ / 2)) (σ / 2) (σ / 2) (p 0)
  obtain ⟨h3, h4⟩ := plateau_mem (b - δ) (a + δ) δ (p 1)
  obtain ⟨h5, h6⟩ := plateau_mem (-σ) σ σ (p 2)
  exact ⟨mul_nonneg h1 (mul_nonneg h3 h5), mul_le_one₀ h2 (mul_nonneg h3 h5)
    (mul_le_one₀ h4 h5 h6)⟩

/-- The weight is zero unless the point is in twice the box and strictly within its width. -/
theorem glue_eq_zero (hσ : 0 < σ) (hδ : 0 < δ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : σ ≤ |p 0| ∨ p ∉ stripBox a b (2 * σ) (2 * δ)) : glue a b σ δ p = 0 := by
  by_cases h : σ ≤ |p 0|
  · rw [glue, plateau_eq_zero (by linarith) ?_, zero_mul]
    rintro ⟨h1, h2⟩
    exact (abs_lt.2 ⟨by linarith, by linarith⟩ : |p 0| < σ).not_ge h
  · rw [glue, cutOff_eq_zero hσ hδ fun h' =>
      (hp.resolve_left h) ⟨by linarith [not_le.1 h], h'⟩, mul_zero]

/-- In the middle of the box the weight is one. -/
theorem glue_eq_one (hσ : 0 < σ) (hδ : 0 < δ) {p : EuclideanSpace ℝ (Fin 3)} (hu : |p 0| ≤ σ / 2)
    (hv : b - δ ≤ p 1) (hv' : p 1 ≤ a + δ) (hw : |p 2| ≤ σ) : glue a b σ δ p = 1 := by
  rw [glue, plateau_eq_one (half_pos hσ) (abs_le.1 hu), cutOff_eq_one hσ hδ hv hv' hw, one_mul]

/-- In the box the weight falls along every field whose first coordinate is `k u` with `0 ≤ k`. -/
theorem fderiv_glue_nonpos (hσ : 0 < σ) (hδ : 0 < δ) {p : EuclideanSpace ℝ (Fin 3)}
    (hv : b - δ < p 1) (hv' : p 1 < a + δ) (hw : p 2 = 0) (x y : ℝ) {k : ℝ} (hk : 0 ≤ k)
    (hx : x = k * p 0) : fderiv ℝ (glue a b σ δ) p (point x y 0) ≤ 0 := by
  have hev : glue a b σ δ =ᶠ[𝓝 p] fun q => plateau (-(σ / 2)) (σ / 2) (σ / 2) (q 0) := by
    have h1 : ∀ᶠ q in 𝓝 p, b - δ < q 1 ∧ q 1 < a + δ ∧ |q 2| < σ := by
      have hc := fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
      refine Filter.Eventually.and ((hc 1).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hv))
        (Filter.Eventually.and ((hc 1).continuousAt.preimage_mem_nhds (Iio_mem_nhds hv'))
          ((hc 2).abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds ?_)))
      simp [hw, hσ]
    filter_upwards [h1] with q ⟨hq1, hq2, hq3⟩
    rw [glue, cutOff_eq_one hσ hδ hq1.le hq2.le hq3.le, mul_one]
  rw [hev.fderiv_eq]
  have hd := ((contDiff_plateau (-(σ / 2)) (σ / 2) (σ / 2)).differentiable (by simp)
    (p 0)).hasDerivAt.comp_hasFDerivAt p
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 0).hasFDerivAt
  rw [show (fun q : E3 => plateau (-(σ / 2)) (σ / 2) (σ / 2) (q 0)) =
    plateau (-(σ / 2)) (σ / 2) (σ / 2) ∘ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 0 from rfl,
    hd.fderiv]
  have h := mul_deriv_plateau_nonpos (half_pos hσ) (half_pos hσ) (p 0)
  show deriv (plateau (-(σ / 2)) (σ / 2) (σ / 2)) (p 0) * x ≤ 0
  rw [hx]
  nlinarith

end Canon.Sutured.StripModel
