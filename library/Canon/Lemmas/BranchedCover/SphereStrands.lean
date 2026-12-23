/-
Double coverings of the 3-sphere branched along strands that wind around a great circle.
-/
import Canon.Lemmas.BranchedCover.SqrtCover
import Canon.Lemmas.Knot.OpenBook

/-!
# Double coverings of the 3-sphere branched along strands around a great circle

The 3-sphere is the unit sphere of `R4 = ℂ²`, with the complex coordinates `z₁`, `z₂` of
`Canon/Lemmas/Knot/OpenBook.lean`.  Off the great circle `z₁ = 0` a point is given by the
direction `e^{iθ}` of `z₁` and by `z₂`, which lies in the open unit disc.  Let `β k`, for `k` in
`Fin n`, be continuous maps of the line to the open unit disc, pairwise distinct at every angle,
such that a full turn permutes them: `β k (θ + 2π) = β (σ k) θ`.  The points with the direction
`e^{iθ}` and `z₂ = β k θ` form a closed braid around the circle `z₁ = 0`
(`BranchedCover.strandSet`).

The function `F = ∏ (z₂ - c β k θ)`, with `θ` the argument of `z₁` and `c` a cut-off function
that is `1` near the strands and `0` on the circle `z₁ = 0`, is continuous on the whole sphere,
because the product does not change when the strands are permuted, and it vanishes exactly on
the closed braid.  Along the strand `β j` the sphere has the chart `(z₂ - β j θ, θ)`, in which
`F` is the complex coordinate times the product of the other factors, which has no zero nearby.
So the space of the square roots of `F` is a double covering of the sphere branched along the
closed braid (`BranchedCover.isDoubleBranchedCover_sqrt`).

## Main results

* `BranchedCover.strandSet`: the closed braid of the strands `β k`.
* `BranchedCover.strandFun`, `BranchedCover.continuous_strandFun`,
  `BranchedCover.strandFun_eq_zero_iff`: the function `F`, its continuity and its zero set.
* `BranchedCover.exists_chart_strand`: the chart along a strand.
* `BranchedCover.exists_isDoubleBranchedCover_strandSet`: the double branched covering.
-/

open Set Topology Manifold3 Knot.OpenBook

noncomputable section

namespace BranchedCover

/-- The space `ℝ⁴`, written `R4` in this file and the next. -/
abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The 3-sphere, the unit sphere of `ℝ⁴`, written `S3` in this file and the next. -/
abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {β : Fin n → ℝ → ℂ} {σ : Equiv.Perm (Fin n)}

/-- The set swept in the 3-sphere by the strands `β k`: the points with complex coordinates
`(z₁, z₂)` such that `z₁` has the direction `e^{iθ}` and `z₂ = β k θ`, for some `k` and `θ`. -/
def strandSet (β : Fin n → ℝ → ℂ) : Set S3 :=
  {x | ∃ (k : Fin n) (θ : ℝ),
    z₁ (x : EuclideanSpace ℝ (Fin 4)) = (‖z₁ (x : EuclideanSpace ℝ (Fin 4))‖ : ℂ) *
      Complex.exp (θ * Complex.I) ∧ z₂ (x : EuclideanSpace ℝ (Fin 4)) = β k θ}

/-- Strands that are permuted by `σ` after a full turn are permuted by `σ ^ m` after `m` full
turns. -/
theorem strand_add_int_mul (hσ : ∀ k θ, β k (θ + 2 * Real.pi) = β (σ k) θ) (m : ℤ) (k : Fin n)
    (θ : ℝ) : β k (θ + m * (2 * Real.pi)) = β ((σ ^ m) k) θ := by
  have hnat : ∀ (m : ℕ) (k : Fin n) (θ : ℝ),
      β k (θ + m * (2 * Real.pi)) = β ((σ ^ m) k) θ := by
    intro m
    induction m with
    | zero => intro k θ; simp
    | succ m ih =>
      intro k θ
      have h1 : θ + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) = θ + m * (2 * Real.pi) + 2 * Real.pi := by
        push_cast
        ring
      rw [h1, hσ, ih, pow_succ, Equiv.Perm.mul_apply]
  obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using hnat m k θ
  · have h := hnat m ((σ ^ (-(m : ℤ))) k) (θ + (-(m : ℤ) : ℤ) * (2 * Real.pi))
    have h1 : θ + ((-(m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) + m * (2 * Real.pi) = θ := by
      push_cast
      ring
    rw [h1] at h
    have hk : (σ ^ m) ((σ ^ (-(m : ℤ))) k) = k := by
      rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
      simp
    rw [hk] at h
    exact h.symm

/-- The product of the factors `u - c β k θ` over all strands depends only on the direction
`e^{iθ}`. -/
theorem prod_sub_smul_eq_of_exp_eq (hσ : ∀ k θ, β k (θ + 2 * Real.pi) = β (σ k) θ) {θ θ' : ℝ}
    (h : Complex.exp (θ * Complex.I) = Complex.exp (θ' * Complex.I)) (u : ℂ) (c : ℝ) :
    ∏ k, (u - c • β k θ) = ∏ k, (u - c • β k θ') := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hθ : θ = θ' + m * (2 * Real.pi) := by
    have h1 : (θ : ℂ) = ((θ' + m * (2 * Real.pi) : ℝ) : ℂ) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      apply mul_right_cancel₀ hI
      rw [hm]
      push_cast
      ring
    exact_mod_cast h1
  rw [hθ]
  simp_rw [strand_add_int_mul hσ]
  exact Equiv.prod_comp (σ ^ m) fun k => u - c • β k θ'

/-- Continuous strands in the open unit disc that are permuted after a full turn stay in a
smaller closed disc. -/
theorem exists_norm_strand_le (hβ : ∀ k, Continuous (β k))
    (hσ : ∀ k θ, β k (θ + 2 * Real.pi) = β (σ k) θ) (hlt : ∀ k θ, ‖β k θ‖ < 1) :
    ∃ ρ : ℝ, ρ < 1 ∧ ∀ k θ, ‖β k θ‖ ≤ ρ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  let h : ℝ → ℝ := fun θ => ∏ k, (1 - ‖β k θ‖)
  have hcont : Continuous h := continuous_finsetProd _ fun k _ =>
    continuous_const.sub (hβ k).norm
  have hper : Function.Periodic h (2 * Real.pi) := fun θ => by
    show ∏ k, (1 - ‖β k (θ + 2 * Real.pi)‖) = ∏ k, (1 - ‖β k θ‖)
    simp_rw [hσ]
    exact Equiv.prod_comp σ fun k => 1 - ‖β k θ‖
  have hpos : ∀ θ, 0 < h θ := fun θ => Finset.prod_pos fun k _ => sub_pos.2 (hlt k θ)
  obtain ⟨θ₀, -, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMinOn
    ⟨0, left_mem_Icc.2 hpi.le⟩ hcont.continuousOn
  refine ⟨1 - h θ₀, by linarith [hpos θ₀], fun k θ => ?_⟩
  obtain ⟨θ₁, hθ₁, hθθ₁⟩ := hper.exists_mem_Ico₀ hpi θ
  have h1 : h θ₀ ≤ h θ := by
    rw [hθθ₁]
    exact hmin (Ico_subset_Icc_self hθ₁)
  have h2 : h θ ≤ 1 - ‖β k θ‖ := by
    show ∏ j, (1 - ‖β j θ‖) ≤ 1 - ‖β k θ‖
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have h3 : ∏ j ∈ Finset.univ.erase k, (1 - ‖β j θ‖) ≤ 1 :=
      Finset.prod_le_one (fun j _ => (sub_pos.2 (hlt j θ)).le)
        fun j _ => by linarith [norm_nonneg (β j θ)]
    exact mul_le_of_le_one_right (sub_pos.2 (hlt k θ)).le h3
  linarith

/-! ### The angle of the first coordinate -/

/-- The angle of the first complex coordinate of a point of the sphere, measured from the
direction `e^{iφ}`: a real number `θ` with `|θ - φ| ≤ π` such that `z₁` has the direction
`e^{iθ}`. -/
def angleFrom (φ : ℝ) (x : S3) : ℝ :=
  Complex.arg (z₁ (x : R4) * Complex.exp (-(φ * Complex.I))) + φ

/-- The first complex coordinate has the direction of its angle. -/
theorem norm_mul_exp_angleFrom (φ : ℝ) (x : S3) :
    (‖z₁ (x : R4)‖ : ℂ) * Complex.exp (angleFrom φ x * Complex.I) = z₁ (x : R4) := by
  have h := Complex.norm_mul_exp_arg_mul_I (z₁ (x : R4) * Complex.exp (-(φ * Complex.I)))
  have hn : ‖z₁ (x : R4) * Complex.exp (-(φ * Complex.I))‖ = ‖z₁ (x : R4)‖ := by
    rw [norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hn] at h
  have h2 : Complex.exp (angleFrom φ x * Complex.I) =
      Complex.exp (Complex.arg (z₁ (x : R4) * Complex.exp (-(φ * Complex.I))) * Complex.I) *
        Complex.exp (φ * Complex.I) := by
    rw [← Complex.exp_add, angleFrom]
    push_cast
    ring_nf
  rw [h2, ← mul_assoc, h, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    mul_one]

/-- The angle measured from `e^{iφ}` is continuous on the half of the sphere where the first
complex coordinate makes an acute angle with `e^{iφ}`. -/
theorem continuousOn_angleFrom (φ : ℝ) :
    ContinuousOn (angleFrom φ)
      {x : S3 | 0 < (z₁ (x : R4) * Complex.exp (-(φ * Complex.I))).re} := fun _ hx =>
  ContinuousAt.continuousWithinAt <| ContinuousAt.add
    (ContinuousAt.comp (f := fun x : S3 => z₁ (x : R4) * Complex.exp (-(φ * Complex.I)))
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl hx)))
      ((continuous_z₁.comp continuous_subtype_val).mul continuous_const).continuousAt)
    continuousAt_const

/-- The half of the sphere where the first complex coordinate makes an acute angle with
`e^{iφ}` is open. -/
theorem isOpen_re_pos (φ : ℝ) :
    IsOpen {x : S3 | 0 < (z₁ (x : R4) * Complex.exp (-(φ * Complex.I))).re} :=
  isOpen_lt continuous_const (Complex.continuous_re.comp
    ((continuous_z₁.comp continuous_subtype_val).mul continuous_const))

/-- Turned back by its own argument, the first complex coordinate of a point of the sphere is
its modulus; measured from its own argument, its angle is that argument. -/
theorem angleFrom_arg (x : S3) :
    z₁ (x : R4) * Complex.exp (-(Complex.arg (z₁ (x : R4)) * Complex.I)) = (‖z₁ (x : R4)‖ : ℂ) ∧
      angleFrom (Complex.arg (z₁ (x : R4))) x = Complex.arg (z₁ (x : R4)) := by
  have h1 : z₁ (x : R4) * Complex.exp (-(Complex.arg (z₁ (x : R4)) * Complex.I)) =
      (‖z₁ (x : R4)‖ : ℂ) := by
    calc z₁ (x : R4) * Complex.exp (-(Complex.arg (z₁ (x : R4)) * Complex.I))
        = (‖z₁ (x : R4)‖ : ℂ) * Complex.exp (Complex.arg (z₁ (x : R4)) * Complex.I) *
            Complex.exp (-(Complex.arg (z₁ (x : R4)) * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖z₁ (x : R4)‖ : ℂ) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  refine ⟨h1, ?_⟩
  rw [angleFrom, h1, Complex.arg_ofReal_of_nonneg (norm_nonneg _), zero_add]

/-- On the sphere the height over the second complex coordinate is the modulus of the first. -/
theorem rad_z₂ (x : S3) : rad (z₂ (x : R4)) = ‖z₁ (x : R4)‖ := by
  have h := sq_add_sq_of_mem_sphere x
  have h2 : 1 - ‖z₂ (x : R4)‖ ^ 2 = ‖z₁ (x : R4)‖ ^ 2 := by linarith
  rw [rad, h2, Real.sqrt_sq (norm_nonneg _)]

/-- On the sphere the second complex coordinate lies in the closed unit disc. -/
theorem norm_z₂_le (x : S3) : ‖z₂ (x : R4)‖ ≤ 1 := by
  have h := sq_add_sq_of_mem_sphere x
  nlinarith [norm_nonneg (z₁ (x : R4)), norm_nonneg (z₂ (x : R4))]

/-! ### The cut-off and the function -/

/-- The cut-off function of the sphere that is `1` where `|z₂| ≤ ρ` and decreases to `0` on the
circle `z₁ = 0`. -/
def cutoff (ρ : ℝ) (x : S3) : ℝ := min 1 ((1 - ‖z₂ (x : R4)‖) / (1 - ρ))

/-- The cut-off function is continuous. -/
theorem continuous_cutoff (ρ : ℝ) : Continuous (cutoff ρ) :=
  continuous_const.min ((continuous_const.sub
    (continuous_z₂.comp continuous_subtype_val).norm).div_const _)

/-- The cut-off function is not negative. -/
theorem cutoff_nonneg {ρ : ℝ} (hρ : ρ < 1) (x : S3) : 0 ≤ cutoff ρ x :=
  le_min zero_le_one (div_nonneg (sub_nonneg.2 (norm_z₂_le x)) (sub_pos.2 hρ).le)

/-- The cut-off function is at most `1`. -/
theorem cutoff_le_one (ρ : ℝ) (x : S3) : cutoff ρ x ≤ 1 := min_le_left _ _

/-- The cut-off function is `1` where `|z₂| ≤ ρ`. -/
theorem cutoff_eq_one {ρ : ℝ} (hρ : ρ < 1) {x : S3} (hx : ‖z₂ (x : R4)‖ ≤ ρ) :
    cutoff ρ x = 1 :=
  min_eq_left ((one_le_div (sub_pos.2 hρ)).2 (by linarith))

/-- Where the cut-off function is less than `1`, the second complex coordinate has modulus
greater than `ρ`. -/
theorem lt_norm_z₂_of_cutoff_lt_one {ρ : ℝ} (hρ : ρ < 1) {x : S3} (hx : cutoff ρ x < 1) :
    ρ < ‖z₂ (x : R4)‖ := by
  by_contra h
  exact hx.ne (cutoff_eq_one hρ (not_lt.1 h))

/-- The cut-off function vanishes on the great circle `z₁ = 0`. -/
theorem cutoff_eq_zero (ρ : ℝ) {x : S3} (hx : z₁ (x : R4) = 0) :
    cutoff ρ x = 0 := by
  have h := sq_add_sq_of_mem_sphere x
  rw [hx, norm_zero] at h
  have h1 : ‖z₂ (x : R4)‖ = 1 := by nlinarith [norm_nonneg (z₂ (x : R4))]
  rw [cutoff, h1, sub_self, zero_div]
  exact min_eq_right zero_le_one

/-- The complex function on the sphere whose zero set is the set swept by the strands `β k`:
the product over the strands of `z₂ - c β k θ`, where `θ` is the argument of `z₁` and `c` the
cut-off function. -/
def strandFun (β : Fin n → ℝ → ℂ) (ρ : ℝ) (x : S3) : ℂ :=
  ∏ k, (z₂ (x : R4) - cutoff ρ x • β k (Complex.arg (z₁ (x : R4))))

/-- In the function of the strands the argument of `z₁` may be replaced by every angle of
`z₁`. -/
theorem strandFun_eq (hσ : ∀ k θ, β k (θ + 2 * Real.pi) = β (σ k) θ) (ρ : ℝ)
    {x : S3} {θ : ℝ}
    (hθ : (‖z₁ (x : R4)‖ : ℂ) * Complex.exp (θ * Complex.I) = z₁ (x : R4)) :
    strandFun β ρ x = ∏ k, (z₂ (x : R4) - cutoff ρ x • β k θ) := by
  by_cases hx : z₁ (x : R4) = 0
  · simp [strandFun, cutoff_eq_zero ρ hx]
  · refine prod_sub_smul_eq_of_exp_eq hσ ?_ _ _
    have hn : (‖z₁ (x : R4)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
    apply mul_left_cancel₀ hn
    rw [Complex.norm_mul_exp_arg_mul_I, hθ]

/-- The function of the strands is continuous. -/
theorem continuous_strandFun (hβ : ∀ k, Continuous (β k))
    (hσ : ∀ k θ, β k (θ + 2 * Real.pi) = β (σ k) θ) (hle : ∀ k θ, ‖β k θ‖ ≤ 1) {ρ : ℝ}
    (hρ : ρ < 1) : Continuous (strandFun β ρ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx₀ : z₁ (x₀ : R4) = 0
  · refine tendsto_finsetProd _ fun k _ => Filter.Tendsto.sub
      (continuous_z₂.comp continuous_subtype_val).continuousAt ?_
    rw [cutoff_eq_zero ρ hx₀, zero_smul]
    refine squeeze_zero_norm (a := cutoff ρ) (fun x => ?_) ?_
    · rw [norm_smul, Real.norm_of_nonneg (cutoff_nonneg hρ x)]
      exact mul_le_of_le_one_right (cutoff_nonneg hρ x) (hle k _)
    · have h := (continuous_cutoff ρ).continuousAt (x := x₀)
      rwa [ContinuousAt, cutoff_eq_zero ρ hx₀] at h
  · have hfun : strandFun β ρ = fun x : S3 => ∏ k, (z₂ (x : R4) -
        cutoff ρ x • β k (angleFrom (Complex.arg (z₁ (x₀ : R4))) x)) :=
      funext fun x => strandFun_eq hσ ρ (norm_mul_exp_angleFrom _ x)
    rw [hfun]
    have hmem : x₀ ∈ {x : S3 | 0 < (z₁ (x : R4) *
        Complex.exp (-(Complex.arg (z₁ (x₀ : R4)) * Complex.I))).re} := by
      show 0 < (z₁ (x₀ : R4) * Complex.exp (-(Complex.arg (z₁ (x₀ : R4)) * Complex.I))).re
      rw [(angleFrom_arg x₀).1, Complex.ofReal_re]
      exact norm_pos_iff.2 hx₀
    have hang : ContinuousAt (angleFrom (Complex.arg (z₁ (x₀ : R4)))) x₀ :=
      (continuousOn_angleFrom _).continuousAt ((isOpen_re_pos _).mem_nhds hmem)
    exact tendsto_finsetProd _ fun k _ => Filter.Tendsto.sub
      (continuous_z₂.comp continuous_subtype_val).continuousAt
      ((continuous_cutoff ρ).continuousAt.smul ((hβ k).continuousAt.comp hang))

/-- The function of the strands vanishes exactly on the set swept by the strands. -/
theorem strandFun_eq_zero_iff (hσ : ∀ k θ, β k (θ + 2 * Real.pi) = β (σ k) θ) {ρ₀ ρ : ℝ}
    (hρ₀ : ∀ k θ, ‖β k θ‖ ≤ ρ₀) (hρ₀ρ : ρ₀ < ρ) (hρ : ρ < 1) (x : S3) :
    strandFun β ρ x = 0 ↔ x ∈ strandSet β := by
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h
    have hk' : z₂ (x : R4) = cutoff ρ x • β k (Complex.arg (z₁ (x : R4))) := sub_eq_zero.1 hk
    have hc : cutoff ρ x = 1 := by
      by_contra hne
      have hlt := lt_norm_z₂_of_cutoff_lt_one hρ (lt_of_le_of_ne (cutoff_le_one ρ x) hne)
      have h1 : ‖z₂ (x : R4)‖ ≤ ρ₀ := by
        rw [hk', norm_smul, Real.norm_of_nonneg (cutoff_nonneg hρ x)]
        calc cutoff ρ x * ‖β k (Complex.arg (z₁ (x : R4)))‖
            ≤ 1 * ρ₀ := mul_le_mul (cutoff_le_one ρ x) (hρ₀ k _) (norm_nonneg _) zero_le_one
          _ = ρ₀ := one_mul _
      linarith
    rw [hc, one_smul] at hk'
    exact ⟨k, Complex.arg (z₁ (x : R4)), (Complex.norm_mul_exp_arg_mul_I _).symm, hk'⟩
  · rintro ⟨k, θ, hθ, hk⟩
    rw [strandFun_eq hσ ρ hθ.symm]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [cutoff_eq_one hρ (by rw [hk]; exact (hρ₀ k θ).trans hρ₀ρ.le), one_smul, hk, sub_self]

/-! ### The charts along the strands -/

/-- The chart of the sphere along the strand `β j` near the angle `φ`: a point with complex
coordinates `(z₁, z₂)`, where `z₁` has the direction `e^{iθ}` with `|θ - φ| < π / 2`, has the
coordinates `(z₂ - β j θ, θ)`.  The domain is the part of the sphere where `|z₂| < ρ` and where
the product `G` of the factors `z₂ - β k θ` over the other strands is not zero. -/
theorem exists_chart_strand (hβ : ∀ k, Continuous (β k)) {ρ : ℝ} (hρ : ρ < 1) (j : Fin n)
    (φ : ℝ) :
    ∃ e' : OpenPartialHomeomorph S3 (ℂ × ℝ),
      e'.source = {x : S3 | 0 < (z₁ (x : R4) * Complex.exp (-(φ * Complex.I))).re ∧
        ‖z₂ (x : R4)‖ < ρ ∧
        ∏ k ∈ Finset.univ.erase j, (z₂ (x : R4) - β k (angleFrom φ x)) ≠ 0} ∧
      ∀ x : S3, e' x = (z₂ (x : R4) - β j (angleFrom φ x), angleFrom φ x) := by
  classical
  -- the half of the sphere about the direction `φ`, and the product over the other strands
  set N : Set S3 := {x : S3 | 0 < (z₁ (x : R4) * Complex.exp (-(φ * Complex.I))).re} with hN
  have hNo : IsOpen N := isOpen_re_pos φ
  have hang : ContinuousOn (angleFrom φ) N := continuousOn_angleFrom φ
  have hz₂ : Continuous fun x : S3 => z₂ (x : R4) := continuous_z₂.comp continuous_subtype_val
  let G : S3 → ℂ := fun x => ∏ k ∈ Finset.univ.erase j, (z₂ (x : R4) - β k (angleFrom φ x))
  have hG : ContinuousOn G N := continuousOn_finsetProd _ fun k _ =>
    hz₂.continuousOn.sub ((hβ k).comp_continuousOn hang)
  -- the inverse
  have hsph : ∀ (w : ℂ) (t : ℝ), ‖w‖ ≤ 1 →
      pt ((rad w : ℂ) * Complex.exp (t * Complex.I)) w ∈ Metric.sphere (0 : R4) 1 :=
      fun w t hw => by
    refine pt_mem_sphere ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (rad_nonneg w), rad_sq hw]
    ring
  let inv : ℂ × ℝ → S3 := fun q =>
    if h : ‖q.1 + β j q.2‖ ≤ 1 then
      ⟨pt ((rad (q.1 + β j q.2) : ℂ) * Complex.exp (q.2 * Complex.I)) (q.1 + β j q.2),
        hsph _ _ h⟩
    else ⟨pt 1 0, pt_mem_sphere (by simp)⟩
  have hinv : ∀ q : ℂ × ℝ, ‖q.1 + β j q.2‖ ≤ 1 → (inv q : R4) =
      pt ((rad (q.1 + β j q.2) : ℂ) * Complex.exp (q.2 * Complex.I)) (q.1 + β j q.2) :=
    fun q h => by simp only [inv, dif_pos h]
  -- the coordinates of the points of the inverse
  have hinv_angle : ∀ q : ℂ × ℝ, |q.2 - φ| < Real.pi / 2 → ‖q.1 + β j q.2‖ < ρ →
      0 < (z₁ (inv q : R4) * Complex.exp (-(φ * Complex.I))).re ∧ angleFrom φ (inv q) = q.2 ∧
        z₂ (inv q : R4) = q.1 + β j q.2 := by
    intro q hq1 hq2
    have hw : ‖q.1 + β j q.2‖ < 1 := hq2.trans hρ
    have hr : 0 < rad (q.1 + β j q.2) := rad_pos hw
    have habs := abs_lt.1 hq1
    have hmem : q.2 - φ ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hz : z₁ (inv q : R4) * Complex.exp (-(φ * Complex.I)) =
        (rad (q.1 + β j q.2) : ℂ) * (Complex.cos ((q.2 - φ : ℝ) : ℂ) +
          Complex.sin ((q.2 - φ : ℝ) : ℂ) * Complex.I) := by
      rw [hinv q hw.le, z₁_pt, mul_assoc, ← Complex.exp_add, ← Complex.exp_mul_I]
      congr 2
      push_cast
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hz, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hcos : 0 < Real.cos (q.2 - φ) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
        sub_zero, add_zero, zero_add]
      nlinarith
    · rw [angleFrom, hz, Complex.arg_mul_cos_add_sin_mul_I hr hmem]
      ring
    · rw [hinv q hw.le, z₂_pt]
  refine ⟨
    { toFun := fun x => (z₂ (x : R4) - β j (angleFrom φ x), angleFrom φ x)
      invFun := inv
      source := {x : S3 | 0 < (z₁ (x : R4) * Complex.exp (-(φ * Complex.I))).re ∧
        ‖z₂ (x : R4)‖ < ρ ∧ G x ≠ 0}
      target := {q : ℂ × ℝ | |q.2 - φ| < Real.pi / 2 ∧ ‖q.1 + β j q.2‖ < ρ ∧
        ∏ k ∈ Finset.univ.erase j, (q.1 + β j q.2 - β k q.2) ≠ 0}
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := ?_
      open_target := ?_
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }, rfl, fun x => rfl⟩
  · rintro x ⟨hx1, hx2, hx3⟩
    refine ⟨?_, ?_, ?_⟩
    · show |angleFrom φ x - φ| < Real.pi / 2
      rw [angleFrom, add_sub_cancel_right]
      exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hx1)
    · show ‖z₂ (x : R4) - β j (angleFrom φ x) + β j (angleFrom φ x)‖ < ρ
      rwa [sub_add_cancel]
    · show ∏ k ∈ Finset.univ.erase j, (z₂ (x : R4) - β j (angleFrom φ x) +
        β j (angleFrom φ x) - β k (angleFrom φ x)) ≠ 0
      simp only [sub_add_cancel]
      exact hx3
  · rintro q ⟨hq1, hq2, hq3⟩
    obtain ⟨h1, h2, h3⟩ := hinv_angle q hq1 hq2
    refine ⟨h1, by rw [h3]; exact hq2, ?_⟩
    show ∏ k ∈ Finset.univ.erase j, (z₂ (inv q : R4) - β k (angleFrom φ (inv q))) ≠ 0
    rw [h2, h3]
    exact hq3
  · rintro x ⟨hx1, hx2, -⟩
    have hw : ‖z₂ (x : R4) - β j (angleFrom φ x) + β j (angleFrom φ x)‖ ≤ 1 := by
      rw [sub_add_cancel]
      exact norm_z₂_le x
    apply Subtype.ext
    show (inv (z₂ (x : R4) - β j (angleFrom φ x), angleFrom φ x) : R4) = x
    rw [hinv _ hw]
    show pt ((rad (z₂ (x : R4) - β j (angleFrom φ x) + β j (angleFrom φ x)) : ℂ) *
      Complex.exp (angleFrom φ x * Complex.I))
      (z₂ (x : R4) - β j (angleFrom φ x) + β j (angleFrom φ x)) = x
    rw [sub_add_cancel, rad_z₂, norm_mul_exp_angleFrom, pt_z₁_z₂]
  · rintro q ⟨hq1, hq2, -⟩
    obtain ⟨-, h2, h3⟩ := hinv_angle q hq1 hq2
    show (z₂ (inv q : R4) - β j (angleFrom φ (inv q)), angleFrom φ (inv q)) = q
    rw [h2, h3, add_sub_cancel_right]
  · have hsub : {x : S3 | 0 < (z₁ (x : R4) * Complex.exp (-(φ * Complex.I))).re ∧
        ‖z₂ (x : R4)‖ < ρ ∧ G x ≠ 0} ⊆ N := fun x hx => hx.1
    exact ((hz₂.continuousOn.sub ((hβ j).comp_continuousOn hang)).prodMk hang).mono hsub
  · refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 ?_
    have hcont : Continuous fun q : ℂ × ℝ =>
        pt ((rad (q.1 + β j q.2) : ℂ) * Complex.exp (q.2 * Complex.I)) (q.1 + β j q.2) := by
      have hc1 : Continuous fun q : ℂ × ℝ => q.1 + β j q.2 :=
        continuous_fst.add ((hβ j).comp continuous_snd)
      exact continuous_pt.comp (((Complex.continuous_ofReal.comp (continuous_rad.comp hc1)).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
          continuous_const))).prodMk hc1)
    refine hcont.continuousOn.congr ?_
    rintro q ⟨-, hq2, -⟩
    exact hinv q (hq2.trans hρ).le
  · have h1 : IsOpen (N ∩ {x : S3 | ‖z₂ (x : R4)‖ < ρ}) :=
      hNo.inter (isOpen_lt hz₂.norm continuous_const)
    have h2 : IsOpen (N ∩ G ⁻¹' {0}ᶜ) := hG.isOpen_inter_preimage hNo isOpen_compl_singleton
    convert h1.inter h2 using 1
    ext x
    simp only [hN, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff]
    tauto
  · have hc1 : Continuous fun q : ℂ × ℝ => q.1 + β j q.2 :=
      continuous_fst.add ((hβ j).comp continuous_snd)
    refine (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const).inter
      ((isOpen_lt hc1.norm continuous_const).inter ?_)
    exact isOpen_ne_fun (continuous_finsetProd _ fun k _ =>
      hc1.sub ((hβ k).comp continuous_snd)) continuous_const

/-! ### The double branched covering -/

/-- **A double covering of the 3-sphere branched along strands that wind around a great
circle.**  Let `β k`, for `k` in `Fin n`, be continuous maps of the line to the open unit disc,
pairwise distinct at every angle, which a full turn permutes: `β k (θ + 2π) = β (σ k) θ`.  The
points of the 3-sphere with complex coordinates `(r e^{iθ}, β k θ)` form a closed braid around
the great circle `z₁ = 0`, and the 3-sphere has a double covering branched along it: the space
of the square roots of a continuous function that vanishes exactly there. -/
theorem exists_isDoubleBranchedCover_strandSet (hβ : ∀ k, Continuous (β k))
    (hσ : ∀ k θ, β k (θ + 2 * Real.pi) = β (σ k) θ)
    (hinj : ∀ θ, Function.Injective fun k => β k θ) (hlt : ∀ k θ, ‖β k θ‖ < 1) :
    ∃ (M : Type) (_ : TopologicalSpace M) (p : M → S3),
      IsDoubleBranchedCover p (strandSet β) := by
  obtain ⟨ρ₀, hρ₀1, hρ₀⟩ := exists_norm_strand_le hβ hσ hlt
  have hρ₀ρ : ρ₀ < (ρ₀ + 1) / 2 := by linarith
  have hρ : (ρ₀ + 1) / 2 < 1 := by linarith
  have hF : Continuous (strandFun β ((ρ₀ + 1) / 2)) :=
    continuous_strandFun hβ hσ (fun k θ => (hlt k θ).le) hρ
  have hzero : strandFun β ((ρ₀ + 1) / 2) ⁻¹' {0} = strandSet β := by
    ext x
    exact strandFun_eq_zero_iff hσ hρ₀ hρ₀ρ hρ x
  refine ⟨{q : S3 × ℂ // strandFun β ((ρ₀ + 1) / 2) q.1 = q.2 ^ 2}, inferInstance,
    fun y => y.1.1, ?_⟩
  rw [← hzero]
  refine isDoubleBranchedCover_sqrt hF fun b hb => ?_
  -- the strand through `b` and the chart along it
  obtain ⟨j, θ, hθ, hj⟩ := (strandFun_eq_zero_iff hσ hρ₀ hρ₀ρ hρ b).1 hb
  obtain ⟨e', hs, he'⟩ := exists_chart_strand hβ hρ j θ
  have hsub : e'.source ⊆ {x : S3 | 0 < (z₁ (x : R4) * Complex.exp (-(θ * Complex.I))).re} := by
    rw [hs]
    exact fun x hx => hx.1
  refine ⟨e', fun x => ∏ k ∈ Finset.univ.erase j, (z₂ (x : R4) - β k (angleFrom θ x)),
    ?_, ?_, fun x hx => ?_⟩
  · -- the point `b` lies in the domain of the chart
    have hz₁ : z₁ (b : R4) ≠ 0 := by
      intro h0
      have h := sq_add_sq_of_mem_sphere b
      rw [h0, norm_zero, hj] at h
      nlinarith [hlt j θ, norm_nonneg (β j θ)]
    have hturn : z₁ (b : R4) * Complex.exp (-(θ * Complex.I)) = (‖z₁ (b : R4)‖ : ℂ) := by
      conv_lhs => rw [hθ]
      rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    have hangle : angleFrom θ b = θ := by
      rw [angleFrom, hturn, Complex.arg_ofReal_of_nonneg (norm_nonneg _), zero_add]
    rw [hs]
    refine ⟨?_, ?_, ?_⟩
    · rw [hturn, Complex.ofReal_re]
      exact norm_pos_iff.2 hz₁
    · rw [hj]
      exact (hρ₀ j θ).trans_lt hρ₀ρ
    · rw [hangle, hj]
      refine Finset.prod_ne_zero_iff.2 fun k hk => sub_ne_zero.2 fun h => ?_
      exact (Finset.ne_of_mem_erase hk) (hinj θ h).symm
  · exact (continuousOn_finsetProd _ fun k _ =>
      ((continuous_z₂.comp continuous_subtype_val).continuousOn.sub
        ((hβ k).comp_continuousOn (continuousOn_angleFrom θ)))).mono hsub
  · rw [hs] at hx
    obtain ⟨-, hx2, hx3⟩ := hx
    refine ⟨hx3, ?_⟩
    rw [strandFun_eq hσ _ (norm_mul_exp_angleFrom θ x), he',
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [cutoff_eq_one hρ hx2.le, one_smul]

end BranchedCover
