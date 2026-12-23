import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# The growth of `F ∣[k] g` for `g ∈ SL(2, ℝ)`

* `exists_norm_slash_le`: if `F` is bounded by a multiple of `max 1 (1 / y ^ k)`, then `F ∣[k] g` is
  bounded by a polynomial in `|x|`, `y` and `1 / y`.
* `isBoundedAt_of_isBigO`: a `Γ`-invariant function of subexponential growth, locally uniformly in
  `x`, is bounded at the cusps of `Γ`.
* `exists_lt_norm_slash`: for irrational `α` the slash of `E₄` by `(α, -1; 1, 0)` is unbounded on
  every horizontal line.
-/

open UpperHalfPlane hiding I
open Complex Filter Asymptotics Function.Periodic ModularForm OnePoint
open Matrix.SpecialLinearGroup (mapGL toGL)
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped Real Manifold MatrixGroups Topology ModularForm

noncomputable section

namespace ComplementaryLemmas

/-! ### Polynomial bounds -/

lemma norm_denom_le (g : SL(2, ℝ)) (z : ℍ) :
    ‖denom g z‖ ≤ (1 + |g 0 0| + |g 0 1| + |g 1 0| + |g 1 1|) * (1 + |z.re| + z.im + z.im⁻¹) := by
  have hy := z.im_pos
  have hd : denom g z = g 1 0 * z + g 1 1 := rfl
  have hz : ‖(z : ℂ)‖ ≤ |z.re| + z.im := by
    simpa [abs_of_pos hy] using Complex.norm_le_abs_re_add_abs_im (z : ℂ)
  have hu : 0 < z.im⁻¹ := inv_pos.mpr hy
  calc ‖denom g z‖ ≤ |g 1 0| * ‖(z : ℂ)‖ + |g 1 1| := by
        rw [hd]
        refine (norm_add_le _ _).trans (by rw [norm_mul]; simp)
    _ ≤ |g 1 0| * (|z.re| + z.im) + |g 1 1| := by gcongr
    _ ≤ _ := by
      nlinarith [abs_nonneg z.re, abs_nonneg (g 0 0), abs_nonneg (g 0 1), abs_nonneg (g 1 0),
        abs_nonneg (g 1 1), mul_nonneg (abs_nonneg (g 0 0)) (abs_nonneg z.re),
        mul_nonneg (abs_nonneg (g 0 1)) (abs_nonneg z.re),
        mul_nonneg (abs_nonneg (g 1 0)) (abs_nonneg z.re),
        mul_nonneg (abs_nonneg (g 1 1)) (abs_nonneg z.re),
        mul_nonneg (abs_nonneg (g 0 0)) hy.le, mul_nonneg (abs_nonneg (g 0 1)) hy.le,
        mul_nonneg (abs_nonneg (g 1 0)) hy.le, mul_nonneg (abs_nonneg (g 1 1)) hy.le,
        mul_nonneg (abs_nonneg (g 0 0)) hu.le, mul_nonneg (abs_nonneg (g 0 1)) hu.le,
        mul_nonneg (abs_nonneg (g 1 0)) hu.le, mul_nonneg (abs_nonneg (g 1 1)) hu.le]

lemma one_le_norm_denom_mul (g : SL(2, ℝ)) (z : ℍ) :
    1 ≤ ‖denom g z‖ * ((1 + |g 0 0| + |g 0 1| + |g 1 0| + |g 1 1|) *
      (1 + |z.re| + z.im + z.im⁻¹) ^ 2) := by
  have hy := z.im_pos
  have hd : denom g z = g 1 0 * z + g 1 1 := rfl
  have hre : |g 1 0 * z.re + g 1 1| ≤ ‖denom g z‖ := by
    simpa [hd] using Complex.abs_re_le_norm (denom g z)
  have him : |g 1 0| * z.im ≤ ‖denom g z‖ := by
    simpa [hd, abs_mul, abs_of_pos hy] using Complex.abs_im_le_norm (denom g z)
  have hdet : g 0 0 * (g 1 0 * z.re + g 1 1) - g 1 0 * (g 0 0 * z.re + g 0 1) = 1 := by
    have := Matrix.det_fin_two (g : Matrix (Fin 2) (Fin 2) ℝ)
    rw [g.det_coe] at this
    linear_combination -this
  have h1 : 1 ≤ |g 0 0| * |g 1 0 * z.re + g 1 1| + |g 1 0| * (|g 0 0| * |z.re| + |g 0 1|) := by
    calc (1 : ℝ) = |g 0 0 * (g 1 0 * z.re + g 1 1) - g 1 0 * (g 0 0 * z.re + g 0 1)| := by
          rw [hdet, abs_one]
      _ ≤ |g 0 0 * (g 1 0 * z.re + g 1 1)| + |g 1 0 * (g 0 0 * z.re + g 0 1)| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul]
        gcongr
        exact (abs_add_le _ _).trans (by rw [abs_mul])
  set n := ‖denom g z‖
  set u := z.im⁻¹
  have hu : 0 < u := inv_pos.mpr hy
  have hc : |g 1 0| ≤ n * u := by
    rw [← div_eq_mul_inv, le_div_iff₀ hy]
    exact him
  have hn : 0 ≤ n := norm_nonneg _
  calc (1 : ℝ) ≤ _ := h1
    _ ≤ |g 0 0| * n + n * u * (|g 0 0| * |z.re| + |g 0 1|) := by gcongr
    _ = n * (|g 0 0| * (1 + |z.re| * u) + |g 0 1| * u) := by ring
    _ ≤ n * ((1 + |g 0 0| + |g 0 1| + |g 1 0| + |g 1 1|) * (1 + |z.re| + z.im + u) ^ 2) := by
      gcongr
      have h2 : 1 + |z.re| * u ≤ (1 + |z.re| + z.im + u) ^ 2 := by
        nlinarith [abs_nonneg z.re, mul_nonneg (abs_nonneg z.re) hu.le,
          mul_nonneg (abs_nonneg z.re) hy.le, mul_nonneg hu.le hy.le, sq_nonneg |z.re|]
      have h3 : u ≤ (1 + |z.re| + z.im + u) ^ 2 := by
        nlinarith [abs_nonneg z.re, mul_nonneg (abs_nonneg z.re) hu.le,
          mul_nonneg (abs_nonneg z.re) hy.le, mul_nonneg hu.le hy.le, sq_nonneg |z.re|]
      nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (g 0 0)),
        mul_le_mul_of_nonneg_left h3 (abs_nonneg (g 0 1)),
        mul_nonneg (abs_nonneg (g 1 0)) (sq_nonneg (1 + |z.re| + z.im + u)),
        mul_nonneg (abs_nonneg (g 1 1)) (sq_nonneg (1 + |z.re| + z.im + u)),
        sq_nonneg (1 + |z.re| + z.im + u)]

/-- If `F` is bounded by a multiple of `max 1 (1 / y ^ k)`, as a modular form of weight `k` is, then
`F ∣[k] g` is bounded by a polynomial in `|x|`, `y` and `1 / y`. -/
lemma exists_norm_slash_le {F : ℍ → ℂ} {k : ℕ} {C : ℝ}
    (hC : ∀ z : ℍ, ‖F z‖ ≤ C * max 1 (1 / z.im ^ k)) (g : SL(2, ℝ)) :
    ∃ K, ∀ z : ℍ, ‖(F ∣[(k : ℤ)] toGL g) z‖ ≤
      K * (1 + |z.re| + z.im + z.im⁻¹) ^ (5 * k) := by
  have hC0 : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC UpperHalfPlane.I)) (by positivity)
  set M := 1 + |g 0 0| + |g 0 1| + |g 1 0| + |g 1 1|
  have hM : 1 ≤ M := by
    have := abs_nonneg (g 0 0)
    have := abs_nonneg (g 0 1)
    have := abs_nonneg (g 1 0)
    have := abs_nonneg (g 1 1)
    simp only [M]
    linarith
  refine ⟨C * ((1 + M ^ 2) * M) ^ k, fun z ↦ ?_⟩
  have hy := z.im_pos
  have hu : 0 < z.im⁻¹ := inv_pos.mpr hy
  set B := 1 + |z.re| + z.im + z.im⁻¹ with hB
  have hB1 : 1 ≤ B := by linarith [abs_nonneg z.re]
  have hBu : z.im⁻¹ ≤ B := by linarith [abs_nonneg z.re]
  have hn : 0 < ‖denom g z‖ := norm_pos_iff.mpr (denom_ne_zero _ z)
  have hn1 : ‖denom g z‖ ≤ M * B := norm_denom_le g z
  have hn2 : ‖denom g z‖⁻¹ ≤ M * B ^ 2 :=
    (inv_le_iff_one_le_mul₀' hn).mpr (one_le_norm_denom_mul g z)
  clear_value M B
  have hval : (F ∣[(k : ℤ)] toGL g) z = F (g • z) * (denom g z ^ k)⁻¹ := by
    rw [slash_apply]
    simp [UpperHalfPlane.σ]
    rfl
  have him : (g • z).im⁻¹ ≤ M ^ 2 * B ^ 3 := by
    have h1 : (g • z).im = z.im / ‖denom g z‖ ^ 2 := by
      have := UpperHalfPlane.im_smul_eq_div_normSq (toGL g) z
      rw [Complex.normSq_eq_norm_sq] at this
      exact this.trans (by simp)
    rw [h1, inv_div, div_eq_mul_inv]
    calc ‖denom g z‖ ^ 2 * z.im⁻¹ ≤ (M * B) ^ 2 * B := by gcongr
      _ = M ^ 2 * B ^ 3 := by ring
  have hmax : max 1 (1 / (g • z).im ^ k) ≤ ((1 + M ^ 2) * B ^ 3) ^ k := by
    have hB3 : 1 ≤ B ^ 3 := one_le_pow₀ hB1
    refine max_le (one_le_pow₀ (by nlinarith [sq_nonneg M])) ?_
    rw [one_div, ← inv_pow]
    refine pow_le_pow_left₀ (inv_nonneg.mpr (g • z).im_pos.le) (him.trans ?_) k
    nlinarith [sq_nonneg M]
  calc ‖(F ∣[(k : ℤ)] toGL g) z‖
      = ‖F (g • z)‖ * ‖denom g z‖⁻¹ ^ k := by
        rw [hval, norm_mul, norm_inv, norm_pow, inv_pow]
    _ ≤ C * ((1 + M ^ 2) * B ^ 3) ^ k * (M * B ^ 2) ^ k := by
      gcongr
      exact (hC _).trans (by gcongr)
    _ = C * ((1 + M ^ 2) * M) ^ k * B ^ (5 * k) := by
      rw [pow_mul, mul_assoc C, mul_assoc C, ← mul_pow, ← mul_pow]
      ring

/-! ### Functions with a real period -/

/-- A function on `ℍ` with a real period, extended to `ℂ`, has that period. -/
lemma periodic_comp_ofComplex {G : ℍ → ℂ} {w : ℝ} (hper : ∀ z : ℍ, G (w +ᵥ z) = G z) :
    Function.Periodic (G ∘ ofComplex) w := by
  intro z
  by_cases hz : 0 < z.im
  · have hz' : 0 < (z + w).im := by simpa using hz
    rw [Function.comp_apply, Function.comp_apply, ofComplex_apply_of_im_pos hz,
      ofComplex_apply_of_im_pos hz', ← hper ⟨z, hz⟩]
    congr 1
    ext
    simp [add_comm]
  · have hz' : ¬ 0 < (z + w).im := by simpa using hz
    rw [Function.comp_apply, Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      ofComplex_apply_of_im_nonpos (not_lt.mp hz')]

/-- For a function with a real period a bound over one period holds everywhere. -/
lemma isBigO_of_periodic {G : ℍ → ℂ} {w : ℝ} (hw : 0 < w) (hper : ∀ z : ℍ, G (w +ᵥ z) = G z)
    {l : Filter ℝ} {φ : ℝ → ℝ}
    (h : G =O[comap UpperHalfPlane.im l ⊓ 𝓟 {z | |z.re| ≤ w}] fun z ↦ φ z.im) :
    G =O[comap UpperHalfPlane.im l] fun z ↦ φ z.im := by
  obtain ⟨c, hc⟩ := h.bound
  refine IsBigO.of_bound c ?_
  rw [eventually_inf_principal, eventually_comap] at hc
  rw [eventually_comap]
  filter_upwards [hc] with y hy z hz
  have hp : Function.Periodic (fun t : ℝ ↦ G (t +ᵥ z)) w := fun t ↦ by
    simp only [add_comm t w, ← vadd_vadd, hper]
  have h1 := hp.sub_int_mul_eq (x := 0) ⌊z.re / w⌋
  simp only [zero_sub, zero_vadd] at h1
  have h2 : |((-(⌊z.re / w⌋ * w)) +ᵥ z : ℍ).re| ≤ w := by
    have h3 := Int.floor_le (z.re / w)
    have h4 := Int.lt_floor_add_one (z.re / w)
    rw [le_div_iff₀ hw] at h3
    rw [div_lt_iff₀ hw] at h4
    rw [vadd_re, abs_le]
    constructor <;> linarith
  have h5 := hy _ (by rw [vadd_im, hz]) h2
  rwa [h1, vadd_im] at h5

/-- A holomorphic function with real period `w` that is `O(e^{πy/w})` at `∞` is bounded there: in
`q = e^{2πiz/w}` its singularity at `0` is removable. -/
lemma isBoundedAtImInfty_of_periodic {G : ℍ → ℂ} (hG : MDiff G) {w : ℝ} (hw : 0 < w)
    (hper : Function.Periodic (G ∘ ofComplex) w)
    (hgr : G =O[atImInfty] fun z ↦ Real.exp (π / w * z.im)) : IsBoundedAtImInfty G := by
  set F := Function.Periodic.cuspFunction w (G ∘ ofComplex) with hF
  have hd : ∀ᶠ q in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ F q :=
    hper.eventually_differentiableAt_cuspFunction_nhds_ne_zero hw
      (eventually_of_mem (preimage_mem_comap (Ioi_mem_atTop 0))
        fun z hz ↦ UpperHalfPlane.mdifferentiableAt_iff.mp (hG ⟨z, hz⟩))
  have hO : F =O[𝓝[≠] 0] fun q ↦ ‖q‖ ^ (-(1 / 2) : ℝ) := by
    have h1 := (hgr.comp_tendsto tendsto_comap_im_ofComplex).comp_tendsto (invQParam_tendsto hw)
    refine h1.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      rw [hF, cuspFunction_eq_of_nonzero _ _ hq]
      rfl
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hq1
      have hpos := im_invQParam_pos_of_norm_lt_one hw (mem_ball_zero_iff.mp hq1) hq
      rw [Function.comp_apply, Function.comp_apply, ofComplex_apply_of_im_pos hpos]
      change Real.exp (π / w * (invQParam w q).im) = _
      rw [im_invQParam, Real.rpow_def_of_pos (norm_pos_iff.mpr hq)]
      congr 1
      field_simp
  have hinv : (fun q : ℂ ↦ ‖q‖ ^ (-(1 / 2) : ℝ)) =o[𝓝[≠] 0] fun q ↦ (q - 0)⁻¹ := by
    have h0 : (fun q : ℂ ↦ ‖q‖ ^ (1 / 2 : ℝ)) =o[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
      refine (isLittleO_one_iff ℝ).mpr (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
      have : Continuous fun q : ℂ ↦ ‖q‖ ^ (1 / 2 : ℝ) :=
        continuous_norm.rpow_const fun _ ↦ .inr (by norm_num)
      simpa using this.tendsto 0
    have h2 : (fun q : ℂ ↦ ‖q‖ ^ (-(1 / 2) : ℝ)) =o[𝓝[≠] 0] fun q ↦ ‖(q - 0)⁻¹‖ := by
      refine (h0.mul_isBigO (isBigO_refl (fun q : ℂ ↦ ‖q‖⁻¹) _)).congr' ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with q hq
        rw [← Real.rpow_neg_one, ← Real.rpow_add (norm_pos_iff.mpr hq)]
        norm_num
      · exact .of_forall fun q ↦ by simp
    exact h2.of_norm_right
  have h1 : (fun _ : ℂ ↦ F 0) =o[𝓝[≠] 0] fun q ↦ (q - 0)⁻¹ := by
    refine isLittleO_const_left.mpr (.inr ?_)
    simpa [Function.comp_def] using tendsto_norm_cobounded_atTop.comp
      (Filter.tendsto_inv₀_nhdsNE_zero (α := ℂ))
  have ht := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_isLittleO hd
    ((hO.trans_isLittleO hinv).sub h1)
  have h2 := ht.comp ((qParam_tendsto hw).comp tendsto_coe_atImInfty)
  have h3 : (F ∘ Function.Periodic.qParam w ∘ UpperHalfPlane.coe) = G := by
    funext z
    simp [hF, eq_cuspFunction hw.ne' hper]
  rw [h3] at h2
  exact h2.isBigO_one ℝ

/-! ### The cusps of a subgroup of `SL(2, ℝ)` -/

lemma slash_upperRightHom_apply (G : ℍ → ℂ) (k : ℤ) (t : ℝ) (z : ℍ) :
    (G ∣[k] upperRightHom t) z = G (t +ᵥ z) := by
  have h : upperRightHom t • z = t +ᵥ z := by
    ext
    simp [σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
  rw [slash_apply, h]
  simp [σ, denom, Matrix.GeneralLinearGroup.val_det_apply]

/-- If `F` is invariant under `Γ` and `h` takes `∞` to a cusp of `Γ`, then `F ∣[k] h` has a real
period. -/
lemma exists_period_slash {Γ : Subgroup SL(2, ℝ)} {k : ℤ} {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Γ, F ∣[k] toGL γ = F) (h : SL(2, ℝ)) (hc : IsCusp (toGL h • ∞) (Γ.map toGL)) :
    ∃ w : ℝ, 0 < w ∧ ∀ z : ℍ, (F ∣[k] toGL h) (w +ᵥ z) = (F ∣[k] toGL h) z := by
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hp, hfix⟩ := hc
  set G := F ∣[k] toGL h with hG
  set p : GL (Fin 2) ℝ := (toGL h)⁻¹ * toGL γ * toGL h with hp_def
  have hpp : p.IsParabolic := by simpa [hp_def] using hp
  have hp10 : p 1 0 = 0 := by
    rw [← smul_infty_eq_self_iff, hp_def, mul_smul, mul_smul, hfix, inv_smul_smul]
  have hdet : p.det = 1 := by
    simp [hp_def]
  have hGp : G ∣[k] p = G := by
    rw [hG, hp_def, ← SlashAction.slash_mul, mul_assoc, mul_inv_cancel_left, SlashAction.slash_mul,
      hF γ hγ]
  have hGp2 : G ∣[k] (p ^ 2) = G := by rw [sq, SlashAction.slash_mul, hGp, hGp]
  obtain ⟨x, hx, hxp⟩ : ∃ x : ℝ, x ≠ 0 ∧ p ^ 2 = upperRightHom x := by
    rcases (Matrix.GeneralLinearGroup.isParabolic_iff_of_upperTriangular_of_det (.inl hdet)
      hp10).mp hpp with ⟨x, hx, h⟩ | ⟨x, hx, h⟩ <;>
    refine ⟨x + x, by simpa using hx, ?_⟩
    · rw [h, sq, AddChar.map_add_eq_mul]
    · rw [h, neg_sq, sq, AddChar.map_add_eq_mul]
  have hper (z : ℍ) : G (x +ᵥ z) = G z := by
    rw [← slash_upperRightHom_apply G k, ← hxp, hGp2]
  rcases hx.lt_or_gt with hx | hx
  · exact ⟨-x, neg_pos.mpr hx, fun z ↦ by rw [← hper, vadd_vadd, add_neg_cancel, zero_vadd]⟩
  · exact ⟨x, hx, hper⟩

/-- The matrix `(x, -1; 1, 0)`, which takes `∞` to `x`. -/
def inftyTo (x : ℝ) : SL(2, ℝ) := ⟨!![x, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

lemma coe_inftyTo (x : ℝ) : (inftyTo x : Matrix (Fin 2) (Fin 2) ℝ) = !![x, -1; 1, 0] := rfl

lemma inftyTo_smul_infty (x : ℝ) : toGL (inftyTo x) • (∞ : OnePoint ℝ) = x := by
  have h : toGL (inftyTo x) 0 0 = x ∧ toGL (inftyTo x) 1 0 = 1 := ⟨rfl, rfl⟩
  simp [h, smul_infty_eq_ite]

lemma denom_inftyTo (x : ℝ) (z : ℍ) : denom (toGL (inftyTo x)) z = z := by
  have h : toGL (inftyTo x) 1 0 = 1 ∧ toGL (inftyTo x) 1 1 = 0 := ⟨rfl, rfl⟩
  simp [h, denom]

lemma im_inftyTo_smul (x : ℝ) (z : ℍ) : (toGL (inftyTo x) • z).im = z.im / normSq z := by
  rw [UpperHalfPlane.im_smul_eq_div_normSq, denom_inftyTo]
  simp

lemma re_inftyTo_smul (x : ℝ) (z : ℍ) : (toGL (inftyTo x) • z).re = x - z.re / normSq z := by
  have h : ((toGL (inftyTo x) • z : ℍ) : ℂ) = x - (z : ℂ)⁻¹ := by
    have h : toGL (inftyTo x) 0 0 = x ∧ toGL (inftyTo x) 0 1 = -1 := ⟨rfl, rfl⟩
    have := z.ne_zero
    rw [UpperHalfPlane.coe_smul_of_det_pos (by simp), num, denom_inftyTo]
    simp [h]
    field_simp
    ring
  rw [← coe_re, h]
  simp

/-- If `F` grows subexponentially towards the real axis, near `x`, then its slash by `(x, -1; 1, 0)`
grows subexponentially towards `∞`. -/
lemma isBigO_slash_inftyTo {F : ℍ → ℂ} {R C : ℝ} (hR : 0 ≤ R) (hC : 0 < C) (x : ℝ) (k : ℤ)
    (hF : F =O[comap UpperHalfPlane.im (𝓝[>] 0) ⊓ 𝓟 {z | |z.re| ≤ |x| + R}]
      fun z : ℍ ↦ Real.exp (C / z.im)) :
    (F ∣[k] toGL (inftyTo x)) =O[atImInfty ⊓ 𝓟 {z | |z.re| ≤ R}]
      fun z : ℍ ↦ Real.exp (2 * C * z.im) := by
  have hy : ∀ᶠ z : ℍ in atImInfty ⊓ 𝓟 {z | |z.re| ≤ R}, 1 ≤ z.im ∧ |z.re| ≤ R := by
    filter_upwards [mem_inf_of_left ((eventually_ge_atTop (1 : ℝ)).comap UpperHalfPlane.im),
      mem_inf_of_right (mem_principal_self _)] with z hz hx using ⟨hz, hx⟩
  have hN (z : ℍ) : normSq (z : ℂ) = z.re ^ 2 + z.im ^ 2 := by
    rw [normSq_apply, coe_re, coe_im]
    ring
  have ht : Tendsto (fun z : ℍ ↦ toGL (inftyTo x) • z) (atImInfty ⊓ 𝓟 {z | |z.re| ≤ R})
      (comap UpperHalfPlane.im (𝓝[>] 0) ⊓ 𝓟 {z | |z.re| ≤ |x| + R}) := by
    refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
    · refine tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
        ⟨squeeze_zero (fun z ↦ (toGL (inftyTo x) • z).im_pos.le) (fun z ↦ ?_)
          ((tendsto_inv_atTop_zero.comp tendsto_comap).mono_left inf_le_left),
          .of_forall fun z ↦ (toGL (inftyTo x) • z).im_pos⟩)
      have := z.im_pos
      rw [Function.comp_apply, im_inftyTo_smul, hN, Function.comp_apply, ← one_div,
        div_le_div_iff₀ (by positivity) this]
      nlinarith [sq_nonneg z.re]
    · filter_upwards [hy] with z hz
      rw [re_inftyTo_smul]
      refine (abs_sub _ _).trans ?_
      gcongr
      have h1 : 1 ≤ normSq (z : ℂ) := by
        rw [hN]
        nlinarith [hz.1, sq_nonneg z.re]
      rw [abs_div, abs_of_pos (zero_lt_one.trans_le h1)]
      exact (div_le_self (abs_nonneg _) h1).trans hz.2
  have h1 := hF.comp_tendsto ht
  have h2 : (fun z : ℍ ↦ Real.exp (C / (toGL (inftyTo x) • z).im))
      =O[atImInfty ⊓ 𝓟 {z | |z.re| ≤ R}] fun z : ℍ ↦ Real.exp (C * z.im) := by
    refine IsBigO.of_bound (Real.exp (C * R ^ 2)) ?_
    filter_upwards [hy] with z hz
    have := z.im_pos
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_add, Real.exp_le_exp, im_inftyTo_smul, hN, div_div_eq_mul_div, div_le_iff₀ this]
    have h3 : z.re ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [(abs_le.mp hz.2).1]) (abs_le.mp hz.2).2
    nlinarith [mul_le_mul_of_nonneg_left h3 hC.le, mul_nonneg hC.le (sq_nonneg R), hz.1,
      mul_nonneg (mul_nonneg hC.le (sq_nonneg R)) (sub_nonneg.mpr hz.1)]
  have h3 : (fun z : ℍ ↦ (z : ℂ) ^ (-k)) =O[atImInfty ⊓ 𝓟 {z | |z.re| ≤ R}]
      fun z : ℍ ↦ Real.exp (C * z.im) := by
    set n := k.natAbs
    refine IsBigO.of_bound (n.factorial / C ^ n * Real.exp (C * R)) ?_
    filter_upwards [hy] with z hz
    have h4 : 1 ≤ ‖(z : ℂ)‖ := hz.1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm z))
    have h5 : ‖(z : ℂ)‖ ≤ R + z.im := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [coe_re, coe_im, abs_of_pos z.im_pos]
      linarith [hz.2]
    have h6 : (C * (R + z.im)) ^ n / n.factorial ≤ Real.exp (C * (R + z.im)) :=
      Real.pow_div_factorial_le_exp _ (by have := z.im_pos; positivity) n
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_zpow]
    calc ‖(z : ℂ)‖ ^ (-k) ≤ ‖(z : ℂ)‖ ^ (n : ℤ) := zpow_le_zpow_right₀ h4 (by omega)
      _ ≤ (R + z.im) ^ n := by
        rw [zpow_natCast]
        gcongr
      _ = n.factorial / C ^ n * ((C * (R + z.im)) ^ n / n.factorial) := by
        rw [mul_pow]
        field_simp
      _ ≤ n.factorial / C ^ n * Real.exp (C * (R + z.im)) := by gcongr
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
  refine ((h1.trans h2).mul h3).congr_left ?_ |>.congr_right ?_
  · intro z
    rw [slash_apply, denom_inftyTo]
    simp [σ]
  · intro z
    rw [← Real.exp_add]
    ring_nf

/-- A holomorphic function on `ℍ` that is invariant under `Γ` in weight `k` and of subexponential
growth, locally uniformly in `x`, is bounded at every cusp of `Γ`. -/
theorem isBoundedAt_of_isBigO {Γ : Subgroup SL(2, ℝ)} {k : ℤ} {F : ℍ → ℂ} (hol : MDiff F)
    (hF : ∀ γ ∈ Γ, F ∣[k] toGL γ = F)
    (hgr : ∀ C : ℝ, 0 < C → ∀ R : ℝ,
      (F =O[atImInfty ⊓ 𝓟 {z | |z.re| ≤ R}] fun z : ℍ ↦ Real.exp (C * z.im)) ∧
        F =O[comap UpperHalfPlane.im (𝓝[>] 0) ⊓ 𝓟 {z | |z.re| ≤ R}]
          fun z : ℍ ↦ Real.exp (C / z.im))
    {c : OnePoint ℝ} (hc : IsCusp c (Γ.map toGL)) : c.IsBoundedAt F k := by
  have key (h : SL(2, ℝ)) (hh : toGL h • ∞ = c) (hgr : ∀ C : ℝ, 0 < C → ∀ R : ℝ, 0 ≤ R →
      (F ∣[k] toGL h) =O[atImInfty ⊓ 𝓟 {z | |z.re| ≤ R}] fun z : ℍ ↦ Real.exp (C * z.im)) :
      c.IsBoundedAt F k := by
    rw [OnePoint.isBoundedAt_iff hh]
    obtain ⟨w, hw, hper⟩ := exists_period_slash hF h (hh ▸ hc)
    exact isBoundedAtImInfty_of_periodic (hol.slash _ _) hw (periodic_comp_ofComplex hper)
      (isBigO_of_periodic hw hper (φ := fun y ↦ Real.exp (π / w * y))
        (hgr _ (by positivity) w hw.le))
  induction c using OnePoint.rec with
  | infty => exact key 1 (by simp) fun C hC R _ ↦ by simpa using (hgr C hC R).1
  | coe x =>
    refine key (inftyTo x) (inftyTo_smul_infty x) fun C hC R hR ↦ ?_
    have h := isBigO_slash_inftyTo hR (half_pos hC) x k (hgr _ (half_pos hC) _).2
    rwa [mul_div_cancel₀ C two_ne_zero] at h

/-! ### The Eisenstein series of weight 4 seen from an irrational point -/

lemma tendsto_E₄ : Tendsto ⇑E₄ atImInfty (𝓝 1) := by
  have hΓ := one_mem_strictPeriods_SL
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex E₄ hΓ
  have h1 : valueAtInfty ⇑E₄ = 1 := by
    rw [← qExpansion_coeff_zero one_pos
      (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos hΓ) hper]
    exact EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩
  have h2 := hper.tendsto_at_I_inf one_pos
    (eventually_of_mem (preimage_mem_comap (Ioi_mem_atTop 0))
      fun z hz ↦ UpperHalfPlane.mdifferentiableAt_iff.mp (ModularFormClass.holo E₄ ⟨z, hz⟩))
    ((ModularFormClass.bdd_at_infty E₄).comp_tendsto tendsto_comap_im_ofComplex)
  have h3 : Function.Periodic.cuspFunction 1 (⇑E₄ ∘ ofComplex) 0 = 1 := by
    rw [← h1]
    exact cuspFunction_apply_zero one_pos
      (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos hΓ) hper
  rw [h3] at h2
  simpa [Function.comp_def] using h2.comp tendsto_coe_atImInfty

/-- For irrational `α` the slash of `E₄` by `(α, -1; 1, 0)` is unbounded on every horizontal line:
if `p / q` is close to `α`, it is large at `z = q / (qα - p) + iA`. -/
theorem exists_lt_norm_slash {α : ℝ} (hα : Irrational α) {A : ℝ} (hA : 0 < A) (K : ℝ) :
    ∃ z : ℍ, z.im = A ∧ K < ‖(⇑E₄ ∣[(4 : ℤ)] toGL (inftyTo α)) z‖ := by
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp (tendsto_E₄.norm.eventually_const_lt
    (show (1 / 2 : ℝ) < ‖(1 : ℂ)‖ by norm_num))
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (max (Y * A) (2 * K * A ^ 4)))
  have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hnY : Y * A < n := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn
  have hnK : 2 * K * A ^ 4 < n := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn
  obtain ⟨r, hr, -⟩ := Real.exists_rat_abs_sub_le_and_den_le α (n := n) (by exact_mod_cast hn0)
  have hq : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  set ε : ℝ := r.den * α - r.num with hε
  have hεr : ε = r.den * (α - r) := by
    rw [show (r : ℝ) = r.num / r.den by exact_mod_cast (Rat.num_div_den r).symm]
    field_simp
    exact hε
  have hε1 : |ε| * (n + 1) ≤ 1 := by
    rw [hεr, abs_mul, abs_of_pos hq]
    calc r.den * |α - r| * (n + 1) ≤ r.den * (1 / ((n + 1) * r.den)) * (n + 1) := by gcongr
      _ = 1 := by field_simp
  have hε0 : ε ≠ 0 := by
    rw [hεr]
    exact mul_ne_zero hq.ne' (sub_ne_zero.mpr fun h ↦ hα ⟨r, h.symm⟩)
  have hε2 : n ≤ 1 / ε ^ 2 := by
    have h0 : 0 < |ε| := abs_pos.mpr hε0
    rw [← sq_abs, le_div_iff₀ (by positivity)]
    have h1 : |ε| ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hε1 h0.le]
  have hcop : IsCoprime (r.den : ℤ) (-r.num) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using r.reduced.symm)).neg_right
  obtain ⟨γ, hγ⟩ := hcop.exists_SL2_row 1
  let z : ℍ := ⟨r.den / ε + A * I, by simpa using hA⟩
  have hzim : z.im = A := by simp [z, UpperHalfPlane.im]
  refine ⟨z, hzim, ?_⟩
  set g := mapGL ℝ γ * toGL (inftyTo α) with hg
  have hslash : (⇑E₄ ∣[(4 : ℤ)] toGL (inftyTo α)) = ⇑E₄ ∣[(4 : ℤ)] g := by
    rw [SlashAction.slash_mul,
      SlashInvariantForm.slash_action_eqn E₄ _ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)]
  have hg10 : g 1 0 = ε := by
    simp [hg, Matrix.mul_apply, Fin.sum_univ_two, coe_inftyTo, hγ, hε]
    ring
  have hg11 : g 1 1 = -r.den := by
    simp [hg, Matrix.mul_apply, Fin.sum_univ_two, coe_inftyTo, hγ]
  have hden : denom g z = ε * A * I := by
    have : (ε : ℂ) ≠ 0 := by exact_mod_cast hε0
    simp only [denom, hg10, hg11, z]
    field_simp
    push_cast
    ring
  have hdet : g.det = 1 := by
    simp [hg]
  have him : (g • z).im = 1 / (ε ^ 2 * A) := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq, hden, hzim, hdet]
    simp [normSq_apply]
    field_simp
  have h1 : 1 / 2 < ‖E₄ (g • z)‖ := by
    refine hY _ ?_
    rw [him, ← div_div, le_div_iff₀ hA]
    exact hnY.le.trans hε2
  have h2 : ‖(⇑E₄ ∣[(4 : ℤ)] g) z‖ = ‖E₄ (g • z)‖ * ((1 / ε ^ 2) ^ 2 / A ^ 4) := by
    rw [slash_apply, hden, hdet]
    simp [σ, hdet, abs_of_pos hA]
    left
    rw [mul_pow, mul_inv, div_eq_mul_inv, ← pow_mul, (by decide : Even 4).pow_abs]
  rw [hslash, h2]
  calc K < n / (2 * A ^ 4) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
    _ ≤ 1 / 2 * ((1 / ε ^ 2) ^ 2 / A ^ 4) := by
      have : (n : ℝ) ≤ (1 / ε ^ 2) ^ 2 := by nlinarith
      rw [div_mul_div_comm, one_mul]
      gcongr
    _ ≤ ‖E₄ (g • z)‖ * ((1 / ε ^ 2) ^ 2 / A ^ 4) := by gcongr

end ComplementaryLemmas
