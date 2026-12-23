/-
Two sheets above one, as four sheets in a window.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.LineWindow

/-!
# Four sheets over a tee

The relation `4Tu` is about a surface which consists of the four sheets `|x y| = 1` in a window.
There is an embedding of space which takes the upper two to parallel vertical planes, and the lower
two to one horizontal plane below them.  So the relation holds for two sheets above a third.

## Main results

* `RefinedNotions.EmbeddedLocal.isWindow_of_deriv_pos`: plane maps that increase along the horizontal
  lines and along the vertical ones.
* `RefinedNotions.EmbeddedLocal.exists_teeMap`: the embedding, and the segments between the sheets.
-/

open Set Function Metric FurtherNotions FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- A map of the plane which first moves the points along the horizontal lines and then along the
vertical ones, increasing on each of them, gives a window. -/
theorem isWindow_of_deriv_pos {a b : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (ha' : ∀ x y, 0 < deriv (fun x => a ⟨x, y⟩) x) (hb' : ∀ x y, 0 < deriv (fun y => b ⟨x, y⟩) y)
    {c : ℝ} (hc : c ≠ 0) : IsWindow univ fun q : ℂ × ℝ =>
      ((⟨a q.1, b ⟨a q.1, q.1.im⟩⟩ : ℂ), c * q.2) := by
  let E : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  have hE : ∀ p, E p = ⟨p.1, p.2⟩ := fun _ => rfl
  have hA : ContDiff ℝ ∞ fun z : ℂ => (⟨a z, z.im⟩ : ℂ) :=
    E.contDiff.comp (ha.prodMk Complex.imCLM.contDiff)
  have hF : ContDiff ℝ ∞ fun q : ℂ × ℝ => ((⟨a q.1, b ⟨a q.1, q.1.im⟩⟩ : ℂ), c * q.2) :=
    ((E.contDiff.comp (ha.prodMk (hb.comp hA))).comp contDiff_fst).prodMk
      (contDiff_const.mul contDiff_snd)
  refine ⟨hF, fun p q h => ?_, fun q => ?_, subset_univ _⟩
  · have h1 : a p.1 = a q.1 := congrArg (fun x => x.1.re) h
    have h2 : b ⟨a p.1, p.1.im⟩ = b ⟨a q.1, q.1.im⟩ := congrArg (fun x => x.1.im) h
    rw [h1] at h2
    have h3 : p.1.im = q.1.im := (strictMono_of_deriv_pos (hb' (a q.1))).injective h2
    have h4 : a ⟨p.1.re, q.1.im⟩ = a ⟨q.1.re, q.1.im⟩ := by rw [← h3]; exact h1.trans (by rw [h3])
    exact Prod.ext (Complex.ext ((strictMono_of_deriv_pos (ha' · q.1.im)).injective h4) h3)
      (mul_left_cancel₀ hc (congrArg Prod.snd h))
  · have ha1 := (ha.differentiable (by simp) q.1).hasFDerivAt
    have hb1 := (hb.differentiable (by simp) ⟨a q.1, q.1.im⟩).hasFDerivAt
    have hA1 := E.hasFDerivAt.comp q.1 (ha1.prodMk Complex.imCLM.hasFDerivAt)
    have hF1 := ((E.hasFDerivAt.comp q.1 (ha1.prodMk (hb1.comp q.1 hA1))).comp q
      hasFDerivAt_fst).prodMk (hasFDerivAt_snd.const_mul c)
    have ha2 : fderiv ℝ a q.1 (E (1, 0)) ≠ 0 := by
      have := ha1.comp_hasDerivAt q.1.re (E.hasFDerivAt.comp_hasDerivAt q.1.re
        ((hasDerivAt_id q.1.re).prodMk (hasDerivAt_const q.1.re q.1.im)))
      exact this.deriv ▸ (ha' q.1.re q.1.im).ne'
    have hb2 : fderiv ℝ b ⟨a q.1, q.1.im⟩ (E (0, 1)) ≠ 0 := by
      have := hb1.comp_hasDerivAt q.1.im (E.hasFDerivAt.comp_hasDerivAt q.1.im
        ((hasDerivAt_const q.1.im (a q.1)).prodMk (hasDerivAt_id q.1.im)))
      exact this.deriv ▸ (hb' (a q.1) q.1.im).ne'
    have hinj : Injective (fderiv ℝ (fun q : ℂ × ℝ =>
        ((⟨a q.1, b ⟨a q.1, q.1.im⟩⟩ : ℂ), c * q.2)) q : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h0 := (congrArg (· v) hF1.fderiv).symm.trans hv
      have h1 : fderiv ℝ a q.1 v.1 = 0 := congrArg (fun x => x.1.re) h0
      have h2 : fderiv ℝ b ⟨a q.1, q.1.im⟩ (E (fderiv ℝ a q.1 v.1, v.1.im)) = 0 :=
        congrArg (fun x => x.1.im) h0
      have h3 : c * v.2 = 0 := congrArg Prod.snd h0
      have h4 : E (fderiv ℝ a q.1 v.1, v.1.im) = v.1.im • E (0, 1) := by
        rw [h1, ← map_smul]
        simp
      rw [h4, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hb2] at h2
      have h5 : v.1 = v.1.re • E (1, 0) := by
        rw [← map_smul, hE]
        exact Complex.ext (by simp) (by simpa using h2)
      rw [h5, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left ha2] at h1
      exact Prod.ext (Complex.ext h1 h2) ((mul_eq_zero.1 h3).resolve_left hc)
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- A smooth positive function which is constant up to `1 / 8` and the identity from `1 / 4` on. -/
private theorem exists_slope {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 8) : ∃ m : ℝ → ℝ, ContDiff ℝ ∞ m ∧
    (∀ y, 0 < m y) ∧ (∀ y, 0 ≤ deriv m y) ∧ (∀ y, m y ≤ max σ y) ∧ (∀ y ≤ 1 / 8, m y = σ) ∧
      ∀ y, 1 / 4 ≤ y → m y = y := by
  let l : ℝ → ℝ := fun y => Real.smoothTransition (8 * y - 1)
  have hl : ContDiff ℝ ∞ l := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hl0 : ∀ y ≤ 1 / 8, l y = 0 := fun y hy => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hm : Monotone fun y => σ + l y * (y - σ) := fun x y hxy => by
    have h1 : l x ≤ l y := Real.smoothTransition.monotone (by linarith)
    have h2 : 0 ≤ l x := Real.smoothTransition.nonneg _
    rcases le_total y (1 / 8) with hy | hy
    · simp [hl0 y hy, hl0 x (hxy.trans hy)]
    · have := mul_nonneg (sub_nonneg.2 h1) (by linarith : 0 ≤ y - σ)
      have := mul_nonneg h2 (sub_nonneg.2 hxy)
      simp only
      linarith
  have h0 : ∀ y ≤ 1 / 8, σ + l y * (y - σ) = σ := fun y hy => by simp [hl0 y hy]
  refine ⟨_, contDiff_const.add (hl.mul (contDiff_id.sub contDiff_const)), fun y => ?_,
    fun y => hm.deriv_nonneg, fun y => ?_, h0, fun y hy => ?_⟩
  · exact hσ0.trans_le ((h0 _ (min_le_right y _)).symm.trans_le (hm (min_le_left y (1 / 8))))
  · have h1 : l y ≤ 1 := Real.smoothTransition.le_one _
    have h2 : 0 ≤ l y := Real.smoothTransition.nonneg _
    rw [id]
    rcases le_total y σ with hy | hy
    · exact le_max_of_le_left (by nlinarith)
    · exact le_max_of_le_right (by nlinarith)
  · simp [l, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 8 * y - 1)]

/-- A height of the point `(x, y)`: on each vertical line it increases, it vanishes on the lower
two of the sheets `|x y| = 1`, and it is a function of `y` from `1 / 8` on. -/
private theorem exists_height : ∃ B : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry B) ∧
    (∀ x y, 0 < deriv (B x) y) ∧ (∀ x y, |B x y| ≤ 1) ∧ (∀ x, ∀ y ≤ 0, |B x y| ≤ 1 / 2) ∧
    (∀ x, ∀ y ≤ 0, B x y = 0 ↔ (x * y) ^ 2 = 1) ∧ (∀ x, ∀ y > 0, 0 < B x y) ∧
    (∀ x y, B (-x) y = B x y) ∧ ∀ x x' y, 1 / 8 ≤ y → B x y = B x' y := by
  obtain ⟨φ, hφ, hφd, hφ1, hφ0, hφ2⟩ : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ y, 0 < deriv φ y) ∧
      (∀ y, |φ y| ≤ 1) ∧ φ 0 = 0 ∧ ∀ y, φ y ^ 2 = 1 - 1 / (1 + y ^ 2) := by
    refine ⟨fun y => Real.sin (Real.arctan y), Real.contDiff_sin.comp Real.contDiff_arctan,
      fun y => ?_, fun y => Real.abs_sin_le_one _, by simp, fun y => by
        rw [Real.sin_sq, Real.cos_sq_arctan]⟩
    rw [((Real.hasDerivAt_arctan y).sin).deriv]
    have := Real.cos_arctan_pos y
    positivity
  obtain ⟨ψ, hψ, hψ0, hψ1, hψe, hψ2⟩ : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, 0 < ψ x) ∧
      (∀ x, ψ x ≤ 1) ∧ (∀ x, ψ (-x) = ψ x) ∧ ∀ x, ψ x ^ 2 = 1 / (1 + x ^ 2) :=
    ⟨fun x => Real.cos (Real.arctan x), Real.contDiff_cos.comp Real.contDiff_arctan,
      Real.cos_arctan_pos, fun x => Real.cos_le_one _, fun x => by simp, Real.cos_sq_arctan⟩
  obtain ⟨μ, hμ, hμd, hμ0, hμ1, hμl, hμr⟩ : ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ (∀ y, 0 ≤ deriv μ y) ∧
      (∀ y, 0 ≤ μ y) ∧ (∀ y, μ y ≤ 1) ∧ (∀ y ≤ 0, μ y = 0) ∧ ∀ y, 1 / 8 ≤ y → μ y = 1 :=
    ⟨fun y => Real.smoothTransition (8 * y),
      Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id),
      fun y => Monotone.deriv_nonneg fun _ _ h => Real.smoothTransition.monotone (by linarith),
      fun y => Real.smoothTransition.nonneg _, fun y => Real.smoothTransition.le_one _,
      fun y hy => Real.smoothTransition.zero_of_nonpos (by linarith),
      fun y hy => Real.smoothTransition.one_of_one_le (by linarith)⟩
  have hpos : StrictMono φ := strictMono_of_deriv_pos hφd
  have hmix : ∀ x y, 0 ≤ μ y + (1 - μ y) * ψ x ∧ μ y + (1 - μ y) * ψ x ≤ 1 := fun x y => by
    constructor <;> nlinarith [hμ0 y, hμ1 y, hψ0 x, hψ1 x]
  refine ⟨fun x y => (φ y + (μ y + (1 - μ y) * ψ x)) / 2, ?_, fun x y => ?_, fun x y => ?_,
    fun x y hy => ?_, fun x y hy => ?_, fun x y hy => ?_, fun x y => ?_, fun x x' y hy => ?_⟩
  · exact ((hφ.comp contDiff_snd).add ((hμ.comp contDiff_snd).add ((contDiff_const.sub
      (hμ.comp contDiff_snd)).mul (hψ.comp contDiff_fst)))).div_const 2
  · have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasDerivAt f (deriv f y) y := fun hf =>
      (hf.differentiable (by simp) y).hasDerivAt
    have h := ((hd hφ).add ((hd hμ).add (((hd hμ).const_sub 1).mul_const (ψ x)))).div_const 2
    refine h.deriv ▸ half_pos ?_
    nlinarith [hφd y, hμd y, hψ1 x]
  · have h1 := abs_le.1 (hφ1 y)
    have h2 := hmix x y
    rw [abs_le]
    constructor <;> linarith
  · have h1 := abs_le.1 (hφ1 y)
    have h2 := hmix x y
    have h3 : φ y ≤ 0 := hφ0 ▸ hpos.monotone hy
    rw [abs_le]
    constructor <;> linarith
  · have h3 : φ y ≤ 0 := hφ0 ▸ hpos.monotone hy
    have h4 : φ y + ψ x = 0 ↔ φ y ^ 2 = ψ x ^ 2 := by
      rw [sq_eq_sq_iff_eq_or_eq_neg, ← eq_neg_iff_add_eq_zero, or_iff_right_of_imp]
      intro h
      linarith [hψ0 x]
    have hx : 0 < 1 + x ^ 2 := by positivity
    have hy' : 0 < 1 + y ^ 2 := by positivity
    have h5 : (φ y + (μ y + (1 - μ y) * ψ x)) / 2 = 0 ↔ φ y + ψ x = 0 := by
      rw [hμl y hy, zero_add, sub_zero, one_mul, div_eq_zero_iff, or_iff_left two_ne_zero]
    rw [h5, h4, hφ2, hψ2]
    field_simp
    constructor <;> intro h <;> linarith
  · have h3 : 0 < φ y := hφ0 ▸ hpos hy
    linarith [hmix x y]
  · simp only [hψe]
  · simp only [hμr y hy]
    ring

/-- **Four sheets over a tee.**  Let a set consist of two vertical half planes above the plane
`im z = 0`, and of this plane in the middle.  Then there is a window in which it consists of the
four sheets `|x y| = 1`.  The segments between neighbouring sheets join the two vertical planes, or
the horizontal plane to itself, or run up from the horizontal plane to a vertical one. -/
theorem exists_teeMap {κ : ℝ} (hκ : 0 < κ) :
    ∃ (W : ℂ × ℝ → ℂ × ℝ) (h σ : ℝ) (ξ β b : ℝ → ℝ), IsWindow univ W ∧
      (∀ S : Set (ℂ × ℝ),
        (∀ q : ℂ × ℝ, 0 < q.1.im → q.1.im ≤ 1 → |q.2| ≤ 1 → (q ∈ S ↔ q.1.re = 1 ∨ q.1.re = 2)) →
        (∀ q : ℂ × ℝ, |q.1.re - 3 / 2| ≤ κ → |q.1.im| ≤ 1 → |q.2| ≤ 1 → (q ∈ S ↔ q.1.im = 0)) →
        ∀ q ∈ closedBall (0 : ℂ × ℝ) 4, W q ∈ S ↔ (q.1.re * q.1.im) ^ 2 = 1) ∧
      (0 < h ∧ h ≤ 1 ∧ ∀ x : ℝ,
        W ((x - 3 / 2 : ℝ) + 2 * Complex.I, 0) = (x + h * Complex.I, 0)) ∧
      (0 < σ ∧ σ ≤ κ ∧ ContDiff ℝ ∞ b ∧ ∀ x : ℝ, |b x| ≤ 1 / 2 ∧
        W (x - 2 * Complex.I, 0) = ((3 / 2 + σ * x / 2 : ℝ) + b x * Complex.I, 0)) ∧
      ContDiff ℝ ∞ ξ ∧ ContDiff ℝ ∞ β ∧
      (∀ y : ℝ, W (2 + y * Complex.I, 0) = ((3 / 2 + ξ y : ℝ) + β y * Complex.I, 0) ∧
        W (-2 + y * Complex.I, 0) = ((3 / 2 - ξ y : ℝ) + β y * Complex.I, 0)) ∧
      (∀ y, 0 ≤ deriv ξ y ∧ 0 < deriv β y ∧ 0 < ξ y ∧ β y ≤ 1) ∧ (∀ y ≤ 0, ξ y ≤ κ / 2) ∧
      ξ (1 / 2) = 1 / 2 ∧ β (-1 / 2) = 0 := by
  obtain ⟨σ, hσ0, hσκ, hσ1⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ κ / 2 ∧ σ ≤ 1 / 8 :=
    ⟨min (κ / 2) (1 / 8), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨m, hm, hm0, hmd, hmm, hml, hmr⟩ := exists_slope hσ0 hσ1
  obtain ⟨B, hB, hBd, hB1, hBl, hB0, hBp, hBe, hBr⟩ := exists_height
  have hre := Complex.reCLM.contDiff (n := (∞ : WithTop ℕ∞))
  have him := Complex.imCLM.contDiff (n := (∞ : WithTop ℕ∞))
  have hW := isWindow_of_deriv_pos (a := fun z => (3 + m z.im * z.re) / 2)
    (b := fun z => B ((2 * z.re - 3) / σ) z.im) (c := 1 / 4)
    ((contDiff_const.add ((hm.comp him).mul hre)).div_const _)
    (hB.comp ((((contDiff_const.mul hre).sub contDiff_const).div_const _).prodMk him))
    (fun x y => ?_) (fun x y => hBd ((2 * x - 3) / σ) y) (by norm_num)
  · have hB2 : ∀ x y, B ((2 * ((3 + m y * x) / 2) - 3) / σ) y = B x y := fun x y => by
      rcases le_total y (1 / 8) with hy | hy
      · rw [hml y hy]
        congr 1
        field_simp
        ring
      · exact hBr _ _ y hy
    simp only [hB2] at hW
    refine ⟨_, B 0 2, σ, m, B 2, fun x => B x (-2), hW, fun S h1 h2 q hq => ?_,
      ⟨hBp _ _ two_pos, (abs_le.1 (hB1 _ _)).2, fun x => ?_⟩,
      ⟨hσ0, by linarith, hB.comp (contDiff_id.prodMk contDiff_const), fun x =>
        ⟨hBl _ _ (by norm_num), ?_⟩⟩, hm, hB.comp (contDiff_const.prodMk contDiff_id),
      fun y => ⟨?_, ?_⟩, fun y => ⟨hmd y, hBd 2 y, hm0 y, (abs_le.1 (hB1 2 y)).2⟩,
      fun y hy => (hml y (by linarith)).trans_le hσκ, hmr _ (by norm_num),
      (hB0 _ _ (by norm_num)).2 (by norm_num)⟩
    · have hq1 : |q.1.re| ≤ 4 ∧ |q.1.im| ≤ 4 ∧ |q.2| ≤ 4 := by
        rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff] at hq
        exact ⟨(Complex.abs_re_le_norm _).trans hq.1, (Complex.abs_im_le_norm _).trans hq.1, hq.2⟩
      have hq2 : |1 / 4 * q.2| ≤ 1 := by
        rw [abs_mul, abs_of_pos (by norm_num)]
        linarith
      rcases le_or_gt q.1.im 0 with hy | hy
      · rw [← hB0 _ _ hy]
        refine h2 _ ?_ (hB1 _ _) hq2
        have h3 : (3 + m q.1.im * q.1.re) / 2 - 3 / 2 = σ / 2 * q.1.re := by
          rw [hml _ (by linarith)]
          ring
        rw [h3, abs_mul, abs_of_pos (half_pos hσ0)]
        nlinarith
      · rw [h1 _ (hBp _ _ hy) (abs_le.1 (hB1 _ _)).2 hq2]
        have h3 : (3 + m q.1.im * q.1.re) / 2 = 1 ∨ (3 + m q.1.im * q.1.re) / 2 = 2 ↔
            (q.1.re * m q.1.im) ^ 2 = 1 := by
          rw [sq_eq_one_iff, or_comm]
          refine or_congr ?_ ?_ <;> constructor <;> intro h <;> linarith
        rw [h3]
        rcases le_or_gt (1 / 4) q.1.im with hy' | hy'
        · rw [hmr _ hy']
        · have h4 : ∀ {u : ℝ}, 0 < u → u < 1 / 4 → (q.1.re * u) ^ 2 ≠ 1 := fun {u} hu hu' h => by
            have h5 : |q.1.re * u| < 1 := by
              rw [abs_mul, abs_of_pos hu]
              nlinarith [abs_nonneg q.1.re]
            exact ((sq_lt_one_iff_abs_lt_one _).2 h5).ne h
          exact iff_of_false (h4 (hm0 _) ((hmm _).trans_lt (max_lt (by linarith) hy'))) (h4 hy hy')
    · refine Prod.ext (Complex.ext ?_ ?_) ?_
      · simp [hmr 2 (by norm_num)]
        ring
      · simpa using hBr _ _ _ (by norm_num)
      · simp
    · refine Prod.ext (Complex.ext ?_ ?_) ?_
      · simp [hml (-2) (by norm_num)]
        ring
      · simp
      · simp
    · refine Prod.ext (Complex.ext ?_ ?_) ?_
      · simp
        ring
      · simp
      · simp
    · refine Prod.ext (Complex.ext ?_ ?_) ?_
      · simp
        ring
      · simp [hBe]
      · simp
  · have h := (((hasDerivAt_id x).const_mul (m y)).const_add 3).div_const 2
    rw [mul_one] at h
    exact h.deriv ▸ half_pos (hm0 y)

end RefinedNotions.EmbeddedLocal
