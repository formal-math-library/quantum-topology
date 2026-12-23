/-
The deformed projection over two merging sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoublePair
import Canon.Lemmas.BorderedFloer.Strips.East.Branched

/-!
# The two sheets over the deformed projection

Over a pair of discs at one point at east infinity the deformed projection is that of the two
discs moved along the line by one number: it is holomorphic there and differs from the projection
by an imaginary function.  So the completed deformed projection has two sheets over a half disc,
and the surface in which they are replaced by their double cover exists.

## Main results

* `BorderedFloer.Strips.East.DoublePair.exists_shift`: the deformed projection on the two sheets.
* `BorderedFloer.Strips.East.DoublePair.exists_isSheetPair`: the sheets.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Strips.East

/-- Near `1` the exponential of a point is left of the imaginary axis. -/
private theorem exp_add_I_ne_zero_near {z : ℂ} (hz : z.re ∈ Ioo (1 / 2 : ℝ) (3 / 2)) :
    Complex.exp (Complex.I * Real.pi * z) + Complex.I ≠ 0 := fun h => by
  have hc : Real.cos (Real.pi * z.re) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [hz.1, Real.pi_pos])
      (by nlinarith [hz.2, Real.pi_pos])
  simpa [Complex.exp_re, hc.ne] using congrArg Complex.re h

/-- Near `1` the map to the disc is injective. -/
theorem injOn_toDisc_near_one : InjOn toDisc {z | z.re ∈ Ioo (1 / 2 : ℝ) (3 / 2)} := by
  intro z hz z' hz' he
  rw [toDisc, toDisc, div_eq_div_iff (exp_add_I_ne_zero_near hz) (exp_add_I_ne_zero_near hz')] at he
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show
    Complex.exp (Complex.I * Real.pi * z) = Complex.exp (Complex.I * Real.pi * z') from
    mul_left_cancel₀ Complex.I_ne_zero (by linear_combination he / 2))
  have h2 : z = z' + 2 * m :=
    mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      (by linear_combination hm)
  have h3 : z.re = z'.re + 2 * m := by simpa using congrArg Complex.re h2
  have hlo : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith [hz.1, hz'.2])
  have hhi : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith [hz.2, hz'.1])
  simp [h2, show m = 0 by omega]

/-- Near `1` the map to the disc is regular and takes the strip to the closed disc. -/
theorem toDisc_near_one {z : ℂ} (hz : z.re ∈ Ioo (1 / 2 : ℝ) (3 / 2)) :
    DifferentiableAt ℂ toDisc z ∧ deriv toDisc z ≠ 0 ∧ (‖toDisc z‖ ≤ 1 ↔ z.re ≤ 1) ∧
      (‖toDisc z‖ = 1 ↔ z.re = 1) := by
  set e := Complex.exp (Complex.I * Real.pi * z) with he
  have hne : e + Complex.I ≠ 0 := exp_add_I_ne_zero_near hz
  have hd : HasDerivAt toDisc
      ((e * (Complex.I * Real.pi) * (e + Complex.I) - (e - Complex.I) * (e * (Complex.I * Real.pi)))
        / (e + Complex.I) ^ 2) z := by
    have hexp : HasDerivAt (fun w : ℂ => Complex.exp (Complex.I * Real.pi * w))
        (e * (Complex.I * Real.pi)) z := by
      simpa using ((hasDerivAt_id z).const_mul (Complex.I * Real.pi)).cexp
    exact (hexp.sub_const Complex.I).div (hexp.add_const Complex.I) hne
  have hsgn : (0 ≤ e.im ↔ z.re ≤ 1) ∧ (e.im = 0 ↔ z.re = 1) := by
    have hsin : e.im = Real.exp (Complex.I * Real.pi * z).re * Real.sin (Real.pi * z.re) := by
      simp [he, Complex.exp_im]
    have hexp := Real.exp_pos (Complex.I * Real.pi * z).re
    rcases lt_trichotomy z.re 1 with h | h | h
    · have hs : 0 < Real.sin (Real.pi * z.re) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith [hz.1]))
          (by nlinarith [Real.pi_pos])
      rw [hsin]
      exact ⟨iff_of_true (mul_pos hexp hs).le h.le, iff_of_false (mul_pos hexp hs).ne' h.ne⟩
    · have h0 : e.im = 0 := by simp [hsin, h]
      exact ⟨iff_of_true h0.ge h.le, iff_of_true h0 h⟩
    · have hs : Real.sin (Real.pi * z.re) < 0 := by
        rw [← Real.sin_sub_two_pi]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos, hz.2])
          (by nlinarith [Real.pi_pos])
      rw [hsin]
      exact ⟨iff_of_false (mul_neg_of_pos_of_neg hexp hs).not_ge h.not_ge,
        iff_of_false (mul_neg_of_pos_of_neg hexp hs).ne h.ne'⟩
  refine ⟨hd.differentiableAt, ?_, ?_, ?_⟩
  · rw [hd.deriv, show e * (Complex.I * Real.pi) * (e + Complex.I) -
        (e - Complex.I) * (e * (Complex.I * Real.pi)) =
          e * (Complex.I * Real.pi) * (2 * Complex.I) by ring]
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))) ?_)
      (pow_ne_zero _ hne)
    simp
  all_goals rw [show toDisc z = (e - Complex.I) / (e + Complex.I) from rfl, norm_div]
  · rw [div_le_one (norm_pos_iff.2 hne), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm, Complex.sq_norm, ← hsgn.1]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im]
    constructor <;> intro h <;> nlinarith
  · rw [div_eq_one_iff_eq (norm_ne_zero_iff.2 hne), ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm, Complex.sq_norm, ← hsgn.2]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im]
    constructor <;> intro h <;> nlinarith

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ}

/-- The chart of a merged puncture has the projection as coordinate. -/
theorem IsMergeDisc.notMem_range_disc {q : X} {i : Fin M.cover.size} {R θ a : ℝ} {g : ℂ → ℂ}
    (hd : IsMergeDisc M t₀ q i R θ a g) (hEb : E ⊆ (𝓡∂ 2).boundary X) : i ∉ range M.disc := by
  rintro ⟨l, rfl⟩
  exact M.data.inside l q ((M.disc_chart l).2.1 hd.puncture.2.1) (hEb hd.puncture.1)

namespace DoublePair

variable (D : DoublePair M t₀)

/-- A point of a sheet is no puncture at the two ends. -/
theorem sheet_notMem (k : Bool) {w : ℂ} (hw : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}) :
    D.sheet k w ∉ Pm ∪ Pp :=
  disjoint_left.1 (M.cover.disjoint_source _) (D.sheet_spec k hw).1.1

/-- The sheets are continuous. -/
theorem continuousOn_sheet (k : Bool) :
    ContinuousOn (D.sheet k) (ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}) := by
  refine (M.cover.chart (D.chart k)).continuousOn_invFun.comp
    (Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.equivRealProdCLM.continuous.comp (continuous_eastPoint t₀))).continuousOn
    fun w hw => ?_
  exact M.mem_target ⟨mem_strip_of_mem_mergeRegion (D.spec k).radius.2 (planePoint_mem hw),
    ((D.spec k).part _ (planePoint_mem hw)).1⟩

/-- The coordinate is continuous on a disc. -/
theorem continuousOn_coordOf (k : Bool) : ContinuousOn (D.coordOf k) (D.disc k) :=
  ((contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.comp
    Complex.equivRealProdCLM.continuous).comp_continuousOn
      ((M.cover.chart (D.chart k)).continuousOn_toFun.mono fun _ h => h.1)

/-- An open part of a sheet is open. -/
theorem isOpen_sheet_image (k : Bool) {R : ℝ} (hR : R ≤ D.radius) {O : Set ℂ} (hO : IsOpen O) :
    IsOpen (D.sheet k '' (ball 0 R ∩ {w | 0 ≤ w.im} ∩ O)) := by
  convert (D.continuousOn_coordOf k).isOpen_inter_preimage (D.isOpen_disc k)
    (isOpen_ball.inter hO (s := ball (0 : ℂ) R)) using 1
  ext z
  constructor
  · rintro ⟨w, ⟨⟨hw, hi⟩, hwO⟩, rfl⟩
    obtain ⟨h1, h2, -⟩ := D.sheet_spec k ⟨ball_subset_ball hR hw, hi⟩
    exact ⟨h1, by rw [mem_preimage, h2]; exact ⟨hw, hwO⟩⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨hw, he⟩ := D.exists_sheet_eq k h1
    exact ⟨_, ⟨⟨h2, hw.2⟩, h3⟩, he⟩

variable (hEb : E ⊆ (𝓡∂ 2).boundary X) {b : M.data.Parameter} (hb : b ∈ M.params)
include hEb hb

/-- **The deformed projection on the two sheets** is the projection moved along the line by one
number. -/
theorem exists_shift : ∃ β : ℝ, ∀ k, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im},
    M.data.deform b (D.sheet k w) = eastPoint (t₀ + β) w := by
  set ψ : ℂ → ℝ := fun z => ∑ l, b.2 l * M.data.bump l z
  have hψ : Differentiable ℝ ψ :=
    Differentiable.fun_sum fun l _ =>
      ((M.data.bump l).contDiff (n := 1)).differentiable one_ne_zero |>.const_mul _
  have hF : ∀ k, chartModel M.data M.disc M.scale (D.chart k) b = M.data.shiftModel b := fun k => by
    rw [chartModel, dif_neg fun ⟨l, hl⟩ => (D.spec k).notMem_range_disc hEb ⟨l, hl⟩]
  set S : Set ℂ := eastPoint t₀ '' (ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im})
  have hzero : ∀ z ∈ S, fderiv ℝ ψ z = 0 := by
    rintro _ ⟨w, hw, rfl⟩
    have hx := (D.spec true).undeformed _ (planePoint_mem hw) b hb
    rw [hF, planePoint, ContinuousLinearEquiv.symm_apply_apply] at hx
    set z := eastPoint t₀ w
    have hd : HasFDerivAt (M.data.shiftModel b) _ z :=
      (hasFDerivAt_id z).add
        ((Complex.ofRealCLM.hasFDerivAt.comp z (hψ z).hasFDerivAt).const_mul Complex.I)
    simp only [wirtingerBar, hd.fderiv, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Complex.ofRealCLM_apply] at hx
    refine ContinuousLinearMap.ext fun y => ?_
    have h1 := congrArg Complex.re hx
    have h2 := congrArg Complex.im hx
    simp at h1 h2
    rw [show y = y.re • (1 : ℂ) + y.im • Complex.I by simp [Complex.real_smul],
      map_add, map_smul, map_smul]
    simp only [smul_eq_mul, zero_apply, h1, h2, mul_zero, add_zero]
  have hconv : Convex ℝ S := by
    have he : (fun z => (1 : ℂ) + t₀ * Complex.I + z) '' ((fun w => Complex.I * w) ''
        (ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im})) = S := by
      rw [image_image]
      rfl
    rw [← he]
    exact ((((convex_ball _ _).inter (convex_halfSpace_im_ge 0)).linear_image
      (LinearMap.mulLeft ℝ Complex.I))).translate _
  refine ⟨ψ (eastPoint t₀ 0), fun k w hw => ?_⟩
  obtain ⟨⟨hs, -⟩, -, hvw⟩ := D.sheet_spec k hw
  have hc : (M.cover.chart (D.chart k)).toFun (D.sheet k w) = eastPoint t₀ w := by
    rw [← hvw]
    exact (M.other_chart _ ((D.spec k).notMem_range_disc hEb)).1 hs
  have hconst : ψ (eastPoint t₀ w) = ψ (eastPoint t₀ 0) := by
    have h0 : eastPoint t₀ 0 ∈ S :=
      mem_image_of_mem _ ⟨mem_ball_self (D.spec true).radius.1, le_refl (0 : ℝ)⟩
    have := hconv.norm_image_sub_le_of_norm_fderiv_le (C := 0) (fun z _ => hψ z)
      (fun z hz => by simp [hzero z hz]) h0 (mem_image_of_mem _ hw)
    simpa [sub_eq_zero] using this
  rw [← M.model_coord b hs, hc, hF]
  show eastPoint t₀ w + Complex.I * (ψ (eastPoint t₀ w) : ℂ) = _
  rw [hconst]
  generalize ψ (eastPoint t₀ 0) = r
  simp only [eastPoint]
  push_cast
  ring

/-- **The two sheets** of the completed deformed projection. -/
theorem exists_isSheetPair (hR : D.radius ≤ 1 / 2) :
    ∃ β : ℝ, (∀ k, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im},
        M.data.deform b (D.sheet k w) = eastPoint (t₀ + β) w) ∧
      IsSheetPair (completion (M.data.deform b) Pm Pp) D.cut.rIn
        (fun w => toDisc (eastPoint (t₀ + β) w)) D.sheet := by
  obtain ⟨β, hβ⟩ := D.exists_shift hEb hb
  refine ⟨β, hβ, ?_⟩
  set t := t₀ + β
  have hlt : D.cut.rIn < D.radius := D.cut.rIn_lt_rOut.trans D.cut_lt
  have hsub : ball (0 : ℂ) D.cut.rIn ∩ {w | 0 ≤ w.im} ⊆
      ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    inter_subset_inter_left _ (ball_subset_ball hlt.le)
  have hnear : ∀ w ∈ ball (0 : ℂ) D.cut.rIn, (eastPoint t w).re ∈ Ioo (1 / 2 : ℝ) (3 / 2) :=
    fun w hw => by
      have := abs_le.1 ((Complex.abs_im_le_norm w).trans (mem_ball_zero_iff.1 hw).le)
      rw [eastPoint_re]
      have := (mem_ball_zero_iff.1 hw)
      have := abs_lt.1 ((Complex.abs_im_le_norm w).trans_lt this)
      constructor <;> linarith
  have hd : ∀ w, HasDerivAt (eastPoint t) Complex.I w := fun w =>
    (((hasDerivAt_id w).const_mul Complex.I).const_add _).congr_deriv (mul_one _)
  refine ⟨?_, ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_,
    fun k => (D.continuousOn_sheet k).mono hsub, fun k w hw => ?_,
    fun k O hO => D.isOpen_sheet_image k hlt.le hO, ?_⟩
  · exact DifferentiableOn.analyticOnNhd (fun w hw =>
      ((toDisc_near_one (hnear w hw)).1.comp w (hd w).differentiableAt).differentiableWithinAt)
      isOpen_ball
  · exact fun w hw w' hw' he =>
      eastPoint_injective t (injOn_toDisc_near_one (hnear w hw) (hnear w' hw') he)
  · rw [(toDisc_near_one (hnear w hw)).2.2.1, eastPoint_re, sub_le_self_iff]
  · rw [(toDisc_near_one (hnear w hw)).2.2.2, eastPoint_re, sub_eq_self]
  · obtain ⟨h1, h2, -⟩ := toDisc_near_one (hnear w hw)
    rw [(show HasDerivAt (fun w => toDisc (eastPoint t w)) _ w from
      h1.hasDerivAt.comp w (hd w)).deriv]
    exact mul_ne_zero h2 Complex.I_ne_zero
  · rw [StripCover.IsStripMap.completion_of_notMem (D.sheet_notMem k (hsub hw)), hβ k w (hsub hw)]
  · refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
    have h1 := (D.sheet_spec false (hsub hw')).1
    rw [he] at h1
    exact Bool.false_ne_true (D.eq_of_mem_disc h1 (D.sheet_spec true (hsub hw)).1)

end DoublePair

end BorderedFloer.Strips.East
