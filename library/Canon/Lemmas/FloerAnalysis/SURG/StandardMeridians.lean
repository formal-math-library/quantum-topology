/-
Meridian circles of the standard smooth handlebody.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Surface.StandardModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Meridians of the standard handlebody

For each hole of the standard handlebody the vertical plane through its centre cuts the part
`y > 0` in a disc. The boundary circles of these discs are smooth, and the standard surface stays
connected without them.

## Main definitions and results

* `FloerAnalysis.Surgery.standardMeridian`: the circles, and
  `FloerAnalysis.Surgery.isSmoothEmbedding_standardMeridian`.
* `FloerAnalysis.Surgery.meridianPoint_mem`: their discs.
* `FloerAnalysis.Surgery.isConnected_carrier_diff_meridians`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Surface.StandardModel

noncomputable section

namespace FloerAnalysis.Surgery

variable {g : ℕ}

/-- The centre of a hole of the standard handlebody. -/
def holeCentre (i : Fin g) : ℝ := -1 + (2 * (i : ℝ) + 1) / g

/-- The radius of the holes of the standard handlebody. -/
def holeRadius (g : ℕ) : ℝ := 1 / (3 * (g : ℝ))

/-- The height of the unit circle above the centre of a hole. -/
def rimHeight (i : Fin g) : ℝ := √(1 - holeCentre i ^ 2)

/-- The radius of a hole is positive and smaller than the height of the circle above it. -/
theorem radius_lt_rimHeight (i : Fin g) : 0 < holeRadius g ∧ holeRadius g < rimHeight i := by
  have hr : 0 < holeRadius g := radius_pos i
  refine ⟨hr, Real.lt_sqrt_of_sq_lt ?_⟩
  have h := disc_pos_of_hole_nonpos (i := i) (x := holeCentre i) (y := holeRadius g)
    (by simp [hole, holeCentre, holeRadius])
  exact sub_pos.1 h

/-- The square of the height of the circle above a hole. -/
theorem rimHeight_sq (i : Fin g) : rimHeight i ^ 2 = 1 - holeCentre i ^ 2 := by
  obtain ⟨h1, h2⟩ := radius_lt_rimHeight i
  refine Real.sq_sqrt ?_
  by_contra h
  rw [rimHeight, Real.sqrt_eq_zero_of_nonpos (le_of_lt (not_le.1 h))] at h2
  exact h1.not_ge h2.le

/-- The middle of the segment above a hole. -/
def meridianMid (i : Fin g) : ℝ := (holeRadius g + rimHeight i) / 2

/-- Half the length of the segment above a hole. -/
def meridianHalf (i : Fin g) : ℝ := (rimHeight i - holeRadius g) / 2

/-- Half the length of the segment is positive. -/
theorem meridianHalf_pos (i : Fin g) : 0 < meridianHalf i := by
  obtain ⟨h1, h2⟩ := radius_lt_rimHeight i
  rw [meridianHalf]
  exact div_pos (sub_pos.2 h2) zero_lt_two

/-- The profile above the centre of a hole, divided by the two factors that vanish there. -/
def meridianProfile (i : Fin g) (y : ℝ) : ℝ :=
  (rimHeight i + y) * (y + holeRadius g) *
    ∏ j ∈ Finset.univ.erase i, hole g j (holeCentre i) y

/-- The profile above the centre of a hole, in the coordinate of the segment. -/
theorem profile_meridian (i : Fin g) (v : ℝ) :
    profile g (holeCentre i) (meridianMid i + meridianHalf i * v) =
      meridianHalf i ^ 2 * (1 - v ^ 2) * meridianProfile i (meridianMid i + meridianHalf i * v) := by
  rw [profile_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), meridianProfile]
  have hb := rimHeight_sq i
  set P := ∏ j ∈ Finset.univ.erase i, hole g j (holeCentre i) (meridianMid i + meridianHalf i * v)
  set y := meridianMid i + meridianHalf i * v
  have h1 : hole g i (holeCentre i) y = y ^ 2 - holeRadius g ^ 2 := by
    simp [hole, holeCentre, holeRadius]
  have h2 : meridianHalf i ^ 2 * (1 - v ^ 2) = (rimHeight i - y) * (y - holeRadius g) := by
    simp only [y, meridianMid, meridianHalf]
    ring
  rw [h1, h2, ← hb]
  ring

/-- On the segment the reduced profile is positive. -/
theorem meridianProfile_pos (i : Fin g) {v : ℝ} (hv : |v| ≤ 1) :
    0 < meridianProfile i (meridianMid i + meridianHalf i * v) := by
  obtain ⟨hr, hb⟩ := radius_lt_rimHeight i
  have hh := meridianHalf_pos i
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  have hy : holeRadius g ≤ meridianMid i + meridianHalf i * v := by
    have : meridianMid i - meridianHalf i = holeRadius g := by simp [meridianMid, meridianHalf]; ring
    nlinarith
  refine mul_pos (mul_pos (add_pos (hr.trans_le hb.le) (hr.trans_le hy))
      (add_pos (hr.trans_le hy) hr))
      (Finset.prod_pos fun j hj => ?_)
  have hj' : j ≠ i := Finset.ne_of_mem_erase hj
  have h := three_radius_lt_abs_centre_sub hj'.symm
  show 0 < hole g j _ _
  simp only [hole]
  have h3 : (1 / (3 * (g : ℝ))) ^ 2 < (holeCentre i - (-1 + (2 * (j : ℝ) + 1) / g)) ^ 2 := by
    rw [← sq_abs (holeCentre i - _)]
    have h4 : 0 < 1 / (3 * (g : ℝ)) := radius_pos i
    exact pow_lt_pow_left₀ (by linarith [show |holeCentre i - (-1 + (2 * (j : ℝ) + 1) / g)| =
      |(-1 + (2 * (i : ℝ) + 1) / g) - (-1 + (2 * (j : ℝ) + 1) / g)| from rfl]) h4.le two_ne_zero
  nlinarith [sq_nonneg (meridianMid i + meridianHalf i * v)]

/-- The point with coordinate `v` of the disc above a hole. -/
def meridianPoint (i : Fin g) (v : ℂ) : (EuclideanSpace ℝ (Fin 3)) :=
  !₂[holeCentre i, meridianMid i + meridianHalf i * v.re,
    meridianHalf i * v.im * √(meridianProfile i (meridianMid i + meridianHalf i * v.re))]

/-- The disc above a hole depends continuously on its coordinate. -/
theorem continuous_meridianPoint (i : Fin g) : Continuous (meridianPoint i) := by
  unfold meridianPoint meridianProfile hole
  fun_prop

/-- The coordinates of the disc above a hole are injective. -/
theorem meridianPoint_injOn (i : Fin g) : InjOn (meridianPoint i) (closedBall 0 1) := by
  intro v hv w hw h
  have hh := meridianHalf_pos i
  have h1 : v.re = w.re := by
    have := congrArg (fun q : (EuclideanSpace ℝ (Fin 3)) => q 1) h
    simp [meridianPoint] at this
    exact this.resolve_right hh.ne'
  refine Complex.ext h1 ?_
  have h2 := congrArg (fun q : (EuclideanSpace ℝ (Fin 3)) => q 2) h
  simp only [meridianPoint, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, h1] at h2
  have hpos : 0 < √(meridianProfile i (meridianMid i + meridianHalf i * w.re)) :=
    Real.sqrt_pos.2 (meridianProfile_pos i
      ((Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw)))
  exact mul_left_cancel₀ hh.ne' (mul_right_cancel₀ hpos.ne' h2)

/-- The defining function of the handlebody on the disc above a hole. -/
theorem defect_meridianPoint (i : Fin g) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    defect g (meridianPoint i v) = meridianHalf i ^ 2 *
      meridianProfile i (meridianMid i + meridianHalf i * v.re) * (‖v‖ ^ 2 - 1) := by
  simp only [defect, meridianPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [profile_meridian, mul_pow, Real.sq_sqrt (meridianProfile_pos i
    ((Complex.abs_re_le_norm v).trans hv)).le, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **The disc above a hole lies in the handlebody**, and only its rim on the surface. -/
theorem meridianPoint_mem (i : Fin g) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    meridianPoint i v ∈ Manifold3.smoothHandlebody g ∧
      (meridianPoint i v ∈ carrier g ↔ ‖v‖ = 1) := by
  have hpos : 0 < meridianHalf i ^ 2 * meridianProfile i (meridianMid i + meridianHalf i * v.re) :=
    mul_pos (pow_pos (meridianHalf_pos i) 2)
      (meridianProfile_pos i ((Complex.abs_re_le_norm v).trans hv))
  rw [Manifold3.smoothHandlebody_eq, carrier_eq_zeroSet, mem_ofPred_eq, mem_ofPred_eq,
    defect_meridianPoint i hv]
  refine ⟨mul_nonpos_of_nonneg_of_nonpos hpos.le
    (sub_nonpos.2 (pow_le_one₀ (norm_nonneg _) hv)), ?_⟩
  rw [mul_eq_zero, or_iff_right hpos.ne', sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _)
    two_ne_zero]

/-- The boundary circle of the disc above a hole. -/
def standardMeridian (i : Fin g) (u : Circle) : (EuclideanSpace ℝ (Fin 3)) := meridianPoint i u

/-- **The meridians are smoothly embedded.** -/
theorem isSmoothEmbedding_standardMeridian (i : Fin g) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (standardMeridian i) := by
  have hh := meridianHalf_pos i
  set R : ℝ → ℝ := fun θ => meridianProfile i (meridianMid i + meridianHalf i * Real.cos θ) with hR
  have hRpos : ∀ θ, 0 < R θ := fun θ => meridianProfile_pos i (Real.abs_cos_le_one θ)
  have hRs : ContDiff ℝ ∞ R := by
    unfold R meridianProfile hole
    fun_prop
  set γ : ℝ → (EuclideanSpace ℝ (Fin 3)) := fun θ => !₂[holeCentre i, meridianMid i + meridianHalf i * Real.cos θ,
    meridianHalf i * Real.sin θ * √(R θ)] with hγ
  have hper : Periodic γ (2 * Real.pi) := fun θ => by simp [hγ, hR]
  have hsq : ContDiff ℝ ∞ fun θ => √(R θ) := hRs.sqrt fun θ => (hRpos θ).ne'
  have hγs : ContDiff ℝ ∞ γ := by
    rw [contDiff_piLp]
    intro k
    fin_cases k
    · simpa [hγ] using contDiff_const
    · simpa [hγ] using (contDiff_const (c := meridianMid i)).add
        ((contDiff_const (c := meridianHalf i)).mul Real.contDiff_cos)
    · simpa [hγ] using ((contDiff_const (c := meridianHalf i)).mul Real.contDiff_sin).mul hsq
  have heq : standardMeridian i = Manifold.circleDescent γ := by
    funext u
    have h1 : Real.cos (Complex.arg u) = (u : ℂ).re := by
      rw [Complex.cos_arg (Circle.coe_ne_zero u), Circle.norm_coe, div_one]
    have h2 : Real.sin (Complex.arg u) = (u : ℂ).im := by
      rw [Complex.sin_arg, Circle.norm_coe, div_one]
    simp [Manifold.circleDescent, standardMeridian, meridianPoint, hγ, hR, h1, h2]
  rw [heq]
  refine Manifold.isSmoothEmbedding_circleDescent (by simp) hγs.contMDiff hper (fun θ h0 => ?_)
    fun a b hab => ?_
  · rw [mfderiv_eq_fderiv] at h0
    have hd : deriv γ θ = 0 := by
      rw [← fderiv_apply_one_eq_deriv]
      exact DFunLike.congr_fun h0 (1 : ℝ)
    have hdk : ∀ k, HasDerivAt (fun x => γ x k) 0 θ := fun k => by
      have h := (hγs.differentiable (by simp) θ).hasDerivAt
      rw [hd] at h
      simpa [comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt θ h
    have h1 := hdk 1
    have h1' : HasDerivAt (fun x => γ x 1) (meridianHalf i * -Real.sin θ) θ := by
      simpa [hγ] using ((Real.hasDerivAt_cos θ).const_mul (meridianHalf i)).const_add (meridianMid i)
    have hsin : Real.sin θ = 0 := by simpa [hh.ne'] using h1'.unique h1
    have h2' : HasDerivAt (fun x => γ x 2)
        (meridianHalf i * Real.cos θ * √(R θ) +
          meridianHalf i * Real.sin θ * deriv (fun x => √(R x)) θ) θ := by
      simpa [hγ] using ((Real.hasDerivAt_sin θ).const_mul (meridianHalf i)).fun_mul
        ((hsq.differentiable (by simp)) θ).hasDerivAt
    have h2 := h2'.unique (hdk 2)
    rw [hsin, mul_zero, zero_mul, add_zero] at h2
    have hcos : Real.cos θ = 0 := by simpa [hh.ne', (Real.sqrt_pos.2 (hRpos θ)).ne'] using h2
    have := Real.sin_sq_add_cos_sq θ
    rw [hsin, hcos] at this
    norm_num at this
  · have h1 : standardMeridian i (Circle.exp a) = standardMeridian i (Circle.exp b) := by
      rw [heq, Manifold.circleDescent_exp hper, Manifold.circleDescent_exp hper, hab]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.coe_injective (meridianPoint_injOn i
      (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)
      (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le) h1))
    exact ⟨m, by linarith⟩

/-- The meridian is where the vertical plane above a hole meets the surface. -/
theorem range_standardMeridian (i : Fin g) :
    range (standardMeridian i) = carrier g ∩ {q | q 0 = holeCentre i ∧ 0 < q 1} := by
  obtain ⟨hr, hb⟩ := radius_lt_rimHeight i
  have hh := meridianHalf_pos i
  have hlo : meridianMid i - meridianHalf i = holeRadius g := by
    simp [meridianMid, meridianHalf]; ring
  have hhi : meridianMid i + meridianHalf i = rimHeight i := by
    simp [meridianMid, meridianHalf]; ring
  apply subset_antisymm
  · rintro _ ⟨u, rfl⟩
    refine ⟨(meridianPoint_mem i (Circle.norm_coe u).le).2.2 (Circle.norm_coe u),
      by simp [standardMeridian, meridianPoint], ?_⟩
    have h1 := abs_le.1 ((Complex.abs_re_le_norm (u : ℂ)).trans (Circle.norm_coe u).le)
    simp [standardMeridian, meridianPoint]
    nlinarith [h1.1]
  · rintro q ⟨hq, hq0, hq1⟩
    have hq' : q 2 ^ 2 = profile g (q 0) (q 1) := hq
    obtain ⟨hu, hhole⟩ := profile_nonneg_iff.1 (hq' ▸ sq_nonneg (q 2))
    have h1 : holeRadius g ≤ q 1 := by
      have h := hhole i
      simp only [hole, hq0, holeCentre, sub_self] at h
      have h' : holeRadius g ^ 2 ≤ q 1 ^ 2 := by rw [holeRadius]; nlinarith
      exact (sq_le_sq₀ hr.le hq1.le).1 h'
    have h2 : q 1 ≤ rimHeight i := Real.le_sqrt_of_sq_le (by rw [← hq0]; exact sub_nonneg.1 hu)
    set v := (q 1 - meridianMid i) / meridianHalf i with hv
    have hvy : meridianMid i + meridianHalf i * v = q 1 := by
      rw [hv, mul_div_cancel₀ _ hh.ne']; exact add_sub_cancel _ _
    have hvabs : |v| ≤ 1 := by
      rw [hv, abs_div, abs_of_pos hh, div_le_one hh, abs_le]
      constructor <;> linarith
    have hpos := Real.sqrt_pos.2 (meridianProfile_pos i hvabs)
    set w := q 2 / (meridianHalf i * √(meridianProfile i (meridianMid i + meridianHalf i * v)))
      with hw
    have hwsq : w ^ 2 = 1 - v ^ 2 := by
      rw [hw, div_pow, mul_pow, Real.sq_sqrt (meridianProfile_pos i hvabs).le, hq', hq0, ← hvy,
        profile_meridian, div_eq_iff (ne_of_gt (mul_pos (pow_pos hh 2)
          (meridianProfile_pos i hvabs)))]
      ring
    refine ⟨⟨⟨v, w⟩, mem_sphere_zero_iff_norm.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg _)
      two_ne_zero).1 ?_)⟩, ?_⟩
    · rw [Complex.sq_norm, Complex.normSq_mk]
      linear_combination hwsq
    · ext k
      fin_cases k
      · simp [standardMeridian, meridianPoint, hq0]
      · simpa [standardMeridian, meridianPoint] using hvy
      · simp only [standardMeridian, meridianPoint, hw]
        simp
        field_simp

/-- Distinct meridians are disjoint. -/
theorem disjoint_range_standardMeridian {i j : Fin g} (hij : i ≠ j) :
    Disjoint (range (standardMeridian i)) (range (standardMeridian j)) := by
  rw [range_standardMeridian, range_standardMeridian, Set.disjoint_left]
  rintro q ⟨-, hi, -⟩ ⟨-, hj, -⟩
  refine hij (Fin.ext ?_)
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
  rw [hi, holeCentre, holeCentre, add_right_inj, div_left_inj' hg.ne'] at hj
  exact_mod_cast (by linarith : (i : ℝ) = j)

/-- A vertical segment of the plane inside the holed disc. -/
theorem segment_subset_region {x a b : ℝ}
    (h : ∀ y ∈ uIcc a b, y ^ 2 ≤ 1 - x ^ 2 ∧ ∀ i : Fin g,
      holeRadius g ^ 2 ≤ (x - holeCentre i) ^ 2 + y ^ 2) {w : ℂ}
    (hw : w ∈ (fun y : ℝ => (⟨x, y⟩ : ℂ)) '' uIcc a b) : 0 ≤ profile g w.re w.im := by
  obtain ⟨y, hy, rfl⟩ := hw
  obtain ⟨h1, h2⟩ := h y hy
  refine profile_nonneg_iff.2 ⟨by simp only; exact sub_nonneg.2 h1, fun i => ?_⟩
  have h3 := h2 i
  simp only [hole, holeRadius, holeCentre] at h3 ⊢
  linarith

/-- The part of the holed disc off the slits above the holes is connected. -/
theorem isPreconnected_slitRegion (g : ℕ) :
    IsPreconnected {w : ℂ | 0 ≤ profile g w.re w.im ∧ ¬∃ i : Fin g,
      w.re = holeCentre i ∧ 0 < w.im} := by
  set W := {w : ℂ | 0 ≤ profile g w.re w.im ∧ ¬∃ i : Fin g, w.re = holeCentre i ∧ 0 < w.im}
  set top : ℝ → ℝ := fun x => √(1 - x ^ 2) with htop
  set low : Set ℂ := (fun x : ℝ => (⟨x, -top x⟩ : ℂ)) '' Icc (-1) 1
  have hvert : ∀ x : ℝ, Continuous fun y : ℝ => (⟨x, y⟩ : ℂ) := fun x =>
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have harc : ∀ σ : ℝ, Continuous fun x : ℝ => (⟨x, σ * top x⟩ : ℂ) := fun σ =>
    Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_id.prodMk (by simp only [htop]; fun_prop))
  have hcirc : ∀ x : ℝ, |x| ≤ 1 → ∀ i : Fin g,
      holeRadius g ^ 2 ≤ (x - holeCentre i) ^ 2 + top x ^ 2 := fun x hx i => by
    have hs : top x ^ 2 = 1 - x ^ 2 :=
      Real.sq_sqrt (by nlinarith [(sq_le_one_iff_abs_le_one x).2 hx])
    by_contra hlt
    have h := disc_pos_of_hole_nonpos (i := i) (x := x) (y := top x) (by
      simp only [hole, holeRadius, holeCentre] at hlt ⊢; linarith)
    linarith
  have hlow : low ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨segment_subset_region (a := -top x) (b := -top x) (fun y hy => ?_)
      ⟨-top x, left_mem_uIcc, rfl⟩, fun ⟨i, _, hi⟩ => ?_⟩
    · rw [uIcc_self, mem_singleton_iff] at hy
      subst hy
      rw [neg_sq]
      refine ⟨(Real.sq_sqrt (by nlinarith [(sq_le_one_iff_abs_le_one x).2 (abs_le.2 hx)])).le,
        hcirc x (abs_le.2 hx)⟩
    · simp at hi
      linarith [Real.sqrt_nonneg (1 - x ^ 2)]
  have hlowc : IsPreconnected low :=
    isPreconnected_Icc.image _ (by simpa using (harc (-1)).continuousOn)
  refine isPreconnected_of_forall (⟨0, -top 0⟩ : ℂ) fun w hw => ?_
  have h0 : (⟨0, -top 0⟩ : ℂ) ∈ low := ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  obtain ⟨hu, hholes⟩ := profile_nonneg_iff.1 hw.1
  have hx : |w.re| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg w.im])
  have hy : |w.im| ≤ top w.re := Real.abs_le_sqrt (by linarith)
  have hcol : ∀ y : ℝ, |w.im| ≤ |y| → |y| ≤ top w.re →
      y ^ 2 ≤ 1 - w.re ^ 2 ∧ ∀ i : Fin g, holeRadius g ^ 2 ≤ (w.re - holeCentre i) ^ 2 + y ^ 2 := by
    intro y h1 h2
    refine ⟨?_, fun i => ?_⟩
    · calc y ^ 2 = |y| ^ 2 := (sq_abs y).symm
        _ ≤ top w.re ^ 2 := pow_le_pow_left₀ (abs_nonneg y) h2 2
        _ = 1 - w.re ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg w.im])
    · have h3 := hholes i
      have h4 : w.im ^ 2 ≤ y ^ 2 := sq_le_sq.2 h1
      simp only [hole, holeRadius, holeCentre] at h3 ⊢
      linarith
  have htopx : 0 ≤ top w.re := Real.sqrt_nonneg _
  rcases lt_or_ge w.im 0 with hneg | hnn
  · refine ⟨(fun y : ℝ => (⟨w.re, y⟩ : ℂ)) '' uIcc (-top w.re) w.im ∪ low,
      union_subset (fun z hz => ?_) hlow, Or.inr h0, Or.inl ⟨w.im, right_mem_uIcc, rfl⟩,
      IsPreconnected.union ⟨w.re, -top w.re⟩ ⟨_, left_mem_uIcc, rfl⟩ ⟨w.re, abs_le.1 hx, rfl⟩
        (isPreconnected_uIcc.image _ (hvert _).continuousOn) hlowc⟩
    have hle : -top w.re ≤ w.im := by linarith [(abs_le.1 hy).1]
    refine ⟨segment_subset_region (fun y hy' => ?_) hz, ?_⟩
    · rw [uIcc_of_le hle, mem_Icc] at hy'
      exact hcol y (by rw [abs_of_neg hneg, abs_of_neg (by linarith : y < 0)]; linarith)
        (by rw [abs_of_neg (by linarith : y < 0)]; linarith)
    · obtain ⟨y, hy', rfl⟩ := hz
      rw [uIcc_of_le hle, mem_Icc] at hy'
      rintro ⟨i, -, hi⟩
      simp at hi
      linarith
  · have hgood : ∀ i : Fin g, w.re ≠ holeCentre i := fun i hi => by
      rcases hnn.lt_or_eq with h | h
      · exact hw.2 ⟨i, hi, h⟩
      · have h3 := hholes i
        simp only [hole, holeCentre] at h3 hi
        rw [← h, hi] at h3
        simp at h3
        exact absurd h3 (Fin.pos i).ne'
    -- a clear vertical line with no centre between it and the point
    obtain ⟨d, hd1, hd, hdside⟩ : ∃ d : ℝ, |d| ≤ 1 ∧
        (∀ i : Fin g, holeRadius g ≤ |d - holeCentre i|) ∧
        ∀ x ∈ uIcc w.re d, ∀ i : Fin g, x ≠ holeCentre i := by
      rcases Nat.eq_zero_or_pos g with rfl | hg
      · exact ⟨w.re, hx, fun i => i.elim0, fun x _ i => i.elim0⟩
      set k := (Finset.univ.filter fun i : Fin g => holeCentre i < w.re).card
      have hgR : (0 : ℝ) < g := Nat.cast_pos.2 hg
      have hkg : (k : ℝ) ≤ g := by
        have : k ≤ g := (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast this
      have hmono : ∀ i j : Fin g, i ≤ j → holeCentre i ≤ holeCentre j := fun i j hij => by
        simp only [holeCentre]
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        gcongr
      have hiff : ∀ i : Fin g, holeCentre i < w.re ↔ (i : ℕ) < k := fun i => by
        constructor
        · intro h
          have : Finset.Iic i ⊆ Finset.univ.filter fun j : Fin g => holeCentre j < w.re :=
            fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (hmono j i (Finset.mem_Iic.1 hj)).trans_lt h⟩
          have := Finset.card_le_card this
          simp [Fin.card_Iic] at this
          omega
        · intro h
          by_contra hge
          have : (Finset.univ.filter fun j : Fin g => holeCentre j < w.re) ⊆ Finset.Iio i :=
            fun j hj => Finset.mem_Iio.2 (not_le.1 fun hij => hge
              ((hmono i j hij).trans_lt (Finset.mem_filter.1 hj).2))
          have := Finset.card_le_card this
          simp [Fin.card_Iio] at this
          omega
      have hsub : ∀ i : Fin g, (-1 + 2 * (k : ℝ) / g) - holeCentre i =
          (2 * ((k : ℝ) - i) - 1) / g := fun i => by
        rw [holeCentre]; field_simp; ring
      refine ⟨-1 + 2 * (k : ℝ) / g, abs_le.2 ⟨?_, ?_⟩, fun i => ?_, fun x hxI i hxi => ?_⟩
      · have : (0 : ℝ) ≤ 2 * (k : ℝ) / g := div_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg k)) hgR.le
        linarith
      · have : 2 * (k : ℝ) / g ≤ 2 := by rw [div_le_iff₀ hgR]; linarith
        linarith
      · rw [hsub, abs_div, abs_of_pos hgR, holeRadius, div_le_div_iff₀ (by positivity) hgR]
        have h1 : (1 : ℝ) ≤ |2 * ((k : ℝ) - i) - 1| := by
          rcases lt_or_ge (i : ℕ) k with h | h
          · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
            exact (by linarith : (1 : ℝ) ≤ _).trans (le_abs_self _)
          · have : (k : ℝ) ≤ i := by exact_mod_cast h
            exact (by linarith : (1 : ℝ) ≤ _).trans (neg_le_abs _)
        nlinarith
      · subst hxi
        rcases lt_or_ge (i : ℕ) k with h | h
        · have h1 := (hiff i).2 h
          have : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
          have h2 : holeCentre i < -1 + 2 * (k : ℝ) / g := by
            have h3 : 0 < (2 * ((k : ℝ) - i) - 1) / g := div_pos (by linarith) hgR
            linarith [hsub i]
          rcases mem_uIcc.1 hxI with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
        · have h1 : w.re ≤ holeCentre i := not_lt.1 fun hlt => by
            have := (hiff i).1 hlt
            omega
          have h1' := h1.lt_of_ne (hgood i)
          have : (k : ℝ) ≤ i := by exact_mod_cast h
          have h2 : -1 + 2 * (k : ℝ) / g < holeCentre i := by
            have h3 : (2 * ((k : ℝ) - i) - 1) / g < 0 := div_neg_of_neg_of_pos (by linarith) hgR
            linarith [hsub i]
          rcases mem_uIcc.1 hxI with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
    have hle : w.im ≤ top w.re := (abs_le.1 hy).2
    set A := (fun y : ℝ => (⟨w.re, y⟩ : ℂ)) '' uIcc w.im (top w.re)
    set B := (fun x : ℝ => (⟨x, top x⟩ : ℂ)) '' uIcc w.re d
    set C := (fun y : ℝ => (⟨d, y⟩ : ℂ)) '' uIcc (top d) (-top d)
    have hA : A ⊆ W := fun z hz => by
      refine ⟨segment_subset_region (fun y hy' => ?_) hz, ?_⟩
      · rw [uIcc_of_le hle, mem_Icc] at hy'
        exact hcol y (by rw [abs_of_nonneg hnn, abs_of_nonneg (hnn.trans hy'.1)]; exact hy'.1)
          (by rw [abs_of_nonneg (hnn.trans hy'.1)]; exact hy'.2)
      · obtain ⟨y, -, rfl⟩ := hz
        exact fun ⟨i, hi, _⟩ => hgood i hi
    have hB : B ⊆ W := by
      rintro _ ⟨x, hxI, rfl⟩
      have hxabs : |x| ≤ 1 := by
        rcases mem_uIcc.1 hxI with ⟨a, b⟩ | ⟨a, b⟩ <;>
          exact abs_le.2 ⟨by linarith [(abs_le.1 hx).1, (abs_le.1 hd1).1],
            by linarith [(abs_le.1 hx).2, (abs_le.1 hd1).2]⟩
      refine ⟨segment_subset_region (a := top x) (b := top x) (fun y hy' => ?_)
        ⟨top x, left_mem_uIcc, rfl⟩, fun ⟨i, hi, _⟩ => hdside x hxI i hi⟩
      rw [uIcc_self, mem_singleton_iff] at hy'
      subst hy'
      exact ⟨(Real.sq_sqrt (by nlinarith [(sq_le_one_iff_abs_le_one x).2 hxabs])).le,
        hcirc x hxabs⟩
    have hC : C ⊆ W := fun z hz => by
      refine ⟨segment_subset_region (fun y hy' => ⟨?_, fun i => ?_⟩) hz, ?_⟩
      · have h1 : |y| ≤ top d := by
          rcases mem_uIcc.1 hy' with ⟨a, b⟩ | ⟨a, b⟩ <;>
            exact abs_le.2 ⟨by linarith [Real.sqrt_nonneg (1 - d ^ 2)],
              by linarith [Real.sqrt_nonneg (1 - d ^ 2)]⟩
        calc y ^ 2 = |y| ^ 2 := (sq_abs y).symm
          _ ≤ top d ^ 2 := pow_le_pow_left₀ (abs_nonneg y) h1 2
          _ = 1 - d ^ 2 := Real.sq_sqrt (by nlinarith [(sq_le_one_iff_abs_le_one d).2 hd1])
      · have h2 := pow_le_pow_left₀ (radius_pos i).le (hd i) 2
        rw [sq_abs] at h2
        linarith [sq_nonneg y, show holeRadius g ^ 2 = (1 / (3 * (g : ℝ))) ^ 2 from rfl]
      · obtain ⟨y, -, rfl⟩ := hz
        rintro ⟨i, hi, -⟩
        have h2 := hd i
        simp only at hi
        rw [hi, sub_self, abs_zero] at h2
        linarith [radius_pos i, show holeRadius g = 1 / (3 * (g : ℝ)) from rfl]
    have hBc : IsPreconnected B :=
      isPreconnected_uIcc.image _ (by simpa using (harc 1).continuousOn)
    refine ⟨((A ∪ B) ∪ C) ∪ low, union_subset (union_subset (union_subset hA hB) hC) hlow,
      Or.inr h0, Or.inl (Or.inl (Or.inl ⟨w.im, left_mem_uIcc, rfl⟩)), ?_⟩
    exact IsPreconnected.union (⟨d, -top d⟩ : ℂ) (Or.inr ⟨_, right_mem_uIcc, rfl⟩)
      ⟨d, abs_le.1 hd1, rfl⟩
      (IsPreconnected.union (⟨d, top d⟩ : ℂ) (Or.inr ⟨d, right_mem_uIcc, rfl⟩)
        ⟨_, left_mem_uIcc, rfl⟩
        (IsPreconnected.union (⟨w.re, top w.re⟩ : ℂ) ⟨_, right_mem_uIcc, rfl⟩
          ⟨_, left_mem_uIcc, rfl⟩ (isPreconnected_uIcc.image _ (hvert _).continuousOn) hBc)
        (isPreconnected_uIcc.image _ (hvert _).continuousOn)) hlowc

/-- **The standard surface without the meridians is connected.** -/
theorem isConnected_carrier_diff_meridians (g : ℕ) :
    IsConnected (carrier g \ ⋃ i, range (standardMeridian (g := g) i)) := by
  set W := {w : ℂ | 0 ≤ profile g w.re w.im ∧ ¬∃ i : Fin g, w.re = holeCentre i ∧ 0 < w.im}
  have hset : carrier g \ ⋃ i, range (standardMeridian (g := g) i) =
      sheet g 1 '' W ∪ sheet g (-1) '' W := by
    ext q
    constructor
    · rintro ⟨hq, hn⟩
      rw [carrier_eq_union] at hq
      have key : ∀ s : ℝ, s ^ 2 = 1 → q ∈ sheet g s '' {w : ℂ | 0 ≤ profile g w.re w.im} →
          q ∈ sheet g s '' W := by
        rintro s hs ⟨w, hw, rfl⟩
        refine ⟨w, ⟨hw, fun ⟨i, hi, hi'⟩ => hn (mem_iUnion.2 ⟨i, ?_⟩)⟩, rfl⟩
        rw [range_standardMeridian]
        exact ⟨sheet_mem_carrier hs hw, by simp [sheet, hi], by simpa [sheet] using hi'⟩
      exact hq.imp (key 1 (by norm_num)) (key (-1) (by norm_num))
    · have key : ∀ s : ℝ, s ^ 2 = 1 → ∀ w ∈ W,
          sheet g s w ∈ carrier g \ ⋃ i, range (standardMeridian (g := g) i) := fun s hs w hw => by
        refine ⟨sheet_mem_carrier hs hw.1, fun h => ?_⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        rw [range_standardMeridian] at hi
        exact hw.2 ⟨i, by simpa [sheet] using hi.2.1, by simpa [sheet] using hi.2.2⟩
      rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      exacts [key 1 (by norm_num) w hw, key (-1) (by norm_num) w hw]
  rw [hset]
  have h0 : (⟨0, -1⟩ : ℂ) ∈ W := by
    refine ⟨?_, fun ⟨i, _, h⟩ => by simp at h; exact h.not_ge zero_le_one⟩
    simp [profile_eq]
  have heq : sheet g 1 ⟨0, -1⟩ = sheet g (-1) ⟨0, -1⟩ := by
    ext k; fin_cases k <;> simp [sheet, profile_eq]
  exact ⟨⟨_, Or.inl (mem_image_of_mem _ h0)⟩, IsPreconnected.union (sheet g 1 ⟨0, -1⟩)
    (mem_image_of_mem _ h0) (heq ▸ mem_image_of_mem _ h0)
    ((isPreconnected_slitRegion g).image _ (continuous_sheet g 1).continuousOn)
    ((isPreconnected_slitRegion g).image _ (continuous_sheet g (-1)).continuousOn)⟩

end FloerAnalysis.Surgery
