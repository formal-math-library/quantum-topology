import Canon.BordismPresentation.StringNet.Orientation
import Canon.Lemmas.PL.AffineGerm
import Mathlib.Analysis.Complex.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Positive piecewise-linear maps of half-planes

A selection among finitely many affine maps on the upper side of the real axis that is positive
above the axis is near some point of every interval of the axis a single affine map of positive
determinant.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology

/-- Two affine maps of the plane with equal values at two real points agree on the real axis. -/
theorem eq_of_eq_on_real {T T' : ℂ →ᵃ[ℝ] ℂ} {x y : ℝ} (hxy : x ≠ y) (hx : T x = T' x)
    (hy : T y = T' y) (z : ℝ) : T z = T' z := by
  have h0 : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  have h1 : (z : ℂ) = AffineMap.lineMap (x : ℂ) (y : ℂ) ((z - x) / (y - x)) := by
    rw [AffineMap.lineMap_apply_module', Complex.real_smul, ← Complex.ofReal_sub,
      ← Complex.ofReal_mul, div_mul_cancel₀ _ h0, ← Complex.ofReal_add, sub_add_cancel]
  rw [h1, AffineMap.apply_lineMap, AffineMap.apply_lineMap, hx, hy]

/-- An affine map of the plane that agrees with another on the real axis and at a point off it is
equal to it. -/
theorem eq_of_eq_on_real_of_im_ne_zero {T T' : ℂ →ᵃ[ℝ] ℂ} (h : ∀ x : ℝ, T x = T' x) {y : ℂ}
    (hy : y.im ≠ 0) (he : T y = T' y) : T = T' := by
  have hd : ∀ v : ℂ, (T.linear - T'.linear) v = T v - T' v := fun v => by
    rw [LinearMap.sub_apply, show T v = T.linear v + T 0 by simpa using T.map_vadd 0 v,
      show T' v = T'.linear v + T' 0 by simpa using T'.map_vadd 0 v,
      show T 0 = T' 0 by simpa using h 0]
    abel
  have h1 : (T.linear - T'.linear) 1 = 0 := by rw [hd]; simpa [sub_eq_zero] using h 1
  have hI : y.im • (T.linear - T'.linear) Complex.I = 0 := by
    have h2 : (T.linear - T'.linear) (y.re • (1 : ℂ) + y.im • Complex.I) = 0 := by
      rw [show y.re • (1 : ℂ) + y.im • Complex.I = y by apply Complex.ext <;> simp, hd, he,
        sub_self]
    rwa [map_add, map_smul, map_smul, h1, smul_zero, zero_add] at h2
  have hI' : (T.linear - T'.linear) Complex.I = 0 := (smul_eq_zero.1 hI).resolve_left hy
  have hl : T.linear = T'.linear := sub_eq_zero.1 (Complex.basisOneI.ext fun i => by
    fin_cases i <;> simp [Complex.coe_basisOneI, -LinearMap.sub_apply, h1, hI'])
  exact AffineMap.ext_linear hl (p := 0) (by simpa using h 0)

/-- Above some point of an interval of the real axis, a positive selection among finitely many
affine maps is one affine map of positive determinant. -/
theorem exists_halfBall_affine {f : ℂ → ℂ} {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    (hf : ContinuousOn f (Icc a b ×ℂ Icc 0 c)) (A : Finset (ℂ →ᵃ[ℝ] ℂ))
    (hsel : ∀ z ∈ Icc a b ×ℂ Icc 0 c, ∃ T ∈ A, f z = T z)
    (hpos : ∀ z ∈ Ioo a b ×ℂ Ioo 0 c, PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) f z) :
    ∃ x ∈ Ioo a b, ∃ r > 0, ∃ T : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det T.linear ∧
      ∀ z : ℂ, ‖z - x‖ < r → 0 ≤ z.im → f z = T z := by
  classical
  -- a point of the interval at which two members agree only when they agree on the axis
  have hfin : {x : ℝ | ∃ T ∈ A, ∃ T' ∈ A, T x = T' x ∧ ∃ y : ℝ, T y ≠ T' y}.Finite := by
    refine (Set.Finite.biUnion (A ×ˢ A).finite_toSet
      (t := fun p => {x : ℝ | p.1 x = p.2 x ∧ ∃ y : ℝ, p.1 y ≠ p.2 y}) fun p _ => ?_).subset ?_
    · refine Set.Subsingleton.finite fun x hx y hy => ?_
      by_contra hxy
      obtain ⟨z, hz⟩ := hx.2
      exact hz (eq_of_eq_on_real hxy hx.1 hy.1 z)
    · rintro x ⟨T, hT, T', hT', h⟩
      exact mem_biUnion (x := (T, T')) (by simp [hT, hT']) h
  obtain ⟨x, hx, hgen⟩ := (Ioo_infinite hab).exists_notMem_finite hfin
  have hne : ∀ T ∈ A, ∀ T' ∈ A, ∀ᶠ z in 𝓝 (x : ℂ), z.im ≠ 0 → T z = T' z → T = T' := by
    intro T hT T' hT'
    by_cases h : T x = T' x
    · have hall : ∀ y : ℝ, T y = T' y := fun y => by
        by_contra hy
        exact hgen ⟨T, hT, T', hT', h, y, hy⟩
      exact Eventually.of_forall fun z hz he => eq_of_eq_on_real_of_im_ne_zero hall hz he
    · filter_upwards [(isOpen_ne_fun T.continuous_of_finiteDimensional
        T'.continuous_of_finiteDimensional).mem_nhds h] with z hz _ he
      exact absurd he hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_all_finset A).2 fun T hT => (eventually_all_finset A).2 fun T' hT' =>
      hne T hT T' hT')
  obtain ⟨r', hr', hrr, hra, hrb, hrc⟩ :
      ∃ r' > 0, r' ≤ r ∧ r' ≤ x - a ∧ r' ≤ b - x ∧ r' ≤ c :=
    ⟨min (min r c) (min (x - a) (b - x)),
      lt_min (lt_min hr hc) (lt_min (by linarith [hx.1]) (by linarith [hx.2])),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _), (min_le_left _ _).trans (min_le_right _ _)⟩
  set U : Set ℂ := Metric.ball (x : ℂ) r' ∩ {z | 0 < z.im} with hU
  have hUc : Convex ℝ U := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hsub : ∀ z ∈ Metric.ball (x : ℂ) r', 0 ≤ z.im → z ∈ Ioo a b ×ℂ Ico 0 c := by
    intro z hz hz0
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have h1 := (Complex.abs_re_le_norm (z - x)).trans_lt hz
    have h2 := (Complex.abs_im_le_norm (z - x)).trans_lt hz
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
      abs_lt] at h1 h2
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hz0, by linarith [h2.2]⟩
  have hsubK : ∀ z ∈ Metric.ball (x : ℂ) r', 0 ≤ z.im → z ∈ Icc a b ×ℂ Icc 0 c := fun z hz hz0 =>
    ⟨Ioo_subset_Icc_self (hsub z hz hz0).1, Ico_subset_Icc_self (hsub z hz hz0).2⟩
  have hy : (x : ℂ) + ((r' / 2 : ℝ) : ℂ) * Complex.I ∈ U := by
    refine ⟨?_, by simp [hr']⟩
    rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  set y : ℂ := (x : ℂ) + ((r' / 2 : ℝ) : ℂ) * Complex.I with hy'
  obtain ⟨T, hT, hfT⟩ := hsel y (hsubK y hy.1 (le_of_lt hy.2))
  have heq : EqOn f T U :=
    PL.eqOn_of_selection_of_isPreconnected hUc.isPreconnected
      (hf.mono fun z hz => hsubK z hz.1 (le_of_lt hz.2)) A
      (fun z hz => hsel z (hsubK z hz.1 (le_of_lt hz.2)))
      (fun z hz S hS S' hS' he => hball z (Metric.ball_subset_ball hrr hz.1) S hS S' hS'
        (ne_of_gt hz.2) he) hT hy hfT
  have hopen : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  obtain ⟨u, hu, B, hB, hfB⟩ := hpos y
    ⟨(hsub y hy.1 hy.2.le).1, hy.2, (hsub y hy.1 hy.2.le).2.2⟩
  have hTB : T ∈ B := PL.affineMap_mem_of_forall_exists_eq T B
    ⟨y, mem_interior_iff_mem_nhds.2 (inter_mem hu (hopen.mem_nhds hy))⟩ fun z hz => by
      obtain ⟨S, hS, hfS⟩ := hfB z hz.1
      exact ⟨S, hS, by rw [← heq hz.2]; exact hfS⟩
  refine ⟨x, hx, r', hr', T, by simpa using hB T hTB, fun z hz hz0 => ?_⟩
  have hzb : z ∈ Metric.ball (x : ℂ) r' := by rwa [Metric.mem_ball, Complex.dist_eq]
  have hcl : EqOn f T (Metric.ball (x : ℂ) r' ∩ {w | 0 ≤ w.im}) :=
    heq.of_subset_closure (hf.mono fun w hw => hsubK w hw.1 hw.2)
      T.continuous_of_finiteDimensional.continuousOn
      (fun w hw => ⟨hw.1, show 0 ≤ w.im from hw.2.le⟩) <| by
      intro w hw
      refine Metric.isOpen_ball.inter_closure ⟨hw.1, ?_⟩
      rw [show {z : ℂ | 0 < z.im} = Complex.im ⁻¹' Ioi 0 from rfl, Complex.closure_preimage_im]
      simpa using hw.2
  exact hcl ⟨hzb, hz0⟩

end BordismPresentation.StringNets
