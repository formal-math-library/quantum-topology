/-
A bound near finitely many points of the quadrant from bounds on the axes.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreePolynomial
import Mathlib.Analysis.Complex.AbsMax

/-!
# A bound near the crossings

Let `E` be holomorphic on the closed first quadrant off small discs about finitely many points,
bounded by `C` on the axes and at infinity, and let it be within a factor `C` of a function `F`
holomorphic on a fixed disc about each point, on the annulus between the two discs.  The product
of `E` with the Blaschke factors of the points is small on the small circles against the bound of
`F` on the fixed ones, so by the maximum principle that bound does not depend on the small discs.

## Main results

* `FloerAnalysis.Link.exists_bound_near_crossings`: the bound.
-/

open Filter Topology Set Metric Complex Bornology
open scoped ComplexConjugate

noncomputable section

namespace FloerAnalysis.Link

/-- The Blaschke factor of the quadrant at `p`. -/
def quadrantBlaschke (p z : ℂ) : ℂ := (z ^ 2 - p ^ 2) / (z ^ 2 - conj p ^ 2)

/-- The denominator does not vanish on the closed quadrant. -/
theorem sq_sub_conj_sq_ne_zero {p z : ℂ} (hp : p ∈ quadrant) (hz : z ∈ closedQuadrant) :
    z ^ 2 - conj p ^ 2 ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  simp only [sub_im, sq, mul_im, conj_re, conj_im, zero_im] at h1
  nlinarith [mul_pos hp.1 hp.2, mul_nonneg hz.1 hz.2]

/-- The factor has modulus one on the axes and at most one in the quadrant. -/
theorem norm_quadrantBlaschke_le {p z : ℂ} (hp : p ∈ quadrant) (hz : z ∈ closedQuadrant) :
    ‖quadrantBlaschke p z‖ ≤ 1 := by
  rw [quadrantBlaschke, norm_div,
    div_le_one (norm_pos_iff.2 (sq_sub_conj_sq_ne_zero hp hz)), ← sq_le_sq₀ (norm_nonneg _)
      (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, sq, mul_re, mul_im, conj_re, conj_im]
  nlinarith [mul_nonneg (mul_nonneg hz.1 hz.2) (mul_pos hp.1 hp.2).le]

/-- The factor vanishes only at its point. -/
theorem quadrantBlaschke_ne_zero {p z : ℂ} (hp : p ∈ quadrant) (hz : z ∈ closedQuadrant)
    (hne : z ≠ p) : quadrantBlaschke p z ≠ 0 := by
  refine div_ne_zero (fun h => ?_) (sq_sub_conj_sq_ne_zero hp hz)
  have h' : (z - p) * (z + p) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact hne (sub_eq_zero.1 h1)
  · have := congrArg Complex.re h1
    simp at this
    linarith [hp.1, hz.1]

/-- The factor is holomorphic on the closed quadrant. -/
theorem differentiableAt_quadrantBlaschke {p z : ℂ} (hp : p ∈ quadrant)
    (hz : z ∈ closedQuadrant) : DifferentiableAt ℂ (quadrantBlaschke p) z := by
  unfold quadrantBlaschke
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (sq_sub_conj_sq_ne_zero hp hz)

/-- **The bound near the crossings.**  For small `ρ` there is for every `C` a bound `C'` such
that, for small `r`, a function holomorphic off the discs of radius `r` about the points, at most
`C` on the axes and at infinity, and a function holomorphic on each disc of radius `ρ` that is
within the factor `C` of it on the annulus, force the second to be at most `C'`. -/
theorem exists_bound_near_crossings {c : ℕ} {p : Fin c → ℂ} (hp : Function.Injective p)
    (hq : ∀ i, p i ∈ quadrant) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ C : ℝ, 0 ≤ C → ∃ C' : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ (E : ℂ → ℂ) (F : Fin c → ℂ → ℂ),
        ContinuousOn E (closedQuadrant \ ⋃ i, ball (p i) r) →
        DifferentiableOn ℂ E (quadrant \ ⋃ i, closedBall (p i) r) →
        (∀ z ∈ closedQuadrant, z.re = 0 ∨ z.im = 0 → ‖E z‖ ≤ C) →
        (∀ᶠ z in cocompact ℂ ⊓ 𝓟 closedQuadrant, ‖E z‖ ≤ C) →
        (∀ i, DiffContOnCl ℂ (F i) (ball (p i) ρ)) →
        (∀ i, ∀ z, r ≤ dist z (p i) → dist z (p i) ≤ ρ →
          ‖E z‖ ≤ C * ‖F i z‖ ∧ ‖F i z‖ ≤ C * ‖E z‖) →
        ∀ i, ∀ z ∈ closedBall (p i) ρ, ‖F i z‖ ≤ C' := by
  classical
  have hqo : IsOpen quadrant :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)
  have hball : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, closedBall (p i) ρ ⊆ quadrant := by
    refine nhdsWithin_le_nhds (eventually_all.2 fun i => ?_)
    exact eventually_closedBall_subset (hqo.mem_nhds (hq i))
  have hsep : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * ρ < dist (p i) (p j) := by
    refine nhdsWithin_le_nhds (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
    by_cases hij : i = j
    · exact Eventually.of_forall fun ρ h => absurd hij h
    · refine ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually_lt_const
        (dist_pos.2 fun h => hij (hp h)) |>.mono fun ρ h _ => h
  filter_upwards [hball, hsep, (self_mem_nhdsWithin : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ)]
    with ρ hρq hρs hρ C hC
  have hρ : (0 : ℝ) < ρ := hρ
  set P : ℂ → ℂ := fun z => ∏ i, quadrantBlaschke (p i) z with hP
  -- bounds of the factors on the fixed discs and circles
  have hK : IsCompact (⋃ i, sphere (p i) ρ) := isCompact_iUnion fun i => isCompact_sphere _ _
  have hsph : ∀ z ∈ ⋃ i, sphere (p i) ρ, z ∈ closedQuadrant ∧ ∀ j, z ≠ p j := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    have hzq := hρq i (sphere_subset_closedBall hi)
    refine ⟨⟨hzq.1.le, hzq.2.le⟩, fun j hj => ?_⟩
    subst hj
    rcases eq_or_ne j i with rfl | hji
    · rw [mem_sphere, dist_self] at hi
      exact hρ.ne hi
    · rw [mem_sphere] at hi
      linarith [hρs j i hji, hi]
  obtain ⟨b, hb, hbP⟩ : ∃ b > 0, ∀ z ∈ ⋃ i, sphere (p i) ρ, b ≤ ‖P z‖ := by
    rcases (⋃ i, sphere (p i) ρ).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => absurd hz (h ▸ notMem_empty z)⟩
    have hc : ContinuousOn (fun z => ‖P z‖) (⋃ i, sphere (p i) ρ) := fun z hz =>
      ((DifferentiableAt.fun_finsetProd fun i _ =>
        differentiableAt_quadrantBlaschke (hq i) (hsph z hz).1).continuousAt.norm).continuousWithinAt
    obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn h hc
    refine ⟨_, ?_, fun z hz => hmin hz⟩
    exact norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun i _ =>
      quadrantBlaschke_ne_zero (hq i) (hsph z₀ hz₀).1 ((hsph z₀ hz₀).2 i))
  have hzero : ∀ δ > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ∀ z ∈ closedBall (p i) r,
      ‖quadrantBlaschke (p i) z‖ ≤ δ := by
    intro δ hδ
    refine eventually_all.2 fun i => ?_
    have hc : ContinuousAt (fun z => ‖quadrantBlaschke (p i) z‖) (p i) :=
      (differentiableAt_quadrantBlaschke (hq i) ⟨(hq i).1.le, (hq i).2.le⟩).continuousAt.norm
    have h0 : ‖quadrantBlaschke (p i) (p i)‖ = 0 := by simp [quadrantBlaschke]
    obtain ⟨s, hs, hsub⟩ := nhds_basis_closedBall.mem_iff.1
      (hc.preimage_mem_nhds (h0 ▸ Iic_mem_nhds hδ))
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs)] with r hr z hz
    exact hsub (closedBall_subset_closedBall hr.le hz)
  -- the two circles
  refine ⟨(C + 1) * (2 * C + 1) / b, ?_⟩
  filter_upwards [hzero (b / (2 * (C + 1) ^ 2)) (by positivity),
    nhdsWithin_le_nhds (Iio_mem_nhds hρ), (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r)]
    with r hrB hrρ hr E F hEc hEd hax hinf hF hann
  have hdisj : ∀ i, ∀ z ∈ closedBall (p i) ρ, ∀ j, j ≠ i → r < dist z (p j) := by
    intro i z hz j hj
    have h1 := dist_triangle (p j) z (p i)
    rw [dist_comm (p j) z] at h1
    rw [mem_closedBall] at hz
    have hrρ' : r < ρ := hrρ
    linarith [hρs j i hj]
  have hin : ∀ i, ∀ z ∈ closedBall (p i) ρ, r ≤ dist z (p i) →
      z ∈ closedQuadrant \ ⋃ j, ball (p j) r := by
    intro i z hz hzi
    refine ⟨⟨(hρq i hz).1.le, (hρq i hz).2.le⟩, fun h => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rcases eq_or_ne j i with rfl | hji
    · exact not_lt.2 hzi (mem_ball.1 hj)
    · exact (hdisj i z hz j hji).not_gt (mem_ball.1 hj)
  rcases isEmpty_or_nonempty (Fin c) with hc | hc
  · exact fun i => hc.elim i
  -- the largest value of `E` on the fixed circles
  have hsne : (⋃ i, sphere (p i) ρ).Nonempty :=
    ⟨p hc.some + ρ, mem_iUnion.2 ⟨hc.some, by simp [abs_of_pos hρ]⟩⟩
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hsne (hEc.norm.mono fun z hz => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact hin i z (sphere_subset_closedBall hi) (by rw [mem_sphere] at hi; exact hi ▸ hrρ.le))
  set M := ‖E z₀‖ with hM
  have hFM : ∀ i, ∀ z ∈ closedBall (p i) ρ, ‖F i z‖ ≤ C * M := by
    intro i z hz
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hF i) (fun w hw => ?_)
      (by rwa [closure_ball _ hρ.ne'])
    rw [frontier_ball _ hρ.ne'] at hw
    have hw' : dist w (p i) = ρ := hw
    exact (hann i w (hw' ▸ hrρ.le) hw'.le).2.trans
      (mul_le_mul_of_nonneg_left (hmax (mem_iUnion.2 ⟨i, hw⟩)) hC)
  -- the maximum principle for the product
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ z ∈ closedQuadrant, R₀ ≤ ‖z‖ → ‖E z‖ ≤ C := by
    rw [eventually_inf_principal, ← cobounded_eq_cocompact,
      ← comap_norm_atTop, eventually_comap] at hinf
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hinf
    exact ⟨R₀, fun z hz hzR => hR₀ ‖z‖ hzR z rfl hz⟩
  set R : ℝ := max R₀ (‖z₀‖ + 1) with hR
  set U : Set ℂ := (quadrant \ ⋃ i, closedBall (p i) r) ∩ ball 0 R with hU
  have hUcl : closure U ⊆ closedQuadrant \ ⋃ i, ball (p i) r := by
    refine closure_minimal ?_ (isClosed_closedQuadrant.sdiff (isOpen_iUnion fun i => isOpen_ball))
    rintro z ⟨⟨hzq, hzb⟩, -⟩
    exact ⟨⟨hzq.1.le, hzq.2.le⟩, fun h => hzb (iUnion_mono (fun i => ball_subset_closedBall) h)⟩
  have hUo : IsOpen U := (hqo.sdiff
    (isClosed_iUnion_of_finite fun i => isClosed_closedBall)).inter isOpen_ball
  have hPd : ∀ z ∈ closedQuadrant, DifferentiableAt ℂ P z := fun z hz =>
    DifferentiableAt.fun_finsetProd fun i _ => differentiableAt_quadrantBlaschke (hq i) hz
  have hP1 : ∀ z ∈ closedQuadrant, ∀ i, ‖P z‖ ≤ ‖quadrantBlaschke (p i) z‖ ∧ ‖P z‖ ≤ 1 := by
    intro z hz i
    have h0 : ∀ j, ‖quadrantBlaschke (p j) z‖ ≤ 1 := fun j => norm_quadrantBlaschke_le (hq j) hz
    simp only [P, norm_prod]
    refine ⟨?_, Finset.prod_le_one (fun j _ => norm_nonneg _) fun j _ => h0 j⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one (fun j _ => norm_nonneg _) fun j _ => h0 j)
  have hM0 : 0 ≤ M := norm_nonneg _
  have hbd : ∀ z ∈ frontier U, ‖E z * P z‖ ≤ max C (b / 2 * M) := by
    intro z hz
    rw [hUo.frontier_eq] at hz
    obtain ⟨hzc, hzU⟩ := hz
    obtain ⟨hzq, hzb⟩ := hUcl hzc
    have hzR : z ∈ closedBall (0 : ℂ) R :=
      closure_ball_subset_closedBall (closure_mono inter_subset_right hzc)
    rw [norm_mul]
    have hsimple : ‖E z‖ ≤ C → ‖E z‖ * ‖P z‖ ≤ max C (b / 2 * M) := fun h =>
      ((mul_le_of_le_one_right (norm_nonneg _) (hP1 z hzq hc.some).2).trans h).trans
        (le_max_left _ _)
    by_cases hax' : z.re = 0 ∨ z.im = 0
    · exact hsimple (hax z hzq hax')
    by_cases hzR' : R₀ ≤ ‖z‖
    · exact hsimple (hR₀ z hzq hzR')
    push Not at hax' hzR'
    obtain ⟨i, hi⟩ : ∃ i, z ∈ closedBall (p i) r := by
      by_contra h
      refine hzU ⟨⟨⟨hzq.1.lt_of_ne' hax'.1, hzq.2.lt_of_ne' hax'.2⟩,
        fun h' => h (mem_iUnion.1 h')⟩, ?_⟩
      rw [mem_ball_zero_iff]
      exact hzR'.trans_le (le_max_left _ _)
    have hzi : r ≤ dist z (p i) := not_lt.1 fun h => hzb (mem_iUnion.2 ⟨i, h⟩)
    have hziρ : dist z (p i) ≤ ρ := (mem_closedBall.1 hi).trans hrρ.le
    refine le_trans ?_ (le_max_right _ _)
    calc ‖E z‖ * ‖P z‖ ≤ (C * (C * M)) * (b / (2 * (C + 1) ^ 2)) :=
          mul_le_mul ((hann i z hzi hziρ).1.trans
            (mul_le_mul_of_nonneg_left (hFM i z hziρ) hC))
            ((hP1 z hzq i).1.trans (hrB i z hi)) (norm_nonneg _) (by positivity)
      _ = (C ^ 2 / (C + 1) ^ 2) * (b / 2 * M) := by field_simp
      _ ≤ b / 2 * M := mul_le_of_le_one_left (by positivity)
          ((div_le_one (by positivity)).2 (by gcongr; linarith))
  have hd : DiffContOnCl ℂ (fun z => E z * P z) U :=
    ⟨fun z hz => ((hEd.mono inter_subset_left) z hz).mul
        (hPd z ⟨hz.1.1.1.le, hz.1.1.2.le⟩).differentiableWithinAt,
      (hEc.mono hUcl).mul fun z hz => (hPd z (hUcl hz).1).continuousAt.continuousWithinAt⟩
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hz₀
  have hz₀ρ : dist z₀ (p i₀) = ρ := hi₀
  have hz₀U : z₀ ∈ closure U := by
    refine subset_closure ⟨⟨hρq i₀ (sphere_subset_closedBall hi₀), fun h => ?_⟩, ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      rcases eq_or_ne j i₀ with rfl | hji
      · exact (hz₀ρ ▸ hrρ).not_ge (mem_closedBall.1 hj)
      · exact (hdisj i₀ z₀ hz₀ρ.le j hji).not_ge (mem_closedBall.1 hj)
    · rw [mem_ball_zero_iff]
      exact (lt_add_one _).trans_le (le_max_right _ _)
  have hkey := norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset inter_subset_right) hd hbd hz₀U
  rw [norm_mul] at hkey
  have hlow : M * b ≤ max C (b / 2 * M) :=
    (mul_le_mul_of_nonneg_left (hbP z₀ (mem_iUnion.2 ⟨i₀, hi₀⟩)) hM0).trans hkey
  have hMb : M ≤ 2 * C / b := by
    rw [le_div_iff₀ hb]
    rcases le_total C (b / 2 * M) with h | h
    · rw [max_eq_right h] at hlow
      nlinarith
    · rw [max_eq_left h] at hlow
      linarith
  intro i z hz
  refine (hFM i z hz).trans ((mul_le_mul_of_nonneg_left hMb hC).trans ?_)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith) hb.le

end FloerAnalysis.Link

end
