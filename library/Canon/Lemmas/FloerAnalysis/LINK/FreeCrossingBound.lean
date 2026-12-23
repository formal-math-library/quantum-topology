/-
Two-sided bounds for a product near the crossings.
-/
import Canon.Lemmas.FloerAnalysis.LINK.CrossingBound
import Canon.Lemmas.FloerAnalysis.LINK.FreeExtension
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The product near the crossings is bounded above and below

Let `E` be holomorphic without zeros on the closed quadrant off small discs about finitely many
points, bounded with its inverse on the axes and at infinity, and let functions `g` have simple
zeros at the points.  If on each annulus `F = E a` with `a` close to `g` and `F` holomorphic
without zeros on the fixed disc, then `F` and its inverse are bounded independently of the small
discs: `CrossingBound` applies to `E` times the Blaschke factors, which is comparable with `F`,
and to its inverse.

## Main results

* `FloerAnalysis.Link.exists_bound_product`: the bounds.
-/

open Filter Topology Set Metric Complex Bornology
open scoped ComplexConjugate

noncomputable section

namespace FloerAnalysis.Link

/-- The factor has modulus one on the axes. -/
theorem norm_quadrantBlaschke_eq_one {p z : ℂ} (hp : p ∈ quadrant) (hz : z ∈ closedQuadrant)
    (h : z.re = 0 ∨ z.im = 0) : ‖quadrantBlaschke p z‖ = 1 := by
  have hre : conj (z ^ 2) = z ^ 2 := by
    rw [conj_eq_iff_im]
    rcases h with h | h <;> simp [sq, h]
  rw [quadrantBlaschke, norm_div, div_eq_one_iff_eq
    (norm_ne_zero_iff.2 (sq_sub_conj_sq_ne_zero hp hz)), ← norm_conj (z ^ 2 - p ^ 2), map_sub, hre,
    map_pow]

/-- The factor tends to one at infinity. -/
theorem tendsto_quadrantBlaschke (p : ℂ) :
    Tendsto (quadrantBlaschke p) (cocompact ℂ) (𝓝 1) := by
  have hsq : Tendsto (fun z : ℂ => ‖z ^ 2 - conj p ^ 2‖) (cocompact ℂ) atTop := by
    refine tendsto_atTop_mono (fun z => norm_sub_norm_le (z ^ 2) (conj p ^ 2)) ?_
    refine tendsto_atTop_add_const_right _ _ ?_
    simp only [norm_pow]
    exact (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop
  have hd : Tendsto (fun z : ℂ => (z ^ 2 - conj p ^ 2)⁻¹) (cocompact ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 hsq)
  have h := (hd.const_mul (conj p ^ 2 - p ^ 2)).const_add 1
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hsq.eventually (eventually_gt_atTop 0)] with z hz
  rw [quadrantBlaschke, ← div_eq_mul_inv, eq_div_iff (norm_pos_iff.1 hz), add_mul, one_mul,
    div_mul_cancel₀ _ (norm_pos_iff.1 hz)]
  ring

variable {c : ℕ} {p : Fin c → ℂ}

/-- Near one of the points the product of the factors and a function with a simple zero there are
comparable with the distance. -/
theorem exists_compare_dist (hp : Function.Injective p) (hq : ∀ i, p i ∈ quadrant)
    {g : Fin c → ℂ → ℂ} (hg : ∀ i, AnalyticAt ℂ (g i) (p i)) (hg0 : ∀ i, g i (p i) = 0)
    (hg1 : ∀ i, deriv (g i) (p i) ≠ 0) :
    ∃ m > 0, ∃ M, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ∀ z ∈ closedBall (p i) ρ,
      (m * dist z (p i) ≤ ‖g i z‖ ∧ ‖g i z‖ ≤ M * dist z (p i)) ∧
      m * dist z (p i) ≤ ‖∏ j, quadrantBlaschke (p j) z‖ ∧
        ‖∏ j, quadrantBlaschke (p j) z‖ ≤ M * dist z (p i) := by
  classical
  have key : ∀ (f : ℂ → ℂ) (h : ℂ → ℂ) (a : ℂ), ContinuousAt h a → h a ≠ 0 →
      (∀ᶠ z in 𝓝 a, f z = (z - a) * h z) → ∀ m M : ℝ, m < ‖h a‖ → ‖h a‖ < M →
      ∀ᶠ z in 𝓝 a, m * dist z a ≤ ‖f z‖ ∧ ‖f z‖ ≤ M * dist z a := by
    intro f h a hc _ hf m M hm hM
    filter_upwards [hf, hc.norm.eventually (lt_mem_nhds hm),
      hc.norm.eventually (gt_mem_nhds hM)] with z hz h1 h2
    rw [hz, norm_mul, dist_eq_norm, mul_comm m, mul_comm M]
    constructor <;> gcongr
  let d : Fin c → ℂ → ℂ := fun i z => (z + p i) / (z ^ 2 - conj (p i) ^ 2) *
    ∏ j ∈ Finset.univ.erase i, quadrantBlaschke (p j) z
  have hcl : ∀ i, p i ∈ closedQuadrant := fun i => ⟨(hq i).1.le, (hq i).2.le⟩
  have hd : ∀ i, ContinuousAt (d i) (p i) := fun i => by
    have h1 : ContinuousAt (fun z => (z + p i) / (z ^ 2 - conj (p i) ^ 2)) (p i) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (sq_sub_conj_sq_ne_zero (hq i) (hcl i))
    have h2 : ContinuousAt (fun z => ∏ j ∈ Finset.univ.erase i, quadrantBlaschke (p j) z) (p i) :=
      tendsto_finsetProd _ fun j _ =>
        (differentiableAt_quadrantBlaschke (hq j) (hcl i)).continuousAt
    exact h1.mul h2
  have hd0 : ∀ i, d i (p i) ≠ 0 := fun i => mul_ne_zero
    (div_ne_zero (fun h => by
        have := congrArg Complex.re h
        simp at this
        linarith [(hq i).1])
      (sq_sub_conj_sq_ne_zero (hq i) (hcl i)))
    (Finset.prod_ne_zero_iff.2 fun j hj =>
      quadrantBlaschke_ne_zero (hq j) (hcl i) (hp.ne (Finset.ne_of_mem_erase hj).symm))
  have hprod : ∀ i z, ∏ j, quadrantBlaschke (p j) z = (z - p i) * d i z := fun i z => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [d, quadrantBlaschke]
    ring
  have hs : ∀ i, ContinuousAt (dslope (g i) (p i)) (p i) := fun i =>
    continuousAt_dslope_same.2 (hg i).differentiableAt
  have hs0 : ∀ i, dslope (g i) (p i) (p i) ≠ 0 := fun i => by rw [dslope_same]; exact hg1 i
  let A : Fin c → ℝ := fun i => min ‖dslope (g i) (p i) (p i)‖ ‖d i (p i)‖
  let B : Fin c → ℝ := fun i => max ‖dslope (g i) (p i) (p i)‖ ‖d i (p i)‖
  have hA : ∀ i, 0 < A i := fun i => lt_min (norm_pos_iff.2 (hs0 i)) (norm_pos_iff.2 (hd0 i))
  obtain ⟨m, hm, hmA⟩ : ∃ m > 0, ∀ i, m < A i := by
    have hpos : ∀ᶠ m in 𝓝[>] (0 : ℝ), 0 < m := self_mem_nhdsWithin
    obtain ⟨m, h1, h2⟩ := (hpos.and
      (eventually_all.2 fun i =>
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hA i)))).exists
    exact ⟨m, h1, h2⟩
  obtain ⟨M, hMB⟩ := (eventually_all.2 fun i => eventually_gt_atTop (B i) :
    ∀ᶠ M in atTop, ∀ i, B i < M).exists
  refine ⟨m, hm, M, eventually_all.2 fun i => ?_⟩
  have h := (key (g i) _ (p i) (hs i) (hs0 i) (Eventually.of_forall fun z => by
      have := sub_smul_dslope (g i) (p i) z
      rw [hg0 i, sub_zero, smul_eq_mul] at this
      exact this.symm) m M ((hmA i).trans_le (min_le_left _ _))
      ((le_max_left _ _).trans_lt (hMB i))).and
    (key _ _ (p i) (hd i) (hd0 i) (Eventually.of_forall (hprod i)) m M
      ((hmA i).trans_le (min_le_right _ _)) ((le_max_right _ _).trans_lt (hMB i)))
  exact eventually_nhdsWithin_of_eventually_nhds
    (eventually_closedBall_subset h |>.mono fun ρ hρ z hz => hρ hz)

/-- **The bounds of the product.**  For small `ρ` and every `K` there is `C` such that, for small
`r` and then small `ε`, the functions of the module docstring, with `E` and its inverse at most
`K` and `a` within `ε` of `g`, have `F` and its inverse at most `C` on the discs of radius `ρ`. -/
theorem exists_bound_product (hp : Function.Injective p) (hq : ∀ i, p i ∈ quadrant)
    {g : Fin c → ℂ → ℂ} (hg : ∀ i, AnalyticAt ℂ (g i) (p i)) (hg0 : ∀ i, g i (p i) = 0)
    (hg1 : ∀ i, deriv (g i) (p i) ≠ 0) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ K : ℝ, ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ ε > 0,
      ∀ (E : ℂ → ℂ) (F a : Fin c → ℂ → ℂ),
        ContinuousOn E (closedQuadrant \ ⋃ i, ball (p i) r) →
        DifferentiableOn ℂ E (quadrant \ ⋃ i, closedBall (p i) r) →
        (∀ z ∈ closedQuadrant \ ⋃ i, ball (p i) r, E z ≠ 0) →
        (∀ z ∈ closedQuadrant, z.re = 0 ∨ z.im = 0 → ‖E z‖ ≤ K ∧ ‖(E z)⁻¹‖ ≤ K) →
        (∀ᶠ z in cocompact ℂ ⊓ 𝓟 closedQuadrant, ‖E z‖ ≤ K ∧ ‖(E z)⁻¹‖ ≤ K) →
        (∀ i, DiffContOnCl ℂ (F i) (ball (p i) ρ)) →
        (∀ i, ∀ z ∈ closedBall (p i) ρ, F i z ≠ 0) →
        (∀ i, ∀ z, r ≤ dist z (p i) → dist z (p i) ≤ ρ →
          ‖a i z - g i z‖ ≤ ε ∧ F i z = E z * a i z) →
        ∀ i, ∀ z ∈ closedBall (p i) ρ, ‖F i z‖ ≤ C ∧ ‖(F i z)⁻¹‖ ≤ C := by
  classical
  obtain ⟨m, hm, M, hcomp⟩ := exists_compare_dist hp hq hg hg0 hg1
  have hball : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, closedBall (p i) ρ ⊆ quadrant := eventually_all.2
    fun i => eventually_nhdsWithin_of_eventually_nhds
      (eventually_closedBall_subset (isOpen_quadrant.mem_nhds (hq i)))
  have hsep : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * ρ < dist (p i) (p j) :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => absurd hij h
      · have : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝 0) :=
          ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero 2)).mono_left
            nhdsWithin_le_nhds
        exact (this.eventually_lt_const (dist_pos.2 (hp.ne hij))).mono fun _ h _ => h
  filter_upwards [exists_bound_near_crossings hp hq, hcomp, hball, hsep, self_mem_nhdsWithin]
    with ρ hbound hρc hρq hρs (hρ : 0 < ρ) K
  set C₀ := max (max (2 * |M| / m) (2 * |K|)) 1 with hC₀
  have hC₀0 : 0 ≤ C₀ := le_max_of_le_right zero_le_one
  obtain ⟨C', hC'⟩ := hbound C₀ hC₀0
  refine ⟨C', ?_⟩
  filter_upwards [hC', Ioo_mem_nhdsGT hρ] with r hr ⟨hr0, hrρ⟩
  refine ⟨m * r / 2, by positivity, fun E F a hEc hEd hE0 hax hinf hF hF0 ha => ?_⟩
  set Pb : ℂ → ℂ := fun z => ∏ j, quadrantBlaschke (p j) z with hB
  have hoff : ∀ i z, r ≤ dist z (p i) → dist z (p i) ≤ ρ →
      z ∈ closedQuadrant \ ⋃ j, ball (p j) r := fun i z h1 h2 => by
    have hzq := hρq i (mem_closedBall.2 h2)
    refine ⟨⟨hzq.1.le, hzq.2.le⟩, fun h => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rcases eq_or_ne i j with rfl | hij
    · exact absurd (mem_ball.1 hj) (not_lt.2 h1)
    · linarith [hρs i j hij, dist_triangle_left (p i) (p j) z, mem_ball.1 hj]
  have hBc : ∀ z ∈ closedQuadrant, DifferentiableAt ℂ Pb z := fun z hz =>
    DifferentiableAt.fun_finsetProd fun j _ => differentiableAt_quadrantBlaschke (hq j) hz
  have hB0 : ∀ z ∈ closedQuadrant \ ⋃ j, ball (p j) r, Pb z ≠ 0 := fun z hz =>
    Finset.prod_ne_zero_iff.2 fun j _ => quadrantBlaschke_ne_zero (hq j) hz.1 fun h =>
      hz.2 (mem_iUnion.2 ⟨j, h ▸ mem_ball_self hr0⟩)
  have hBle : ∀ z ∈ closedQuadrant, ‖Pb z‖ ≤ 1 := fun z hz => by
    rw [hB, norm_prod]
    exact Finset.prod_le_one (fun j _ => norm_nonneg _) fun j _ =>
      norm_quadrantBlaschke_le (hq j) hz
  have hBax : ∀ z ∈ closedQuadrant, z.re = 0 ∨ z.im = 0 → ‖Pb z‖ = 1 := fun z hz h => by
    rw [hB, norm_prod]
    exact Finset.prod_eq_one fun j _ => norm_quadrantBlaschke_eq_one (hq j) hz h
  have hBinf : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 closedQuadrant, 1 / 2 ≤ ‖Pb z‖ := by
    have h := (tendsto_finsetProd Finset.univ fun (j : Fin c) _ =>
      tendsto_quadrantBlaschke (p j)).norm
    simp only [Finset.prod_const_one, norm_one] at h
    exact (h.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1))).filter_mono
      inf_le_left
  -- the comparison on the annulus
  have hann : ∀ i z, r ≤ dist z (p i) → dist z (p i) ≤ ρ →
      ‖E z * Pb z‖ ≤ C₀ * ‖F i z‖ ∧ ‖F i z‖ ≤ C₀ * ‖E z * Pb z‖ := fun i z h1 h2 => by
    obtain ⟨⟨g1, g2⟩, d1, d2⟩ := hρc i z (mem_closedBall.2 h2)
    obtain ⟨hag, hFE⟩ := ha i z h1 h2
    have hmd : m * r ≤ m * dist z (p i) := by gcongr
    have hMm : M ≤ |M| := le_abs_self M
    have hd0 : 0 ≤ dist z (p i) := dist_nonneg
    have ha1 : m / 2 * dist z (p i) ≤ ‖a i z‖ := by
      linarith [norm_sub_norm_le (g i z) (a i z), norm_sub_rev (a i z) (g i z)]
    have hmM : m ≤ |M| := le_trans (le_of_mul_le_mul_right (g1.trans g2)
      (lt_of_lt_of_le hr0 h1)) hMm
    have ha2 : ‖a i z‖ ≤ 2 * |M| * dist z (p i) := by
      have h3 : M * dist z (p i) ≤ |M| * dist z (p i) := by gcongr
      have h4 : m * dist z (p i) ≤ |M| * dist z (p i) := by gcongr
      linarith [norm_sub_norm_le (a i z) (g i z)]
    have hC : 2 * |M| / m ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
    rw [div_le_iff₀ hm] at hC
    rw [hFE, norm_mul, norm_mul]
    refine ⟨?_, ?_⟩
    · rw [mul_left_comm]
      gcongr
      calc ‖Pb z‖ ≤ M * dist z (p i) := d2
        _ ≤ |M| * dist z (p i) := by gcongr
        _ ≤ C₀ * (m / 2 * dist z (p i)) := by nlinarith
        _ ≤ C₀ * ‖a i z‖ := by gcongr
    · rw [mul_left_comm]
      gcongr
      calc ‖a i z‖ ≤ 2 * |M| * dist z (p i) := ha2
        _ ≤ C₀ * (m * dist z (p i)) := by nlinarith
        _ ≤ C₀ * ‖Pb z‖ := by gcongr
  have hsub : quadrant \ ⋃ i, closedBall (p i) r ⊆ closedQuadrant \ ⋃ i, ball (p i) r :=
    sdiff_subset_sdiff (fun z hz => ⟨hz.1.le, hz.2.le⟩) (iUnion_mono fun i => ball_subset_closedBall)
  have hKC : 2 * |K| ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  have h1 := hr (fun z => E z * Pb z) F (hEc.mul fun z hz => (hBc z hz.1).continuousAt.continuousWithinAt)
    (hEd.mul fun z hz => (hBc z (hsub hz).1).differentiableWithinAt)
    (fun z hz h => by
      rw [norm_mul, hBax z hz h, mul_one]
      linarith [(hax z hz h).1, le_abs_self K, abs_nonneg K])
    (by
      filter_upwards [hinf, mem_inf_of_right (mem_principal_self closedQuadrant)] with z hz hzq
      rw [norm_mul]
      calc ‖E z‖ * ‖Pb z‖ ≤ ‖E z‖ * 1 := by gcongr; exact hBle z hzq
        _ ≤ C₀ := by linarith [hz.1, le_abs_self K, abs_nonneg K])
    hF hann
  have h2 := hr (fun z => (E z * Pb z)⁻¹) (fun i z => (F i z)⁻¹)
    ((hEc.mul fun z hz => (hBc z hz.1).continuousAt.continuousWithinAt).inv₀ fun z hz =>
      mul_ne_zero (hE0 z hz) (hB0 z hz))
    ((hEd.mul fun z hz => (hBc z (hsub hz).1).differentiableWithinAt).inv fun z hz =>
      mul_ne_zero (hE0 z (hsub hz)) (hB0 z (hsub hz)))
    (fun z hz h => by
      rw [norm_inv, norm_mul, hBax z hz h, mul_one, ← norm_inv]
      linarith [(hax z hz h).2, le_abs_self K, abs_nonneg K])
    (by
      filter_upwards [hinf, hBinf] with z hz hP
      rw [mul_inv, norm_mul, norm_inv (Pb z)]
      calc ‖(E z)⁻¹‖ * ‖Pb z‖⁻¹ ≤ |K| * (1 / 2)⁻¹ := by
            gcongr
            exact hz.2.trans (le_abs_self K)
        _ ≤ C₀ := by rw [one_div, inv_inv]; linarith)
    (fun i => (hF i).inv fun z hz => hF0 i z (closure_ball_subset_closedBall hz))
    (fun i z h1 h2 => by
      obtain ⟨u1, u2⟩ := hann i z h1 h2
      have p1 : 0 < ‖E z * Pb z‖ := norm_pos_iff.2
        (mul_ne_zero (hE0 z (hoff i z h1 h2)) (hB0 z (hoff i z h1 h2)))
      have p2 : 0 < ‖F i z‖ := norm_pos_iff.2 (hF0 i z (mem_closedBall.2 h2))
      rw [norm_inv, norm_inv]
      constructor
      · rw [inv_le_iff_one_le_mul₀ p1, mul_assoc, mul_comm _ ‖E z * Pb z‖, ← mul_assoc,
          ← div_eq_mul_inv, one_le_div p2]
        linarith
      · rw [inv_le_iff_one_le_mul₀ p2, mul_assoc, mul_comm _ ‖F i z‖, ← mul_assoc,
          ← div_eq_mul_inv, one_le_div p1]
        linarith)
  exact fun i z hz => ⟨h1 i z hz, h2 i z hz⟩

end FloerAnalysis.Link

end
