/-
The upper region off thin sheared tubes.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.Clopen

/-!
# The upper region off thin sheared tubes

Let tubes `Circle × ℂ` in a space be given in which a height is affine on each fibre and a closed
set is a graph over `0 ≤ re`.  If on each fibre which meets the positive heights the height grows
towards `re → -∞`, and either does not depend on the imaginary part or is positive nowhere on the
graph, then a connected region of the positive heights off the closed set stays connected without
the closed tubes about the graph: every point near a core leads to an exit segment `re = -η`.

## Main results

* `SkeinStructure.StateSurface.closure_image_shearedTube`
* `SkeinStructure.StateSurface.eventually_isPreconnected_diff_tubes`
-/

open Set Filter Topology Metric

noncomputable section

namespace SkeinStructure.StateSurface

/-- The closure of a sheared open tube is the sheared closed tube. -/
theorem closure_image_shearedTube {X : Type*} [TopologicalSpace X] [T2Space X]
    {ν : Circle × ℂ → X} (hν : Continuous ν) (g : C(Circle × ℝ, ℝ)) {ρ : ℝ} (hρ : 0 < ρ) :
    closure (ν '' {p | ‖p.2 - (g (p.1, max p.2.re 0) : ℝ) * Complex.I‖ < ρ}) =
      ν '' {p | ‖p.2 - (g (p.1, max p.2.re 0) : ℝ) * Complex.I‖ ≤ ρ} := by
  set sh : Circle × ℂ → Circle × ℂ := fun p =>
    (p.1, p.2 + (g (p.1, max p.2.re 0) : ℝ) * Complex.I)
  have hsh : Continuous sh := by fun_prop
  have himage : ∀ P : ℝ → Prop, {p : Circle × ℂ |
      P ‖p.2 - (g (p.1, max p.2.re 0) : ℝ) * Complex.I‖} = sh '' (univ ×ˢ {v | P ‖v‖}) := by
    intro P
    ext p
    refine ⟨fun hp => ⟨(p.1, p.2 - (g (p.1, max p.2.re 0) : ℝ) * Complex.I),
      ⟨mem_univ _, hp⟩, by simp [sh]⟩, ?_⟩
    rintro ⟨q, hq, rfl⟩
    simpa [sh] using hq.2
  have hball : {v : ℂ | ‖v‖ < ρ} = ball 0 ρ := (ball_zero_eq ρ).symm
  have hcball : {v : ℂ | ‖v‖ ≤ ρ} = closedBall 0 ρ := by ext v; simp
  rw [himage (· < ρ), himage (· ≤ ρ), ← image_comp, ← image_comp, hball, hcball]
  refine Subset.antisymm (closure_minimal
    (image_mono (prod_mono Subset.rfl ball_subset_closedBall))
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image (hν.comp hsh)).isClosed) ?_
  refine Subset.trans ?_ (image_closure_subset_closure_image (hν.comp hsh))
  rw [closure_prod_eq, closure_univ, closure_ball (0 : ℂ) hρ.ne']

/-- In one fibre a small point of positive height leads to the exit segment `re = -η`: if it is
off the closed sheared disc and off the graph, it is joined to a point of the segment within
positive heights off both. -/
theorem exists_exit {a b c η ρ : ℝ} {g : ℝ → ℝ} {w : ℂ} (hρ : ρ < η / 2) (hw : ‖w‖ < η / 2)
    (hg0 : g 0 = 0) (hg : ∀ r ∈ Icc 0 |w.re|, |g r| < η / 2)
    (hpos : 0 < c + (a * w.re - b * w.im)) (ha : a < 0)
    (hb : b = 0 ∨ (0 ≤ w.re → c + (a * w.re - b * g w.re) ≤ 0)) :
    ∃ q : ℂ, q.re = -η ∧ |q.im| ≤ η ∧ 0 < c + (a * q.re - b * q.im) ∧
      (ρ < ‖w - (g (max w.re 0) : ℝ) * Complex.I‖ → (0 ≤ w.re → w.im ≠ g w.re) →
        ∃ T : Set ℂ, IsPreconnected T ∧ w ∈ T ∧ q ∈ T ∧ ∀ v ∈ T, ‖v‖ ≤ 2 * η ∧
          0 < c + (a * v.re - b * v.im) ∧ ρ < ‖v - (g (max v.re 0) : ℝ) * Complex.I‖ ∧
          (0 ≤ v.re → v.im ≠ g v.re)) := by
  obtain ⟨hre1, hre2⟩ := abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt hw)
  have him := (Complex.abs_im_le_norm w).trans_lt hw
  have hη : 0 < η := by linarith [norm_nonneg w]
  have hnorm : ∀ r s : ℝ, |r| ≤ η → |s| ≤ η → ‖(⟨r, s⟩ : ℂ)‖ ≤ 2 * η := fun r s hr hs =>
    (Complex.norm_le_abs_re_add_abs_im _).trans (by simp only; linarith)
  have hline : ∀ s : ℝ, Continuous fun r : ℝ => (⟨r, s⟩ : ℂ) := fun s =>
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hcol : ∀ r : ℝ, Continuous fun s : ℝ => (⟨r, s⟩ : ℂ) := fun r =>
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  rcases lt_or_ge w.re 0 with hneg | hnn
  · have hleft : ∀ r ≤ w.re, 0 < c + (a * r - b * w.im) := fun r hr => by nlinarith
    refine ⟨⟨-η, w.im⟩, rfl, by simp only; linarith, hleft _ (by linarith), fun hout _ =>
      ⟨_, isPreconnected_Icc.image _ (hline w.im).continuousOn,
        ⟨w.re, ⟨by linarith, le_rfl⟩, rfl⟩, ⟨-η, ⟨le_rfl, by linarith⟩, rfl⟩, ?_⟩⟩
    rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩
    refine ⟨hnorm r _ (abs_le.2 ⟨hr1, by linarith⟩) (by linarith), hleft r hr2, ?_,
      fun h => absurd h (not_le.2 (by simp only; linarith))⟩
    refine hout.trans_le ?_
    simp only [max_eq_right hneg.le, max_eq_right (show r ≤ 0 by linarith), hg0,
      Complex.ofReal_zero, zero_mul, sub_zero]
    rw [Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [Complex.normSq_apply]
    nlinarith
  · have hgw := abs_lt.1 (hg w.re ⟨hnn, le_abs_self _⟩)
    obtain ⟨w1, w2⟩ := abs_lt.1 him
    -- the vertical direction away from the graph
    obtain ⟨σ, hσ, hseg⟩ : ∃ σ : ℝ, |σ| = η ∧ ∀ s ∈ uIcc w.im σ,
        b * (s - w.im) ≤ 0 ∧ |w.im - g w.re| ≤ |s - g w.re| ∧ |s| ≤ η := by
      by_cases hside : g w.re ≤ w.im
      · refine ⟨η, abs_of_pos hη, fun s hs => ?_⟩
        rw [uIcc_of_le (by linarith)] at hs
        refine ⟨?_, abs_le_abs_of_nonneg (sub_nonneg.2 hside) (by linarith [hs.1]),
          abs_le.2 ⟨by linarith [hs.1], hs.2⟩⟩
        rcases hb with hb | hb
        · simp [hb]
        · have hlt : b * (w.im - g w.re) < 0 := by linarith [hb hnn]
          have hb' : b ≤ 0 := le_of_not_gt fun h =>
            hlt.not_ge (mul_nonneg h.le (sub_nonneg.2 hside))
          exact mul_nonpos_of_nonpos_of_nonneg hb' (sub_nonneg.2 hs.1)
      · refine ⟨-η, by rw [abs_neg, abs_of_pos hη], fun s hs => ?_⟩
        rw [uIcc_of_ge (by linarith)] at hs
        replace hside := not_le.1 hside
        refine ⟨?_, ?_, abs_le.2 ⟨hs.1, by linarith [hs.2]⟩⟩
        · rcases hb with hb | hb
          · simp [hb]
          · have hlt : b * (w.im - g w.re) < 0 := by linarith [hb hnn]
            have hb' : 0 ≤ b := le_of_not_gt fun h =>
              hlt.not_ge (mul_nonneg_of_nonpos_of_nonpos h.le (sub_nonpos.2 hside.le))
            exact mul_nonpos_of_nonneg_of_nonpos hb' (sub_nonpos.2 hs.2)
        · rw [abs_of_neg (sub_neg.2 hside), abs_of_neg (by linarith [hs.2])]
          linarith [hs.2]
    have hleft : ∀ r ≤ w.re, 0 < c + (a * r - b * σ) := fun r hr => by
      nlinarith [(hseg σ right_mem_uIcc).1]
    have hv : IsPreconnected ((fun s : ℝ => (⟨w.re, s⟩ : ℂ)) '' uIcc w.im σ) :=
      isPreconnected_uIcc.image _ (hcol w.re).continuousOn
    have hh : IsPreconnected ((fun r : ℝ => (⟨r, σ⟩ : ℂ)) '' Icc (-η) w.re) :=
      isPreconnected_Icc.image _ (hline σ).continuousOn
    refine ⟨⟨-η, σ⟩, rfl, hσ.le, hleft _ (by linarith), fun hout hoff =>
      ⟨_, IsPreconnected.union ⟨w.re, σ⟩ (mem_image_of_mem _ right_mem_uIcc)
        (mem_image_of_mem _ (right_mem_Icc.2 (by linarith))) hv hh,
        Or.inl (mem_image_of_mem _ left_mem_uIcc),
        Or.inr (mem_image_of_mem _ (left_mem_Icc.2 (by linarith))), ?_⟩⟩
    rintro _ (⟨s, hs, rfl⟩ | ⟨r, ⟨hr1, hr2⟩, rfl⟩)
    · obtain ⟨hbs, hfar, hsη⟩ := hseg s hs
      refine ⟨hnorm _ s (abs_le.2 ⟨by linarith, by linarith⟩) hsη, by simp only; linarith,
        hout.trans_le ?_, fun _ heq => hoff hnn ?_⟩
      · simp only [max_eq_left hnn]
        rw [Complex.norm_def, Complex.norm_def]
        refine Real.sqrt_le_sqrt ?_
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        nlinarith [sq_le_sq.2 hfar]
      · simp only at heq
        simpa [heq, sub_eq_zero] using hfar
    · have hfar : η / 2 < |σ - g (max r 0)| := by
        have hgr := hg (max r 0) ⟨le_max_right _ _, max_le (hr2.trans (le_abs_self _))
          (abs_nonneg _)⟩
        linarith [abs_sub_abs_le_abs_sub σ (g (max r 0))]
      refine ⟨hnorm r σ (abs_le.2 ⟨hr1, by linarith⟩) hσ.le, hleft r hr2, ?_, fun h heq => ?_⟩
      · exact hρ.trans (hfar.trans_le ((le_of_eq (by simp)).trans (Complex.abs_im_le_norm _)))
      · simp only at h heq
        rw [max_eq_left h, heq, sub_self, abs_zero] at hfar
        linarith

/-- **The upper region off thin tubes.** A connected region of the positive heights off a closed
set stays connected without the closed sheared tubes of small radius about the graphs, if on every
fibre which meets the positive heights the height decreases with `re` and either does not depend
on `im` or is not positive on the closed set. -/
theorem eventually_isPreconnected_diff_tubes {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyConnectedSpace X]
    {f : X → ℝ} (hf : Continuous f) {F : Set X} (hF : IsClosed F)
    (hΩ : IsPreconnected ({x | 0 < f x} \ F)) (μ : Fin n → Circle × ℂ → X)
    (hμ : ∀ i, IsOpenEmbedding (μ i)) (g : Fin n → C(Circle × ℝ, ℝ))
    (hg : ∀ i z, g i (z, 0) = 0) {κ : ℝ} (hκ : 0 < κ)
    (hdis : ∀ i j, i ≠ j → ∀ p q, ‖p.2‖ < κ → ‖q.2‖ < κ → μ i p ≠ μ j q)
    (hgraph : ∀ i z w, ‖w‖ < κ → (μ i (z, w) ∈ F ↔ 0 ≤ w.re ∧ w.im = g i (z, w.re)))
    (hexit : ∀ i z, ∃ a b c : ℝ, ∀ w : ℂ, ‖w‖ < κ →
      f (μ i (z, w)) = c + (a * w.re - b * w.im) ∧
        (0 < f (μ i (z, w)) → a < 0 ∧ (b = 0 ∨ μ i (z, w) ∉ F))) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), IsPreconnected (({x | 0 < f x} \ F) \
      ⋃ i, μ i '' {p | ‖p.2 - (g i (p.1, max p.2.re 0) : ℝ) * Complex.I‖ ≤ ρ}) := by
  set η := κ / 3 with hηdef
  have hη : 0 < η := by positivity
  -- small real parts give small graphs, and small radii small tubes
  obtain ⟨ε, hε, hgs⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun i =>
    (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun r z => |g i (z, r)| < η / 2) fun z _ =>
      (show Continuous fun p : ℝ × Circle => |g i (p.2, p.1)| by fun_prop).continuousAt
        |>.eventually_lt_const (by simp [hg, hη])))
  set η' := min ε (η / 2)
  have hη'0 : 0 < η' := lt_min hε (by positivity)
  obtain ⟨R, hR, hthin⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun i =>
    (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℂ))
      (P := fun v z => ‖v + (g i (z, max v.re 0) : ℝ) * Complex.I‖ < η') fun z _ =>
      (show Continuous fun p : ℂ × Circle =>
        ‖p.1 + (g i (p.2, max p.1.re 0) : ℝ) * Complex.I‖ by fun_prop).continuousAt
        |>.eventually_lt_const (by simp [hg, hη'0])))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hR (half_pos hη))] with ρ hρ
  obtain ⟨hρ0, hρR, hρη⟩ := And.imp_right lt_min_iff.1 hρ
  set T : Fin n → Set (Circle × ℂ) := fun i =>
    {p | ‖p.2 - (g i (p.1, max p.2.re 0) : ℝ) * Complex.I‖ ≤ ρ}
  have hT : ∀ i, ∀ p ∈ T i, ‖p.2‖ < η' := fun i p hp => by
    have h := hthin (y := p.2 - (g i (p.1, max p.2.re 0) : ℝ) * Complex.I)
      (by rw [dist_zero_right]; exact lt_of_le_of_lt hp hρR) i p.1 (mem_univ _)
    simpa using h
  have hη'η : η' ≤ η / 2 := min_le_right _ _
  have hη'κ : η' < κ := by linarith
  set Ω := {x | 0 < f x} \ F
  set Ω' := Ω \ ⋃ i, μ i '' T i
  have hTc : ∀ i, IsClosed (μ i '' T i) := fun i => by
    rw [← closure_image_shearedTube (hμ i).continuous (g i) hρ0]
    exact isClosed_closure
  have hΩ'o : IsOpen Ω' :=
    ((isOpen_lt continuous_const hf).sdiff hF).sdiff (isClosed_iUnion_of_finite hTc)
  -- points of the fibres outside the tubes and the graph
  have hmem : ∀ i z v, ‖v‖ < κ → 0 < f (μ i (z, v)) →
      ρ < ‖v - (g i (z, max v.re 0) : ℝ) * Complex.I‖ →
      (0 ≤ v.re → v.im ≠ g i (z, v.re)) → μ i (z, v) ∈ Ω' := by
    refine fun i z v hv hpos hout hoff =>
      ⟨⟨hpos, fun h => hoff ((hgraph i z v hv).1 h).1 ((hgraph i z v hv).1 h).2⟩, fun h => ?_⟩
    obtain ⟨j, p, hp, he⟩ := mem_iUnion.1 h
    by_cases hji : j = i
    · subst hji
      rw [(hμ j).injective he] at hp
      exact hout.not_ge hp
    · exact hdis j i hji p (z, v) ((hT j p hp).trans hη'κ) hv he
  have hκ' : ∀ v : ℂ, v.re = -η → |v.im| ≤ η → ‖v‖ < κ := fun v h1 h2 =>
    (Complex.norm_le_abs_re_add_abs_im v).trans_lt (by
      rw [h1, abs_neg, abs_of_pos hη]; linarith)
  set Exit : Fin n → Circle → Set ℂ := fun i z =>
    {q | q.re = -η ∧ |q.im| ≤ η ∧ 0 < f (μ i (z, q))}
  have hExit : ∀ i z q, q ∈ Exit i z → ‖q‖ < κ ∧ μ i (z, q) ∈ Ω' := by
    intro i z q ⟨h1, h2, h3⟩
    refine ⟨hκ' q h1 h2, hmem i z q (hκ' q h1 h2) h3
      (lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _))
      fun h => by linarith⟩
    simp [h1, abs_of_pos hη]
    linarith
  -- the exits of a fibre are in one component
  have hsame : ∀ i z, ∀ q ∈ Exit i z, ∀ q' ∈ Exit i z,
      connectedComponentIn Ω' (μ i (z, q)) = connectedComponentIn Ω' (μ i (z, q')) := by
    intro i z q hq q' hq'
    obtain ⟨a, b, c, habc⟩ := hexit i z
    refine connectedComponentIn_eq (IsPreconnected.subset_connectedComponentIn
      ((convex_segment (𝕜 := ℝ) q q').isPreconnected.image (fun v => μ i (z, v))
        ((hμ i).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
      ⟨q, left_mem_segment ℝ q q', rfl⟩ ?_ ⟨q', right_mem_segment ℝ q q', rfl⟩)
    rintro _ ⟨v, hv, rfl⟩
    refine (hExit i z v ?_).2
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hv
    obtain ⟨e1, e2, e3⟩ := hq
    obtain ⟨e1', e2', e3'⟩ := hq'
    have hre : (s • q + t • q').re = -η := by
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, e1, e1']
      linear_combination -η * hst
    have him : |(s • q + t • q').im| ≤ η := by
      simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
      obtain ⟨g1, g2⟩ := abs_le.1 e2
      obtain ⟨g1', g2'⟩ := abs_le.1 e2'
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    refine ⟨hre, him, ?_⟩
    rw [(habc _ (hκ' q e1 e2)).1] at e3
    rw [(habc _ (hκ' q' e1' e2')).1] at e3'
    rw [(habc _ (hκ' _ hre him)).1]
    simp only [Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im, smul_eq_mul]
    rcases hs.eq_or_lt with rfl | hs'
    · obtain rfl : t = 1 := by linarith
      linarith
    · exact (add_pos_of_pos_of_nonneg (mul_pos hs' e3) (mul_nonneg ht e3'.le)).trans_eq
        (by linear_combination c * hst)
  -- small points of positive height lead to exits
  have hlead : ∀ i z w, ‖w‖ < η' → 0 < f (μ i (z, w)) → ∃ q ∈ Exit i z,
      μ i (z, w) ∈ Ω' → connectedComponentIn Ω' (μ i (z, w)) =
        connectedComponentIn Ω' (μ i (z, q)) := by
    intro i z w hw hpos
    obtain ⟨a, b, c, habc⟩ := hexit i z
    have hwκ := hw.trans hη'κ
    have hsmall : ∀ r ∈ Icc 0 |w.re|, |g i (z, r)| < η / 2 := fun r hr =>
      hgs (y := r) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
        exact hr.2.trans_lt ((Complex.abs_re_le_norm w).trans_lt
          (hw.trans_le (min_le_left _ _)))) i z (mem_univ _)
    have hb : b = 0 ∨ (0 ≤ w.re → c + (a * w.re - b * g i (z, w.re)) ≤ 0) := by
      refine or_iff_not_imp_left.2 fun hb0 h0 => le_of_not_gt fun hgt => ?_
      have hv : ‖(⟨w.re, g i (z, w.re)⟩ : ℂ)‖ < κ :=
        (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by
          simp only
          linarith [Complex.abs_re_le_norm w, hsmall w.re ⟨h0, le_abs_self _⟩])
      exact (((habc _ hv).2 ((habc _ hv).1.symm ▸ hgt)).2.resolve_left hb0)
        ((hgraph i z _ hv).2 ⟨h0, rfl⟩)
    obtain ⟨he, ha⟩ := habc w hwκ
    obtain ⟨q, h1, h2, h3, hjoin⟩ := exists_exit (g := fun r => g i (z, r)) hρη
      (hw.trans_le hη'η) (hg i z) hsmall (he ▸ hpos) (ha hpos).1 hb
    refine ⟨q, ⟨h1, h2, by rwa [(habc q (hκ' q h1 h2)).1]⟩, fun hin => ?_⟩
    obtain ⟨T', hT', hwT, hqT, hvT⟩ := hjoin
      (not_le.1 fun h => hin.2 (mem_iUnion.2 ⟨i, (z, w), h, rfl⟩))
      (fun h0 heq => hin.1.2 ((hgraph i z w hwκ).2 ⟨h0, heq⟩))
    refine connectedComponentIn_eq (IsPreconnected.subset_connectedComponentIn
      (hT'.image (fun v => μ i (z, v))
        ((hμ i).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
      ⟨w, hwT, rfl⟩ ?_ ⟨q, hqT, rfl⟩)
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨v1, v2, v3, v4⟩ := hvT v hv
    have hvκ : ‖v‖ < κ := by linarith
    exact hmem i z v hvκ (by rwa [(habc v hvκ).1]) v3 v4
  -- the component to which a point of the region leads is locally constant
  set Anchor : X → X → Prop := fun x y => x = y ∧ x ∈ Ω' ∨
    ∃ i z w q, ‖w‖ < η' ∧ μ i (z, w) = x ∧ q ∈ Exit i z ∧ μ i (z, q) = y
  have hanchor : ∀ x ∈ Ω, ∃ y, Anchor x y := by
    intro x hx
    by_cases h : x ∈ Ω'
    · exact ⟨x, Or.inl ⟨rfl, h⟩⟩
    obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 (not_not.1 fun hn => h ⟨hx, hn⟩)
    obtain ⟨q, hq, -⟩ := hlead i p.1 p.2 (hT i p hp) (by rw [Prod.mk.eta, he]; exact hx.1)
    exact ⟨_, Or.inr ⟨i, p.1, p.2, q, hT i p hp, he, hq, rfl⟩⟩
  have hunique : ∀ x ∈ Ω, ∀ y y', Anchor x y → Anchor x y' →
      connectedComponentIn Ω' y = connectedComponentIn Ω' y' := by
    have hmixed : ∀ x ∈ Ω, ∀ y, x ∈ Ω' → Anchor x y →
        connectedComponentIn Ω' x = connectedComponentIn Ω' y := by
      rintro x hx y hx' (⟨rfl, -⟩ | ⟨i, z, w, q, hw, rfl, hq, rfl⟩)
      · rfl
      obtain ⟨q', hq', h⟩ := hlead i z w hw hx.1
      exact (h hx').trans (hsame i z q' hq' q hq)
    rintro x hx y y' (⟨rfl, hx'⟩ | ⟨i, z, w, q, hw, rfl, hq, rfl⟩) h'
    · exact hmixed x hx y' hx' h'
    rcases h' with ⟨rfl, hx'⟩ | ⟨j, z', w', q', hw', he, hq', rfl⟩
    · exact (hmixed _ hx _ hx' (Or.inr ⟨i, z, w, q, hw, rfl, hq, rfl⟩)).symm
    obtain rfl : j = i := not_not.1 fun hji =>
      hdis j i hji _ _ (hw'.trans hη'κ) (hw.trans hη'κ) he
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ((hμ j).injective he)
    exact hsame j _ q hq q' hq'
  set P : X → X → Prop := fun x y => ∀ a b, Anchor x a → Anchor y b →
    connectedComponentIn Ω' a = connectedComponentIn Ω' b
  have hlocal : ∀ x ∈ Ω, ∀ᶠ y in 𝓝[Ω] x, P x y := by
    intro x hx
    by_cases h : x ∈ Ω'
    · -- off the tubes there is a preconnected neighbourhood
      filter_upwards [nhdsWithin_le_nhds
        (hΩ'o.connectedComponentIn.mem_nhds (mem_connectedComponentIn h)), self_mem_nhdsWithin]
        with y hy hyΩ a b ha hb
      have hy' : y ∈ Ω' := connectedComponentIn_subset _ _ hy
      exact (hunique x hx a x ha (Or.inl ⟨rfl, h⟩)).trans
        ((connectedComponentIn_eq hy).trans (hunique y hyΩ y b (Or.inl ⟨rfl, hy'⟩) hb))
    obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 (not_not.1 fun hn => h ⟨hx, hn⟩)
    obtain ⟨z, w⟩ := p
    have hw : ‖w‖ < η' := hT i _ hp
    obtain ⟨q, hq, -⟩ := hlead i z w hw (by rw [he]; exact hx.1)
    obtain ⟨t₀, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    obtain ⟨ε', hε', hev⟩ := Metric.eventually_nhds_iff.1
      (((hf.comp ((hμ i).continuous.comp
        (Circle.exp.continuous.prodMk continuous_const))).continuousAt
          (x := t₀)).eventually_const_lt
          (show 0 < f (μ i (Circle.exp t₀, q)) from hq.2.2))
    set N := Circle.exp '' ball t₀ ε'
    have hnhds : μ i '' (N ×ˢ ball (0 : ℂ) η') ∈ 𝓝 x := by
      rw [← he]
      exact ((hμ i).isOpenMap _
        ((isLocalHomeomorph_circleExp.isOpenMap _ isOpen_ball).prod isOpen_ball)).mem_nhds
        ⟨_, ⟨⟨t₀, mem_ball_self hε', rfl⟩, mem_ball_zero_iff.2 hw⟩, rfl⟩
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with y hy hyΩ
    obtain ⟨⟨z', w'⟩, ⟨⟨t, ht, rfl⟩, hw'⟩, rfl⟩ := hy
    intro a b ha hb
    have hqt : q ∈ Exit i (Circle.exp t) := ⟨hq.1, hq.2.1, hev ht⟩
    refine (hunique x hx a _ ha (Or.inr ⟨i, _, w, q, hw, he, hq, rfl⟩)).trans
      (Eq.trans ?_ (hunique _ hyΩ _ b
        (Or.inr ⟨i, _, w', q, mem_ball_zero_iff.1 hw', rfl, hqt, rfl⟩) hb))
    refine connectedComponentIn_eq (IsPreconnected.subset_connectedComponentIn
      ((convex_ball t₀ ε').isPreconnected.image (fun t => μ i (Circle.exp t, q))
        ((hμ i).continuous.comp
          (Circle.exp.continuous.prodMk continuous_const)).continuousOn)
      ⟨t₀, mem_ball_self hε', rfl⟩ ?_ ⟨t, ht, rfl⟩)
    rintro _ ⟨s, hs, rfl⟩
    exact (hExit i _ q ⟨hq.1, hq.2.1, hev hs⟩).2
  refine isPreconnected_of_forall_pair fun x hx y hy => ⟨connectedComponentIn Ω' x,
    connectedComponentIn_subset _ _, mem_connectedComponentIn hx, ?_,
    isPreconnected_connectedComponentIn⟩
  rw [hΩ.induction₂ P hlocal (fun x y z _ hy _ hxy hyz a c ha hc => ?_)
    (fun x y _ _ h a b ha hb => (h b a hb ha).symm) hx.1 hy.1 x y (Or.inl ⟨rfl, hx⟩)
    (Or.inl ⟨rfl, hy⟩)]
  · exact mem_connectedComponentIn hy
  · obtain ⟨b, hb⟩ := hanchor y hy
    exact (hxy a b ha hb).trans (hyz b c hb hc)

end SkeinStructure.StateSurface

end
