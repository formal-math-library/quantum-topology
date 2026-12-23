/-
Centres for pairings that depend on time.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Centres for time-dependent pairings

Let `F t x` vanish for `t` outside `[a, b]`, be differentiable in `t` near the graph of a path
`u₀`, with `F` and this derivative continuous there, and let the integral of the derivative along
`u₀` be non-zero.  A path `u` uniformly close to `u₀` on a slightly larger window has exactly one
small shift `s` at which `∫ F (t, u (t + s))` takes the value that it has on `u₀`.  In gluing
`F t x` is a weight times a linear form of the coordinate of `x` in a chart at time `t`; its zero
fixes the translation of a piece.
-/

open Set Filter MeasureTheory Metric
open scoped Topology

namespace FloerAnalysis.GLUA

variable {X : Type*} [PseudoMetricSpace X]

/-- An integral over an interval sees only an interval outside which the function vanishes. -/
theorem integral_eq_of_forall_eq_zero {f : ℝ → ℝ} {a b c d : ℝ} (hca : c ≤ a) (hab : a ≤ b)
    (hbd : b ≤ d) (hf : ∀ t ∉ Icc a b, f t = 0) : ∫ t in c..d, f t = ∫ t in a..b, f t := by
  have hwhole : ∀ x y, x ≤ y → (∀ t ∉ Icc x y, f t = 0) → ∫ t in x..y, f t = ∫ t, f t :=
    fun x y hxy h => by
      rw [intervalIntegral.integral_of_le hxy, ← integral_Icc_eq_integral_Ioc,
        setIntegral_eq_integral_of_forall_compl_eq_zero h]
  rw [hwhole a b hab hf,
    hwhole c d (by linarith) fun t ht => hf t fun h => ht (Icc_subset_Icc hca hbd h)]

omit [PseudoMetricSpace X] in
/-- The pairing shifted onto the path, as an integral over a window that does not move. -/
theorem integral_pairing_eq {F : ℝ → X → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsupp : ∀ t ∉ Icc a b, ∀ x, F t x = 0) (u : ℝ → X) {s : ℝ} (hs : |s| ≤ 1) :
    ∫ t in a..b, F t (u (t + s)) = ∫ τ in (a - 1)..(b + 1), F (τ - s) (u τ) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hs
  rw [← integral_eq_of_forall_eq_zero (c := a - 1 - s) (d := b + 1 - s) (by linarith) hab
      (by linarith) fun t ht => hsupp t ht _,
    ← intervalIntegral.integral_comp_sub_right (fun t => F t (u (t + s))) s]
  simp [sub_add_cancel]

variable {F : ℝ → X → ℝ} {O : Set (ℝ × X)} {u₀ : ℝ → X} {a b : ℝ}

/-- Near the graph of `u₀` over the window the function and its time derivative are uniformly
close to their values on the graph. -/
theorem exists_uniform_near_graph (hu₀ : ContinuousOn u₀ (Icc (a - 1) (b + 1))) (hO : IsOpen O)
    (hgraph : ∀ τ ∈ Icc (a - 1) (b + 1), (τ, u₀ τ) ∈ O)
    {G : ℝ × X → ℝ} (hG : ContinuousOn G O) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ τ ∈ Icc (a - 1) (b + 1), ∀ q : ℝ × X, dist q (τ, u₀ τ) < ρ →
      q ∈ O ∧ |G q - G (τ, u₀ τ)| ≤ η := by
  have hK : IsCompact ((fun τ => (τ, u₀ τ)) '' Icc (a - 1) (b + 1)) :=
    isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hu₀)
  have hsub : (fun τ => (τ, u₀ τ)) '' Icc (a - 1) (b + 1) ⊆ O := image_subset_iff.2 hgraph
  obtain ⟨ρ₁, hρ₁, hthick⟩ := hK.exists_thickening_subset_open hO hsub
  obtain ⟨ρ₂, hρ₂, hclose⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt G
      (fun q hq => hG.continuousAt (hO.mem_nhds (hsub hq)))
      (Metric.dist_mem_uniformity hη))
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun τ hτ q hq => ⟨hthick ?_, ?_⟩⟩
  · exact mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hτ, hq.trans_le (min_le_left _ _)⟩
  · have h : dist (G (τ, u₀ τ)) (G q) < η :=
      hclose (by rw [dist_comm]; exact hq.trans_le (min_le_right _ _)) (mem_image_of_mem _ hτ)
    rw [Real.dist_eq, abs_sub_comm] at h
    exact h.le

variable {F' : ℝ → X → ℝ}

/-- The centre: near `u₀` at most one small shift gives the pairing its value on `u₀`, a closer
path has such a shift as small as wished. -/
theorem exists_time_centre (hab : a ≤ b) (hsupp : ∀ t ∉ Icc a b, ∀ x, F t x = 0)
    (hu₀ : ContinuousOn u₀ (Icc (a - 1) (b + 1))) (hO : IsOpen O)
    (hgraph : ∀ t ∈ Icc a b, (t, u₀ t) ∈ O)
    (hd : ∀ q ∈ O, HasDerivAt (fun t => F t q.2) (F' q.1 q.2) q.1)
    (hF : ContinuousOn (fun q : ℝ × X => F q.1 q.2) O)
    (hF' : ContinuousOn (fun q : ℝ × X => F' q.1 q.2) O)
    (hne : ∫ t in a..b, F' t (u₀ t) ≠ 0) :
    ∃ δ > 0, ∃ ε₀ > 0,
      (∀ u : ℝ → X, ContinuousOn u (Icc (a - 1) (b + 1)) →
        (∀ τ ∈ Icc (a - 1) (b + 1), dist (u τ) (u₀ τ) < ε₀) →
        ∀ s ∈ Icc (-δ) δ, ∀ s' ∈ Icc (-δ) δ,
        ∫ t in a..b, F t (u (t + s)) = ∫ t in a..b, F t (u₀ t) →
        ∫ t in a..b, F t (u (t + s')) = ∫ t in a..b, F t (u₀ t) → s = s') ∧
      (∀ μ > 0, ∃ ε > 0, ε ≤ ε₀ ∧ ∀ u : ℝ → X, ContinuousOn u (Icc (a - 1) (b + 1)) →
        (∀ τ ∈ Icc (a - 1) (b + 1), dist (u τ) (u₀ τ) < ε) →
        ∃ s ∈ Icc (-δ) δ, |s| ≤ μ ∧ ∫ t in a..b, F t (u (t + s)) = ∫ t in a..b, F t (u₀ t)) := by
  set K := Icc (a - 1) (b + 1) with hKdef
  set O' : Set (ℝ × X) := O ∪ (Icc a b)ᶜ ×ˢ univ
  set D : ℝ × X → ℝ := fun q => deriv (fun t => F t q.2) q.1
  set G : ℝ × X → ℝ := fun q => F q.1 q.2
  have hout : ∀ q ∈ (Icc a b)ᶜ ×ˢ (univ : Set X), HasDerivAt (fun t => F t q.2) 0 q.1 := by
    intro q hq
    refine (hasDerivAt_const q.1 (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hq.1] with t ht using hsupp t ht _
  have hP : IsOpen ((Icc a b)ᶜ ×ˢ (univ : Set X)) := isClosed_Icc.isOpen_compl.prod isOpen_univ
  have hO' : IsOpen O' := hO.union hP
  have hGc : ContinuousOn G O' := hF.union_of_isOpen
    ((continuousOn_const (c := (0 : ℝ))).congr fun q hq => hsupp _ hq.1 _) hO hP
  have hDc : ContinuousOn D O' := (hF'.congr fun q hq => (hd q hq).deriv).union_of_isOpen
    ((continuousOn_const (c := (0 : ℝ))).congr fun q hq => (hout q hq).deriv) hO hP
  have hdD : ∀ q ∈ O', HasDerivAt (fun t => F t q.2) (D q) q.1 := fun q hq =>
    hq.elim (fun h => (hd q h).differentiableAt.hasDerivAt)
      (fun h => (hout q h).differentiableAt.hasDerivAt)
  have hgraph' : ∀ τ ∈ K, (τ, u₀ τ) ∈ O' := fun τ _ => (em (τ ∈ Icc a b)).imp
    (hgraph τ) (fun h => mk_mem_prod h (mem_univ _))
  have hwin : a - 1 ≤ b + 1 := by linarith
  -- the rate at which the pairing moves with the shift
  set κ := ∫ τ in (a - 1)..(b + 1), D (τ, u₀ τ) with hκdef
  have hκ : κ ≠ 0 := by
    rw [hκdef, integral_eq_of_forall_eq_zero (by linarith) hab (by linarith)
      fun t ht => (hout (t, u₀ t) (mk_mem_prod ht (mem_univ _))).deriv]
    convert hne using 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    exact (hd _ (hgraph t ht)).deriv
  set L := b - a + 2 with hL
  have hLpos : 0 < L := by linarith
  obtain ⟨ρ, hρ, hnear⟩ := exists_uniform_near_graph hu₀ hO' hgraph' hDc
    (η := |κ| / (2 * L)) (by positivity)
  set δ := min (ρ / 2) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  have hshift : ∀ τ : ℝ, ∀ x : X, dist x (u₀ τ) < ρ → ∀ s ∈ Icc (-δ) δ,
      dist ((τ - s, x) : ℝ × X) (τ, u₀ τ) < ρ := fun τ x hx s hs => by
    refine max_lt ?_ hx
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]
    linarith [abs_le.2 hs, min_le_left (ρ / 2) (1 : ℝ)]
  have hint : ∀ u : ℝ → X, ContinuousOn u K → (∀ τ ∈ K, dist (u τ) (u₀ τ) < ρ) →
      ∀ s ∈ Icc (-δ) δ, IntervalIntegrable (fun τ => F (τ - s) (u τ)) volume (a - 1) (b + 1) :=
    fun u hu hc s hs => ((hGc.comp ((continuous_sub_right s).continuousOn.prodMk hu)
      fun τ hτ => (hnear τ hτ _ (hshift τ _ (hc τ hτ) s hs)).1)).intervalIntegrable_of_Icc hwin
  have hD₀ : IntervalIntegrable (fun τ => D (τ, u₀ τ)) volume (a - 1) (b + 1) :=
    (hDc.comp (continuousOn_id.prodMk hu₀) fun τ hτ => hgraph' τ hτ).intervalIntegrable_of_Icc hwin
  have hΨ : ∀ (u : ℝ → X), ∀ s ∈ Icc (-δ) δ,
      ∫ t in a..b, F t (u (t + s)) = ∫ τ in (a - 1)..(b + 1), F (τ - s) (u τ) :=
    fun u s hs => integral_pairing_eq hab hsupp u
      ((abs_le.2 hs).trans (min_le_right _ _))
  have hrate : ∀ u : ℝ → X, ContinuousOn u K → (∀ τ ∈ K, dist (u τ) (u₀ τ) < ρ) →
      ∀ s ∈ Icc (-δ) δ, ∀ s' ∈ Icc (-δ) δ,
        |(∫ t in a..b, F t (u (t + s))) - (∫ t in a..b, F t (u (t + s'))) + (s - s') * κ| ≤
          |κ| / 2 * |s - s'| := by
    intro u hu hc s hs s' hs'
    rw [hΨ u s hs, hΨ u s' hs', hκdef, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint u hu hc s hs) (hint u hu hc s' hs'),
      ← intervalIntegral.integral_add ((hint u hu hc s hs).sub (hint u hu hc s' hs'))
        (hD₀.const_mul _), ← Real.norm_eq_abs, ← hκdef]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := |κ| / (2 * L) * |s - s'|) fun τ hτ => ?_).trans (le_of_eq ?_)
    · rw [uIoc_of_le hwin] at hτ
      have hτK : τ ∈ K := Ioc_subset_Icc_self hτ
      have h := (convex_Icc (-δ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => F (τ - r) (u τ) + r * D (τ, u₀ τ))
        (f' := fun r => -D (τ - r, u τ) + D (τ, u₀ τ)) (C := |κ| / (2 * L))
        (fun r hr => by
          have h1 := ((hdD (τ - r, u τ) (hnear τ hτK _ (hshift τ _ (hc τ hτK) r hr)).1).comp r
            ((hasDerivAt_id r).const_sub τ)).add ((hasDerivAt_id r).mul_const (D (τ, u₀ τ)))
          simpa [Function.comp_def] using! h1.hasDerivWithinAt)
        (fun r hr => by
          rw [Real.norm_eq_abs, neg_add_eq_sub, abs_sub_comm]
          exact (hnear τ hτK _ (hshift τ _ (hc τ hτK) r hr)).2) hs' hs
      rw [Real.norm_eq_abs (s - s')] at h
      convert h using 2
      ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ b + 1 - (a - 1))]
      field_simp
      ring
  have hlow : ∀ u : ℝ → X, ContinuousOn u K → (∀ τ ∈ K, dist (u τ) (u₀ τ) < ρ) →
      ∀ s ∈ Icc (-δ) δ, ∀ s' ∈ Icc (-δ) δ,
        |κ| / 2 * |s - s'| ≤
          |(∫ t in a..b, F t (u (t + s))) - ∫ t in a..b, F t (u (t + s'))| :=
    fun u hu hc s hs s' hs' => by
      have h := hrate u hu hc s hs s' hs'
      have h' := abs_sub ((∫ t in a..b, F t (u (t + s))) - (∫ t in a..b, F t (u (t + s'))) +
        (s - s') * κ) ((∫ t in a..b, F t (u (t + s))) - ∫ t in a..b, F t (u (t + s')))
      rw [add_sub_cancel_left, abs_mul] at h'
      linarith
  refine ⟨δ, hδ, ρ, hρ, fun u hu hc s hs s' hs' e e' => ?_, fun μ hμ => ?_⟩
  · have h := hlow u hu hc s hs s' hs'
    rw [e, e', sub_self, abs_zero] at h
    exact sub_eq_zero.1 (abs_eq_zero.1
      (le_antisymm (nonpos_of_mul_nonpos_right h (by positivity)) (abs_nonneg _)))
  · set m := min μ δ
    have hm : 0 < m := lt_min hμ hδ
    obtain ⟨ρ', hρ', hnear'⟩ := exists_uniform_near_graph hu₀ hO' hgraph' hGc
      (η := |κ| * m / (2 * L)) (by positivity)
    refine ⟨min ρ ρ', lt_min hρ hρ', min_le_left _ _, fun u hu hc => ?_⟩
    have hc' : ∀ τ ∈ K, dist (u τ) (u₀ τ) < ρ := fun τ hτ =>
      (hc τ hτ).trans_le (min_le_left _ _)
    have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨neg_nonpos.2 hδ.le, hδ.le⟩
    have hmem : ∀ s ∈ Icc (-m) m, s ∈ Icc (-δ) δ := fun s hs =>
      Icc_subset_Icc (neg_le_neg (min_le_right _ _)) (min_le_right _ _) hs
    set Ψ := fun s => ∫ t in a..b, F t (u (t + s))
    set v := ∫ t in a..b, F t (u₀ t)
    have hv : |Ψ 0 - v| ≤ |κ| / 2 * m := by
      have hv0 : v = ∫ t in a..b, F t (u₀ (t + 0)) := by simp [v]
      rw [hv0, show Ψ 0 = _ from hΨ u 0 h0, hΨ u₀ 0 h0,
        ← intervalIntegral.integral_sub (hint u hu hc' 0 h0)
        (hint u₀ hu₀ (fun τ _ => by simpa using hρ) 0 h0), ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := |κ| * m / (2 * L)) fun τ hτ => ?_).trans (le_of_eq ?_)
      · rw [uIoc_of_le hwin] at hτ
        have hτK : τ ∈ K := Ioc_subset_Icc_self hτ
        simpa [G] using (hnear' τ hτK (τ, u τ) (max_lt (by simpa using hρ')
          ((hc τ hτK).trans_le (min_le_right _ _)))).2
      · rw [abs_of_nonneg (by linarith : 0 ≤ b + 1 - (a - 1))]
        field_simp
        ring
    have hcont : ContinuousOn Ψ (Icc (-m) m) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := (2 * |κ|).toNNReal) fun s hs s' hs' => ?_)
        |>.continuousOn
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
      have h1 := hrate u hu hc' s (hmem s hs) s' (hmem s' hs')
      have h2 := abs_sub (Ψ s - Ψ s' + (s - s') * κ) ((s - s') * κ)
      rw [add_sub_cancel_right, abs_mul] at h2
      nlinarith [mul_nonneg (abs_nonneg κ) (abs_nonneg (s - s'))]
    have hp := abs_le.1 (hrate u hu hc' m (hmem m ⟨by linarith, le_rfl⟩) 0 h0)
    have hn := abs_le.1 (hrate u hu hc' (-m) (hmem _ ⟨le_rfl, by linarith⟩) 0 h0)
    have hv' := abs_le.1 hv
    simp only [sub_zero, abs_neg, abs_of_pos hm, neg_mul] at hp hn
    have hbetween : v ∈ uIcc (Ψ (-m)) (Ψ m) := by
      rw [mem_uIcc]
      rcases lt_or_gt_of_ne hκ with hk | hk
      · rw [abs_of_neg hk] at hp hn hv'
        left; constructor <;> linarith
      · rw [abs_of_pos hk] at hp hn hv'
        right; constructor <;> linarith
    obtain ⟨s, hs, he⟩ := intermediate_value_uIcc
      (by rwa [uIcc_of_le (by linarith : -m ≤ m)]) hbetween
    rw [uIcc_of_le (by linarith : -m ≤ m)] at hs
    exact ⟨s, hmem s hs, (abs_le.2 hs).trans (min_le_left _ _), he⟩

end FloerAnalysis.GLUA
