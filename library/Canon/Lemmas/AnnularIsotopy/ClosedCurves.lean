/-
Compact smooth curves in the plane as systems of directed closed curves.
-/
import Canon.Lemmas.AnnularIsotopy.Sides
import Canon.Lemmas.Jordan.SmoothDisc
import Canon.Lemmas.Planar.CircleArc
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle

/-!
# Compact smooth curves as systems of directed closed curves

The complement of a compact smooth curve in the plane has a checkerboard shading, since this holds
for every Jordan curve.  The circles of the curve can be directed so that the unshaded regions lie
on their left.

## Main results

* `ComparisonTheorems.AnnularIsotopy.exists_isShading_of_isCompact`: the shading.
* `ComparisonTheorems.AnnularIsotopy.exists_curveSystem`: the directed circles.
-/

open Set Filter PlanarAlgebra HigherBord
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

/-! ### Shadings of the plane -/

/-- Shadings of the complements of two disjoint closed sets have a common refinement. -/
theorem IsShading.union {X Y : Set ℂ} {s t : ℂ → Bool} (hs : IsShading univ X s)
    (ht : IsShading univ Y t) (hX : IsClosed X) (hY : IsClosed Y) (hXY : Disjoint X Y) :
    IsShading univ (X ∪ Y) fun z => s z ^^ t z := by
  have key : ∀ {X Y : Set ℂ} {s t : ℂ → Bool}, IsShading univ X s → IsShading univ Y t →
      IsClosed Y → Disjoint X Y → ∀ p ∈ X, ∀ c,
        p ∈ closure {q ∈ univ \ (X ∪ Y) | (s q ^^ t q) = c} := by
    intro X Y s t hs ht hY hXY p hp c
    have hpY : p ∉ Y := disjoint_left.1 hXY hp
    have h1 : ∀ᶠ q in 𝓝 p, t q = t p ∧ q ∉ Y := by
      have h2 : ContinuousAt t p := ht.1.continuousAt (by
        rw [← compl_eq_univ_sdiff]
        exact hY.isOpen_compl.mem_nhds hpY)
      exact (h2.eventually (by simp [nhds_discrete] : ∀ᶠ b in 𝓝 (t p), b = t p)).and
        (hY.isOpen_compl.mem_nhds hpY)
    refine mem_closure_iff_frequently.2 (((mem_closure_iff_frequently.1
      (hs.2 p hp (c ^^ t p))).and_eventually h1).mono ?_)
    rintro q ⟨⟨hq, hqc⟩, hqt, hqY⟩
    exact ⟨⟨trivial, fun h => h.elim hq.2 hqY⟩, by rw [hqc, hqt]; simp⟩
  refine ⟨?_, ?_⟩
  · have h : Continuous fun b : Bool × Bool => b.1 ^^ b.2 := continuous_of_discreteTopology
    exact h.comp_continuousOn ((hs.1.mono (sdiff_subset_sdiff_right subset_union_left)).prodMk
      (ht.1.mono (sdiff_subset_sdiff_right subset_union_right)))
  · rintro p (hp | hp) c
    · exact key hs ht hY hXY p hp c
    · have := key ht hs hX hXY.symm p hp c
      rw [union_comm] at this
      simpa only [Bool.xor_comm] using this

/-- The complement of a Jordan curve has a checkerboard shading. -/
theorem exists_isShading_range {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Function.Injective γ) :
    ∃ s, IsShading univ (range γ) s := by
  classical
  have hcl : IsClosed (range γ) := (isCompact_range hγ).isClosed
  have hdis := Jordan.disjoint_inside_outside (range γ)
  refine ⟨fun z => decide (z ∈ Jordan.inside (range γ)), fun z hz => ?_, fun p hp c => ?_⟩
  · have hz' : z ∈ Jordan.inside (range γ) ∪ Jordan.outside (range γ) := by
      rw [Jordan.inside_union_outside]
      exact hz.2
    refine ContinuousAt.continuousWithinAt ?_
    rcases hz' with h | h
    · refine (continuousAt_const (y := true)).congr_of_eventuallyEq ?_
      filter_upwards [(Jordan.isOpen_inside hcl).mem_nhds h] with w hw using decide_eq_true hw
    · refine (continuousAt_const (y := false)).congr_of_eventuallyEq ?_
      filter_upwards [(Jordan.isOpen_outside hcl).mem_nhds h] with w hw using
        decide_eq_false (disjoint_right.1 hdis hw)
  · have hsub := Jordan.inside_union_outside (range γ)
    cases c
    · refine closure_mono ?_ ((Jordan.frontier_outside_range hγ hinj).ge hp).1
      exact fun q hq => ⟨⟨trivial, hsub.le (Or.inr hq)⟩, decide_eq_false (disjoint_right.1 hdis hq)⟩
    · refine closure_mono ?_ ((Jordan.frontier_inside_range hγ hinj).ge hp).1
      exact fun q hq => ⟨⟨trivial, hsub.le (Or.inl hq)⟩, decide_eq_true hq⟩

/-- A smooth curve has a real equation near each of its points. -/
theorem isCurveAt_of_isSubmanifold {X : Set ℂ} (hX : IsSubmanifold 1 X) {p : ℂ} (hp : p ∈ X) :
    PlaneCurve.IsCurveAt X p := by
  obtain ⟨g, hg, hd, hXg⟩ := exists_scalar_of_isSubmanifold hX hp
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hXg
  refine ⟨U, g, hUo, hpU, hg.contDiffOn, hd, ?_⟩
  ext z
  exact and_congr_left fun hz => hU z hz

/-- The complement of a compact smooth curve in the plane has a checkerboard shading. -/
theorem exists_isShading_of_isCompact {X : Set ℂ} (hX : IsCompact X) (hXs : IsSubmanifold 1 X) :
    ∃ s, IsShading univ X s := by
  obtain ⟨𝒞, hfin, rfl, hdis, h𝒞⟩ := PlaneCurve.exists_circles hX
    fun p hp => isCurveAt_of_isSubmanifold hXs hp
  clear hX hXs
  have hcl : ∀ C ∈ 𝒞, IsClosed C := fun C hC => by
    obtain ⟨⟨γ, hγ, -, rfl⟩, -⟩ := h𝒞 C hC
    exact (isCompact_range hγ).isClosed
  have hsh : ∀ C ∈ 𝒞, ∃ s, IsShading univ C s := fun C hC => by
    obtain ⟨⟨γ, hγ, hinj, rfl⟩, -⟩ := h𝒞 C hC
    exact exists_isShading_range hγ hinj
  clear h𝒞
  induction 𝒞, hfin using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => false, continuousOn_const, fun p hp => by simp at hp⟩
  | @insert C 𝒞 hC hfin ih =>
    obtain ⟨s, hs⟩ := ih (hdis.subset (subset_insert _ _)) (fun D hD => hcl D (Or.inr hD))
      fun D hD => hsh D (Or.inr hD)
    obtain ⟨t, ht⟩ := hsh C (mem_insert _ _)
    rw [sUnion_insert]
    refine ⟨_, ht.union hs (hcl C (mem_insert _ _)) ?_ ?_⟩
    · rw [sUnion_eq_biUnion]
      exact hfin.isClosed_biUnion fun D hD => hcl D (Or.inr hD)
    · exact disjoint_sUnion_right.2 fun D hD => hdis (mem_insert _ _) (Or.inr hD)
        fun h => hC (h ▸ hD)

/-! ### Directed closed curves -/

/-- A function that vanishes at `0` and increases there is positive just after `0` and negative just
before `0`. -/
theorem eventually_pos_and_neg {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) (h0 : f 0 = 0)
    (hd : 0 < d) : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < f r ∧ f (-r) < 0 := by
  have h1 := eventually_nhdsWithin_iff.1
    ((hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hd))
  have h2 : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.eventually h1, self_mem_nhdsWithin]
    with r h3 h4 (hr : 0 < r)
  have h5 : 0 < slope f 0 r := h3 (by simpa using hr.ne')
  have h6 : 0 < slope f 0 (-r) := h4 (by simpa using hr.ne')
  rw [slope_def_field, h0, sub_zero, sub_zero] at h5 h6
  have h7 := mul_pos h5 hr
  have h8 := mul_neg_of_pos_of_neg h6 (neg_neg_of_pos hr)
  rw [div_mul_cancel₀ _ hr.ne'] at h7
  rw [div_mul_cancel₀ _ (neg_neg_of_pos hr).ne] at h8
  exact ⟨h7, h8⟩

/-- The sides of a regular curve that runs on a smooth curve `X`: a shading of the complement of `X`
takes one value just to the left of the curve and the other one just to its right. -/
theorem IsShading.exists_sides {X : Set ℂ} {s : ℂ → Bool} (hs : IsShading univ X s)
    (hX : IsSubmanifold 1 X) {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (hγ' : ∀ t, deriv γ t ≠ 0)
    (hγX : ∀ t, γ t ∈ X) :
    ∃ c, ∀ t, ∀ᶠ r : ℝ in 𝓝[>] 0,
      (γ t + r * Complex.I * deriv γ t ∉ X ∧ s (γ t + r * Complex.I * deriv γ t) = c) ∧
      (γ t - r * Complex.I * deriv γ t ∉ X ∧ s (γ t - r * Complex.I * deriv γ t) = !c) := by
  set Q : Bool → ℝ → Prop := fun c t => ∀ᶠ r : ℝ in 𝓝[>] 0,
      (γ t + r * Complex.I * deriv γ t ∉ X ∧ s (γ t + r * Complex.I * deriv γ t) = c) ∧
      (γ t - r * Complex.I * deriv γ t ∉ X ∧ s (γ t - r * Complex.I * deriv γ t) = !c)
  have huniq : ∀ {c c' t}, Q c t → Q c' t → c = c' := fun h h' => by
    obtain ⟨r, h1, h2⟩ := (h.and h').exists
    exact h1.1.2.symm.trans h2.1.2
  have hloc : ∀ t₀, ∃ c, ∀ᶠ t in 𝓝 t₀, Q c t := by
    intro t₀
    obtain ⟨g, hg, hd, hXg⟩ := exists_scalar_of_isSubmanifold hX (hγX t₀)
    obtain ⟨V, hV, hVs⟩ := exists_nhds_shading univ_mem hg hd hXg
    obtain ⟨c, hc⟩ := hVs s hs.1 (hs.2 _ (hγX t₀))
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (hXg.and hV)
    set D : ℝ → ℝ := fun t => fderiv ℝ g (γ t) (Complex.I * deriv γ t)
    have hD : Continuous D := ((hg.continuous_fderiv (by simp)).comp hγ.continuous).clm_apply
      (continuous_const.mul (hγ.continuous_deriv (by simp)))
    have hγt : ∀ᶠ t in 𝓝 t₀, γ t ∈ U := hγ.continuous.continuousAt.eventually (hUo.mem_nhds hpU)
    have hder : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
      (hγ.differentiable (by simp) t).hasDerivAt
    have hg0 : fderiv ℝ g (γ t₀) (deriv γ t₀) = 0 := by
      have h1 := (hg.differentiable (by simp) (γ t₀)).hasFDerivAt.comp_hasDerivAt t₀ (hder t₀)
      have h2 : HasDerivAt (g ∘ γ) 0 t₀ := (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [hγt] with t ht using (hU _ ht).1.1 (hγX t))
      exact h1.unique h2
    have hD0 : D t₀ ≠ 0 := by
      intro h
      refine hd (ContinuousLinearMap.ext fun v => ?_)
      have hv : v = (v / deriv γ t₀).re • deriv γ t₀ +
          (v / deriv γ t₀).im • (Complex.I * deriv γ t₀) := by
        conv_lhs => rw [← div_mul_cancel₀ v (hγ' t₀), ← Complex.re_add_im (v / deriv γ t₀)]
        simp only [Complex.real_smul]
        ring
      rw [hv, map_add, map_smul, map_smul, hg0, show fderiv ℝ g (γ t₀) _ = 0 from h]
      simp
    have hline : ∀ t, HasDerivAt (fun r : ℝ => g (γ t + r * Complex.I * deriv γ t)) (D t) 0 := by
      intro t
      have h1 : HasDerivAt (fun r : ℝ => γ t + r * Complex.I * deriv γ t)
          (Complex.I * deriv γ t) 0 := by
        have h2 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).mul_const
          (deriv γ t)).const_add (γ t)
        simpa using h2
      have h3 : HasFDerivAt g (fderiv ℝ g (γ t))
          (γ t + ((0 : ℝ) : ℂ) * Complex.I * deriv γ t) := by
        simpa using (hg.differentiable (by simp) (γ t)).hasFDerivAt
      exact h3.comp_hasDerivAt (0 : ℝ) h1
    have hnear : ∀ t, γ t ∈ U → ∀ᶠ r : ℝ in 𝓝[>] 0, γ t + r * Complex.I * deriv γ t ∈ U ∧
        γ t - r * Complex.I * deriv γ t ∈ U := by
      intro t ht
      have h1 : Continuous fun r : ℝ => γ t + r * Complex.I * deriv γ t := by fun_prop
      have h2 : Continuous fun r : ℝ => γ t - r * Complex.I * deriv γ t := by fun_prop
      have h3 := (h1.tendsto 0).eventually (hUo.mem_nhds (by simpa using ht))
      have h4 := (h2.tendsto 0).eventually (hUo.mem_nhds (by simpa using ht))
      exact (h3.and h4).filter_mono nhdsWithin_le_nhds
    have hval : ∀ q ∈ U, g q ≠ 0 → q ∉ X ∧ s q = (c ^^ decide (0 < g q)) := fun q hq h0 => by
      have h1 : q ∉ X := fun h => h0 ((hU q hq).1.1 h)
      exact ⟨h1, (hc q ⟨(hU q hq).2, h1⟩).2⟩
    have h0 : ∀ t, γ t ∈ U → g (γ t + ((0 : ℝ) : ℂ) * Complex.I * deriv γ t) = 0 := fun t ht => by
      simpa using (hU _ ht).1.1 (hγX t)
    have hneg : ∀ t (r : ℝ), γ t + ((-r : ℝ) : ℂ) * Complex.I * deriv γ t =
        γ t - r * Complex.I * deriv γ t := fun t r => by
      push_cast
      ring
    rcases hD0.lt_or_gt with hlt | hgt
    · refine ⟨c, ?_⟩
      filter_upwards [hγt, hD.continuousAt.eventually (gt_mem_nhds hlt)] with t ht hDt
      filter_upwards [hnear t ht, eventually_pos_and_neg (hline t).neg
        (by rw [Pi.neg_apply, h0 t ht, neg_zero])
        (neg_pos.2 hDt)] with r hr hr'
      rw [Pi.neg_apply, Pi.neg_apply, hneg, neg_pos, neg_neg_iff_pos] at hr'
      have h1 := hval _ hr.1 hr'.1.ne
      have h2 := hval _ hr.2 hr'.2.ne'
      exact ⟨⟨h1.1, by rw [h1.2]; simp [hr'.1.not_gt]⟩, h2.1, by rw [h2.2]; simp [hr'.2]⟩
    · refine ⟨!c, ?_⟩
      filter_upwards [hγt, hD.continuousAt.eventually (lt_mem_nhds hgt)] with t ht hDt
      filter_upwards [hnear t ht, eventually_pos_and_neg (hline t) (h0 t ht) hDt] with r hr hr'
      rw [hneg] at hr'
      have h1 := hval _ hr.1 hr'.1.ne'
      have h2 := hval _ hr.2 hr'.2.ne
      exact ⟨⟨h1.1, by rw [h1.2]; simp [hr'.1]⟩, h2.1, by rw [h2.2]; simp [hr'.2.not_gt]⟩
  choose c hc using hloc
  have hconst : IsLocallyConstant c := IsLocallyConstant.iff_eventually_eq c |>.2 fun t => by
    filter_upwards [hc t] with t' ht' using huniq (hc t').self_of_nhds ht'
  exact ⟨c 0, fun t => by
    rw [← hconst.apply_eq_of_preconnectedSpace t 0]
    exact (hc t).self_of_nhds⟩

/-- A smooth Jordan curve on a smooth curve `X` has a smooth regular parametrisation of period `1`
with the unshaded side of `X` on its left. -/
theorem IsShading.exists_closedCurve {X : Set ℂ} {s : ℂ → Bool} (hs : IsShading univ X s)
    (hX : IsSubmanifold 1 X) {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Function.Injective γ)
    (hsm : ∀ p ∈ range γ, PlaneCurve.IsCurveAt (range γ) p) (hγX : range γ ⊆ X) :
    ∃ δ : ℝ → ℂ, ContDiff ℝ ∞ δ ∧ (∀ t, deriv δ t ≠ 0) ∧ Function.Periodic δ 1 ∧
      InjOn δ (Ico 0 1) ∧ δ '' Icc 0 1 = range γ ∧ ∀ t, ∀ᶠ r : ℝ in 𝓝[>] 0,
        (δ t + r * Complex.I * deriv δ t ∉ X ∧ s (δ t + r * Complex.I * deriv δ t) = false) ∧
        (δ t - r * Complex.I * deriv δ t ∉ X ∧ s (δ t - r * Complex.I * deriv δ t) = true) := by
  obtain ⟨β, O, hβ, -, hBO, hβinj, hβd, hβs, -, -⟩ := PlaneCurve.exists_smoothDisc hγ hinj hsm
  have hmem : ∀ w t, PlanarCurve.circleArc 0 1 0 w t ∈ Metric.sphere (0 : ℂ) 1 := fun w t => by
    simpa using PlanarCurve.circleArc_mem_sphere 0 1 0 w t
  have hBO' : ∀ w t, PlanarCurve.circleArc 0 1 0 w t ∈ O := fun w t =>
    hBO (Metric.sphere_subset_closedBall (hmem w t))
  let δ : ℝ → ℝ → ℂ := fun w t => β (PlanarCurve.circleArc 0 1 0 w t)
  have hδX : ∀ w t, δ w t ∈ X := fun w t => hγX (hβs.le (mem_image_of_mem β (hmem w t)))
  have hδ : ∀ w, ContDiff ℝ ∞ (δ w) := fun w =>
    hβ.comp (PlanarCurve.contDiff_circleArc 0 1 0 w)
  have hder : ∀ w t, deriv (δ w) t = fderiv ℝ β (PlanarCurve.circleArc 0 1 0 w t)
      (deriv (PlanarCurve.circleArc 0 1 0 w) t) := fun w t =>
    ((hβ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((PlanarCurve.contDiff_circleArc 0 1 0 w).differentiable (by simp) t).hasDerivAt).deriv
  have hreg : ∀ w ≠ 0, ∀ t, deriv (δ w) t ≠ 0 := fun w hw t => by
    rw [hder]
    exact fun h => PlanarCurve.deriv_circleArc_ne_zero 0 0 one_ne_zero hw t
      (hβd _ (hBO' w t) (h.trans (map_zero _).symm))
  have hπ : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hinj' : ∀ w ≠ 0, |w| ≤ 2 * Real.pi → InjOn (δ w) (Ico 0 1) := fun w hw hw' =>
    hβinj.comp (PlanarCurve.injOn_circleArc_Ico 0 0 one_ne_zero hw hw') fun t _ => hBO' w t
  obtain ⟨c, hc⟩ := hs.exists_sides hX (hδ (2 * Real.pi)) (hreg _ hπ) (hδX _)
  cases c
  · exact ⟨δ (2 * Real.pi), hδ _, hreg _ hπ,
      fun t => congrArg β (PlanarCurve.circleArc_periodic 0 1 0 t),
      hinj' _ hπ (abs_of_pos Real.two_pi_pos).le,
      by rw [← hβs, ← PlanarCurve.image_circleArc_Icc 0 0 zero_le_one, image_image], hc⟩
  · obtain ⟨c, hc'⟩ := hs.exists_sides hX (hδ (-(2 * Real.pi))) (hreg _ (neg_ne_zero.2 hπ)) (hδX _)
    obtain rfl : c = false := by
      obtain ⟨r, h1, h2⟩ := ((hc 0).and (hc' 0)).exists
      have h3 : δ (-(2 * Real.pi)) 0 = δ (2 * Real.pi) 0 := by simp [δ, PlanarCurve.circleArc]
      have h4 : deriv (δ (-(2 * Real.pi))) 0 = -deriv (δ (2 * Real.pi)) 0 := by
        rw [hder, hder, ← map_neg, PlanarCurve.deriv_circleArc, PlanarCurve.deriv_circleArc]
        simp [PlanarCurve.circleArc]
      rw [← h2.1.2, h3, h4, mul_neg, ← sub_eq_add_neg, h1.2.2]
      rfl
    exact ⟨δ (-(2 * Real.pi)), hδ _, hreg _ (neg_ne_zero.2 hπ),
      fun t => congrArg β (PlanarCurve.circleArc_periodic_neg 0 1 0 t),
      hinj' _ (neg_ne_zero.2 hπ) (by rw [abs_neg, abs_of_pos Real.two_pi_pos]),
      by rw [← hβs, ← PlanarCurve.image_circleArc_neg_Icc 0 0 zero_le_one, image_image], hc'⟩

/-- **Compact smooth curves are systems of directed closed curves.**  For every shading of its
complement a compact smooth curve `X` in the plane is covered by a system of closed curves whose
left sides are unshaded. -/
theorem exists_curveSystem {X : Set ℂ} (hX : IsCompact X) (hXs : IsSubmanifold 1 X) {s : ℂ → Bool}
    (hs : IsShading univ X s) :
    ∃ C : CurveSystem, C.m = 0 ∧ C.support = X ∧ C.IsCoherent ∅ {z | z ∉ X ∧ s z = false} := by
  obtain ⟨𝒞, hfin, hU, hdis, h𝒞⟩ := PlaneCurve.exists_circles hX
    fun p hp => isCurveAt_of_isSubmanifold hXs hp
  have hpar : ∀ C : 𝒞, ∃ δ : ℝ → ℂ, ContDiff ℝ ∞ δ ∧ (∀ t, deriv δ t ≠ 0) ∧
      Function.Periodic δ 1 ∧ InjOn δ (Ico 0 1) ∧ δ '' Icc 0 1 = C ∧ ∀ t, ∀ᶠ r : ℝ in 𝓝[>] 0,
        (δ t + r * Complex.I * deriv δ t ∉ X ∧ s (δ t + r * Complex.I * deriv δ t) = false) ∧
        (δ t - r * Complex.I * deriv δ t ∉ X ∧ s (δ t - r * Complex.I * deriv δ t) = true) := by
    rintro ⟨C, hC⟩
    obtain ⟨⟨γ, hγ, hinj, rfl⟩, hsm⟩ := h𝒞 C hC
    exact hs.exists_closedCurve hXs hγ hinj hsm (hU ▸ subset_sUnion_of_mem hC)
  choose δ h1 h2 h3 h4 h5 h6 using hpar
  have := hfin.to_subtype
  let e := Finite.equivFin 𝒞
  let C : CurveSystem :=
    { m := 0
      l := Nat.card 𝒞
      curve := Sum.elim Fin.elim0 fun i => δ (e.symm i)
      smooth := by
        rintro (a | i)
        exacts [a.elim0, h1 _]
      regular := by
        rintro (a | i)
        exacts [a.elim0, h2 _]
      injOn_arc := fun a => a.elim0
      periodic := fun i => h3 _
      injOn_loop := fun i => h4 _
      disjoint := by
        rintro (a | i) (b | i') hne
        · exact a.elim0
        · exact a.elim0
        · exact b.elim0
        · simp only [Sum.elim_inr, h5]
          exact hdis (e.symm i).2 (e.symm i').2 fun h => hne (by
            rw [e.symm.injective (Subtype.ext h)]) }
  have hsupp : C.support = X := by
    rw [← hU, sUnion_eq_iUnion, CurveSystem.support, iUnion_sum]
    have : (⋃ i : Fin C.l, C.curve (.inr i) '' Icc 0 1) = ⋃ D : 𝒞, (D : Set ℂ) := by
      rw [← e.symm.surjective.iUnion_comp]
      exact iUnion_congr fun i => h5 _
    rw [this, iUnion_of_empty, empty_union]
  refine ⟨C, rfl, hsupp, ?_, ?_, ?_⟩
  · rw [hsupp, union_empty]
    exact fun z hz => hz.1
  · rw [hsupp, union_empty]
    intro x hx y hy
    have hy' := connectedComponentIn_subset _ _ hy
    refine ⟨hy', ?_⟩
    rw [← hx.2]
    refine isPreconnected_connectedComponentIn.constant (hs.1.mono ?_) hy
      (mem_connectedComponentIn hx.1)
    exact (connectedComponentIn_subset _ _).trans (compl_eq_univ_sdiff X).le
  · rintro (a | i) t - -
    · exact a.elim0
    · filter_upwards [h6 (e.symm i) t] with r hr
      rw [hsupp, union_empty]
      exact ⟨hr.1, hr.2.1, fun h => Bool.noConfusion (hr.2.2.symm.trans h.2)⟩

end ComparisonTheorems.AnnularIsotopy
