/-
Injective points of simple curves near the punctures at `-∞`.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Equicontinuity
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Sections
import Canon.Lemmas.Manifold.InteriorInfinite

/-!
# Injective points

On a component of a simple curve on which the surface projection is not constant there is an open
set of interior points, arbitrarily near a puncture at `-∞`, each of which is the only point of the
curve with its pair of a surface value and a first coordinate of the strip.  The values avoid the
curves of the diagram and the closure of any region inside the chart at the puncture, so the
structures may be perturbed there.

Otherwise two sheets over an open set of surface values would have the same first coordinate, so
one would be a translate of the other by `i r`; `r ≠ 0` as there are finitely many double points,
the translation continues down to `-∞`, where there is one sheet, and makes it periodic, hence
constant.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.exists_isOpen_injective`: injective points.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer EuclideanHalfSpace CauchyTransform
open Complex (I)

noncomputable section

namespace BorderedFloer.Strips.IsSimpleCurve

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}
  {J : H.StructureFamily} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}

/-- A point over the strip far down whose value is near that of a puncture at `-∞` is near that
puncture. -/
theorem exists_mem_of_im_lt (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {q₀ : X} (hq₀ : q₀ ∈ Pm)
    {U : Set X} (hU : U ∈ 𝓝 q₀) :
    ∃ A ∈ 𝓝 (u q₀), ∃ R : ℝ, ∀ p ∉ Pm ∪ Pp, (v p).im < R → u p ∈ A → p ∈ U := by
  have hloc : ∀ p ∈ (interior U)ᶜ, ∃ M ∈ 𝓝 p, ∃ A ∈ 𝓝 (u q₀), ∃ R : ℝ,
      ∀ p' ∈ M, p' ∉ Pm ∪ Pp → (v p').im < R → u p' ∉ A := by
    intro p hp
    by_cases hPm : p ∈ Pm
    · have hne : u p ≠ u q₀ := fun he => hp (h.asymptotic.1.1 hPm hq₀ he ▸
        mem_interior_iff_mem_nhds.2 hU)
      obtain ⟨A₁, A₂, h1, h2, m1, m2, hd⟩ := t2_separation hne
      exact ⟨u ⁻¹' A₁, (h.continuous.1.continuousAt).preimage_mem_nhds (h1.mem_nhds m1), A₂,
        h2.mem_nhds m2, 0, fun p' hp' _ _ hp'A => disjoint_left.1 hd hp' hp'A⟩
    by_cases hPp : p ∈ Pp
    · have hev := eventually_nhdsWithin_iff.1
        ((h.tendsto.2 p hPp).eventually (eventually_ge_atTop 0))
      exact ⟨_, hev, univ, univ_mem, 0, fun p' hp' hP hlt _ =>
        absurd hlt (hp' (fun he => hP (.inr (he ▸ hPp)))).not_gt⟩
    · have hP : p ∉ Pm ∪ Pp := fun hh => hh.elim hPm hPp
      have hc : ContinuousAt (fun p => (v p).im) p := Complex.continuous_im.continuousAt.comp
        (h.continuous.2.continuousAt (h.isStripMap.finite.isClosed.isOpen_compl.mem_nhds hP))
      exact ⟨_, hc.eventually (lt_mem_nhds (sub_one_lt _)), univ, univ_mem, (v p).im - 1,
        fun p' hp' _ hlt _ => absurd hlt hp'.not_gt⟩
  choose! M hM A hA R hR using hloc
  obtain ⟨t, htU, ht⟩ := isOpen_interior.isClosed_compl.isCompact.elim_nhds_subcover M hM
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ p ∈ t, R₀ ≤ R p := by
    obtain ⟨R₀, hR₀⟩ := (t.finite_toSet.image R).bddBelow
    exact ⟨R₀, fun p hp => hR₀ (mem_image_of_mem _ hp)⟩
  refine ⟨⋂ p ∈ t, A p, (biInter_finset_mem t).2 fun p hp => hA p (htU p hp), R₀,
    fun p hp hlt hup => by_contra fun hpU => ?_⟩
  obtain ⟨p₀, hp₀, hpM⟩ := mem_iUnion₂.1 (ht fun hh => hpU (interior_subset hh))
  exact hR p₀ (htU p₀ hp₀) p hpM hp (hlt.trans_le (hR₀ p₀ hp₀)) (mem_iInter₂.1 hup p₀ hp₀)

omit [CompactSpace X] in
/-- The sheet at a puncture is constant near no point, if the surface projection is not constant
near the puncture. -/
theorem not_eventually_const_of_end (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {q₀ : X}
    (hq₀ : q₀ ∈ Pm) (hne : ¬∀ᶠ p in 𝓝 q₀, u p = u q₀) {U : Set X} {R : ℝ} {σ : ℂ → X}
    (hg : IsSurfaceCurveOn J (u ∘ σ) id {w | w.re ∈ Ioo (0 : ℝ) 1 ∧ w.im < R})
    (hnear : ∀ᶠ p in 𝓝[≠] q₀, p ∈ U ∧ (v p).im < R)
    (hback : ∀ p ∈ U \ {q₀}, p ∈ (𝓡∂ 2).interior X → (v p).im < R → σ (v p) = p)
    {w : ℂ} (hw : w.re ∈ Ioo (0 : ℝ) 1 ∧ w.im < R) {a : H.Surface} :
    ¬∀ᶠ z in 𝓝 w, (u ∘ σ) z = a := by
  intro hev
  set Q := {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1 ∧ w.im < R}
  have hQ : IsPreconnected Q :=
    (((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reLm).inter
      (convex_halfSpace_im_lt R)).isPreconnected
  have hconst := hg.eqOn_const hQ hw hev
  obtain ⟨M, hMs, hMo, hqM⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hnear)
  have hint : ∀ p ∈ M, p ∈ (𝓡∂ 2).interior X → u p = a := fun p hpM hpi => by
    have hpq : p ≠ q₀ := fun he => h.notMem_punctures hpi (.inl (.inl (he ▸ hq₀)))
    have hp' := hMs p hpM hpq
    have hpQ : v p ∈ Q := ⟨h.isStripMap.re_mem_Ioo (by
      rw [← (𝓡∂ 2).compl_interior]; exact fun hh => hh hpi), hp'.2⟩
    have := hconst hpQ
    rwa [Function.comp_apply, hback p ⟨hp'.1, hpq⟩ hpi hp'.2] at this
  have hall : ∀ p ∈ M, u p = a := fun p hp => by
    by_contra hne'
    obtain ⟨r, ⟨hrM, hru⟩, hri⟩ := mem_closure_iff_nhds.1 ((𝓡∂ 2).dense_interior p) _
      ((hMo.inter (isClosed_singleton.preimage h.continuous.1).isOpen_compl).mem_nhds ⟨hp, hne'⟩)
    exact hru (hint r hrM hri)
  exact hne (mem_of_superset (hMo.mem_nhds hqM) fun p hp => (hall p hp).trans (hall q₀ hqM).symm)

variable (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
include hJ

/-- A sheet near a puncture at `-∞` is no translate, in the direction of the strip, of a sheet of
the curve. -/
theorem not_translate (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {q₀ : X} (hq₀ : q₀ ∈ Pm)
    (hne : ¬∀ᶠ p in 𝓝 q₀, u p = u q₀) {U : Set X} (hUo : IsOpen U) (hqU : q₀ ∈ U)
    (hinj : InjOn v (U \ {q₀})) {R : ℝ} {σ : ℂ → X}
    (hσ : ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → w.im < R →
      σ w ∈ U \ {q₀} ∧ σ w ∈ (𝓡∂ 2).interior X ∧ v (σ w) = w ∧ ContinuousAt σ w)
    (hg : IsSurfaceCurveOn J (u ∘ σ) id {w | w.re ∈ Ioo (0 : ℝ) 1 ∧ w.im < R})
    (hnear : ∀ᶠ p in 𝓝[≠] q₀, p ∈ U ∧ (v p).im < R)
    (hback : ∀ p ∈ U \ {q₀}, p ∈ (𝓡∂ 2).interior X → (v p).im < R → σ (v p) = p)
    {O : Set ℂ} (hO : IsOpen O) (hOne : O.Nonempty)
    (hOQ : O ⊆ {w | w.re ∈ Ioo (0 : ℝ) 1 ∧ w.im < R}) {r : ℝ}
    (hO' : ∀ w ∈ O, ∃ p ∉ Pm ∪ Pp, v p = w + r * I ∧ u p = u (σ w) ∧ p ≠ σ w) : False := by
  have hp : ∀ w ∈ O, ∃ p ∉ Pm ∪ Pp ∪ E, v p = w + r * I ∧ u p = u (σ w) ∧ p ≠ σ w := by
    intro w hw
    obtain ⟨p, hp, hvp, hup, hpne⟩ := hO' w hw
    refine ⟨p, fun hh => hh.elim hp fun hE => ?_, hvp, hup, hpne⟩
    exact (h.notMem_punctures (hσ w (hOQ hw).1 (hOQ hw).2).2.1) (Or.inr
      ((h.eq_puncture_iff _).1 (hup ▸ (h.eq_puncture_iff _).2 hE)))
  rcases eq_or_ne r 0 with rfl | hr
  · -- infinitely many double points
    have : Nonempty X := ⟨q₀⟩
    choose! p hp hvp hup hpne using hp
    have hinjw : InjOn (fun w => (σ w, p w)) O := fun a ha b hb hab => by
      rw [← (hσ a (hOQ ha).1 (hOQ ha).2).2.2.1, ← (hσ b (hOQ hb).1 (hOQ hb).2).2.2.1]
      exact congrArg (fun q : X × X => v q.1) hab
    have hinf : O.Infinite := infinite_of_mem_nhds _ (hO.mem_nhds hOne.some_mem)
    refine ((infinite_image_iff hinjw).2 hinf) (h.simple.subset ?_)
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨-, hσi, hσv, -⟩ := hσ w (hOQ hw).1 (hOQ hw).2
    exact ⟨(hpne w hw).symm, h.notMem_punctures hσi, hp w hw, (hup w hw).symm,
      by rw [hσv, hvp w hw]; simp⟩
  set Q := {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1 ∧ w.im < R}
  set g := u ∘ σ
  set P : ℂ → Prop := fun w => ∃ p ∉ Pm ∪ Pp, v p = w + r * I ∧ u p = g w
  obtain ⟨B, hB, hsheets⟩ := h.isStripMap.exists_sheets
  -- a column free of branch values
  obtain ⟨w₀, hw₀⟩ := hOne
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO w₀ hw₀
  obtain ⟨s₁, hs₁, hs₁B⟩ := ((Ioo_infinite (show w₀.re < w₀.re + ε by linarith)).sdiff
    (hB.image Complex.re)).nonempty
  set w₁ : ℂ := w₀ + ((s₁ - w₀.re : ℝ) : ℂ)
  have hw₁ : w₁ ∈ O := hεO (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hs₁.1, hs₁.2])
  have hw₁re : w₁.re = s₁ := by simp [w₁]
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 (inter_mem
    ((hB.image Complex.re).isClosed.isOpen_compl.mem_nhds hs₁B)
    (isOpen_Ioo.mem_nhds (hw₁re ▸ (hOQ hw₁).1 : s₁ ∈ Ioo (0 : ℝ) 1)))
  rw [Real.ball_eq_Ioo] at hδs
  set Ω := {w : ℂ | w.re ∈ Ioo (s₁ - δ) (s₁ + δ) ∧ w.im < R}
  have hΩo : IsOpen Ω := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_im continuous_const)
  have hΩQ : Ω ⊆ Q := fun w hw => ⟨(hδs hw.1).2, hw.2⟩
  have hgood : Ω ⊆ {w | ∀ᶠ z in 𝓝 w, P z} := by
    refine (((convex_Ioo (s₁ - δ) (s₁ + δ)).linear_preimage Complex.reLm).inter
      (convex_halfSpace_im_lt R)).isPreconnected.subset_of_closure_inter_subset
      isOpen_setOfPred_eventually_nhds ⟨w₁, ⟨by
        show w₁.re ∈ Ioo (s₁ - δ) (s₁ + δ)
        rw [hw₁re]; constructor <;> linarith, (hOQ hw₁).2⟩, mem_of_superset (hO.mem_nhds hw₁)
          fun z hz => (hp z hz).imp fun p hp => ⟨fun hh => hp.1 (.inl hh), hp.2.1, hp.2.2.1⟩⟩ ?_
    rintro w ⟨hwc, hwΩ⟩
    by_cases hwG : ∀ᶠ z in 𝓝 w, P z
    · exact hwG
    obtain ⟨ρ, hρ, ch, φ, hs⟩ := hsheets (w + r * I) (by simpa using (hΩQ hwΩ).1)
      fun hwB => (hδs hwΩ.1).1 ⟨_, hwB, by simp⟩
    refine h.eventually_exists_partner hJ hg (hΩQ hwΩ) hρ hs ?_
    rw [frequently_nhdsWithin_iff, frequently_iff]
    intro N hN
    obtain ⟨z, hzN, hz⟩ := mem_closure_iff_nhds.1 hwc N hN
    exact ⟨z, hzN, hz.self_of_nhds, fun he => hwG (mem_singleton_iff.1 he ▸ hz)⟩
  -- far down the other sheet is the sheet itself, so it is periodic
  have hfar : ∀ A ∈ 𝓝 (u q₀), ∃ R' : ℝ, ∀ w ∈ Q, w.im < R' → g w ∈ A := by
    intro A hA
    obtain ⟨M, hMs, -, -, -, R', hR'⟩ := h.isStripMap.exists_injOn_bot hq₀
      (inter_mem (hUo.mem_nhds hqU) (h.continuous.1.continuousAt.preimage_mem_nhds hA))
    refine ⟨R', fun w hw hwR => ?_⟩
    obtain ⟨p, hpM, -, hpw⟩ := hR' w (Ioo_subset_Icc_self hw.1) hwR
    obtain ⟨hσU, -, hσw, -⟩ := hσ w hw.1 hw.2
    show u (σ w) ∈ A
    rw [hinj hσU ⟨(hMs hpM.1).1, hpM.2⟩ (hσw.trans hpw.symm)]
    exact (hMs hpM.1).2
  obtain ⟨A, hA, R₁, hR₁⟩ := h.exists_mem_of_im_lt hq₀ (hUo.mem_nhds hqU)
  obtain ⟨R₂, hR₂⟩ := hfar A hA
  set R₃ := min R (min R₁ R₂)
  have hstep : ∀ w ∈ Ω, w.im < R₃ → w.im + r < R₃ → g (w + r * I) = g w := by
    intro w hw hw1 hw2
    obtain ⟨p, hp, hvp, hup⟩ := (hgood hw).self_of_nhds
    have hre : (v p).re ∈ Ioo (0 : ℝ) 1 := by simpa [hvp] using (hΩQ hw).1
    have him : (v p).im = w.im + r := by simp [hvp]
    have hpU : p ∈ U := hR₁ p hp
      (him ▸ hw2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      (hup ▸ hR₂ w (hΩQ hw) (hw1.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    have hpi : p ∈ (𝓡∂ 2).interior X := by
      rw [← (𝓡∂ 2).compl_boundary]
      intro hb
      rcases h.isStripMap.boundary p hb hp with h0 | h0
      · exact hre.1.ne' h0
      · exact hre.2.ne h0
    have hback' := hback p ⟨hpU, fun he => hp (.inl (mem_singleton_iff.1 he ▸ hq₀))⟩ hpi
      (him ▸ hw2.trans_le (min_le_left _ _))
    show u (σ (w + r * I)) = u (σ w)
    rw [← hvp, hback', hup]
    rfl
  set c : ℝ := -|r|
  have hc : c < 0 := neg_lt_zero.2 (abs_pos.2 hr)
  have hper : ∀ n : ℕ, ∀ w ∈ Ω, w.im < R₃ → g (w + (n * c : ℝ) * I) = g w := by
    intro n
    induction n with
    | zero => intro w _ _; simp
    | succ n ih =>
      intro w hw hwR
      have hw' : w + c * I ∈ Ω := ⟨by simpa using hw.1, by simpa using hw.2.trans' (by linarith)⟩
      have h1 : g (w + c * I) = g w := by
        rcases lt_or_gt_of_ne hr with hneg | hpos
        · rw [show c = r by simp [c, abs_of_neg hneg]]
          exact hstep w hw hwR (by linarith)
        · have := hstep _ hw' (by simp; linarith) (by simp [c, abs_of_pos hpos]; linarith)
          rw [show w + c * I + r * I = w by simp [c, abs_of_pos hpos]] at this
          exact this.symm
      rw [← h1, ← ih (w + c * I) hw' (by simp; linarith)]
      congr 1
      push_cast
      ring
  set w₂ : ℂ := (s₁ : ℂ) + ((R₃ - 1 : ℝ) : ℂ) * I
  have hw₂ : w₂ ∈ Ω ∧ w₂.im < R₃ := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> (simp [w₂, hδ]; try linarith [min_le_left R (min R₁ R₂)])
  refine h.not_eventually_const_of_end hq₀ hne hg hnear hback (hΩQ hw₂.1) (a := u q₀) ?_
  filter_upwards [hΩo.mem_nhds hw₂.1,
    (isOpen_lt Complex.continuous_im continuous_const).mem_nhds hw₂.2] with w hw hwR
  by_contra hcon
  obtain ⟨R₄, hR₄⟩ := hfar _ (isOpen_compl_singleton.mem_nhds (Ne.symm hcon))
  obtain ⟨n, hn⟩ := exists_nat_gt ((R₄ - w.im) / c)
  have hlt : w.im + n * c < R₄ := by
    rw [div_lt_iff_of_neg hc] at hn
    linarith
  refine hR₄ _ ⟨by simpa using (hΩQ hw).1, ?_⟩ (by simpa using hlt) (hper n w hw hwR)
  have : (n : ℝ) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg hc.le
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero]
  linarith [(hΩQ hw).2]

/-- **Injective points.** If the surface projection is not constant near a puncture at `-∞`, every
neighbourhood of it contains an open set of interior points with values off the curves of the
diagram and off the closure of `V`, at which the surface projection is a local homeomorphism and
each of which no other point of the curve has the same surface value and the same first coordinate
as. -/
theorem exists_isOpen_injective (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hV : closure V ⊆ H.endChart.source) {q₀ : X} (hq₀ : q₀ ∈ Pm)
    (hne : ¬∀ᶠ p in 𝓝 q₀, u p = u q₀) {N : Set X} (hN : N ∈ 𝓝 q₀) :
    ∃ O ⊆ N, IsOpen O ∧ O.Nonempty ∧ ∀ q ∈ O, q ∈ (𝓡∂ 2).interior X ∧
      u q ∉ H.alphaSet ∪ H.betaSet ∧ u q ∉ closure V ∧
      (∃ M ∈ 𝓝 q, InjOn u M) ∧ map u (𝓝 q) = 𝓝 (u q) ∧
      ∀ p ∉ Pm ∪ Pp, u p = u q → (v p).re = (v q).re → p = q := by
  have hx : u q₀ ∉ closure V := by
    intro hcl
    obtain ⟨j, hj⟩ := mem_iUnion.1 (x.2.1 (h.asymptotic.1.2 ▸ mem_image_of_mem u hq₀)).2
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj (hV hcl)
  obtain ⟨U, hUN, hUo, hqU, hinj, hclean, R, σ, hσ, hg, hnear, hback⟩ :=
    h.exists_end_section hJ hq₀ (inter_mem hN (h.continuous.1.continuousAt.preimage_mem_nhds
      (isClosed_closure.isOpen_compl.mem_nhds hx)))
  set Q := {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1 ∧ w.im < R}
  set g := u ∘ σ
  have hncg : ∀ w ∈ Q, ¬∀ᶠ z in 𝓝 w, g z = g w := fun w hw =>
    h.not_eventually_const_of_end hq₀ hne hg hnear hback hw
  -- a value off the curves at which the projection is regular
  set w₀ : ℂ := (1 / 2 : ℝ) + (R - 1 : ℝ) * I
  have hw₀ : w₀ ∈ Q := by refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num [w₀]
  have himg : g '' Q ∈ 𝓝 (g w₀) := ((surface_trichotomy hg hw₀).resolve_left (hncg w₀ hw₀)).2.1 _
    (hg.isOpen.mem_nhds hw₀)
  obtain ⟨a₁, ha₁C, ha₁⟩ := (interior_eq_empty_iff_dense_compl.1 (interior_curves_eq_empty H))
    |>.inter_open_nonempty _ isOpen_interior ⟨_, mem_interior_iff_mem_nhds.2 himg⟩ |> fun hh =>
      (⟨hh.some, hh.some_mem.2, hh.some_mem.1⟩ : ∃ a, a ∈ _ ∧ a ∈ _)
  have hCc : IsOpen (H.alphaSet ∪ H.betaSet)ᶜ :=
    ((DomainFiniteness.isClosed_alphaSet H).union
      (DomainFiniteness.isClosed_betaSet H)).isOpen_compl
  have := (CurveLocalDegree.exists_punctured_preconnected a₁ (univ_mem : univ ∈ 𝓝[≠] a₁)).1
  obtain ⟨a, ⟨hareg, haC⟩, haI⟩ := (((h.eventually_regular_fibre hJ ha₁C).and
    (nhdsWithin_le_nhds (hCc.mem_nhds ha₁C) : ∀ᶠ a in 𝓝[≠] a₁, a ∉ H.alphaSet ∪ H.betaSet)).and
    (nhdsWithin_le_nhds (isOpen_interior.mem_nhds ha₁) :
      ∀ᶠ a in 𝓝[≠] a₁, a ∈ interior (g '' Q))).exists
  obtain ⟨w₁, hw₁, hw₁a⟩ := interior_subset haI
  have hw₁' := hσ w₁ hw₁.1 hw₁.2
  set q₁ := σ w₁
  -- the sheets over the value
  have hfin := h.finite_fibre hJ haC
  obtain ⟨W, hW, hdisj⟩ := hfin.t2_separation
  choose M hM hMinj using fun p : u ⁻¹' {a} => (hareg p p.2).1
  set T : u ⁻¹' {a} → Set X := fun p => W p ∩ interior (M p) ∩ (𝓡∂ 2).interior X
  have hTo : ∀ p, IsOpen (T p) := fun p =>
    ((hW p).2.inter isOpen_interior).inter ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))
  have hpT : ∀ p : u ⁻¹' {a}, (p : X) ∈ T p := fun p => ⟨⟨(hW p).1,
    mem_interior_iff_mem_nhds.2 (hM p)⟩, by
      rw [← (𝓡∂ 2).compl_boundary]
      exact h.notMem_boundary (by rwa [show u p = a from p.2])⟩
  have : Finite (u ⁻¹' {a}) := hfin.to_subtype
  have hTinj : ∀ p, InjOn u (T p) := fun p => (hMinj p).mono fun r hr => interior_subset hr.1.2
  have hK : IsClosed (u '' (⋃ p, T p)ᶜ) :=
    ((isOpen_iUnion hTo).isClosed_compl.isCompact.image h.continuous.1).isClosed
  have haK : a ∉ u '' (⋃ p, T p)ᶜ := by
    rintro ⟨r, hr, hra⟩
    exact hr (mem_iUnion.2 ⟨⟨r, hra⟩, hpT _⟩)
  have himgs : ∀ p : u ⁻¹' {a}, u '' T p ∈ 𝓝 a := fun p => by
    rw [← (hareg p p.2).2]
    exact image_mem_map ((hTo p).mem_nhds (hpT p))
  obtain ⟨A, hAsub, hAo, haA⟩ := _root_.mem_nhds_iff.1 (inter_mem (inter_mem
    (hK.isOpen_compl.mem_nhds haK) (hCc.mem_nhds haC)) (iInter_mem.2 himgs))
  set p₁ : u ⁻¹' {a} := ⟨q₁, hw₁a⟩
  set O₁ := T p₁ ∩ U ∩ {q₀}ᶜ ∩ u ⁻¹' A ∩ {p | p ∉ Pm ∪ Pp ∧ (v p).im < R}
  have hO₁o : IsOpen O₁ := by
    refine (((hTo _).inter hUo).inter isClosed_singleton.isOpen_compl |>.inter
      (hAo.preimage h.continuous.1)).inter ?_
    exact h.continuous.2.isOpen_inter_preimage h.isStripMap.finite.isClosed.isOpen_compl
      (isOpen_lt Complex.continuous_im continuous_const)
  have hq₁O : q₁ ∈ O₁ := ⟨⟨⟨⟨hpT p₁, hw₁'.1.1⟩, hw₁'.1.2⟩, by
    show u q₁ ∈ A
    rwa [show u q₁ = a from hw₁a]⟩, hclean _ hw₁'.1, by rw [hw₁'.2.2.1]; exact hw₁.2⟩
  have hopenmap : ∀ (p : u ⁻¹' {a}) (r : X), r ∈ T p → u r ∈ A → ∀ N ∈ 𝓝 r, u '' N ∈ 𝓝 (u r) := by
    intro p r hr hrA N hN
    have hrC : u r ∉ H.alphaSet ∪ H.betaSet := (hAsub hrA).1.2
    exact ((h.local_cases hJ (h.notMem_boundary hrC)).resolve_left
      (h.not_eventually_eq hJ hrC)).2.1 N hN
  -- the preimages over `A` in the sheets
  have hτ : ∀ p q, ∃ r, u q ∈ A → r ∈ T p ∧ u r = u q := fun p q => by
    by_cases hq : u q ∈ A
    · obtain ⟨r, hr, hru⟩ := mem_iInter.1 (hAsub hq).2 p
      exact ⟨r, fun _ => ⟨hr, hru⟩⟩
    · exact ⟨q, fun hh => absurd hh hq⟩
  choose τ hτ using hτ
  have hτc : ∀ p, ∀ q ∈ O₁, ContinuousAt (τ p) q := by
    intro p q hq
    have hqA : u q ∈ A := hq.1.2
    obtain ⟨hr, hru⟩ := hτ p q hqA
    intro N hN
    have hi := hopenmap p _ hr (by rwa [hru]) _ (inter_mem hN ((hTo p).mem_nhds hr))
    rw [hru] at hi
    rw [Filter.mem_map]
    filter_upwards [h.continuous.1.continuousAt.preimage_mem_nhds hi,
      (hAo.preimage h.continuous.1).mem_nhds hqA] with q' ⟨r', hr', hr'u⟩ hq'A
    show τ p q' ∈ N
    rw [hTinj p (hτ p q' hq'A).1 hr'.2 ((hτ p q' hq'A).2.trans hr'u.symm)]
    exact hr'.1
  classical
  set F : u ⁻¹' {a} → Set X := fun p =>
    if p = p₁ then ∅ else O₁ ∩ {q | (v (τ p q)).re = (v q).re}
  by_cases hgood : ∃ q ∈ O₁, q ∉ closure (⋃ p, F p)
  · obtain ⟨q₂, hq₂, hq₂F⟩ := hgood
    refine ⟨O₁ \ closure (⋃ p, F p), fun q hq => (hUN hq.1.1.1.1.2).1, hO₁o.sdiff isClosed_closure,
      ⟨q₂, hq₂, hq₂F⟩, fun q hq => ?_⟩
    obtain ⟨hq1, hqF⟩ := hq
    obtain ⟨⟨⟨⟨hqT, hqU'⟩, -⟩, hqA⟩, -⟩ := id hq1
    refine ⟨hqT.2, (hAsub hqA).1.2, (hUN hqU').2, ⟨_, (hTo p₁).mem_nhds hqT, hTinj p₁⟩,
      le_antisymm h.continuous.1.continuousAt fun N hN => ?_, fun p hp hup hre => ?_⟩
    · exact mem_of_superset (hopenmap p₁ q hqT hqA _ hN) (image_preimage_subset u N)
    obtain ⟨p', hp'⟩ := mem_iUnion.1 (not_not.1 fun hh => (hAsub hqA).1.1 ⟨p, hh, hup⟩)
    by_cases hp'1 : p' = p₁
    · exact hTinj p₁ (hp'1 ▸ hp') hqT hup
    · refine absurd (subset_closure (mem_iUnion.2 ⟨p', ?_⟩)) hqF
      simp only [F, hp'1, ↓reduceIte]
      refine ⟨hq1, ?_⟩
      show (v (τ p' q)).re = (v q).re
      rw [hTinj p' (hτ p' q hqA).1 hp' ((hτ p' q hqA).2.trans hup.symm), hre]
  -- otherwise over an open set one other sheet has the same first coordinate
  push Not at hgood
  exfalso
  have : ∃ p ≠ p₁, ∃ O₃ ⊆ O₁, IsOpen O₃ ∧ O₃.Nonempty ∧ ∀ q ∈ O₃, (v (τ p q)).re = (v q).re := by
    by_contra hcon
    push Not at hcon
    have hd : ∀ p, interior (closure (F p)) ∩ O₁ = ∅ := by
      intro p
      by_cases hp : p = p₁
      · simp [F, hp]
      refine not_nonempty_iff_eq_empty.1 fun hne' => ?_
      obtain ⟨q, hq, hqne⟩ := hcon p hp _ inter_subset_right (isOpen_interior.inter hO₁o) hne'
      refine hqne ?_
      have hcf : ContinuousAt (fun q => (v (τ p q)).re - (v q).re) q := by
        have hP : IsOpen (Pm ∪ Pp)ᶜ := h.isStripMap.finite.isClosed.isOpen_compl
        have hτP : τ p q ∉ Pm ∪ Pp := fun hh =>
          h.notMem_punctures (hτ p q hq.2.1.2).1.2 (.inl hh)
        exact (Complex.continuous_re.continuousAt.comp
          ((h.continuous.2.continuousAt (hP.mem_nhds hτP)).comp (hτc p q hq.2))).sub
          (Complex.continuous_re.continuousAt.comp
            (h.continuous.2.continuousAt (hP.mem_nhds hq.2.2.1)))
      by_contra hne0
      obtain ⟨q', hq', hq'F⟩ := mem_closure_iff_nhds.1 (interior_subset hq.1) _
        (hcf.eventually_ne (sub_ne_zero.2 hne0))
      simp only [F, hp, ↓reduceIte] at hq'F
      exact hq' (sub_eq_zero.2 hq'F.2)
    have hdense : interior (⋃ p, closure (F p)) ∩ O₁ = ∅ := by
      have hall : ∀ s : Finset (u ⁻¹' {a}), interior (⋃ p ∈ s, closure (F p)) ∩ O₁ = ∅ := by
        classical
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert p s _ ih =>
          rw [Finset.set_biUnion_insert]
          refine subset_empty_iff.1 fun q hq => ?_
          have h1 : interior (closure (F p) ∪ ⋃ p ∈ s, closure (F p)) ∩ O₁ ∩ (closure (F p))ᶜ ⊆
              interior (⋃ p ∈ s, closure (F p)) ∩ O₁ := fun z hz => ⟨interior_maximal
            (fun b hb => (interior_subset hb.1.1).resolve_left hb.2)
            ((isOpen_interior.inter hO₁o).inter isClosed_closure.isOpen_compl) hz, hz.1.2⟩
          rw [ih] at h1
          have h2 : interior (closure (F p) ∪ ⋃ p ∈ s, closure (F p)) ∩ O₁ ⊆ closure (F p) :=
            fun z hz => not_not.1 fun hn => h1 ⟨hz, hn⟩
          rw [← hd p]
          exact ⟨interior_maximal h2 (isOpen_interior.inter hO₁o) hq, hq.2⟩
      cases nonempty_fintype (u ⁻¹' {a})
      simpa using hall Finset.univ
    rw [← closure_iUnion_of_finite] at hdense
    exact (hdense.subset ⟨interior_maximal hgood hO₁o hq₁O, hq₁O⟩ : q₁ ∈ (∅ : Set X))
  obtain ⟨p₂, hp₂, O₃, hO₃s, hO₃o, ⟨q₃, hq₃⟩, hO₃⟩ := this
  set Ow := Q ∩ σ ⁻¹' O₃
  have hσc : ContinuousOn σ Q := fun w hw => (hσ w hw.1 hw.2).2.2.2.continuousWithinAt
  have hOwo : IsOpen Ow := hσc.isOpen_inter_preimage hg.isOpen hO₃o
  obtain ⟨⟨⟨⟨hq₃T, hq₃U⟩, hq₃0⟩, hq₃A⟩, hq₃v⟩ := hO₃s hq₃
  have hOwne : Ow.Nonempty := by
    refine ⟨v q₃, ⟨h.isStripMap.re_mem_Ioo ?_, hq₃v.2⟩, ?_⟩
    · rw [← (𝓡∂ 2).compl_interior]; exact fun hh => hh hq₃T.2
    · show σ (v q₃) ∈ O₃
      rwa [hback q₃ ⟨hq₃U, hq₃0⟩ hq₃T.2 hq₃v.2]
  set φ : ℂ → ℂ := fun w => v (τ p₂ (σ w))
  have hτnot : ∀ q ∈ O₃, τ p₂ q ∉ Pm ∪ Pp := fun q hq hh =>
    h.notMem_punctures (hτ p₂ q (hO₃s hq).1.2).1.2 (.inl hh)
  have hφc : ∀ w ∈ Ow, ContinuousAt φ w := fun w hw =>
    ((h.continuous.2.continuousAt (h.isStripMap.finite.isClosed.isOpen_compl.mem_nhds
      (hτnot _ hw.2))).comp (hτc p₂ _ (hO₃s hw.2))).comp (hσ w hw.1.1 hw.1.2).2.2.2
  have hφre : ∀ w ∈ Ow, (φ w).re = w.re := fun w hw => by
    rw [← (congrArg Complex.re (hσ w hw.1.1 hw.1.2).2.2.1)]
    exact hO₃ _ hw.2
  obtain ⟨B, hB, hsheets⟩ := h.isStripMap.exists_sheets
  obtain ⟨w₃, hw₃, hw₃B⟩ : ∃ w ∈ Ow, φ w ∉ B := by
    obtain ⟨w₃, hw₃⟩ := hOwne
    obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hOwo w₃ hw₃
    obtain ⟨t, ht, htB⟩ := ((Ioo_infinite (show w₃.re < w₃.re + ε by linarith)).sdiff
      (hB.image Complex.re)).nonempty
    have hw : w₃ + ((t - w₃.re : ℝ) : ℂ) ∈ Ow := hεs (by
      rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
    exact ⟨_, hw, fun hh => htB ⟨_, hh, by rw [hφre _ hw]; simp⟩⟩
  obtain ⟨ρ, hρ, ch, ψ, hs⟩ := hsheets (φ w₃) (by
    rw [hφre w₃ hw₃]; exact hw₃.1.1) hw₃B
  obtain ⟨j, hj⟩ := hs.fibre (φ w₃) (mem_ball_self hρ) _ (hτnot _ hw₃.2) rfl
  obtain ⟨W', hW', hWd, hWm⟩ := hs.separated
  set O₄ := Ow ∩ φ ⁻¹' ball (φ w₃) ρ ∩ (fun w => τ p₂ (σ w)) ⁻¹' W' j
  have hO₄o : IsOpen O₄ := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨⟨hw, hwb⟩, hwW⟩
    refine inter_mem (inter_mem (hOwo.mem_nhds hw) ((hφc w hw).preimage_mem_nhds
      (isOpen_ball.mem_nhds hwb))) ?_
    exact ((hτc p₂ _ (hO₃s hw.2)).comp (hσ w hw.1.1 hw.1.2).2.2.2).preimage_mem_nhds
      ((hW' j).mem_nhds hwW)
  have hw₃O : w₃ ∈ O₄ := ⟨⟨hw₃, mem_ball_self hρ⟩, by
    show τ p₂ (σ w₃) ∈ W' j
    rw [hj]; exact hWm j _ (mem_ball_self hρ)⟩
  obtain ⟨w₄, hw₄, r, hr⟩ := hg.exists_eventually_translation (h.isSurfaceCurveOn_sheet hJ hs j)
    hO₄o ⟨w₃, hw₃O⟩ (fun w hw => hw.1.1.1)
    (fun z hz z' hz' he => by
      have hzz : σ z = σ z' := hTinj p₁ (hO₃s hz.1.1.2).1.1.1.1 (hO₃s hz'.1.1.2).1.1.1.1 he
      rw [← (hσ z hz.1.1.1.1 hz.1.1.1.2).2.2.1, hzz, (hσ z' hz'.1.1.1.1 hz'.1.1.1.2).2.2.1])
    (fun w hw => (hφc w hw.1.1).continuousWithinAt) (fun w hw => hw.1.2)
    (fun w hw => by
      obtain ⟨i, hi⟩ := hs.fibre (φ w) hw.1.2 _ (hτnot _ hw.1.1.2) rfl
      have hij : i = j := by_contra fun hne' =>
        disjoint_left.1 (hWd hne') (hWm i _ hw.1.2) (hi ▸ hw.2)
      show u _ = u (σ w)
      rw [← hij, ← hi, (hτ p₂ _ (hO₃s hw.1.1.2).1.2).2])
    (fun w hw => hφre w hw.1.1)
  obtain ⟨O₅, hO₅, hO₅o, hw₄O⟩ := _root_.eventually_nhds_iff.1
    (hr.and (eventually_mem_set.2 (hO₄o.mem_nhds hw₄)))
  refine h.not_translate hJ hq₀ hne hUo hqU hinj hσ hg hnear hback hO₅o ⟨w₄, hw₄O⟩
    (fun w hw => (hO₅ w hw).2.1.1.1) (r := r) fun w hw => ?_
  obtain ⟨hwr, hwO⟩ := hO₅ w hw
  obtain ⟨hwT, hwu⟩ := hτ p₂ (σ w) (hO₃s hwO.1.1.2).1.2
  refine ⟨τ p₂ (σ w), hτnot _ hwO.1.1.2, hwr, hwu, fun he => ?_⟩
  exact disjoint_left.1 (hdisj p₂.2 p₁.2 fun e => hp₂ (Subtype.ext e)) hwT.1.1
    (by rw [he]; exact (hO₃s hwO.1.1.2).1.1.1.1.1.1)

end BorderedFloer.Strips.IsSimpleCurve
