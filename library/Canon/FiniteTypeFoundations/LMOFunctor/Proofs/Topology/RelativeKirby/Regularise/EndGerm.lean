/-
A tube at an end, straightened.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Regularise.Immersion
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Straightening a tube at its end

In coordinates about an end, the height first, a tube fixes the disc at height zero, lies above it
for positive parameters, and is a graph over the horizontal coordinates whose function increases.
Blending the function with a line of small slope makes the height linear, and a horizontal shift,
small at small heights, then makes the tube straight.  Both fix what is not above the disc, and
each stage keeps the core and the real direction of the disc independent.

## Main definitions and results

* `FiniteTypeFoundations.RelativeKirby.IsEndGerm`
* `FiniteTypeFoundations.RelativeKirby.IsEndGerm.exists_straightening`
-/

open Set Filter Topology Metric Function Real
open scoped ContDiff NNReal

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- The half space above the disc. -/
private abbrev upper : Set (ℝ × ℂ) := {p | 0 ≤ p.1}

/-- The map is near `0` a tube at an end, its height in the first coordinate. -/
structure IsEndGerm (f : ℝ × ℂ → ℝ × ℂ) (U : Set (ℝ × ℂ)) : Prop where
  isOpen : IsOpen U
  mem : (0 : ℝ × ℂ) ∈ U
  smooth : ContDiffOn ℝ ∞ f U
  disc : ∀ w, ((0, w) : ℝ × ℂ) ∈ U → f (0, w) = (0, w)
  height : ∀ p ∈ U, 0 < p.1 → 0 < (f p).1
  injOn : InjOn f (U ∩ {p | 0 ≤ p.1})
  independent : ∀ p ∈ U, p.2 = 0 → 0 ≤ p.1 →
    LinearIndependent ℝ ![fderiv ℝ f p (1, 0), fderiv ℝ f p (0, 1)]

/-- The map that keeps the parameter and reads the horizontal coordinates. -/
private def frame (f : ℝ × ℂ → ℝ × ℂ) (p : ℝ × ℂ) : ℝ × ℂ := (p.1, (f p).2)

/-- A chart at the end in which the tube is a graph. -/
private theorem IsEndGerm.exists_chart {f : ℝ × ℂ → ℝ × ℂ} {U : Set (ℝ × ℂ)} (h : IsEndGerm f U) :
    ∃ W : Set (ℝ × ℂ), IsOpen W ∧ 0 ∈ W ∧ W ⊆ U ∧ InjOn (frame f) W ∧ IsOpen (frame f '' W) ∧
      ContDiffOn ℝ ∞ (invFunOn (frame f) W) (frame f '' W) ∧
      (∀ p ∈ W, Bijective (fderiv ℝ (frame f) p)) ∧ frame f 0 = 0 := by
  have hs : ∀ p ∈ U, ContDiffAt ℝ ∞ (frame f) p := fun p hp =>
    contDiffAt_fst.prodMk (h.smooth.contDiffAt (h.isOpen.mem_nhds hp)).snd
  have h0 : frame f 0 = 0 := by
    show ((0 : ℝ), (f (0, 0)).2) = 0
    rw [h.disc 0 h.mem]
    rfl
  have hd : DifferentiableAt ℝ (frame f) 0 := (hs 0 h.mem).differentiableAt (by simp)
  have hfst : ∀ v, (fderiv ℝ (frame f) 0 v).1 = v.1 := fun v => by
    have := (hasFDerivAt_fst.comp (0 : ℝ × ℂ) hd.hasFDerivAt).fderiv
    rw [show (Prod.fst ∘ frame f) = Prod.fst from rfl, fderiv_fst] at this
    exact (congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ => L v) this).symm
  have hdisc : ∀ w : ℂ, fderiv ℝ (frame f) 0 (0, w) = (0, w) := fun w => by
    have hl : HasDerivAt (fun r : ℝ => ((0 : ℝ), r • w)) ((0 : ℝ), w) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const w)
    have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp [show ((0, 0) : ℝ × ℂ) = 0 from rfl])
    refine h1.unique (hl.congr_of_eventuallyEq ?_)
    filter_upwards [hl.continuousAt.preimage_mem_nhds (by simpa [show ((0, 0) : ℝ × ℂ) = 0 from rfl] using h.isOpen.mem_nhds h.mem)]
      with r hr
    show (0, (f (0, r • w)).2) = _
    rw [h.disc _ hr]
  have hinj : Injective (fderiv ℝ (frame f) 0) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 : v.1 = 0 := by rw [← hfst v, hv]; rfl
    obtain ⟨t, w⟩ := v
    obtain rfl : t = 0 := h1
    rwa [hdisc] at hv
  have hb : Bijective (fderiv ℝ (frame f) 0) := ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (frame f) 0).toLinearMap) rfl).1 hinj⟩
  obtain ⟨W, hW, hAW, hWU, hi, ho, -, hinv, hWb⟩ := exists_chart_nhdsSet (f := frame f)
    (isCompact_singleton (x := (0 : ℝ × ℂ)))
    (eventually_nhdsSet_iff_exists.2 ⟨U, h.isOpen, singleton_subset_iff.2 h.mem, hs⟩)
    (fun x hx => by rwa [mem_singleton_iff.1 hx]) (injOn_singleton _ _) h.isOpen
    (singleton_subset_iff.2 h.mem)
  exact ⟨W, hW, singleton_subset_iff.1 hAW, hWU, hi, ho, hinv, hWb, h0⟩

/-- The two directions are independent. -/
private theorem linearIndependent_fin2_basis :
    LinearIndependent ℝ ![((1, 0) : ℝ × ℂ), (0, 1)] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  simp [Prod.ext_iff] at h
  exact h

/-- A continuous shift along the discs with small Lipschitz constant is a homeomorphism. -/
private theorem exists_discShiftHomeomorph {P : ℝ → ℂ → ℂ}
    (hP : Continuous fun p : ℝ × ℂ => P p.1 p.2) (hL : ∀ z, LipschitzWith (1 / 2) (P z)) :
    ∃ Γ : ℝ × ℂ ≃ₜ ℝ × ℂ, ∀ p, Γ p = (p.1, p.2 + P p.1 p.2) := by
  have hc : (1 / 2 : ℝ≥0) < 1 := by norm_num
  let e : ℝ → ℂ ≃ₜ ℂ := fun z => LipschitzPerturbation.homeomorph (P z) (hL z) hc
  have he : ∀ z y, e z y = y + P z y := fun z y => rfl
  refine ⟨{ toFun := fun p => (p.1, p.2 + P p.1 p.2)
            invFun := fun p => (p.1, (e p.1).symm p.2)
            left_inv := fun p => Prod.ext rfl ((e p.1).symm_apply_apply p.2)
            right_inv := fun p => Prod.ext rfl ((e p.1).apply_symm_apply p.2)
            continuous_toFun := continuous_fst.prodMk (continuous_snd.add hP)
            continuous_invFun := continuous_fst.prodMk (continuous_iff_continuousAt.2 fun p₀ => ?_) },
    fun p => rfl⟩
  set v₀ := (e p₀.1).symm p₀.2 with hv₀
  have hbound : ∀ p : ℝ × ℂ, ‖(e p.1).symm p.2 - v₀‖ ≤
      2 * (‖p.2 - p₀.2‖ + ‖P p₀.1 v₀ - P p.1 v₀‖) := fun p => by
    set v := (e p.1).symm p.2 with hv
    have h1 : v + P p.1 v = p.2 := (e p.1).apply_symm_apply p.2
    have h2 : v₀ + P p₀.1 v₀ = p₀.2 := (e p₀.1).apply_symm_apply p₀.2
    have h3 := (hL p.1).norm_sub_le v v₀
    push_cast at h3
    have h4 : v - v₀ = (p.2 - p₀.2) + (P p₀.1 v₀ - P p.1 v₀) - (P p.1 v - P p.1 v₀) := by
      rw [← h1, ← h2]; abel
    have h5 : ‖v - v₀‖ ≤ ‖p.2 - p₀.2‖ + ‖P p₀.1 v₀ - P p.1 v₀‖ + ‖P p.1 v - P p.1 v₀‖ := by
      rw [h4]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have hlim : Tendsto (fun p : ℝ × ℂ => 2 * (‖p.2 - p₀.2‖ + ‖P p₀.1 v₀ - P p.1 v₀‖)) (𝓝 p₀)
      (𝓝 0) := by
    have hc : Continuous fun p : ℝ × ℂ => P p.1 v₀ :=
      hP.comp (continuous_fst.prodMk continuous_const)
    have := (continuous_const.mul (((continuous_snd (X := ℝ)).sub continuous_const).norm.add
      ((continuous_const (y := P p₀.1 v₀)).sub hc).norm)).tendsto p₀ (X := ℝ × ℂ)
      (f := fun p : ℝ × ℂ => 2 * (‖p.2 - p₀.2‖ + ‖P p₀.1 v₀ - P p.1 v₀‖))
    simpa using this
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun p => norm_nonneg _) hbound hlim)

/-- A weight on the plane that is one on a half disc. -/
private theorem exists_discWeight {r : ℝ} (hr : 0 < r) :
    ∃ σ : ℂ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ y, σ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, ‖y‖ ≤ r / 2 → σ y = 1) ∧ ∀ y, r * (3 / 4) ≤ ‖y‖ → σ y = 0 :=
  ⟨fun y => smoothTransition (2 - (2 * ‖y‖ / r) ^ 2),
    smoothTransition.contDiff.comp (by
      have e : (fun y : ℂ => 2 - (2 * ‖y‖ / r) ^ 2) = fun y : ℂ => 2 - (2 / r) ^ 2 * ‖y‖ ^ 2 :=
        funext fun y => by ring
      rw [e]
      exact contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))),
    fun y => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    fun y hy => smoothTransition.one_of_one_le (by
      have h1 : 2 * ‖y‖ / r ≤ 1 := by rw [div_le_one hr]; linarith
      nlinarith [div_nonneg (mul_nonneg zero_le_two (norm_nonneg y)) hr.le]),
    fun y hy => smoothTransition.zero_of_nonpos (by
      have h1 : 3 / 2 ≤ 2 * ‖y‖ / r := by rw [le_div_iff₀ hr]; linarith
      nlinarith)⟩

/-- **A tube at an end is straightened**, through tubes that keep the core direction and the real
direction of the disc independent. -/
theorem IsEndGerm.exists_straightening {f : ℝ × ℂ → ℝ × ℂ} {U : Set (ℝ × ℂ)}
    (h : IsEndGerm f U) :
    ∃ c₁ > 0, ∀ c ∈ Ioo 0 c₁, ∃ (C : Set (ℝ × ℂ)) (F : ℝ → ℝ × ℂ → ℝ × ℂ) (δ ρ : ℝ),
      0 < δ ∧ 0 < ρ ∧ IsCompact C ∧ C ⊆ U ∧ ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ U) ∧
      (∀ s, ∀ p ∈ U, p ∉ C → F s p = f p) ∧ (∀ p ∈ U, F 0 p = f p) ∧
      (∀ s w, ((0, w) : ℝ × ℂ) ∈ U → F s (0, w) = (0, w)) ∧
      (∀ t w, |t| < δ → ‖w‖ < ρ → (t, w) ∈ U ∧ F 1 (t, w) = (c * t, w)) ∧
      (∀ s, ∃ H : ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ x ∉ f '' (C ∩ {p | 0 ≤ p.1}), H x = x) ∧
        (∀ x, x.1 ≤ 0 → H x = x) ∧ ∀ p ∈ U, 0 ≤ p.1 → H (f p) = F s p) ∧
      ∀ s, ∀ p ∈ U, p.2 = 0 → 0 ≤ p.1 →
        LinearIndependent ℝ ![fderiv ℝ (F s) p (1, 0), fderiv ℝ (F s) p (0, 1)] := by
  classical
  obtain ⟨W, hW, h0W, hWU, hWi, hWo, hWinv, hWb, h00⟩ := h.exists_chart
  let φ : ℝ × ℂ → ℝ × ℂ := frame f
  let ψ : ℝ × ℂ → ℝ × ℂ := invFunOn φ W
  let G : ℝ × ℂ → ℝ := fun y => (f (ψ y)).1
  have hψ : ∀ p ∈ W, ψ (φ p) = p := fun p hp => hWi.leftInvOn_invFunOn hp
  have hφψ : ∀ y ∈ φ '' W, φ (ψ y) = y ∧ ψ y ∈ W := fun y hy =>
    ⟨invFunOn_eq hy, invFunOn_mem hy⟩
  have hψfst : ∀ y ∈ φ '' W, (ψ y).1 = y.1 := fun y hy => by
    show (φ (ψ y)).1 = y.1
    rw [(hφψ y hy).1]
  have hfG : ∀ p ∈ W, f p = (G (φ p), (φ p).2) := fun p hp => by
    show f p = ((f (ψ (φ p))).1, (f p).2)
    rw [hψ p hp]
  have hfs : ∀ p ∈ U, ContDiffAt ℝ ∞ f p := fun p hp => h.smooth.contDiffAt (h.isOpen.mem_nhds hp)
  have hGs : ContDiffOn ℝ ∞ G (φ '' W) := fun y hy =>
    ((hfs _ (hWU (hφψ y hy).2)).fst.comp y
      (hWinv.contDiffAt (hWo.mem_nhds hy))).contDiffWithinAt
  -- the box
  obtain ⟨d, hd, hdV⟩ := Metric.isOpen_iff.1 hWo 0 ⟨0, h0W, h00⟩
  let r : ℝ := d / 2
  have hr : 0 < r := half_pos hd
  have hbox : Icc (-r) r ×ˢ closedBall (0 : ℂ) r ⊆ φ '' W := fun y hy => hdV (by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨lt_of_le_of_lt (abs_le.2 hy.1) (half_lt_self hd),
      lt_of_le_of_lt (mem_closedBall_zero_iff.1 hy.2) (half_lt_self hd)⟩)
  have hI : Icc 0 r ⊆ Icc (-r) r := Icc_subset_Icc (neg_nonpos.2 hr.le) le_rfl
  have hG0 : ∀ w ∈ closedBall (0 : ℂ) r, G (0, w) = 0 := fun w hw => by
    have hy := hbox (mk_mem_prod (hI (left_mem_Icc.2 hr.le)) hw)
    have e1 : ψ (0, w) = (0, (ψ (0, w)).2) := Prod.ext (hψfst _ hy) rfl
    show (f (ψ (0, w))).1 = 0
    rw [e1, h.disc _ (e1 ▸ hWU (hφψ _ hy).2)]
  have hmono : ∀ w ∈ closedBall (0 : ℂ) r, StrictMonoOn (fun t => G (t, w)) (Icc 0 r) := by
    intro w hw
    have hmem : ∀ t ∈ Icc 0 r, ((t, w) : ℝ × ℂ) ∈ φ '' W := fun t ht =>
      hbox (mk_mem_prod (hI ht) hw)
    rcases (hGs.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      hmem).strictMonoOn_of_injOn_Icc' hr.le (fun t ht t' ht' e => by
        have e' : f (ψ (t, w)) = f (ψ (t', w)) := by
          refine Prod.ext e ?_
          have e1 := congrArg Prod.snd (hφψ _ (hmem t ht)).1
          have e2 := congrArg Prod.snd (hφψ _ (hmem t' ht')).1
          exact e1.trans e2.symm
        have := h.injOn ⟨hWU (hφψ _ (hmem t ht)).2, by
            show 0 ≤ (ψ (t, w)).1
            rw [hψfst _ (hmem t ht)]; exact ht.1⟩
          ⟨hWU (hφψ _ (hmem t' ht')).2, by
            show 0 ≤ (ψ (t', w)).1
            rw [hψfst _ (hmem t' ht')]; exact ht'.1⟩ e'
        simpa [hψfst _ (hmem t ht), hψfst _ (hmem t' ht')] using congrArg Prod.fst this) with hm | hm
    · exact hm
    · exfalso
      have h1 := hm (left_mem_Icc.2 hr.le) (right_mem_Icc.2 hr.le) hr
      have h2 := h.height _ (hWU (hφψ _ (hmem r (right_mem_Icc.2 hr.le))).2) (by
        rw [hψfst _ (hmem r (right_mem_Icc.2 hr.le))]; exact hr)
      simp only [Function.comp, id] at h1
      rw [hG0 w hw] at h1
      exact absurd h2 (not_lt.2 h1.le)
  -- the slope
  have hr2 : r / 2 ∈ Icc 0 r := ⟨by linarith, by linarith⟩
  obtain ⟨m, hm, hmG⟩ : ∃ m > 0, ∀ w ∈ closedBall (0 : ℂ) r, m ≤ G (r / 2, w) := by
    obtain ⟨m, hm, hle⟩ := (isCompact_closedBall (0 : ℂ) r).exists_forall_le'
      (f := fun w => G (r / 2, w)) (hGs.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun w hw => hbox (mk_mem_prod (hI hr2) hw)) (a := 0) fun w hw => by
          have := hmono w hw (left_mem_Icc.2 hr.le) hr2 (by linarith)
          simp only [hG0 w hw] at this
          exact this
    exact ⟨m, hm, hle⟩
  have hmG' : ∀ w ∈ closedBall (0 : ℂ) r, ∀ t ∈ Icc (r / 2) r, m ≤ G (t, w) := fun w hw t ht =>
    (hmG w hw).trans ((hmono w hw).monotoneOn hr2 ⟨by linarith [ht.1], ht.2⟩ ht.1)
  -- the horizontal shift, small at small heights
  obtain ⟨σ, hσs, hσ01, hσ1, hσ0⟩ := exists_discWeight hr
  obtain ⟨u, hu, -, huanti, hu01, hu1, hu0⟩ := exists_weight hr
  obtain ⟨χr, hχrs, -, -, hχr01, hχr1, hχr0⟩ := exists_weight (d := r / 2) (half_pos hr)
  let back : ℝ × ℂ → ℂ := fun y => (χr y.1 * σ y.2) • ((ψ y).2 - y.2)
  have hback0 : ∀ y, y ∉ Icc (-(r * (3 / 4))) (r * (3 / 4)) ×ˢ closedBall (0 : ℂ) (r * (3 / 4)) →
      back y = 0 := fun y hy => by
    by_cases h1 : ‖y.2‖ ≤ r * (3 / 4)
    · have h2 : r / 2 ≤ |y.1| := by
        by_contra h2
        have := abs_lt.1 (not_le.1 h2)
        exact hy ⟨⟨by linarith, by linarith⟩, mem_closedBall_zero_iff.2 h1⟩
      simp [back, hχr0 _ h2]
    · simp [back, hσ0 _ (not_le.1 h1).le]
  have hbacks : ContDiff ℝ ∞ back := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ Icc (-r) r ×ˢ closedBall (0 : ℂ) r
    · exact (((hχrs.comp contDiff_fst).mul (hσs.comp contDiff_snd)).contDiffAt).smul
        ((hWinv.contDiffAt (hWo.mem_nhds (hbox hy))).snd.sub contDiffAt_snd)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_Icc.prod isClosed_closedBall).isOpen_compl.mem_nhds
        (x := y) (s := (Icc (-(r * (3 / 4))) (r * (3 / 4)) ×ˢ closedBall (0 : ℂ) (r * (3 / 4)))ᶜ)
        fun hm => hy ⟨⟨by linarith [hm.1.1], by linarith [hm.1.2]⟩,
          closedBall_subset_closedBall (by linarith) hm.2⟩] with z hz
      exact hback0 z hz
  obtain ⟨η, hη, hηL⟩ := SmoothPerturbation.exists_forall_lipschitzWith hbacks
    (isCompact_closedBall (0 : ℂ) (r * (3 / 4))) (fun t y hy => hback0 _ fun hm => hy hm.2)
    (u₀ := 0) (fun y => by
      by_cases hy : y ∈ closedBall (0 : ℂ) r
      · have hmem := hbox (mk_mem_prod (hI (left_mem_Icc.2 hr.le)) hy)
        have e1 : ψ (0, y) = (0, (ψ (0, y)).2) := Prod.ext (hψfst _ hmem) rfl
        have e2 : (f (ψ (0, y))).2 = y := congrArg Prod.snd (hφψ _ hmem).1
        rw [e1, h.disc _ (e1 ▸ hWU (hφψ _ hmem).2)] at e2
        simp only [] at e2
        simp [back, e2]
      · exact hback0 _ fun hm => hy (closedBall_subset_closedBall (by linarith) hm.2))
    (c := 1 / 2) (by norm_num)
  set η₀ : ℝ := min η (r / 4) with hη₀
  have hη₀0 : 0 < η₀ := lt_min hη (by linarith)
  obtain ⟨β, hβs, -, -, hβ01, hβ1, hβ0⟩ := exists_weight hη₀0
  obtain ⟨χ, hχs, hχ1, hχ0⟩ : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, -(r / 8) ≤ t → χ t = 1) ∧
      ∀ t, t ≤ -(r / 4) → χ t = 0 :=
    ⟨fun t => smoothTransition ((t + r / 4) / (r / 8)),
      smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _),
      fun t ht => smoothTransition.one_of_one_le (by rw [one_le_div (by linarith)]; linarith),
      fun t ht => smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))⟩
  refine ⟨m / r, div_pos hm hr, fun c hc => ?_⟩
  have hc0 := hc.1
  have hcr : c * r < m := by
    rw [← lt_div_iff₀ hr]; exact hc.2
  let P : ℝ → ℂ → ℂ := fun z y => β (z / c) • back (z / c, y)
  have hPs : ContDiff ℝ ∞ fun p : ℝ × ℂ => P p.1 p.2 :=
    (hβs.comp (contDiff_fst.div_const _)).smul
      (hbacks.comp ((contDiff_fst.div_const _).prodMk contDiff_snd))
  have hPL : ∀ z, LipschitzWith (1 / 2) (P z) := fun z => by
    by_cases hz : |z / c| < η₀
    · refine LipschitzWith.of_dist_le_mul fun x y => ?_
      have h1 := (hηL (z / c) (by rw [sub_zero]; exact hz.trans_le (min_le_left _ _))).dist_le_mul x y
      show dist (β (z / c) • back (z / c, x)) (β (z / c) • back (z / c, y)) ≤ _
      rw [dist_smul₀, Real.norm_of_nonneg (hβ01 _).1]
      exact le_trans (mul_le_of_le_one_left dist_nonneg (hβ01 _).2) h1
    · refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simp only [P, hβ0 _ (not_lt.1 hz), zero_smul, dist_self]
      positivity
  have hP0 : ∀ y, P 0 y = 0 := fun y => by
    have : back (0, y) = 0 := by
      have h1 := hηL 0 (by simpa using hη)
      by_cases hy : y ∈ closedBall (0 : ℂ) r
      · have hmem := hbox (mk_mem_prod (hI (left_mem_Icc.2 hr.le)) hy)
        have e1 : ψ (0, y) = (0, (ψ (0, y)).2) := Prod.ext (hψfst _ hmem) rfl
        have e2 : (f (ψ (0, y))).2 = y := congrArg Prod.snd (hφψ _ hmem).1
        rw [e1, h.disc _ (e1 ▸ hWU (hφψ _ hmem).2)] at e2
        simp only [] at e2
        simp [back, e2]
      · exact hback0 _ fun hm => hy (closedBall_subset_closedBall (by linarith) hm.2)
    simp [P, this]
  have hPsupp : ∀ z y, 0 ≤ z → P z y ≠ 0 → z < m ∧ ‖y‖ < r * (3 / 4) := fun z y hz hne => by
    have h1 : |z / c| < η₀ := not_le.1 fun h' => hne (by simp [P, hβ0 _ h'])
    have h2 : ‖y‖ < r * (3 / 4) := not_le.1 fun h' => hne (by simp [P, back, hσ0 _ h'])
    rw [abs_of_nonneg (div_nonneg hz hc0.le), div_lt_iff₀ hc0] at h1
    exact ⟨h1.trans_le (by nlinarith [min_le_right η (r / 4)]), h2⟩
  let hgt : ℝ → ℝ × ℂ → ℝ := fun s y =>
    G y + smoothTransition s * (σ y.2 * u y.1) * (c * y.1 - G y)
  let form : ℝ → ℝ × ℂ → ℝ × ℂ := fun s y =>
    (hgt s y, y.2 + (smoothTransition s * χ y.1) • P (hgt s y) y.2)
  let C : Set (ℝ × ℂ) := ψ '' (Icc (-r) r ×ˢ closedBall (0 : ℂ) r)
  have hC : IsCompact C := (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
    (hWinv.continuousOn.mono hbox)
  have hCW : C ⊆ W := image_subset_iff.2 fun y hy => (hφψ y (hbox hy)).2
  have hCmem : ∀ p ∈ W, φ p ∈ Icc (-r) r ×ˢ closedBall (0 : ℂ) r → p ∈ C := fun p hp hm =>
    ⟨φ p, hm, hψ p hp⟩
  -- off the box the formula is the tube
  have hoff : ∀ s, ∀ p ∈ W, p ∉ C → form s (φ p) = f p := fun s p hp hpC => by
    have hn := fun hm => hpC (hCmem p hp hm)
    have hh : hgt s (φ p) = G (φ p) := by
      by_cases h1 : (φ p).2 ∈ closedBall (0 : ℂ) r
      · have : r ≤ |(φ p).1| := not_lt.1 fun h2 => hn ⟨⟨(abs_lt.1 h2).1.le, (abs_lt.1 h2).2.le⟩, h1⟩
        simp [hgt, hu0 _ this]
      · rw [mem_closedBall_zero_iff, not_le] at h1
        simp [hgt, hσ0 _ (by linarith : r * (3 / 4) ≤ ‖(φ p).2‖)]
    rw [hfG p hp]
    refine Prod.ext hh ?_
    show (φ p).2 + (smoothTransition s * χ (φ p).1) • P (hgt s (φ p)) (φ p).2 = (φ p).2
    rw [hh, add_eq_left]
    by_cases h1 : (φ p).1 ≤ -(r / 4)
    · simp [hχ0 _ h1]
    by_contra hne
    have hne' : P (G (φ p)) (φ p).2 ≠ 0 := fun e => hne (by rw [e, smul_zero])
    have hball : (φ p).2 ∈ closedBall (0 : ℂ) r := by
      by_contra h2
      rw [mem_closedBall_zero_iff, not_le] at h2
      exact hne' (by simp [P, back, hσ0 _ (by linarith : r * (3 / 4) ≤ ‖(φ p).2‖)])
    have ht : r < (φ p).1 := not_le.1 fun h2 => hn ⟨⟨by linarith, h2⟩, hball⟩
    have hpos : 0 ≤ G (φ p) := by
      have := h.height p (hWU hp) (hr.trans ht)
      rw [hfG p hp] at this
      exact this.le
    obtain ⟨hlt, -⟩ := hPsupp _ _ hpos hne'
    have hrC : ((r, (φ p).2) : ℝ × ℂ) ∈ φ '' W := hbox (mk_mem_prod (hI (right_mem_Icc.2 hr.le)) hball)
    obtain ⟨t₁, ht₁, e⟩ := intermediate_value_Icc hr.le
      (hGs.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht' => hbox (mk_mem_prod (hI ht') hball))
      (show G (φ p) ∈ Icc (G (0, (φ p).2)) (G (r, (φ p).2)) from
        ⟨by rw [hG0 _ hball]; exact hpos,
          hlt.le.trans (hmG' _ hball r ⟨by linarith, le_rfl⟩)⟩)
    have hq := hbox (mk_mem_prod (hI ht₁) hball)
    have e' : f (ψ (t₁, (φ p).2)) = f p := by
      rw [hfG p hp]
      refine Prod.ext e ?_
      show (φ (ψ (t₁, (φ p).2))).2 = _
      rw [(hφψ _ hq).1]
    have := h.injOn ⟨hWU (hφψ _ hq).2, by show 0 ≤ (ψ _).1; rw [hψfst _ hq]; exact ht₁.1⟩
      ⟨hWU hp, (hr.trans ht).le⟩ e'
    exact hpC (this ▸ mem_image_of_mem ψ (mk_mem_prod (hI ht₁) hball))
  let F : ℝ → ℝ × ℂ → ℝ × ℂ := fun s p => if p ∈ W then form s (φ p) else f p
  have hFout : ∀ s, ∀ p, p ∉ C → F s p = f p := fun s p hpC => by
    by_cases hp : p ∈ W
    · simp only [F, if_pos hp, hoff s p hp hpC]
    · simp [F, hp]
  have hhs : ∀ s y, y ∈ φ '' W → ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => hgt q.1 q.2) (s, y) :=
    fun s y hy => by
      have hG' : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => G q.2) (s, y) :=
        ContDiffAt.comp (g := G) (f := fun q : ℝ × ℝ × ℂ => q.2) (s, y) (hGs.contDiffAt (hWo.mem_nhds hy)) contDiffAt_snd
      exact hG'.add (((smoothTransition.contDiff.comp contDiff_fst).mul
        ((hσs.comp (contDiff_snd.comp contDiff_snd)).mul
          (hu.comp (contDiff_fst.comp contDiff_snd)))).contDiffAt.mul
        ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).contDiffAt.sub hG'))
  have hforms : ∀ s y, y ∈ φ '' W → ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => form q.1 q.2) (s, y) :=
    fun s y hy => (hhs s y hy).prodMk ((contDiff_snd.comp contDiff_snd).contDiffAt.add
      (((smoothTransition.contDiff.comp contDiff_fst).mul
        (hχs.comp (contDiff_fst.comp contDiff_snd))).contDiffAt.smul
        (hPs.contDiffAt.comp (s, y) ((hhs s y hy).prodMk (contDiff_snd.comp contDiff_snd).contDiffAt))))
  have hφs : ∀ p ∈ W, ContDiffAt ℝ ∞ φ p := fun p hp =>
    contDiffAt_fst.prodMk (hfs p (hWU hp)).snd
  have hFs : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ U) := by
    rintro ⟨s, p⟩ ⟨-, hp⟩
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hpW : p ∈ W
    · refine ((hforms s (φ p) (mem_image_of_mem φ hpW)).comp (s, p) (f := fun q => (q.1, φ q.2))
        (contDiffAt_fst.prodMk ((hφs p hpW).comp (s, p) contDiffAt_snd))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod hW).mem_nhds (show ((s, p) : ℝ × ℝ × ℂ) ∈ univ ×ˢ W from
        ⟨trivial, hpW⟩)] with q hq
      exact if_pos hq.2
    · refine ((hfs p hp).comp (s, p) contDiffAt_snd).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod hC.isClosed.isOpen_compl).mem_nhds
        (show ((s, p) : ℝ × ℝ × ℂ) ∈ univ ×ˢ Cᶜ from ⟨trivial, fun hm => hpW (hCW hm)⟩)] with q hq
      exact hFout q.1 q.2 hq.2
  have hhgt0 : ∀ s, ∀ w ∈ closedBall (0 : ℂ) r, hgt s (0, w) = 0 := fun s w hw => by
    simp [hgt, hG0 w hw]
  refine ⟨C, F, ?_⟩
  -- where the straight part is
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW 0 h0W
  have hφc : ContinuousAt φ 0 := (hφs 0 h0W).continuousAt
  have hnear : Icc (-(η₀ / 2)) (η₀ / 2) ×ˢ closedBall (0 : ℂ) (r / 2) ∈ 𝓝 (φ 0) := by
    rw [show φ 0 = 0 from h00]
    exact prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
      (closedBall_mem_nhds _ (half_pos hr))
  obtain ⟨ε', hε', hεφ⟩ := Metric.mem_nhds_iff.1 (hφc.preimage_mem_nhds hnear)
  refine ⟨min (min ε ε') (r / 8), min ε ε', lt_min (lt_min hε hε') (by linarith), lt_min hε hε', hC,
    hCW.trans hWU, hFs, fun s p _ hpC => hFout s p hpC, fun p _ => ?_, fun s w hw => ?_,
    fun t w ht hw => ?_, fun s => ?_, fun s p hp hp2 hp0 => ?_⟩
  · by_cases hp : p ∈ W
    · simp only [F, if_pos hp, form, hgt, smoothTransition.zero, zero_mul, add_zero, zero_smul]
      exact (hfG p hp).symm
    · simp [F, hp]
  · by_cases hpC : ((0, w) : ℝ × ℂ) ∈ C
    · have hpW := hCW hpC
      have e : φ (0, w) = (0, w) := by
        show ((0 : ℝ), (f (0, w)).2) = _
        rw [h.disc w hw]
      obtain ⟨y, hy, hye⟩ := hpC
      have hy' : y = (0, w) := by rw [← e, ← hye, (hφψ y (hbox hy)).1]
      subst hy'
      simp only [F, if_pos hpW, e, form, hhgt0 s w hy.2, hP0, smul_zero, add_zero]
    · rw [hFout s _ hpC, h.disc w hw]
  · have hm : ((t, w) : ℝ × ℂ) ∈ ball (0 : ℝ × ℂ) (min ε ε') := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      exact ⟨ht.trans_le (min_le_left _ _), hw⟩
    have hpW : ((t, w) : ℝ × ℂ) ∈ W := hεW (ball_subset_ball (min_le_left _ _) hm)
    obtain ⟨⟨ha, hb⟩, hX⟩ : ((-(η₀ / 2) ≤ t ∧ t ≤ η₀ / 2) ∧ _) :=
      hεφ (ball_subset_ball (min_le_right _ _) hm)
    have htr : |t| < r / 8 := ht.trans_le (min_le_right _ _)
    have hX' := mem_closedBall_zero_iff.1 hX
    have hh : hgt 1 (φ (t, w)) = c * t := by
      simp only [hgt, smoothTransition.one, hσ1 _ hX', show (φ (t, w)).1 = t from rfl,
        hu1 t (by linarith)]
      ring
    refine ⟨hWU hpW, ?_⟩
    simp only [F, if_pos hpW, form, hh]
    refine Prod.ext rfl ?_
    show (φ (t, w)).2 + (smoothTransition 1 * χ t) • P (c * t) (φ (t, w)).2 = w
    have hb1 : β (c * t / c) = 1 := by
      rw [mul_div_cancel_left₀ _ hc0.ne']
      exact hβ1 t (abs_le.2 ⟨ha, hb⟩)
    have hback : back (c * t / c, (φ (t, w)).2) = w - (φ (t, w)).2 := by
      rw [mul_div_cancel_left₀ _ hc0.ne']
      simp only [back, hσ1 _ hX', hχr1 t (by linarith), one_mul, one_smul]
      rw [show ((t, (φ (t, w)).2) : ℝ × ℂ) = φ (t, w) from rfl, hψ _ hpW]
    simp only [P, hb1, hback, smoothTransition.one, hχ1 t (by linarith [abs_lt.1 htr]), one_mul,
      one_smul]
    abel
  · -- the homeomorphism at the parameter
    have hu1' : ∀ t ∈ Icc 0 r, t ≤ r / 2 → u t = 1 := fun t ht h' =>
      hu1 t (by rwa [abs_of_nonneg ht.1])
    have hblend : ∀ w ∈ closedBall (0 : ℂ) r, StrictMonoOn (fun t => hgt s (t, w)) (Icc 0 r) := by
      intro w hw
      have hb := strictMonoOn_blend (L := fun t => c * t) (r := r / 2) (hmono w hw)
        (fun x y hxy => mul_lt_mul_of_pos_left hxy hc0) huanti (fun t _ => hu01 t) hu1'
        fun t ht h' => (mul_le_mul_of_nonneg_left ht.2 hc0.le).trans
          (hcr.le.trans (hmG' w hw t ⟨h', ht.2⟩))
      intro x hx y hy hxy
      have e : ∀ t, hgt s (t, w) = (1 - smoothTransition s * σ w) * G (t, w) +
          (smoothTransition s * σ w) * ((1 - u t) * G (t, w) + u t * (c * t)) := fun t => by
        simp only [hgt]; ring
      have hk : smoothTransition s * σ w ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (smoothTransition.nonneg _) (hσ01 w).1,
          mul_le_one₀ (smoothTransition.le_one _) (hσ01 w).1 (hσ01 w).2⟩
      show hgt s (x, w) < hgt s (y, w)
      rw [e, e]
      rcases hk.1.eq_or_lt with h' | h'
      · rw [← h']; simpa using hmono w hw hx hy hxy
      · nlinarith [mul_lt_mul_of_pos_left (hb hx hy hxy) h',
          mul_le_mul_of_nonneg_left (hmono w hw hx hy hxy).le (sub_nonneg.2 hk.2)]
    have hcl : ∀ w ∈ closedBall (0 : ℂ) r, w ∈ closure (closedBall (0 : ℂ) r)ᶜ → σ w = 0 := by
      intro w _ hwc
      have hsub : closure (closedBall (0 : ℂ) r)ᶜ ⊆ {y | r ≤ ‖y‖} :=
        closure_minimal (fun y hy => (not_le.1 fun h' => hy (mem_closedBall_zero_iff.2 h')).le)
          (isClosed_le continuous_const continuous_norm)
      exact hσ0 w (le_trans (by linarith) (hsub hwc))
    obtain ⟨Λ, -, hΛ, hΛfix⟩ := exists_fibreShift (g := fun q : ℂ × ℝ => G (q.2, q.1))
      (h := fun q : ℂ × ℝ => hgt s (q.2, q.1)) hr.le (isCompact_closedBall (0 : ℂ) r)
      (hGs.continuousOn.comp (continuousOn_snd.prodMk continuousOn_fst) fun q hq =>
        hbox (mk_mem_prod (hI hq.2) hq.1))
      (fun q hq => ((hhs s _ (hbox (mk_mem_prod (hI hq.2) hq.1))).continuousAt.comp
        (f := fun q : ℂ × ℝ => (s, q.2, q.1))
        (continuous_const.prodMk (continuous_snd.prodMk continuous_fst)).continuousAt).continuousWithinAt)
      hmono hblend
      (fun w hw => ⟨by simp [hhgt0 s w hw, hG0 w hw], by
        simp [hgt, hu0 r (by rw [abs_of_pos hr])]⟩)
      fun w hw hwc t _ => by simp [hgt, hcl w hw hwc]
    let sw := Homeomorph.prodComm ℝ ℂ
    let Γ₁ : ℝ × ℂ ≃ₜ ℝ × ℂ := sw.trans (Λ.trans sw.symm)
    obtain ⟨Γ₂, hΓ₂⟩ := exists_discShiftHomeomorph
      (P := fun z y => smoothTransition s • P (max z 0) y)
      ((continuous_const (y := smoothTransition s)).smul (hPs.continuous.comp
        ((continuous_fst.max (continuous_const (y := (0 : ℝ)))).prodMk (continuous_snd (X := ℝ)))) :) fun z => by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [dist_smul₀, Real.norm_of_nonneg (smoothTransition.nonneg _)]
      exact le_trans (mul_le_of_le_one_left dist_nonneg (smoothTransition.le_one _))
        ((hPL _).dist_le_mul x y)
    have hneg : ∀ x : ℝ × ℂ, x.1 ≤ 0 → Γ₂ x = x := fun x hx => by
      simp [hΓ₂, max_eq_right hx, hP0]
    have himg : ∀ z (w : ℂ), w ∈ closedBall (0 : ℂ) r → z ∈ Icc 0 (G (r, w)) →
        ((z, w) : ℝ × ℂ) ∈ f '' (C ∩ {p | 0 ≤ p.1}) := fun z w hw hz => by
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hr.le
        (hGs.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun t ht' => hbox (mk_mem_prod (hI ht') hw))
        (show z ∈ Icc (G (0, w)) (G (r, w)) by rwa [hG0 w hw])
      have hq := hbox (mk_mem_prod (hI ht) hw)
      refine ⟨ψ (t, w), ⟨mem_image_of_mem ψ (mk_mem_prod (hI ht) hw), ?_⟩,
        Prod.ext rfl (show (φ (ψ (t, w))).2 = w by rw [(hφψ _ hq).1])⟩
      show 0 ≤ (ψ (t, w)).1
      rw [hψfst _ hq]; exact ht.1
    have hΓ₁fix : ∀ x : ℝ × ℂ, x ∉ f '' (C ∩ {p | 0 ≤ p.1}) → Γ₁ x = x := fun x hx => by
      show sw.symm (Λ (sw x)) = x
      rw [hΛfix, Homeomorph.symm_apply_apply]
      rintro ⟨⟨w, t⟩, ⟨hw, ht⟩, e⟩
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      refine hx ?_
      rw [show x = (G (t, w), w) from Prod.ext e2.symm e1.symm]
      refine himg _ w hw ⟨?_, (hmono w hw).monotoneOn ht (right_mem_Icc.2 hr.le) ht.2⟩
      have := (hmono w hw).monotoneOn (left_mem_Icc.2 hr.le) ht ht.1
      simpa [hG0 w hw] using this
    have hΓ₂fix : ∀ x : ℝ × ℂ, x ∉ f '' (C ∩ {p | 0 ≤ p.1}) → Γ₂ x = x := fun x hx => by
      by_cases hx0 : x.1 ≤ 0
      · exact hneg x hx0
      by_contra hne
      have hP' : P x.1 x.2 ≠ 0 := fun e => hne (by
        rw [hΓ₂, max_eq_left (not_le.1 hx0).le, e, smul_zero, add_zero])
      obtain ⟨h1, h2⟩ := hPsupp _ _ (not_le.1 hx0).le hP'
      have hw : x.2 ∈ closedBall (0 : ℂ) r := mem_closedBall_zero_iff.2 (by linarith)
      exact hx (himg x.1 x.2 hw
        ⟨(not_le.1 hx0).le, h1.le.trans (hmG' _ hw r ⟨by linarith, le_rfl⟩)⟩)
    have hΓ₁neg : ∀ x : ℝ × ℂ, x.1 ≤ 0 → Γ₁ x = x := fun x hx => by
      by_cases hm : x ∈ f '' (C ∩ {p | 0 ≤ p.1})
      · obtain ⟨p, ⟨hpC, hp0⟩, rfl⟩ := hm
        have hp00 : p.1 = 0 := by
          rcases (show 0 ≤ p.1 from hp0).eq_or_lt with e | e
          · exact e.symm
          · exact absurd hx (not_le.2 (h.height p (hWU (hCW hpC)) e))
        obtain ⟨⟨t, w⟩, ⟨htI, hw⟩, rfl⟩ := hpC
        have hq := hbox (mk_mem_prod (hI (left_mem_Icc.2 hr.le)) hw)
        obtain rfl : t = 0 := by
          have e := hψfst (t, w) (hbox (mk_mem_prod htI hw))
          simp only [] at e
          rw [← e]; exact hp00
        rw [show f (ψ (0, w)) = (0, w) from Prod.ext (hG0 w hw)
          (show (φ (ψ (0, w))).2 = w by rw [(hφψ _ hq).1])]
        have := hΛ w hw 0 (left_mem_Icc.2 hr.le)
        show sw.symm (Λ (w, 0)) = _
        rw [show ((w, (0 : ℝ)) : ℂ × ℝ) = (w, G (0, w)) by rw [hG0 w hw], this]
        simp [sw, hhgt0 s w hw]
      · exact hΓ₁fix x hm
    refine ⟨Γ₁.trans Γ₂, fun x hx => ?_, fun x hx => ?_, fun p hp hp0 => ?_⟩
    · show Γ₂ (Γ₁ x) = x
      rw [hΓ₁fix x hx, hΓ₂fix x hx]
    · show Γ₂ (Γ₁ x) = x
      rw [hΓ₁neg x hx, hneg x hx]
    · show Γ₂ (Γ₁ (f p)) = F s p
      by_cases hpC : p ∈ C
      · have hpW := hCW hpC
        obtain ⟨⟨t, w⟩, ⟨htI, hw⟩, rfl⟩ := hpC
        have hq := hbox (mk_mem_prod htI hw)
        have ht : t ∈ Icc 0 r := ⟨by
          have e := hψfst _ hq
          simp only [] at e
          rw [← e]; exact hp0, htI.2⟩
        have e : φ (ψ (t, w)) = (t, w) := (hφψ _ hq).1
        have h1 : Γ₁ (f (ψ (t, w))) = (hgt s (t, w), w) := by
          rw [hfG _ hpW, e]
          show sw.symm (Λ (w, G (t, w))) = _
          rw [hΛ w hw t ht]
          rfl
        have hh0 : 0 ≤ hgt s (t, w) := by
          have := (hblend w hw).monotoneOn (left_mem_Icc.2 hr.le) ht ht.1
          simpa [hhgt0 s w hw] using this
        rw [h1, hΓ₂]
        simp only [F, if_pos hpW, e, form, max_eq_left hh0, hχ1 t (by linarith [ht.1]), mul_one]
      · have hx : f p ∉ f '' (C ∩ {p | 0 ≤ p.1}) := fun ⟨q, ⟨hqC, hq0⟩, e⟩ =>
          hpC (h.injOn ⟨hWU (hCW hqC), hq0⟩ ⟨hp, hp0⟩ e ▸ hqC)
        rw [hΓ₁fix _ hx, hΓ₂fix _ hx, hFout s p hpC]
  · -- independence along the core
    by_cases hpC : p ∈ C
    swap
    · rw [(show F s =ᶠ[𝓝 p] f from
        Filter.eventuallyEq_of_mem (hC.isClosed.isOpen_compl.mem_nhds hpC) fun q hq =>
          hFout s q hq).fderiv_eq]
      exact h.independent p hp hp2 hp0
    have hpW := hCW hpC
    obtain ⟨⟨t, w⟩, ⟨htI, hw⟩, hpe⟩ := hpC
    have hq := hbox (mk_mem_prod htI hw)
    have hφp : φ p = (t, w) := by rw [← hpe]; exact (hφψ _ hq).1
    have ht : t ∈ Icc 0 r := ⟨by
      have e : t = p.1 := by rw [← hpe, hψfst _ hq]
      rw [e]; exact hp0, htI.2⟩
    let k : ℝ := smoothTransition s
    have hk : k ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    let v : ℝ × ℂ → ℝ := fun y => k * (σ y.2 * u y.1)
    have hvs : ContDiff ℝ ∞ v :=
      contDiff_const.mul ((hσs.comp contDiff_snd).mul (hu.comp contDiff_fst))
    have hv0 : ∀ y, 0 ≤ v y := fun y => mul_nonneg hk.1 (mul_nonneg (hσ01 _).1 (hu01 _).1)
    have hG' := (hGs.contDiffAt (hWo.mem_nhds hq)).differentiableAt (by simp)
    have hh' : DifferentiableAt ℝ (hgt s) (t, w) :=
      ((hhs s _ hq).differentiableAt (by simp)).comp (t, w)
        ((differentiableAt_const s).prodMk differentiableAt_id)
    -- the shift after the height
    let A : ℝ × ℂ → ℝ × ℂ := fun y => (hgt s y, y.2)
    let Γ : ℝ × ℂ → ℝ × ℂ := fun y => (y.1, y.2 + k • P y.1 y.2)
    have hA : DifferentiableAt ℝ A (t, w) := hh'.prodMk differentiableAt_snd
    have hΓ : Differentiable ℝ Γ := differentiable_fst.prodMk
      (differentiable_snd.add ((hPs.differentiable (by simp)).const_smul k))
    have hΓinj : ∀ y, Injective (fderiv ℝ Γ y) := fun y => by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hd : HasFDerivAt Γ ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℂ + k • fderiv ℝ (fun p : ℝ × ℂ => P p.1 p.2) y)) y :=
        hasFDerivAt_fst.prodMk
          (hasFDerivAt_snd.add (((hPs.differentiable (by simp)) y).hasFDerivAt.const_smul k))
      rw [hd.fderiv] at hv
      obtain ⟨t', w'⟩ := v
      obtain rfl : t' = 0 := congrArg Prod.fst hv
      have h2 : w' + k • fderiv ℝ (fun p : ℝ × ℂ => P p.1 p.2) y (0, w') = 0 := congrArg Prod.snd hv
      have hb : ‖fderiv ℝ (fun p : ℝ × ℂ => P p.1 p.2) y (0, w')‖ ≤ 1 / 2 * ‖w'‖ := by
        have e := (((hPs.differentiable (by simp)) (y.1, y.2)).hasFDerivAt.comp y.2
          (hasFDerivAt_prodMk_right y.1 y.2)).fderiv
        have := norm_fderiv_le_of_lipschitz ℝ (hPL y.1) (x₀ := y.2)
        rw [show (fun p : ℝ × ℂ => P p.1 p.2) ∘ (fun z => (y.1, z)) = P y.1 from rfl] at e
        rw [e] at this
        refine le_trans (le_of_eq ?_) ((ContinuousLinearMap.le_opNorm _ w').trans
          (mul_le_mul_of_nonneg_right this (norm_nonneg _)))
        rfl
      have h3 : ‖w'‖ ≤ 1 / 2 * ‖w'‖ := calc
        ‖w'‖ = ‖k • fderiv ℝ (fun p : ℝ × ℂ => P p.1 p.2) y (0, w')‖ :=
          (congrArg norm (eq_neg_of_add_eq_zero_left h2)).trans (norm_neg _)
        _ ≤ _ := by
          rw [norm_smul, Real.norm_of_nonneg hk.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hk.2).trans hb
      exact Prod.ext rfl (norm_eq_zero.1 (by linarith [norm_nonneg w']))
    have hFeq : F s =ᶠ[𝓝 p] fun q => Γ (A (φ q)) := by
      filter_upwards [hW.mem_nhds hpW, (hφs p hpW).continuousAt.preimage_mem_nhds
        ((isOpen_lt continuous_const continuous_fst).mem_nhds
          (show -(r / 8) < (φ p).1 by rw [hφp]; show -(r / 8) < t; linarith [ht.1]))] with q hq' hq''
      simp only [F, if_pos hq', form, hχ1 _ (le_of_lt hq''), mul_one]
      rfl
    have hcomp : fderiv ℝ (F s) p =
        (fderiv ℝ Γ (A (t, w))).comp ((fderiv ℝ A (t, w)).comp (fderiv ℝ φ p)) := by
      rw [hFeq.fderiv_eq]
      have hA' : HasFDerivAt A (fderiv ℝ A (t, w)) (φ p) := by rw [hφp]; exact hA.hasFDerivAt
      refine ((hΓ _).hasFDerivAt.comp p
        (hA'.comp p ((hφs p hpW).differentiableAt (by simp)).hasFDerivAt)).fderiv.trans ?_
      rw [show (A ∘ φ) p = A (t, w) from congrArg A hφp]
    have hAi : LinearIndependent ℝ ![fderiv ℝ A (t, w) (fderiv ℝ φ p (1, 0)),
        fderiv ℝ A (t, w) (fderiv ℝ φ p (0, 1))] := by
      set d' := fderiv ℝ (hgt s) (t, w) with hd'
      have hAd : ∀ x, fderiv ℝ A (t, w) x = (d' x, x.2) := fun x => by
        rw [(hh'.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv]
        rfl
      by_cases hht : d' (1, 0) = 0
      · -- the height is unchanged to first order
        have hvz : v (t, w) = 0 := by
          by_contra hne
          have hpos : 0 < v (t, w) := lt_of_le_of_ne (hv0 _) (Ne.symm hne)
          have hl : HasDerivAt (fun r : ℝ => ((r, w) : ℝ × ℂ)) (1, 0) t :=
            (hasDerivAt_id t).prodMk (hasDerivAt_const t w)
          have hgd := hG'.hasFDerivAt.comp_hasDerivAt t hl
          have hud := ((hu.differentiable (by simp)) t).hasDerivAt
          have hhd := hh'.hasFDerivAt.comp_hasDerivAt t hl
          set g' := fderiv ℝ G (t, w) (1, 0) with hg'
          have hval : d' (1, 0) =
              g' + (k * (σ w * deriv u t) * (c * t - G (t, w)) + v (t, w) * (c - g')) := by
            refine hhd.unique ?_
            have h1 := hgd.add (((hud.const_mul (σ w)).const_mul k).mul
              (((hasDerivAt_id t).const_mul c).sub hgd))
            rw [mul_one] at h1
            exact h1
          have hg0 : 0 ≤ g' := by
            have e := (hgd.hasDerivWithinAt (s := Icc 0 r)).derivWithin
              (uniqueDiffOn_Icc hr t ht)
            rw [← e]
            exact (hmono w hw).monotoneOn.derivWithin_nonneg
          have hterm : 0 ≤ k * (σ w * deriv u t) * (c * t - G (t, w)) := by
            rcases le_or_gt t (r / 2) with ht' | ht'
            · have hu' : deriv u t = 0 := by
                refine (IsLocalMax.deriv_eq_zero ?_ : deriv u t = 0)
                exact Filter.Eventually.of_forall fun x => by
                  rw [hu1 t (by rwa [abs_of_nonneg ht.1])]; exact (hu01 x).2
              simp [hu']
            · have hu' : deriv u t ≤ 0 := by
                rw [← (hud.hasDerivWithinAt (s := Icc 0 r)).derivWithin (uniqueDiffOn_Icc hr t ht)]
                exact huanti.derivWithin_nonpos
              have h2 : c * t - G (t, w) ≤ 0 := by
                linarith [mul_le_mul_of_nonneg_left ht.2 hc0.le, hmG' w hw t ⟨ht'.le, ht.2⟩]
              exact mul_nonneg_of_nonpos_of_nonpos
                (mul_nonpos_of_nonneg_of_nonpos hk.1 (mul_nonpos_of_nonneg_of_nonpos (hσ01 w).1 hu'))
                h2
          have hv1 : v (t, w) ≤ 1 := mul_le_one₀ hk.2 (mul_nonneg (hσ01 _).1 (hu01 _).1)
            (mul_le_one₀ (hσ01 _).2 (hu01 _).1 (hu01 _).2)
          nlinarith [mul_pos hpos hc0, mul_nonneg (sub_nonneg.2 hv1) hg0]
        have hdv : fderiv ℝ v (t, w) = 0 :=
          IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun y => by rw [hvz]; exact hv0 y)
        have hdh : d' = fderiv ℝ G (t, w) := by
          have h1 : HasFDerivAt (fun y : ℝ × ℂ => c * y.1 - G y)
              (c • ContinuousLinearMap.fst ℝ ℝ ℂ - fderiv ℝ G (t, w)) (t, w) :=
            (hasFDerivAt_fst.const_mul c).sub hG'.hasFDerivAt
          have h2 := hG'.hasFDerivAt.add (((hvs.differentiable (by simp)) (t, w)).hasFDerivAt.mul h1)
          rw [hvz, hdv] at h2
          simp only [zero_smul, smul_zero, add_zero] at h2
          exact h2.fderiv
        have hf' : ∀ x, fderiv ℝ A (t, w) (fderiv ℝ φ p x) = fderiv ℝ f p x := fun x => by
          rw [hAd, hdh]
          have hG'' : HasFDerivAt (fun y => (G y, y.2))
              ((fderiv ℝ G (t, w)).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)) (φ p) := by
            rw [hφp]; exact hG'.hasFDerivAt.prodMk hasFDerivAt_snd
          have h1 : HasFDerivAt f (((fderiv ℝ G (t, w)).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)).comp
              (fderiv ℝ φ p)) p :=
            (hG''.comp p ((hφs p hpW).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
              (Filter.eventuallyEq_of_mem (hW.mem_nhds hpW) fun q hq' => hfG q hq')
          rw [h1.fderiv]
          rfl
        rw [hf', hf']
        exact h.independent p hp hp2 hp0
      · have hAinj : Injective (fderiv ℝ A (t, w)) := by
          refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
          rw [hAd] at hx
          obtain ⟨a, b⟩ := x
          obtain rfl : b = 0 := congrArg Prod.snd hx
          have h1 : d' (a, 0) = 0 := congrArg Prod.fst hx
          rw [show ((a, 0) : ℝ × ℂ) = a • (1, 0) by simp, map_smul, smul_eq_mul] at h1
          exact Prod.ext ((mul_eq_zero.1 h1).resolve_right hht) rfl
        refine LinearIndependent.pair_iff.2 fun a b e => ?_
        have e' : fderiv ℝ A (t, w) (fderiv ℝ φ p (a • (1, 0) + b • (0, 1))) = 0 := by
          rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]; exact e
        have e'' := (injective_iff_map_eq_zero _).1 (hWb p hpW).1 _
          ((injective_iff_map_eq_zero _).1 hAinj _ e')
        exact LinearIndependent.pair_iff.1 linearIndependent_fin2_basis a b e''
    rw [hcomp]
    refine LinearIndependent.pair_iff.2 fun a b e => LinearIndependent.pair_iff.1 hAi a b ?_
    refine (injective_iff_map_eq_zero _).1 (hΓinj (A (t, w))) _ ?_
    rw [map_add, map_smul, map_smul]
    exact e

end FiniteTypeFoundations.RelativeKirby

end
