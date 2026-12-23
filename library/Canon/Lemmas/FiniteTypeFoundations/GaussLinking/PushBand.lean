import Canon.Lemmas.Analysis.GaussLinking.PushOff

/-!
# Bands about arcs

A map of `ℝ × ℝ × ℝ` which depends on a parameter, a point of a curve and an amount, and whose
derivatives along the curve and in the amount are independent on the curve, separates nearby
amounts. So a band about an arc which runs along the axis of the viewer at the ends keeps its
closed-up side clear of the closed-up arc.

## Main results

* `GaussLinking.exists_pos_forall_band`: bands are injective near their cores.
* `GaussLinking.exists_pos_forall_band_clear`: the closed-up side of a band.
-/

open Set Filter Function
open scoped Topology

noncomputable section

namespace GaussLinking

/-- **Bands are injective near their cores.** Let `B u t a` be continuously differentiable, and
let `P` be a compact set of pairs of parameters on which every core `B u · 0`, `u ∈ [0, 1]`,
separates different parameters and has its velocity independent from the derivative in `a`. Then
for a small bound on the amounts the points of the pairs are separated together with the
amounts. -/
theorem exists_pos_forall_band {B : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ}
    (hB : ContDiff ℝ 1 fun x : ℝ × ℝ × ℝ => B x.1 x.2.1 x.2.2) {P : Set (ℝ × ℝ)} (hP : IsCompact P)
    (hcore : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ P, B u p.1 0 = B u p.2 0 → p.1 = p.2)
    (hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ P, p.1 = p.2 →
      LinearIndependent ℝ ![deriv (fun t => B u t 0) p.1, deriv (B u p.1) 0]) :
    ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ P, ∀ a b : ℝ, |a| ≤ ε → |b| ≤ ε →
      B u p.1 a = B u p.2 b → p.1 = p.2 ∧ a = b := by
  set G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => B x.1 x.2.1 x.2.2
  have hloc : ∀ k ∈ Icc (0 : ℝ) 1 ×ˢ P, ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) in 𝓝 (((0 : ℝ), (0 : ℝ)), k),
      B z.2.1 z.2.2.1 z.1.1 = B z.2.1 z.2.2.2 z.1.2 → z.2.2.1 = z.2.2.2 ∧ z.1.1 = z.1.2 := by
    rintro ⟨u, s, t⟩ ⟨hu, hp⟩
    have hcs : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => B z.2.1 z.2.2.1 z.1.1 :=
      hB.continuous.comp
        (continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk continuous_fst.fst))
    have hct : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => B z.2.1 z.2.2.2 z.1.2 :=
      hB.continuous.comp
        (continuous_snd.fst.prodMk (continuous_snd.snd.snd.prodMk continuous_fst.snd))
    rcases eq_or_ne s t with rfl | hst
    · have hd : HasStrictFDerivAt (fun x : ℝ × ℝ × ℝ => (x.1, G x))
          ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (fderiv ℝ G (u, s, 0))) (u, s, 0) :=
        hasStrictFDerivAt_fst.prodMk (hB.hasStrictFDerivAt one_ne_zero)
      have hGd : HasFDerivAt G (fderiv ℝ G (u, s, 0)) (u, s, 0) :=
        (hB.differentiable one_ne_zero _).hasFDerivAt
      have h1 : deriv (fun t => B u t 0) s = fderiv ℝ G (u, s, 0) (0, 1, 0) :=
        (hGd.comp_hasDerivAt_of_eq s ((hasDerivAt_const s u).prodMk
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))) rfl).deriv
      have h2 : deriv (B u s) 0 = fderiv ℝ G (u, s, 0) (0, 0, 1) :=
        (hGd.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_const (0 : ℝ) u).prodMk
          ((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ)))) rfl).deriv
      obtain ⟨U, hU, hinj⟩ := NormalBand.exists_nhds_injOn_of_hasStrictFDerivAt hd (by
        rw [injective_iff_map_eq_zero]
        rintro ⟨du, dt, da⟩ hw
        simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk_eq_zero]
          at hw
        obtain ⟨rfl, hw2⟩ := hw
        have hlin := LinearIndependent.pair_iff.1 (hind u hu _ hp rfl) dt da (by
          simp only [h1, h2, ← map_smul, ← map_add]
          simpa using hw2)
        simp [hlin.1, hlin.2])
      have hm1 : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => (z.2.1, z.2.2.1, z.1.1) := by fun_prop
      have hm2 : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => (z.2.1, z.2.2.2, z.1.2) := by fun_prop
      filter_upwards [hm1.continuousAt.preimage_mem_nhds hU, hm2.continuousAt.preimage_mem_nhds hU]
        with z hz1 hz2 he
      have := hinj hz1 hz2 (Prod.ext rfl he)
      simp only [Prod.mk.injEq, true_and] at this
      exact this
    · exact ((hcs.continuousAt.prodMk hct.continuousAt).eventually
        (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds
          fun e => hst (hcore u hu _ hp e))).mono fun z hz he => absurd he hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_Icc.prod hP).eventually_forall_of_forall_eventually
      (P := fun (y : ℝ × ℝ) (k : ℝ × ℝ × ℝ) => B k.1 k.2.1 y.1 = B k.1 k.2.2 y.2 →
        k.2.1 = k.2.2 ∧ y.1 = y.2) hloc)
  refine ⟨r / 2, half_pos hr, fun u hu p hp a b ha hb he => ?_⟩
  refine hball (y := (a, b)) ?_ (u, p) ⟨hu, hp⟩ he
  rw [dist_eq_norm, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, Real.norm_eq_abs]
  exact max_lt (ha.trans_lt (half_lt_self hr)) (hb.trans_lt (half_lt_self hr))

/-- **The closed-up side of a band.** Let `c` be an arc in the slab `|y| < 1` which meets the lines
parallel to the `y`-axis through its ends only there, and let `B` be a band about it, with core
`c`, which at both ends is, near the core, the line towards the viewer. Then for small `a > 0` the
side `B u · a` closed up towards the viewer is clear of `c` and of the half-lines behind its ends,
and has `y < 2`. -/
theorem exists_pos_forall_band_clear {c : ℝ → ℝ × ℝ × ℝ} {B : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ}
    (hB : ContDiff ℝ 1 fun x : ℝ × ℝ × ℝ => B x.1 x.2.1 x.2.2) (h0 : ∀ u t, B u t 0 = c t)
    (hinj : InjOn c (Icc 0 1)) (hy : ∀ t ∈ Icc (0 : ℝ) 1, |(c t).2.1| < 1)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, ∀ e : ℝ, e = 0 ∨ e = 1 → (c t).1 = (c e).1 →
      (c t).2.2 = (c e).2.2 → t = e)
    {δ : ℝ} (hδ : 0 < δ)
    (hend : ∀ u a, |a| ≤ δ → ∀ e : ℝ, e = 0 ∨ e = 1 → B u e a = c e + (0, -a, 0))
    (hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv c t, deriv (B u t) 0]) :
    ∃ ε > 0, ∀ a ∈ Ioc (0 : ℝ) ε, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
      (∀ t ∈ Icc (0 : ℝ) 1, closeUp (-3) (fun t => B u t a) s ≠ c t) ∧
      (∀ e : ℝ, e = 0 ∨ e = 1 → ∀ l : ℝ, 0 ≤ l →
        closeUp (-3) (fun t => B u t a) s ≠ c e + (0, l, 0)) ∧
      (closeUp (-3) (fun t => B u t a) s).2.1 < 2 := by
  obtain ⟨ε₂, hε₂, hband₂⟩ := exists_pos_forall_band hB (isCompact_Icc.prod isCompact_Icc)
    (fun u _ p hp e => hinj hp.1 hp.2 (by rwa [h0, h0] at e)) fun u hu p hp _ => by
      simpa only [h0] using hind u hu p.1 hp.1
  obtain ⟨ε₁, hε₁, hε₁δ, hband⟩ : ∃ ε > 0, ε ≤ δ ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ a b : ℝ, |a| ≤ ε → |b| ≤ ε →
        B u p.1 a = B u p.2 b → p.1 = p.2 ∧ a = b :=
    ⟨min ε₂ δ, lt_min hε₂ hδ, min_le_right _ _, fun u hu p hp a b ha hb =>
      hband₂ u hu p hp a b (ha.trans (min_le_left _ _)) (hb.trans (min_le_left _ _))⟩
  have hBc : Continuous fun x : ℝ × ℝ × ℝ => B x.1 x.2.1 x.2.2 := hB.continuous
  have hcc : Continuous c := by
    have : c = fun t => B 0 t 0 := funext fun t => (h0 0 t).symm
    rw [this]
    exact hBc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  -- close to the core
  have hnear : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ k ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |(B k.1 k.2 a).2.1| < 1 ∧ ∀ l ∈ Icc ε₁ 3, ∀ e ∈ ({0, 1} : Set ℝ),
        B k.1 k.2 a ≠ c e + (0, l, 0) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun k hk => ?_
    have hk0 : ContinuousAt (fun z : ℝ × ℝ × ℝ => B z.2.1 z.2.2 z.1) ((0 : ℝ), k) :=
      (hBc.comp (continuous_snd.fst.prodMk (continuous_snd.snd.prodMk continuous_fst))).continuousAt
    refine Eventually.and ?_ ?_
    · exact (continuous_abs.continuousAt.comp
        ((continuous_snd.fst).continuousAt.comp hk0)).eventually
        (eventually_lt_nhds (by simpa [h0] using hy k.2 hk.2))
    · have hcl : IsCompact ((fun x : ℝ × ℝ => c x.2 + ((0 : ℝ), x.1, (0 : ℝ))) ''
          (Icc ε₁ 3 ×ˢ ({0, 1} : Set ℝ))) :=
        (isCompact_Icc.prod (Set.toFinite _).isCompact).image
          ((hcc.comp continuous_snd).add
            (continuous_const.prodMk (continuous_fst.prodMk continuous_const)))
      refine (hk0.eventually (hcl.isClosed.isOpen_compl.mem_nhds ?_)).mono
        fun z hz l hl e he heq => hz ⟨(l, e), ⟨hl, he⟩, heq.symm⟩
      rintro ⟨⟨l, e⟩, ⟨hl, he⟩, heq⟩
      simp only [h0] at heq
      have he' : e = 0 ∨ e = 1 := by simpa using he
      have h1 : k.2 = e := hline k.2 hk.2 e he' (by simpa using congrArg Prod.fst heq.symm)
        (by simpa using congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) heq.symm)
      rw [h1] at heq
      have := congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) heq
      simp only [Prod.snd_add, Prod.fst_add] at this
      linarith [hl.1]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  refine ⟨min ε₁ (r / 2), lt_min hε₁ (half_pos hr), fun a ha u hu s => ?_⟩
  have haε : a ≤ ε₁ := ha.2.trans (min_le_left _ _)
  have haδ : |a| ≤ δ := by rw [abs_of_pos ha.1]; exact haε.trans hε₁δ
  set p := closeParam s
  set o := closeOffset s
  have hp := closeParam_mem_Icc s
  have ho := closeOffset_mem_Icc s
  obtain ⟨hby, hfar⟩ := hball (y := a) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ha.1]
    exact (ha.2.trans (min_le_right _ _)).trans_lt (half_lt_self hr)) (u, p) ⟨hu, hp⟩
  have hyB := abs_lt.1 hby
  have hq : closeUp (-3) (fun t => B u t a) s = B u p a + (0, -3 * o, 0) := rfl
  rw [hq]
  refine ⟨fun t ht heq => ?_, fun e he l hl heq => ?_, by
    simp only [Prod.snd_add, Prod.fst_add]; linarith [hyB.2, ho.1]⟩
  · have e2 := congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) heq
    simp only [Prod.snd_add, Prod.fst_add] at e2
    have hct := abs_lt.1 (hy t ht)
    rcases closeOffset_or_closeParam s with h | h | h
    · have := hband u hu (p, t) ⟨hp, ht⟩ a 0 (by rwa [abs_of_pos ha.1]) (by simpa using hε₁.le)
        (by simpa [show o = 0 from h, h0, Prod.mk_zero_zero] using heq)
      exact ha.1.ne' this.2
    · rw [show o = 1 from h] at e2
      linarith [hyB.2, hct.1]
    · rw [show B u p a = c p + (0, -a, 0) from hend u a haδ p h] at heq e2
      have h1 : t = p := hline t ht p h (by simpa using congrArg Prod.fst heq.symm)
        (by simpa using congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) heq.symm)
      rw [h1] at e2
      simp only [Prod.snd_add, Prod.fst_add] at e2
      linarith [ha.1, ho.1]
  · have e2 := congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) heq
    simp only [Prod.snd_add, Prod.fst_add] at e2
    have hem : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
    have hce := abs_lt.1 (hy e hem)
    rcases closeOffset_or_closeParam s with h | h | h
    · rw [show o = 0 from h] at heq e2
      simp only [mul_zero, Prod.mk_zero_zero, add_zero] at heq
      rcases le_or_gt l ε₁ with hl1 | hl1
      · have := hband u hu (p, e) ⟨hp, hem⟩ a (-l) (by rwa [abs_of_pos ha.1])
          (by rwa [abs_neg, abs_of_nonneg hl]) (by
            rw [hend u (-l) (by rw [abs_neg, abs_of_nonneg hl]; exact hl1.trans hε₁δ) e he, neg_neg]
            exact heq)
        linarith [this.2, ha.1]
      · rcases le_or_gt l 3 with hl3 | hl3
        · exact hfar l ⟨hl1.le, hl3⟩ e (by simpa using he) heq
        · linarith [hyB.2, hce.1]
    · rw [show o = 1 from h] at e2
      linarith [hyB.2, hce.1]
    · rw [show B u p a = c p + (0, -a, 0) from hend u a haδ p h] at heq e2
      have h1 : p = e := hline p hp e he (by simpa using congrArg Prod.fst heq)
        (by simpa using congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) heq)
      rw [h1] at e2
      simp only [Prod.snd_add, Prod.fst_add] at e2
      linarith [ha.1, ho.1]

end GaussLinking
