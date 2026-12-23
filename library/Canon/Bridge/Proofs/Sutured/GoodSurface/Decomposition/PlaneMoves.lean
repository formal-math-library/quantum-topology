/-
Motions of the plane along vertical lines, and uniqueness of the germ of a band along a segment.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# Motions of the plane

Vertical lines are moved piecewise linearly, carrying one graph pair to another.  An injective map
of a neighbourhood of a horizontal segment that fixes the line and keeps its sides agrees near the
segment with a homeomorphism of the plane supported nearby: it is the commutator of itself with a
small vertical push.

## Main results

* `Sutured.GoodSurface.exists_lineMove`: the motion of vertical lines.
* `Sutured.GoodSurface.exists_homeomorph_eqOn_strip`: the uniqueness of the germ.
-/

open Set Function Topology

noncomputable section

namespace Sutured.GoodSurface

/-- The part of `s` in the interval from `lo` to `hi`, measured from `lo`. -/
def clampedPart (lo hi s : ℝ) : ℝ :=
  max lo (min hi s) - lo

/-- The increasing piecewise linear map that fixes `s` for `R ≤ |s|` and sends `a, b` to
`a', b'`. -/
def stretch (R a b a' b' s : ℝ) : ℝ :=
  min s (-R) + (a' + R) / (a + R) * clampedPart (-R) a s + (b' - a') / (b - a) * clampedPart a b s +
    (R - b') / (R - b) * clampedPart b R s + max (s - R) 0

section Stretch

variable {R a b a' b' s t : ℝ}

theorem clampedPart_mono {lo hi : ℝ} (h : s ≤ t) : clampedPart lo hi s ≤ clampedPart lo hi t :=
  sub_le_sub_right (max_le_max le_rfl (min_le_min le_rfl h)) _

theorem clampedPart_sum (ha : -R ≤ a) (hab : a ≤ b) (hb : b ≤ R) (s : ℝ) :
    min s (-R) + clampedPart (-R) a s + clampedPart a b s + clampedPart b R s + max (s - R) 0 = s := by
  simp only [clampedPart]
  rcases le_total s (-R) with h₁ | h₁ <;> rcases le_total s a with h₂ | h₂ <;>
    rcases le_total s b with h₃ | h₃ <;> rcases le_total s R with h₄ | h₄ <;>
      simp [min_def, max_def] <;> split_ifs <;> linarith

theorem stretch_of_le (ha : -R ≤ a) (hab : a ≤ b) (hb : b ≤ R) (h : s ≤ -R) :
    stretch R a b a' b' s = s := by
  simp [stretch, clampedPart, min_eq_left h, max_eq_left (show min a s ≤ -R from (min_le_right _ _).trans h),
    max_eq_left (show min b s ≤ a from (min_le_right _ _).trans (h.trans ha)),
    max_eq_left (show min R s ≤ b from (min_le_right _ _).trans (h.trans (ha.trans hab))),
    max_eq_right (show s - R ≤ 0 by linarith)]

theorem stretch_of_ge (ha : -R < a) (hab : a < b) (hb : b < R) (h : R ≤ s) :
    stretch R a b a' b' s = s := by
  simp only [stretch, clampedPart, min_eq_right (show -R ≤ s by linarith),
    min_eq_left (show a ≤ s by linarith), max_eq_right ha.le,
    min_eq_left (show b ≤ s by linarith), max_eq_right hab.le, min_eq_left h, max_eq_right hb.le,
    max_eq_left (sub_nonneg.2 h), sub_neg_eq_add]
  rw [div_mul_cancel₀ _ (by linarith), div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne'),
    div_mul_cancel₀ _ (sub_ne_zero.2 hb.ne')]
  ring

theorem stretch_left (ha : -R < a) (hab : a ≤ b) (hb : b ≤ R) :
    stretch R a b a' b' a = a' := by
  simp only [stretch, clampedPart, min_eq_right ha.le, min_self, max_eq_right ha.le, sub_neg_eq_add,
    min_eq_right hab, sub_self, mul_zero, add_zero, min_eq_right (hab.trans hb),
    max_self, max_eq_left hab, max_eq_right (show a - R ≤ 0 by linarith)]
  rw [div_mul_cancel₀ _ (by linarith)]
  ring

theorem stretch_right (ha : -R < a) (hab : a < b) (hb : b ≤ R) :
    stretch R a b a' b' b = b' := by
  simp only [stretch, clampedPart, min_eq_right (show -R ≤ b by linarith), min_eq_left hab.le,
    max_eq_right ha.le, sub_neg_eq_add, min_self, max_eq_right hab.le, min_eq_right hb,
    max_self, sub_self, mul_zero, add_zero, max_eq_right (sub_nonpos.2 hb)]
  rw [div_mul_cancel₀ _ (by linarith), div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]
  ring

theorem stretch_between (ha : -R < a) (hb : b ≤ R) (h₁ : a ≤ s) (h₂ : s ≤ b) :
    stretch R a b a' b' s = a' + (b' - a') / (b - a) * (s - a) := by
  simp only [stretch, clampedPart, min_eq_right (show -R ≤ s by linarith), min_eq_left h₁,
    max_eq_right ha.le, sub_neg_eq_add, min_eq_right h₂, max_eq_right h₁,
    min_eq_right (h₂.trans hb), max_eq_left h₂, sub_self, mul_zero, add_zero,
    max_eq_right (sub_nonpos.2 (h₂.trans hb))]
  rw [div_mul_cancel₀ _ (by linarith)]
  ring

theorem stretch_same (ha : -R < a) (hab : a < b) (hb : b < R) (s : ℝ) :
    stretch R a b a b s = s := by
  rw [stretch, div_self (by linarith), div_self (sub_ne_zero.2 hab.ne'),
    div_self (sub_ne_zero.2 hb.ne'), one_mul, one_mul, one_mul]
  exact clampedPart_sum ha.le hab.le hb.le s

theorem strictMono_stretch (ha : -R < a) (hab : a < b) (hb : b < R) (ha' : -R < a') (hab' : a' < b')
    (hb' : b' < R) : StrictMono (stretch R a b a' b') := by
  intro s t hst
  set k := min 1 (min ((a' + R) / (a + R)) (min ((b' - a') / (b - a)) ((R - b') / (R - b))))
  have h₁ : 0 < (a' + R) / (a + R) := div_pos (by linarith) (by linarith)
  have h₂ : 0 < (b' - a') / (b - a) := div_pos (by linarith) (by linarith)
  have h₃ : 0 < (R - b') / (R - b) := div_pos (by linarith) (by linarith)
  have hk : 0 < k := lt_min one_pos (lt_min h₁ (lt_min h₂ h₃))
  have e : ∀ {c x y : ℝ}, k ≤ c → x ≤ y → k * (y - x) ≤ c * y - c * x := fun hc hxy => by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right hc (sub_nonneg.2 hxy)
  have i₁ := e (c := (a' + R) / (a + R)) ((min_le_right _ _).trans (min_le_left _ _))
    (clampedPart_mono (lo := -R) (hi := a) hst.le)
  have i₂ := e (c := (b' - a') / (b - a))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    (clampedPart_mono (lo := a) (hi := b) hst.le)
  have i₃ := e (c := (R - b') / (R - b))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    (clampedPart_mono (lo := b) (hi := R) hst.le)
  have i₀ := e (c := 1) (min_le_left _ _) (min_le_min hst.le (le_refl (-R)))
  have i₄ := e (c := 1) (min_le_left _ _) (max_le_max (sub_le_sub_right hst.le R) (le_refl (0 : ℝ)))
  have es := clampedPart_sum ha.le hab.le hb.le s
  have et := clampedPart_sum ha.le hab.le hb.le t
  unfold stretch
  nlinarith [mul_pos hk (sub_pos.2 hst)]

end Stretch

/-- **Motion of vertical lines.**  Two pairs of graphs which agree off a set `I` are matched by a
homeomorphism of the plane that moves each vertical line monotonically and rests outside a
rectangle. -/
theorem exists_lineMove {a b a' b' : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha' : Continuous a') (hb' : Continuous b') (hab : ∀ u, a u < b u) (hab' : ∀ u, a' u < b' u)
    {I : Set ℝ} {R : ℝ} (hbd : ∀ u, -R < a u ∧ b u < R ∧ -R < a' u ∧ b' u < R)
    (hsame : ∀ u ∉ I, a' u = a u ∧ b' u = b u) :
    ∃ Φ : ℝ × ℝ ≃ₜ ℝ × ℝ, (∀ p ∉ I ×ˢ Icc (-R) R, Φ p = p) ∧ (∀ p, (Φ p).1 = p.1) ∧
      (∀ u, StrictMono fun s => (Φ (u, s)).2) ∧
      ∀ u, Φ (u, a u) = (u, a' u) ∧ Φ (u, b u) = (u, b' u) ∧ ∀ s ∈ Icc (a u) (b u),
        Φ (u, s) = (u, a' u + (b' u - a' u) / (b u - a u) * (s - a u)) := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, stretch R (a p.1) (b p.1) (a' p.1) (b' p.1) p.2)
  have hmono : ∀ u, StrictMono fun s => (f (u, s)).2 := fun u =>
    strictMono_stretch (hbd u).1 (hab u) (hbd u).2.1 (hbd u).2.2.1 (hab' u) (hbd u).2.2.2
  have hr : ∀ {c d : ℝ → ℝ}, Continuous c → Continuous d →
      Continuous fun p : ℝ × ℝ => clampedPart (c p.1) (d p.1) p.2 := fun hc hd => by
    unfold clampedPart
    fun_prop
  have hc : Continuous f := by
    refine continuous_fst.prodMk ?_
    unfold stretch
    refine ((((continuous_snd.min continuous_const).add ?_).add ?_).add ?_).add
      ((continuous_snd.sub continuous_const).max continuous_const)
    · exact (((ha'.comp continuous_fst).add continuous_const).div
        ((ha.comp continuous_fst).add continuous_const) fun p => by
          have := (hbd p.1).1; show a p.1 + R ≠ 0; linarith).mul (hr continuous_const ha)
    · exact (((hb'.comp continuous_fst).sub (ha'.comp continuous_fst)).div
        ((hb.comp continuous_fst).sub (ha.comp continuous_fst)) fun p => by
          have := hab p.1; show b p.1 - a p.1 ≠ 0; linarith).mul (hr ha hb)
    · exact ((continuous_const.sub (hb'.comp continuous_fst)).div
        (continuous_const.sub (hb.comp continuous_fst)) fun p => by
          have := (hbd p.1).2.1; show R - b p.1 ≠ 0; linarith).mul (hr hb continuous_const)
  have hout : ∀ p ∉ I ×ˢ Icc (-R) R, f p = p := by
    rintro ⟨u, s⟩ hp
    refine Prod.ext rfl ?_
    by_cases hu : u ∈ I
    swap
    · simp only [f, (hsame u hu).1, (hsame u hu).2]
      exact stretch_same (hbd u).1 (hab u) (hbd u).2.1 s
    · have hs : ¬ (-R ≤ s ∧ s ≤ R) := fun h => hp ⟨hu, h⟩
      rcases le_or_gt s (-R) with h | h
      · exact stretch_of_le (hbd u).1.le (hab u).le (hbd u).2.1.le h
      · exact stretch_of_ge (hbd u).1 (hab u) (hbd u).2.1
          (not_le.1 fun h' => hs ⟨h.le, h'⟩).le
  have hinj : Injective f := by
    rintro ⟨u, s⟩ ⟨v, t⟩ h
    obtain rfl : u = v := congrArg Prod.fst h
    exact Prod.ext rfl ((hmono u).injective (congrArg Prod.snd h))
  have hsurj : Surjective f := by
    rintro ⟨u, s⟩
    obtain ⟨M, hM⟩ : ∃ M, R ≤ M ∧ |s| ≤ M :=
      ⟨max R |s|, le_max_left _ _, le_max_right _ _⟩
    have hR : -R < R := by linarith [hbd u, hab u]
    have e₁ : (f (u, -M)).2 = -M :=
      stretch_of_le (hbd u).1.le (hab u).le (hbd u).2.1.le (by linarith)
    have e₂ : (f (u, M)).2 = M := stretch_of_ge (hbd u).1 (hab u) (hbd u).2.1 hM.1
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show -M ≤ M by linarith)
      ((continuous_snd.comp hc).comp (continuous_const.prodMk continuous_id)).continuousOn
      (show s ∈ Icc (f (u, -M)).2 (f (u, M)).2 by
        rw [e₁, e₂]; exact abs_le.1 hM.2)
    exact ⟨(u, t), Prod.ext rfl ht⟩
  have hopen : IsOpenMap f :=
    (Brouwer.isOpenEmbedding_of_injective_of_finrank_eq rfl hc hinj).isOpenMap
  refine ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hc hopen, hout,
    fun _ => rfl, hmono, fun u => ⟨?_, ?_, fun s hs => ?_⟩⟩
  · exact Prod.ext rfl (stretch_left (hbd u).1 (hab u).le (hbd u).2.1.le)
  · exact Prod.ext rfl (stretch_right (hbd u).1 (hab u) (hbd u).2.1.le)
  · exact Prod.ext rfl (stretch_between (hbd u).1 (hbd u).2.1.le hs.1 hs.2)

/-- A map of the plane given near a segment of the axis, fixing the axis and keeping its upper
side, agrees just above the segment with a homeomorphism supported nearby that fixes the lower
half plane. -/
theorem exists_homeomorph_eqOn_upper {U : Set (ℝ × ℝ)} (hU : IsOpen U) {g : ℝ × ℝ → ℝ × ℝ}
    (hgc : ContinuousOn g U) (hgi : InjOn g U) (hfix : ∀ u, (u, (0 : ℝ)) ∈ U → g (u, 0) = (u, 0))
    (hside : ∀ p ∈ U, 0 < p.2 → 0 < (g p).2) {lo hi : ℝ} (hlh : lo ≤ hi)
    (hseg : Icc lo hi ×ˢ {(0 : ℝ)} ⊆ U) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hsegV : Icc lo hi ×ˢ {(0 : ℝ)} ⊆ V) :
    ∃ (K : ℝ × ℝ ≃ₜ ℝ × ℝ) (C : Set (ℝ × ℝ)), IsCompact C ∧ C ⊆ V ∧ (∀ p ∉ C, K p = p) ∧
      (∀ p : ℝ × ℝ, p.2 ≤ 0 → K p = p) ∧
      ∃ δ > 0, ∀ p ∈ Icc lo hi ×ˢ Icc (0 : ℝ) δ, p ∈ U ∧ K p = g p := by
  classical
  -- make the map the identity below the axis
  let g₁ : ℝ × ℝ → ℝ × ℝ := fun p => if 0 ≤ p.2 then g p else p
  have hg₁c : ContinuousOn g₁ U := by
    refine ContinuousOn.if (fun p hp => ?_) (hgc.mono inter_subset_left)
      continuousOn_id
    have h0 : p.2 = 0 := (frontier_le_subset_eq continuous_const continuous_snd hp.2).symm
    rw [show p = (p.1, 0) from Prod.ext rfl h0]
    exact hfix _ (by rw [← h0]; exact hp.1)
  have hside' : ∀ p ∈ U, 0 ≤ p.2 → 0 ≤ (g p).2 := fun p hp h => by
    rcases h.eq_or_lt with h | h
    · rw [show p = (p.1, 0) from Prod.ext rfl h.symm, hfix _ (by rw [h]; exact hp)]
    · exact (hside p hp h).le
  have hg₁i : InjOn g₁ U := by
    intro p hp q hq h
    rcases le_or_gt 0 p.2 with hp0 | hp0 <;> rcases le_or_gt 0 q.2 with hq0 | hq0 <;>
      simp only [g₁, if_pos, if_neg, hp0, hq0, not_le.2, not_false_eq_true] at h
    · exact hgi hp hq h
    · linarith [hside' p hp hp0, congrArg Prod.snd h]
    · linarith [hside' q hq hq0, congrArg Prod.snd h]
    · exact h
  have hg₁e : IsOpenEmbedding (U.domRestrict g₁) := by
    refine .of_continuous_injective_isOpenMap hg₁c.domRestrict hg₁i.injective fun A hA => ?_
    rw [domRestrict_eq, image_comp]
    exact Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hU.isOpenMap_subtype_val A hA)
      (hg₁c.mono (Subtype.coe_image_subset _ _)) (hg₁i.mono (Subtype.coe_image_subset _ _))
  -- a small box about the segment inside `U` and `V`, mapped into `V`
  have hnhds : {p | p ∈ U ∧ p ∈ V ∧ g₁ p ∈ V} ∈ 𝓝ˢ (Icc lo hi ×ˢ {(0 : ℝ)}) := by
    refine mem_nhdsSet_iff_forall.2 fun p hp => ?_
    have h1 : g₁ p = p := by
      obtain ⟨u, s⟩ := p
      obtain rfl : s = 0 := hp.2
      simp only [g₁, le_refl, if_true]
      exact hfix u (hseg hp)
    filter_upwards [hU.mem_nhds (hseg hp), hV.mem_nhds (hsegV hp),
      (hg₁c.continuousAt (hU.mem_nhds (hseg hp))).preimage_mem_nhds
        (hV.mem_nhds (h1.symm ▸ hsegV hp))] with q h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨η, hη, hbox⟩ : ∃ η > 0, Icc (lo - η) (hi + η) ×ˢ Icc (-η) η ⊆
      {p | p ∈ U ∧ p ∈ V ∧ g₁ p ∈ V} := by
    obtain ⟨O, hO, hsO, hOsub⟩ := mem_nhdsSet_iff_exists.1 hnhds
    obtain ⟨η, hη, hsub⟩ :=
      (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open hO hsO
    refine ⟨η, hη, fun p hp => hOsub (hsub (Metric.mem_cthickening_of_dist_le p
      (max lo (min hi p.1), 0) η _ ⟨⟨le_max_left _ _, max_le hlh (min_le_left _ _)⟩, rfl⟩ ?_))⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    refine max_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 hp.2) <;>
      rcases le_total p.1 hi with h | h <;> rcases le_total lo p.1 with h' | h' <;>
        simp [min_def, max_def] <;> split_ifs <;> linarith [hp.1.1, hp.1.2]
  -- the push
  let δ := η / 4
  let χ : ℝ → ℝ := fun u => max 0 (min 1 (min ((u - lo + η) / η) ((hi + η - u) / η)))
  have hχ : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ1 : ∀ u ∈ Icc lo hi, χ u = 1 := fun u hu => by
    simp only [χ]
    rw [min_eq_left (le_min ((one_le_div hη).2 (by linarith [hu.1]))
      ((one_le_div hη).2 (by linarith [hu.2]))), max_eq_right zero_le_one]
  have hχ0 : ∀ u, u ∉ Icc (lo - η) (hi + η) → χ u = 0 := fun u hu => by
    simp only [χ]
    refine max_eq_left ((min_le_right _ _).trans ?_)
    by_cases h : lo - η ≤ u
    · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
        (by linarith [not_le.1 fun h' => hu ⟨h, h'⟩]) hη.le)
    · exact (min_le_left _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h]) hη.le)
  have hδ : 0 < δ := by positivity
  have hδ' : ∀ u, 0 ≤ δ * χ u ∧ δ * χ u ≤ δ := fun u =>
    ⟨mul_nonneg hδ.le (hχ u).1, mul_le_of_le_one_right hδ.le (hχ u).2⟩
  have h4 : 4 * δ = η := by ring
  obtain ⟨p, hp_box, hp1, hpmono, hpab⟩ := exists_lineMove (a := fun _ => -δ) (b := fun _ => 0)
    (a' := fun u => -δ + δ * χ u) (b' := fun u => δ * χ u) continuous_const continuous_const
    (by fun_prop) (by fun_prop) (fun _ => by linarith) (fun _ => by linarith)
    (I := Icc (lo - η) (hi + η)) (R := η)
    (fun u => ⟨by linarith, by linarith, by linarith [(hδ' u).1], by linarith [(hδ' u).2]⟩)
    (fun u hu => by simp [hχ0 u hu])
  -- points pushed below the axis come from below
  have hlow : ∀ x : ℝ × ℝ, x.2 ≤ 0 → (p.symm x).2 ≤ 0 := by
    intro x hx
    by_contra h
    have h1 := (hpmono (p.symm x).1) (not_le.1 h)
    simp only [(hpab _).2, Prod.mk.eta, p.apply_symm_apply] at h1
    linarith [(hδ' (p.symm x).1).1]
  -- the push inside `U`
  have hpU : ∀ x, x ∈ U ↔ p x ∈ U := by
    intro x
    by_cases hx : x ∈ Icc (lo - η) (hi + η) ×ˢ Icc (-η) η
    · refine iff_of_true (hbox hx).1 ?_
      by_cases hx' : p x ∈ Icc (lo - η) (hi + η) ×ˢ Icc (-η) η
      · exact (hbox hx').1
      · rw [p.injective (hp_box _ hx')]
        exact (hbox hx).1
    · rw [hp_box x hx]
  let r : U ≃ₜ U := p.subtype hpU
  let Cb : Set U := Subtype.val ⁻¹' (Icc (lo - η) (hi + η) ×ˢ Icc (-η) η)
  have hCb : IsCompact Cb :=
    IsInducing.subtypeVal.isCompact_preimage' (isCompact_Icc.prod isCompact_Icc)
      (by rw [Subtype.range_coe]; exact fun x hx => (hbox hx).1)
  obtain ⟨q, hq, hq_out⟩ := Canon.exists_homeomorph_extend hg₁e r hCb
    fun x hx => Subtype.ext (hp_box x.1 hx)
  have hq' : ∀ x ∈ U, q (g₁ x) = g₁ (p x) := fun x hx => hq ⟨x, hx⟩
  have hg₁low : ∀ x : ℝ × ℝ, x ∈ U → x.2 ≤ 0 → g₁ x = x := by
    intro x hx h
    rcases h.eq_or_lt with h | h
    · simp only [g₁, h, le_refl, if_true]
      rw [show x = (x.1, 0) from Prod.ext rfl h]
      exact hfix _ (by rw [← h]; exact hx)
    · simp [g₁, h.not_ge]
  refine ⟨p.symm.trans q,
    Icc (lo - η) (hi + η) ×ˢ Icc (-η) η ∪ g₁ '' (Icc (lo - η) (hi + η) ×ˢ Icc (-η) η),
    (isCompact_Icc.prod isCompact_Icc).union ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (hg₁c.mono fun x hx => (hbox hx).1)),
    union_subset (fun x hx => (hbox hx).2.1) (image_subset_iff.2 fun x hx => (hbox hx).2.2),
    fun x hx => ?_, fun x hx => ?_, δ, hδ, fun x hx => ?_⟩
  · have h1 : p.symm x = x := p.injective <| by
      rw [p.apply_symm_apply, hp_box x fun h => hx (Or.inl h)]
    show q (p.symm x) = x
    rw [h1, hq_out x]
    rintro ⟨y, hy, rfl⟩
    exact hx (Or.inr ⟨y.1, hy, rfl⟩)
  · show q (p.symm x) = x
    set y := p.symm x with hy
    have hy0 : y.2 ≤ 0 := hlow x hx
    have hpy : p y = x := p.apply_symm_apply x
    by_cases hyU : y ∈ U
    · have h := hq' y hyU
      rw [hg₁low y hyU hy0, hpy, hg₁low x (hpy ▸ (hpU y).1 hyU) hx] at h
      exact h
    · rw [← hpy, hp_box y fun h => hyU (hbox h).1]
      refine hq_out y ?_
      rintro ⟨z, hz, hzy⟩
      by_cases hz0 : z.1.2 ≤ 0
      · exact hyU ((show z.1 = y from (hg₁low z.1 z.2 hz0).symm.trans hzy) ▸ z.2)
      · have : 0 < (g₁ z.1).2 := by
          simp only [g₁, if_pos (not_le.1 hz0).le]
          exact hside z.1 z.2 (not_le.1 hz0)
        rw [show g₁ z.1 = y from hzy] at this
        linarith
  · obtain ⟨u, s⟩ := x
    obtain ⟨hu, hs⟩ := hx
    have hsη : s ≤ η := le_trans hs.2 (by linarith)
    have hxb : ((u, s) : ℝ × ℝ) ∈ Icc (lo - η) (hi + η) ×ˢ Icc (-η) η :=
      ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, by linarith [hs.1], hsη⟩
    refine ⟨(hbox hxb).1, ?_⟩
    -- on `[-δ, 0]` the push is the translation by `δ`
    have e2 := (hpab u).2
    simp only [hχ1 u hu, mul_one] at e2
    set y := p.symm (u, s) with hy
    have hpy : p y = (u, s) := p.apply_symm_apply _
    have hy1 : y.1 = u := by rw [← hp1 y, hpy]
    have hy0 : y.2 ≤ 0 := by
      by_contra h
      have h' := hpmono u (not_le.1 h)
      simp only [e2] at h'
      rw [← hy1, Prod.mk.eta, hpy] at h'
      linarith [hs.2]
    have hyU : y ∈ U := (hpU y).2 (hpy.symm ▸ (hbox hxb).1)
    show q y = g (u, s)
    have h := hq' y hyU
    rw [hg₁low y hyU hy0, hpy] at h
    rw [h]
    simp only [g₁]
    rw [if_pos hs.1]

/-- **Uniqueness of the germ of a band.**  A map of the plane given near a segment of the axis,
fixing the axis and keeping its two sides, agrees near the segment with a homeomorphism supported
nearby that fixes the axis. -/
theorem exists_homeomorph_eqOn_strip {U : Set (ℝ × ℝ)} (hU : IsOpen U) {g : ℝ × ℝ → ℝ × ℝ}
    (hgc : ContinuousOn g U) (hgi : InjOn g U) (hfix : ∀ u, (u, (0 : ℝ)) ∈ U → g (u, 0) = (u, 0))
    (hup : ∀ p ∈ U, 0 < p.2 → 0 < (g p).2) (hdown : ∀ p ∈ U, p.2 < 0 → (g p).2 < 0)
    {lo hi : ℝ} (hlh : lo ≤ hi) (hseg : Icc lo hi ×ˢ {(0 : ℝ)} ⊆ U) {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hsegV : Icc lo hi ×ˢ {(0 : ℝ)} ⊆ V) :
    ∃ (K : ℝ × ℝ ≃ₜ ℝ × ℝ) (C : Set (ℝ × ℝ)), IsCompact C ∧ C ⊆ V ∧ (∀ p ∉ C, K p = p) ∧
      (∀ u : ℝ, K (u, 0) = (u, 0)) ∧
      ∃ δ > 0, ∀ p ∈ Icc lo hi ×ˢ Icc (-δ) δ, p ∈ U ∧ K p = g p := by
  let σ : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)
  have hσ : ∀ p : ℝ × ℝ, σ p = (p.1, -p.2) := fun _ => rfl
  have hσσ : ∀ p, σ (σ p) = p := fun p => by simp [hσ]
  obtain ⟨K₁, C₁, hC₁, hC₁V, hK₁out, hK₁low, δ₁, hδ₁, hK₁⟩ :=
    exists_homeomorph_eqOn_upper hU hgc hgi hfix hup hlh hseg hV hsegV
  have hsegσ : ∀ {T : Set (ℝ × ℝ)}, Icc lo hi ×ˢ {(0 : ℝ)} ⊆ T →
      Icc lo hi ×ˢ {(0 : ℝ)} ⊆ σ ⁻¹' T := by
    rintro T hT ⟨u, s⟩ ⟨hu, rfl : s = 0⟩
    show σ (u, 0) ∈ T
    rw [hσ, neg_zero]
    exact hT ⟨hu, rfl⟩
  obtain ⟨K₂, C₂, hC₂, hC₂V, hK₂out, hK₂low, δ₂, hδ₂, hK₂⟩ :=
    exists_homeomorph_eqOn_upper (U := σ ⁻¹' U) (hU.preimage σ.continuous)
      (g := fun p => σ (g (σ p)))
      (σ.continuous.comp_continuousOn (hgc.comp σ.continuous.continuousOn (mapsTo_preimage σ U)))
      (fun p hp q hq h => σ.injective (hgi hp hq (σ.injective h)))
      (fun u hu => by
        have hu' : (u, (0 : ℝ)) ∈ U := by simpa [hσ] using hu
        simp [hσ, hfix u hu'])
      (fun p hp hp0 => by
        have h := hdown (σ p) hp (by simp [hσ, hp0])
        show 0 < -(g (σ p)).2
        linarith)
      hlh (hsegσ hseg) (hV.preimage σ.continuous) (hsegσ hsegV)
  refine ⟨K₁.trans (σ.trans (K₂.trans σ)), C₁ ∪ σ '' C₂, hC₁.union (hC₂.image σ.continuous),
    union_subset hC₁V (image_subset_iff.2 hC₂V), fun p hp => ?_, fun u => ?_,
    min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  · show σ (K₂ (σ (K₁ p))) = p
    rw [hK₁out p fun h => hp (Or.inl h),
      hK₂out (σ p) fun h => hp (Or.inr ⟨σ p, h, hσσ p⟩), hσσ]
  · show σ (K₂ (σ (K₁ (u, 0)))) = (u, 0)
    rw [hK₁low (u, 0) le_rfl, hK₂low (σ (u, 0)) (by simp [hσ]), hσσ]
  · rintro ⟨u, s⟩ ⟨hu, hs⟩
    show _ ∧ σ (K₂ (σ (K₁ (u, s)))) = g (u, s)
    rcases le_total 0 s with h | h
    · obtain ⟨hmem, he⟩ := hK₁ (u, s) ⟨hu, h, hs.2.trans (min_le_left _ _)⟩
      have h2 : 0 ≤ (g (u, s)).2 := by
        rcases h.eq_or_lt with h | h
        · subst h; rw [hfix u hmem]
        · exact (hup _ hmem h).le
      refine ⟨hmem, ?_⟩
      rw [he, hK₂low _ (show (σ (g (u, s))).2 ≤ 0 by simp [hσ, h2]), hσσ]
    · obtain ⟨hmem, he⟩ := hK₂ (σ (u, s)) ⟨hu, by simpa [hσ] using h,
        show -s ≤ δ₂ by linarith [hs.1, min_le_right δ₁ δ₂]⟩
      rw [mem_preimage, hσσ] at hmem
      refine ⟨hmem, ?_⟩
      rw [hK₁low (u, s) h, he, hσσ, hσσ]

end Sutured.GoodSurface
