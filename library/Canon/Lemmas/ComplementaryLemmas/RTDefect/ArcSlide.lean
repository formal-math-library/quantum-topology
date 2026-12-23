/-
Sliding points along an arc in a surface.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.SurfaceSmoothing
import Canon.Lemmas.Jordan.ArcFamilyTransport

/-!
# Sliding along an arc

Inner points of an arc in a surface that are near one another are carried to each other by a motion
of the surface that carries the arc to itself and is the identity away from the two points.

## Main results

* `ComplementaryLemmas.RTDefect.exists_slide`: the motion.
-/

open Set Metric Filter Topology
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.RTDefect

/-- The tent over an interval with the top at `x₀`. -/
def tent (c x₀ d x : ℝ) : ℝ :=
  max 0 (min ((x - c) / (x₀ - c)) ((d - x) / (d - x₀)))

variable {c x₀ d : ℝ}

theorem continuous_tent : Continuous (tent c x₀ d) := by
  unfold tent
  fun_prop

theorem tent_mem_Icc (hx : x₀ ∈ Ioo c d) (x : ℝ) : tent c x₀ d x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  rcases le_total x x₀ with h | h
  · exact (min_le_left _ _).trans ((div_le_one (by linarith [hx.1])).2 (by linarith))
  · exact (min_le_right _ _).trans ((div_le_one (by linarith [hx.2])).2 (by linarith))

theorem tent_self (hx : x₀ ∈ Ioo c d) : tent c x₀ d x₀ = 1 := by
  rw [tent, div_self (by linarith [hx.1]), div_self (by linarith [hx.2])]
  norm_num

theorem tent_of_notMem (hx : x₀ ∈ Ioo c d) {x : ℝ} (h : x ∉ Icc c d) : tent c x₀ d x = 0 := by
  refine max_eq_left ?_
  rcases not_and_or.1 h with h | h
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h])
      (by linarith [hx.1]))
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h])
      (by linarith [hx.2]))

/-- The top of the tent can be moved anywhere over the interval. -/
theorem strictMono_add_tent (hx : x₀ ∈ Ioo c d) {y₀ : ℝ} (hy : y₀ ∈ Ioo c d) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : StrictMono fun x => x + r * tent c x₀ d x * (y₀ - x₀) := by
  intro x y hxy
  have h₁ : 0 < x₀ - c := by linarith [hx.1]
  have h₂ : 0 < d - x₀ := by linarith [hx.2]
  set a := (y - x) / (x₀ - c) with ha
  set b := (y - x) / (d - x₀) with hb
  have ha0 : 0 < a := div_pos (by linarith) h₁
  have hb0 : 0 < b := div_pos (by linarith) h₂
  have hup : tent c x₀ d y ≤ tent c x₀ d x + a := by
    unfold tent
    refine max_le (by positivity) ?_
    have e : (y - c) / (x₀ - c) = (x - c) / (x₀ - c) + a := by rw [ha]; ring
    have e' : (d - y) / (d - x₀) ≤ (d - x) / (d - x₀) + a :=
      (div_le_div_of_nonneg_right (by linarith) h₂.le).trans (le_add_of_nonneg_right ha0.le)
    rw [e]
    calc min ((x - c) / (x₀ - c) + a) ((d - y) / (d - x₀))
        ≤ min ((x - c) / (x₀ - c) + a) ((d - x) / (d - x₀) + a) := min_le_min_left _ e'
      _ = min ((x - c) / (x₀ - c)) ((d - x) / (d - x₀)) + a := min_add_add_right _ _ _
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have hdown : tent c x₀ d x ≤ tent c x₀ d y + b := by
    unfold tent
    refine max_le (by positivity) ?_
    have e : (d - x) / (d - x₀) = (d - y) / (d - x₀) + b := by rw [hb]; ring
    have e' : (x - c) / (x₀ - c) ≤ (y - c) / (x₀ - c) + b :=
      (div_le_div_of_nonneg_right (by linarith) h₁.le).trans (le_add_of_nonneg_right hb0.le)
    rw [e]
    calc min ((x - c) / (x₀ - c)) ((d - y) / (d - x₀) + b)
        ≤ min ((y - c) / (x₀ - c) + b) ((d - y) / (d - x₀) + b) := min_le_min_right _ e'
      _ = min ((y - c) / (x₀ - c)) ((d - y) / (d - x₀)) + b := min_add_add_right _ _ _
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have hA : a * (x₀ - c) = y - x := div_mul_cancel₀ _ h₁.ne'
  have hB : b * (d - x₀) = y - x := div_mul_cancel₀ _ h₂.ne'
  show x + r * tent c x₀ d x * (y₀ - x₀) < y + r * tent c x₀ d y * (y₀ - x₀)
  have hya := hy.1
  have hyb := hy.2
  have key {q : ℝ} (hq : q < y - x) : r * q < y - x := by
    rcases le_total q 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos hr.1 h).trans_lt (by linarith)
    · exact (mul_le_of_le_one_left h hr.2).trans_lt hq
  rcases le_total x₀ y₀ with h | h
  · have h3 : (tent c x₀ d x - tent c x₀ d y) * (y₀ - x₀) < y - x := by
      calc _ ≤ b * (y₀ - x₀) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ < b * (d - x₀) := mul_lt_mul_of_pos_left (by linarith) hb0
        _ = _ := hB
    linarith [key h3]
  · have h3 : (tent c x₀ d y - tent c x₀ d x) * (x₀ - y₀) < y - x := by
      calc _ ≤ a * (x₀ - y₀) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ < a * (x₀ - c) := mul_lt_mul_of_pos_left (by linarith) ha0
        _ = _ := hA
    linarith [key h3]

/-- A point of the real axis moves along it to another one.  Nothing moves off a thin rectangle
around an interval that holds the two, and the axis keeps its order. -/
theorem exists_slide_real {ε y₀ : ℝ} (hx : x₀ ∈ Ioo c d) (hy : y₀ ∈ Ioo c d) (hε : 0 < ε) :
    ∃ T : I → ℂ → ℂ, Continuous (fun p : I × ℂ => T p.1 p.2) ∧ (∀ s, Function.Bijective (T s)) ∧
      (∀ z, T 0 z = z) ∧ T 1 x₀ = y₀ ∧ (∀ s, ∀ z ∉ Icc c d ×ℂ Icc (-ε) ε, T s z = z) ∧
      ∀ s, ∃ g : ℝ ≃o ℝ, ∀ x : ℝ, T s x = g x := by
  set β : ℝ → ℝ := fun y => max 0 (1 - |y| / ε)
  have hβ (y) : β y ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _
    (by positivity))⟩
  have hβ0 : β 0 = 1 := by simp [β]
  have hβ' {y} (h : y ∉ Icc (-ε) ε) : β y = 0 := max_eq_left (by
    rw [sub_nonpos, one_le_div hε]
    by_contra h'
    exact h (abs_le.1 (not_le.1 h').le))
  let F (s : I) (x y : ℝ) : ℝ := x + s * β y * tent c x₀ d x * (y₀ - x₀)
  have hF (s : I) (y : ℝ) : StrictMono fun x => F s x y :=
    strictMono_add_tent hx hy ⟨mul_nonneg s.2.1 (hβ y).1, mul_le_one₀ s.2.2 (hβ y).1 (hβ y).2⟩
  have hFc : Continuous fun p : I × ℝ × ℝ => F p.1 p.2.1 p.2.2 := by
    have := (continuous_tent (c := c) (x₀ := x₀) (d := d)).comp
      (continuous_snd.fst : Continuous fun p : I × ℝ × ℝ => p.2.1)
    simp only [F, β]
    fun_prop
  have hout (s : I) {x y : ℝ} (h : x ∉ Icc c d ∨ y ∉ Icc (-ε) ε) : F s x y = x := by
    rcases h with h | h
    · simp [F, tent_of_notMem hx h]
    · simp [F, hβ' h]
  have hT (s : I) : Function.Bijective fun z : ℂ => (⟨F s z.re z.im, z.im⟩ : ℂ) := by
    refine Jordan.bijective_shear (R := |c| + |d| + 1) (hFc.comp (continuous_const.prodMk
      continuous_id)) (hF s) fun x y h => hout s (.inl fun h' => ?_)
    have h1 := neg_abs_le c
    have h2 := le_abs_self d
    have h3 := abs_nonneg c
    have h4 := abs_nonneg d
    rcases le_abs.1 h with h | h <;> linarith [h'.1, h'.2]
  refine ⟨fun s z => ⟨F s z.re z.im, z.im⟩, ?_, hT, fun z => Complex.ext (by simp [F]) rfl, ?_,
    fun s z hz => Complex.ext (hout s ?_) rfl,
    fun s => ⟨(hF s 0).orderIsoOfSurjective _ fun y => ?_, fun x => Complex.ext rfl rfl⟩⟩
  · exact Complex.equivRealProdCLM.symm.continuous.comp ((hFc.comp (continuous_fst.prodMk
      ((Complex.continuous_re.comp continuous_snd).prodMk
        (Complex.continuous_im.comp continuous_snd)))).prodMk
        (Complex.continuous_im.comp continuous_snd))
  · exact Complex.ext (by simp [F, hβ0, tent_self hx]) rfl
  · rw [Complex.mem_reProdIm] at hz
    exact not_and_or.1 hz
  · obtain ⟨z, hz⟩ := (hT s).2 y
    have hi : z.im = 0 := congrArg Complex.im hz
    exact ⟨z.re, by simpa [hi] using congrArg Complex.re hz⟩

/-- A map of the line that increases on an interval and is the identity off it increases. -/
theorem strictMono_of_eq_self {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hin : StrictMonoOn h (Icc a b))
    (hout : ∀ s ∉ Ioo a b, h s = s) : StrictMono h := by
  have h₁ : StrictMonoOn h (Iic a) := fun x hx y hy hxy => by
    rwa [hout x fun h => (not_lt.2 hx) h.1, hout y fun h => (not_lt.2 hy) h.1]
  have h₂ : StrictMonoOn h (Ici b) := fun x hx y hy hxy => by
    rwa [hout x fun h => (not_lt.2 hx) h.2, hout y fun h => (not_lt.2 hy) h.2]
  have h₃ : StrictMonoOn h (Iic b) := by
    rw [← Iic_union_Icc_eq_Iic hab]
    exact h₁.union hin isGreatest_Iic (isLeast_Icc hab)
  exact h₃.Iic_union_Ici h₂

variable {X : Type*} [TopologicalSpace X] [T2Space X] {j : ℂ → X} (hj : IsOpenEmbedding j)
  {U : Set X} {α : ℝ → X} {s₀ : ℝ}

include hj in
/-- **Sliding along an arc.**  Inner points of an arc in a surface that are near one another move to
each other along the arc.  Nothing far away moves. -/
theorem exists_slide (hα : ContinuousOn α (Icc (-1) 1)) (hinj : InjOn α (Icc (-1) 1))
    (hs₀ : s₀ ∈ Ioo (-1 : ℝ) 1) (h0 : α s₀ ∈ range j) (hU : IsOpen U) (h0U : α s₀ ∈ U) :
    ∃ δ > 0, ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ s' ∈ Ioo (s₀ - δ) (s₀ + δ),
      ∃ (H : I → X ≃ₜ X) (K : Set X), Continuous (fun p : I × X => H p.1 p.2) ∧ (∀ x, H 0 x = x) ∧
        H 1 (α s) = α s' ∧ IsClosed K ∧ K ⊆ U ∧ (∀ t, ∀ x ∉ K, H t x = x) ∧
        ∀ t, ∃ h : ℝ ≃o ℝ, (∀ s ∉ Ioo (-1 : ℝ) 1, h s = s) ∧
          ∀ s ∈ Ioo (-1 : ℝ) 1, H t (α s) = α (h s) := by
  -- an interval of the arc in a disc
  obtain ⟨r, hr0, hrK⟩ : ∃ r > 0, ∀ s ∈ Icc (s₀ - r) (s₀ + r),
      s ∈ Ioo (-1 : ℝ) 1 ∧ α s ∈ U ∩ range j := by
    have h : ∀ᶠ s in 𝓝 s₀, s ∈ Ioo (-1 : ℝ) 1 ∧ α s ∈ U ∩ range j :=
      Filter.Eventually.and (Ioo_mem_nhds hs₀.1 hs₀.2)
        ((hα.continuousAt (Icc_mem_nhds hs₀.1 hs₀.2)).eventually_mem
          ((hU.inter hj.isOpen_range).mem_nhds ⟨h0U, h0⟩))
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨r / 2, by positivity, fun s hs => h ?_⟩
    rw [Real.dist_eq]
    exact (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans_lt (half_lt_self hr)
  obtain ⟨l, hl⟩ : ∃ l, l = s₀ - r := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = s₀ + r := ⟨_, rfl⟩
  rw [← hl, ← hm] at hrK
  have hlm : l < m := by linarith
  have hl1 := (hrK l (left_mem_Icc.2 hlm.le)).1
  have hm1 := (hrK m (right_mem_Icc.2 hlm.le)).1
  have hrI : Icc l m ⊆ Icc (-1) 1 := Icc_subset_Icc hl1.1.le hm1.2.le
  -- the interval in the plane, made straight
  set P := hj.toOpenPartialHomeomorph j with hP
  set γ : ℝ → ℂ := fun s => P.symm (α s) with hγ
  have hjγ : ∀ s ∈ Icc l m, j (γ s) = α s := fun s hs =>
    P.right_inv (by simpa [hP] using (hrK s hs).2.2)
  have hγc : ContinuousOn γ (Icc l m) := P.continuousOn_symm.comp (hα.mono hrI) fun s hs => by
    simpa [hP] using (hrK s hs).2.2
  have hγi : InjOn γ (Icc l m) := fun s hs t ht hst => hinj (hrI hs) (hrI ht) (by
    rw [← hjγ s hs, ← hjγ t ht, hst])
  obtain ⟨Φ, -, u, v, -, huv, -, hu, hv, hΦ⟩ := Jordan.exists_homeomorph_straighten_arcs
    (k := 1) (fun _ => γ '' Icc l m) (fun _ => γ l) (fun _ => γ m)
    (fun _ => Jordan.IsArc.of_Icc hlm hγc hγi) fun i j h => (h (Subsingleton.elim i j)).elim
  replace huv := huv 0
  replace hu := hu 0
  replace hv := hv 0
  replace hΦ := hΦ 0
  set b : ℝ → ℝ := fun s => (Φ (γ s)).re with hb
  have hbΦ : ∀ s ∈ Icc l m, Φ (γ s) = b s := fun s hs => by
    obtain ⟨x, -, hx⟩ := hΦ.subset (mem_image_of_mem Φ (mem_image_of_mem γ hs))
    rw [hb]
    simp only [← hx, Complex.ofReal_re]
  have hbc : ContinuousOn b (Icc l m) :=
    Complex.continuous_re.comp_continuousOn (Φ.continuous.comp_continuousOn hγc)
  have hbu : b l = u 0 := by simp [hb, hu]
  have hbv : b m = v 0 := by simp [hb, hv]
  have hbm : StrictMonoOn b (Icc l m) :=
    hbc.strictMonoOn_of_injOn_Icc hlm.le (by rw [hbu, hbv]; exact huv.le) fun s hs t ht hst =>
      hγi hs ht (Φ.injective (by rw [hbΦ s hs, hbΦ t ht, hst]))
  -- a thin rectangle around the middle half of the interval
  obtain ⟨l', hl'⟩ : ∃ l, l = s₀ - r / 2 := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m, m = s₀ + r / 2 := ⟨_, rfl⟩
  have hll : l < l' := by linarith
  have hmm : m' < m := by linarith
  have hlm' : l' < m' := by linarith
  have hmem {s : ℝ} (h : s ∈ Icc l' m') : s ∈ Icc l m :=
    ⟨hll.le.trans h.1, h.2.trans hmm.le⟩
  have hl'' : l' ∈ Icc l m := hmem (left_mem_Icc.2 hlm'.le)
  have hm'' : m' ∈ Icc l m := hmem (right_mem_Icc.2 hlm'.le)
  set V : Set X := U \ α '' (Icc (-1) l ∪ Icc m 1) with hV
  have hVo : IsOpen V := hU.sdiff (((isCompact_Icc.union isCompact_Icc).image_of_continuousOn
    (hα.mono (union_subset (Icc_subset_Icc_right hl1.2.le)
      (Icc_subset_Icc_left hm1.1.le)))).isClosed)
  have hcV : ((↑) : ℝ → ℂ) '' Icc (b l') (b m') ⊆ (j ∘ Φ.symm) ⁻¹' V := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hlm'.le (hbc.mono fun s hs => hmem hs) hx
    have e : (j ∘ Φ.symm) (b s) = α s := by
      rw [Function.comp_apply, ← hbΦ s (hmem hs), Φ.symm_apply_apply, hjγ s (hmem hs)]
    rw [mem_preimage, e]
    refine ⟨(hrK s (hmem hs)).2.1, ?_⟩
    rintro ⟨t, ht, hts⟩
    have hts' : t = s := hinj (by
      rcases ht with ht | ht
      · exact ⟨ht.1, ht.2.trans hl1.2.le⟩
      · exact ⟨hm1.1.le.trans ht.1, ht.2⟩) (hrI (hmem hs)) hts
    subst hts'
    rcases ht with ht | ht
    · exact (hll.trans_le hs.1).not_ge ht.2
    · exact (hs.2.trans_lt hmm).not_ge ht.1
  obtain ⟨ε, hε, hεV⟩ :=
    (isCompact_Icc.image Complex.continuous_ofReal).exists_cthickening_subset_open
      (hVo.preimage (hj.continuous.comp Φ.symm.continuous)) hcV
  have hrect : Icc (b l') (b m') ×ℂ Icc (-ε) ε ⊆ (j ∘ Φ.symm) ⁻¹' V := by
    refine Subset.trans (fun z hz => ?_) hεV
    rw [Complex.mem_reProdIm] at hz
    refine mem_cthickening_of_dist_le z z.re ε _ (mem_image_of_mem _ hz.1) ?_
    rw [Complex.dist_of_re_eq (by simp), Complex.ofReal_im, Real.dist_eq, sub_zero]
    exact abs_le.2 hz.2
  refine ⟨r / 2, half_pos hr0, fun s hs s' hs' => ?_⟩
  rw [← hl', ← hm'] at hs hs'
  have hbI {t : ℝ} (ht : t ∈ Ioo l' m') : b t ∈ Ioo (b l') (b m') :=
    ⟨hbm hl'' (hmem (Ioo_subset_Icc_self ht)) ht.1, hbm (hmem (Ioo_subset_Icc_self ht)) hm'' ht.2⟩
  obtain ⟨T, hTc, hTb, hT0, hT1, hTout, hTg⟩ := exists_slide_real (hbI hs) (hbI hs') hε
  have hK : IsCompact (Φ.symm '' (Icc (b l') (b m') ×ℂ Icc (-ε) ε)) :=
    (isCompact_Icc.reProdIm isCompact_Icc).image Φ.symm.continuous
  obtain ⟨H, hHc, hHj, hHout⟩ := BorderedFloer.exists_motion_extend hj
    (T := fun t z => Φ.symm (T t (Φ z)))
    (Φ.symm.continuous.comp (hTc.comp (continuous_fst.prodMk (Φ.continuous.comp continuous_snd))))
    (fun t => Φ.symm.bijective.comp ((hTb t).comp Φ.bijective)) hK fun t z hz => by
      rw [hTout t (Φ z) fun h => hz ⟨_, h, Φ.symm_apply_apply z⟩, Φ.symm_apply_apply]
  have hKV : j '' (Φ.symm '' (Icc (b l') (b m') ×ℂ Icc (-ε) ε)) ⊆ V := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact hrect hz
  have hHα (t : I) {s : ℝ} (hs : s ∈ Icc l m) : H t (α s) = j (Φ.symm (T t (b s))) := by
    rw [← hjγ s hs, hHj, hbΦ s hs]
  refine ⟨H, _, hHc, fun x => ?_, ?_, (hK.image hj.continuous).isClosed,
    hKV.trans sdiff_subset, hHout, fun t => ?_⟩
  · by_cases hx : x ∈ range j
    · obtain ⟨z, rfl⟩ := hx
      rw [hHj, hT0, Φ.symm_apply_apply]
    · exact hHout 0 x fun ⟨z, _, hz⟩ => hx ⟨z, hz⟩
  · rw [hHα 1 (hmem (Ioo_subset_Icc_self hs)), hT1, ← hbΦ s' (hmem (Ioo_subset_Icc_self hs')),
      Φ.symm_apply_apply, hjγ s' (hmem (Ioo_subset_Icc_self hs'))]
  -- the motion of the parameter
  obtain ⟨g, hgT⟩ := hTg t
  have hgout {x : ℝ} (hx : x ∉ Icc (b l') (b m')) : g x = x := Complex.ofReal_injective (by
    rw [← hgT, hTout t x fun h => hx (by simpa using h.1)])
  have hrl : l ∈ Icc l m := left_mem_Icc.2 hlm.le
  have hrh : m ∈ Icc l m := right_mem_Icc.2 hlm.le
  have hgl : g (b l) = b l := hgout fun h => h.1.not_gt (hbm hrl hl'' hll)
  have hgh : g (b m) = b m := hgout fun h => h.2.not_gt (hbm hm'' hrh hmm)
  have hbs {y : ℝ} (hy : y ∈ Icc (b l) (b m)) : ∃ s ∈ Icc l m, b s = y :=
    intermediate_value_Icc hlm.le hbc hy
  have hbI' {s : ℝ} (hs : s ∈ Icc l m) : b s ∈ Icc (b l) (b m) :=
    ⟨hbm.monotoneOn hrl hs hs.1, hbm.monotoneOn hs hrh hs.2⟩
  have hex (s : ℝ) : ∃ s' : ℝ, (s ∈ Icc l m → s' ∈ Icc l m ∧ b s' = g (b s)) ∧
      (s ∉ Icc l m → s' = s) := by
    by_cases hs : s ∈ Icc l m
    · obtain ⟨s', hs', h⟩ := hbs (show g (b s) ∈ Icc (b l) (b m) from
        ⟨hgl ▸ g.monotone (hbI' hs).1, hgh ▸ g.monotone (hbI' hs).2⟩)
      exact ⟨s', fun _ => ⟨hs', h⟩, fun h => (h hs).elim⟩
    · exact ⟨s, fun h => (hs h).elim, fun _ => rfl⟩
  choose h hin hout using hex
  have hout' : ∀ s ∉ Ioo l m, h s = s := fun s hs => by
    by_cases hs' : s ∈ Icc l m
    · refine hbm.injOn (hin s hs').1 hs' ((hin s hs').2.trans ?_)
      rcases hs'.1.eq_or_lt with h | h
      · rw [← h, hgl]
      · rw [hs'.2.eq_of_not_lt fun h' => hs ⟨h, h'⟩, hgh]
    · exact hout s hs'
  have hmono : StrictMono h := strictMono_of_eq_self hlm.le (fun x hx y hy hxy => by
    rw [← hbm.lt_iff_lt (hin x hx).1 (hin y hy).1, (hin x hx).2, (hin y hy).2]
    exact g.strictMono (hbm hx hy hxy)) hout'
  refine ⟨hmono.orderIsoOfSurjective h fun y => ?_, fun s hs => hout' s fun h =>
    hs ⟨hl1.1.trans h.1, h.2.trans hm1.2⟩, fun s hs => ?_⟩
  · by_cases hy : y ∈ Icc l m
    · obtain ⟨s, hs, he⟩ := hbs (show g.symm (b y) ∈ Icc (b l) (b m) from
        ⟨(g.le_symm_apply).2 (hgl.trans_le (hbI' hy).1), (g.symm_apply_le).2
          ((hbI' hy).2.trans_eq hgh.symm)⟩)
      exact ⟨s, hbm.injOn (hin s hs).1 hy (by rw [(hin s hs).2, he, g.apply_symm_apply])⟩
    · exact ⟨y, hout y hy⟩
  · show H t (α s) = α (h s)
    by_cases hs' : s ∈ Icc l m
    · rw [hHα t hs', hgT, ← (hin s hs').2, ← hbΦ _ (hin s hs').1, Φ.symm_apply_apply,
        hjγ _ (hin s hs').1]
    · rw [hout s hs']
      refine hHout t _ fun h => (hKV h).2 ⟨s, ?_, rfl⟩
      rcases not_and_or.1 hs' with h | h
      · exact .inl ⟨hs.1.le, (not_le.1 h).le⟩
      · exact .inr ⟨(not_le.1 h).le, hs.2.le⟩

end ComplementaryLemmas.RTDefect
