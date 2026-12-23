/-
The flow lines between the critical points of a family of planar fields.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.SlideComplex.Signs

/-!
# Flow lines between critical points

A flow line between the two saddles runs over `0` from `p` to `q`, in the line `y = 0`, and no flow
line leaves a minimum. This gives the numbers of Z-paths between critical points of equal index.

## Main results

* `ComplementaryLemmas.ZPath.SlideComplex.isSlide`: the flow lines between critical points.
* `ComplementaryLemmas.ZPath.SlideComplex.count_eq`: the numbers of Z-paths.
-/

open Set Filter Bundle Manifold
open scoped Topology ContDiff

noncomputable section

namespace ComplementaryLemmas.ZPath.SlideComplex

open HandleSlide (Tot h η α)

/-- The filter at the left end of an interval. -/
theorem hasBasis_nhdsGT {a b : ℝ} (h : a < b) :
    (𝓝[>] a).HasBasis (· ∈ Ioo a b) fun t ↦ Ioo a b ∩ Iic t :=
  (nhdsGT_basis a).to_hasBasis
    (fun c hc ↦ ⟨(a + min b c) / 2, by
      have := lt_min h hc
      have := min_le_left b c
      constructor <;> linarith, fun t ht ↦ ⟨ht.1.1, by
      have := lt_min h hc
      have := min_le_right b c
      have := mem_Iic.1 ht.2
      linarith⟩⟩)
    fun c hc ↦ ⟨c, hc.1, fun t ht ↦ ⟨⟨ht.1, ht.2.trans hc.2⟩, ht.2.le⟩⟩

/-- The filter at the right end of an interval. -/
theorem hasBasis_nhdsLT {a b : ℝ} (h : a < b) :
    (𝓝[<] b).HasBasis (· ∈ Ioo a b) fun t ↦ Ioo a b ∩ Ici t :=
  (nhdsLT_basis b).to_hasBasis
    (fun c hc ↦ ⟨(b + max a c) / 2, by
      have := max_lt h hc
      have := le_max_left a c
      constructor <;> linarith, fun t ht ↦ ⟨by
      have := max_lt h hc
      have := le_max_right a c
      have := mem_Ici.1 ht.2
      linarith, ht.1.2⟩⟩)
    fun c hc ↦ ⟨c, hc.2, fun t ht ↦ ⟨⟨hc.1.trans ht.1, ht.2⟩, ht.1.le⟩⟩

variable {σ : PathSegment Tot}

/-- A flow line runs along the field. -/
theorem along_of_isFlowLine (h : σ.IsFlowLine ξ) {b : ℝ}
    (hb : ∀ t ∈ Icc σ.lo σ.hi, (σ.toFun t).proj = b) :
    Along b (Ioo σ.lo σ.hi) fun t ↦ (σ.toFun t).2 := by
  obtain ⟨-, hr, hd⟩ := h
  set w : ℝ → Fin 2 → ℝ := fun t ↦ (σ.toFun t).2 with hw
  obtain ⟨hs, hne⟩ := PathSegment.isRegular_iff.1 hr
  have hC : ∀ t ∈ Ioo σ.lo σ.hi, 0 < ‖deriv w t‖ / ‖vel b (w t)‖ ∧ vel b (w t) ≠ 0 ∧
      HasDerivAt w ((‖deriv w t‖ / ‖vel b (w t)‖) • vel b (w t)) t := by
    intro t ht
    obtain ⟨C, hC, hD⟩ := hd t ht
    replace hD : HasDerivAt w (C • vel b (w t)) t := by
      refine hD.congr_deriv ?_
      rw [← hb t (Ioo_subset_Icc_self ht), ← smul_neg]
      exact congrArg (C • ·) (neg_neg _)
    have h0 : vel b (w t) ≠ 0 := fun h0 ↦ by
      refine hne (ht.1.trans ht.2) t (Ioo_subset_Icc_self ht) ?_
      rw [h0, smul_zero] at hD
      exact hD.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (ht.1.trans ht.2) t
        (Ioo_subset_Icc_self ht))
    have e : ‖deriv w t‖ / ‖vel b (w t)‖ = C := by
      rw [hD.deriv, norm_smul, Real.norm_of_nonneg hC.le, mul_div_assoc,
        div_self (norm_ne_zero_iff.2 h0), mul_one]
    rw [e]
    exact ⟨hC, h0, hD⟩
  have hs' : ContDiffOn ℝ ∞ w (Ioo σ.lo σ.hi) := hs.mono Ioo_subset_Icc_self
  refine ⟨fun t ↦ ‖deriv w t‖ / ‖vel b (w t)‖, ?_, fun t ht ↦ (hC t ht).1,
    fun t ht ↦ (hC t ht).2.2⟩
  exact (hs'.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).norm.div
    ((continuous_vel b).comp_continuousOn hs'.continuousOn).norm
    fun t ht ↦ norm_ne_zero_iff.2 (hC t ht).2.1

/-- A path at the left end of its interval. -/
theorem tendsto_left (h : σ.IsEmbedding) (hlt : σ.lo < σ.hi) :
    Tendsto (fun t ↦ (σ.toFun t).2) (𝓝[>] σ.lo) (𝓝 (σ.toFun σ.lo).2) := by
  rw [← nhdsWithin_Ioo_eq_nhdsGT hlt]
  exact (HandleSlide.continuous_snd.tendsto _).comp
    ((h.2.1 σ.lo (left_mem_Icc.2 h.1)).mono Ioo_subset_Icc_self)

/-- A path at the right end of its interval. -/
theorem tendsto_right (h : σ.IsEmbedding) (hlt : σ.lo < σ.hi) :
    Tendsto (fun t ↦ (σ.toFun t).2) (𝓝[<] σ.hi) (𝓝 (σ.toFun σ.hi).2) := by
  rw [← nhdsWithin_Ioo_eq_nhdsLT hlt]
  exact (HandleSlide.continuous_snd.tendsto _).comp
    ((h.2.1 σ.hi (right_mem_Icc.2 h.1)).mono Ioo_subset_Icc_self)

/-- A flow line of positive length does not rest. -/
theorem not_const (h : σ.IsFlowLine ξ) (hlt : σ.lo < σ.hi) {c : Fin 2 → ℝ}
    (hc : ∀ t ∈ Ioo σ.lo σ.hi, (σ.toFun t).2 = c) : False := by
  obtain ⟨b, hb⟩ := h.1.2
  obtain ⟨s, hs⟩ := nonempty_Ioo.2 hlt
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 hs.2
  have ht' : t ∈ Ioo σ.lo σ.hi := ⟨hs.1.trans ht.1, ht.2⟩
  refine ht.1.ne (h.1.1.2.2 (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht')
    (HandleSlide.ext ?_ ((hc s hs).trans (hc t ht').symm)))
  rw [hb s (Ioo_subset_Icc_self hs), hb t (Ioo_subset_Icc_self ht')]

/-- No flow line leaves a minimum. -/
theorem ne_min (h : σ.IsFlowLine ξ) (hlt : σ.lo < σ.hi) {τ : ℝ} (hτ : τ ^ 2 = 1) :
    (σ.toFun σ.lo).2 ≠ ![1, τ] := fun h0 ↦ by
  obtain ⟨b, hb⟩ := h.1.2
  exact not_const h hlt ((along_of_isFlowLine h hb).eq_min isOpen_Ioo ordConnected_Ioo
    (hasBasis_nhdsGT hlt) (h0 ▸ tendsto_left h.1.1 hlt) rfl hτ)

/-- A flow line between the saddles runs over `0` from `p` to `q`, in the line `y = 0`. -/
theorem of_isFlowLine (h : σ.IsFlowLine ξ) (hlt : σ.lo < σ.hi) {i j : Fin 4}
    (hi : (σ.toFun σ.lo).2 = crit i) (hj : (σ.toFun σ.hi).2 = crit j) (hij : codimA i = codimA j) :
    i = 0 ∧ j = 1 ∧ ∀ t ∈ Icc σ.lo σ.hi, (σ.toFun t).proj = 0 ∧ (σ.toFun t).2 1 = 0 := by
  obtain ⟨b, hb⟩ := h.1.2
  have ha := along_of_isFlowLine h hb
  have hl := hi ▸ tendsto_left h.1.1 hlt
  have hr := hj ▸ tendsto_right h.1.1 hlt
  match i, j with
  | 0, 0 =>
    refine (not_const h hlt (c := ![0, 0]) fun t ht ↦ ?_).elim
    have h1 := ha.downP_eq_zero isOpen_Ioo ordConnected_Ioo (hasBasis_nhdsGT hlt) hl t ht
    have h2 := ha.fst_eq_zero isOpen_Ioo ordConnected_Ioo (hasBasis_nhdsLT hlt) hr rfl t ht
    rw [downP, h2] at h1
    exact eq_of_coords h2 (by linarith)
  | 0, 1 =>
    have h1 : ∀ s ∈ Ioo σ.lo σ.hi, b = 0 ∧ (σ.toFun s).2 1 = 0 := fun s hs ↦
      eq_zero_of_downP_of_upQ
        (ha.downP_eq_zero isOpen_Ioo ordConnected_Ioo (hasBasis_nhdsGT hlt) hl s hs)
        (ha.upQ_eq_zero isOpen_Ioo ordConnected_Ioo (hasBasis_nhdsLT hlt) hr s hs)
        (ha.sq_lt_one isOpen_Ioo ordConnected_Ioo (Ioo_mem_nhdsGT hlt) hl (by simp [crit]) s hs)
    obtain ⟨s, hs⟩ := nonempty_Ioo.2 hlt
    refine ⟨rfl, rfl, fun t ht ↦ ⟨(hb t ht).trans (h1 s hs).1, ?_⟩⟩
    rcases ht.1.eq_or_lt with rfl | h2
    · exact congrFun hi 1
    rcases ht.2.eq_or_lt with rfl | h3
    · exact congrFun hj 1
    exact (h1 t ⟨h2, h3⟩).2
  | 1, 0 =>
    obtain ⟨t, ht⟩ := nonempty_Ioo.2 hlt
    have h1 := ha.fst_eq_one isOpen_Ioo ordConnected_Ioo (hasBasis_nhdsGT hlt) hl rfl t ht
    have h2 := ha.fst_eq_zero isOpen_Ioo ordConnected_Ioo (hasBasis_nhdsLT hlt) hr rfl t ht
    exact absurd (h1.symm.trans h2) one_ne_zero
  | 1, 1 =>
    refine (not_const h hlt (c := ![1, 0]) fun t ht ↦ ?_).elim
    have h1 := ha.fst_eq_one isOpen_Ioo ordConnected_Ioo (hasBasis_nhdsGT hlt) hl rfl t ht
    have h2 := ha.upQ_eq_zero isOpen_Ioo ordConnected_Ioo (hasBasis_nhdsLT hlt) hr t ht
    rw [upQ, h1] at h2
    exact eq_of_coords h1 (by linarith)
  | 0, 2 | 0, 3 | 1, 2 | 1, 3 => exact absurd hij (by decide)
  | 2, _ => exact absurd hi (ne_min h hlt (one_pow 2))
  | 3, _ => exact absurd hi (ne_min h hlt (by norm_num))

/-- The flow line from `p` to `q` over `0`. -/
def link : PathSegment Tot := ⟨0, 1, fun t ↦ ⟨0, ![t, 0]⟩⟩

/-- The segment from `p` to `q` over `0` is a flow line. -/
theorem isLink_link : HandleSlide.IsLink ξ (crit 0) (crit 1) link := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ ![t, 0]) ![1, 0] t :=
    hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨hasDerivAt_id t, hasDerivAt_const t 0⟩)
  have hc : ContDiff ℝ ∞ fun t : ℝ ↦ (![t, 0] : Fin 2 → ℝ) :=
    contDiff_pi.2 (Fin.forall_fin_two.2 ⟨contDiff_id, contDiff_const⟩)
  refine ⟨⟨⟨⟨zero_le_one, ?_, fun s _ t _ h ↦ congrArg (fun z : Tot ↦ z.2 0) h⟩, 0, fun _ _ ↦ rfl⟩,
    PathSegment.isRegular_of_hasDerivAt hc (fun t _ ↦ hd t)
      fun _ _ _ h ↦ one_ne_zero (congrFun h 0), fun t ht ↦ ⟨1 / (t * (1 - t)), ?_, ?_⟩⟩, one_pos,
    rfl, rfl⟩
  · exact (HandleSlide.continuous_mk.comp (continuous_const.prodMk hc.continuous)).continuousOn
  · have h1 : 0 < t := ht.1
    have h2 : 0 < 1 - t := sub_pos.2 ht.2
    positivity
  · have h1 : 0 < t := ht.1
    have h2 : 0 < 1 - t := sub_pos.2 ht.2
    refine (hd t).congr_deriv (Eq.trans ?_ (smul_neg _ _))
    refine Eq.trans ?_ (congrArg _ (neg_neg (vel 0 ![t, 0])).symm)
    refine (eq_of_coords ?_ ?_).symm
    · simp [vel_zero]
      field_simp
    · simp [vel_one]

/-- The flow lines between critical points. -/
theorem isSlide :
    HandleSlide.IsSlide f ξ (range crit) (fun c ↦ codimA (num c)) (crit 0) (crit 1) where
  countable := countable_range crit
  mem_iff := mem_fiberwiseCriticalSet_iff
  left_mem := ⟨0, rfl⟩
  right_mem := ⟨1, rfl⟩
  ne h := zero_ne_one (congrFun h 0)
  ind_le σ h hlt := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [← hi, ← hj, num_crit, num_crit]
    match i with
    | 0 | 1 => exact show codimA j ≤ 1 by fin_cases j <;> decide
    | 2 => exact absurd hi.symm (ne_min h hlt (one_pow 2))
    | 3 => exact absurd hi.symm (ne_min h hlt (by norm_num))
  isLink σ h hlt := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    rw [← hi, ← hj, num_crit, num_crit] at hij
    obtain ⟨rfl, rfl, hσ⟩ := of_isFlowLine h hlt hi.symm hj.symm hij
    exact ⟨h, hlt, HandleSlide.ext (hσ _ (left_mem_Icc.2 hlt.le)).1 hi.symm,
      HandleSlide.ext (hσ _ (right_mem_Icc.2 hlt.le)).1 hj.symm⟩
  reparam σ τ hσ hτ := by
    have key {σ : PathSegment Tot} (hσ : HandleSlide.IsLink ξ (crit 0) (crit 1) σ) :
        MapsTo σ.toFun (Icc σ.lo σ.hi) {z | z.proj = 0 ∧ z.2 1 = 0} := fun t ht ↦
      (of_isFlowLine hσ.1 hσ.2.1 (i := 0) (j := 1) (by rw [hσ.2.2.1]) (by rw [hσ.2.2.2]) rfl).2.2 t
        ht
    have hx : Continuous fun z : Tot ↦ z.2 0 := (continuous_apply 0).comp HandleSlide.continuous_snd
    exact HandleSlide.reparam_of_injOn (S := {z : Tot | z.proj = 0 ∧ z.2 1 = 0})
      (x := fun z ↦ z.2 0) (fun z hz w hw h ↦ HandleSlide.ext (hz.1.trans hw.1.symm)
        (funext (Fin.forall_fin_two.2 ⟨h, hz.2.trans hw.2.symm⟩))) hσ.2.1 hτ.2.1 (key hσ) (key hτ)
      hσ.1.1.1.2.2 hτ.1.1.1.2.2 (hx.comp_continuousOn hσ.1.1.1.2.1)
      (hx.comp_continuousOn hτ.1.1.1.2.1) (hτ.2.2.1.trans hσ.2.2.1.symm)
      (hτ.2.2.2.trans hσ.2.2.2.symm)
  exists_isLink := ⟨link, isLink_link⟩
  le := by
    change val ![1, 0] ≤ val ![0, 0]
    rw [val_one, val_zero]
    norm_num

/-- The numbers of Z-paths from `-1` to `1` between critical points of equal index. -/
theorem count_eq {i j : Fin 4} (hij : codimA i = codimA j) :
    Bundle.ZPath.count 𝓘(ℝ) f ξ h η α signData ⟨-1, crit i⟩ ⟨1, crit j⟩ =
      if i = j ∨ i = 0 ∧ j = 1 then 1 else 0 := by
  rw [isSlide.count_eq ⟨i, rfl⟩ ⟨j, rfl⟩ (by simp only [num_crit, hij]) signData (.inl rfl)
    fun _ _ ↦ rfl]
  simp only [crit_injective.eq_iff]
  split_ifs <;> simp_all

end ComplementaryLemmas.ZPath.SlideComplex
