/-
A saddle that is made of walls and a lid.
-/
import Canon.Lemmas.BarNatan.DiskCob3.CapGluing
import Canon.Lemmas.BarNatan.DiskCob3.CrossingPicture

/-!
# A saddle that is made of walls and a lid

Two vertical walls, which are cut open below a level and joined by a lid at this level, are a saddle
and form a disc.

## Main results

* `BarNatan.nonempty_straightSaddle_homeomorph`
-/

open Set Metric Topology
open Jordan (IsArc)

noncomputable section

namespace BarNatan

/-- The curve that consists of the parts of the lines `|re w| = 2` between two heights `r` and `e`
and of the segment that joins them at the height `r`. -/
def threeSides (r e : ℝ) : Set ℂ := {w | |w.re| = 2 ∧ w.im ∈ uIcc r e ∨ |w.re| ≤ 2 ∧ w.im = r}

theorem isArc_threeSides {r e : ℝ} (h : r ≠ e) : IsArc (threeSides r e) ⟨-2, e⟩ ⟨2, e⟩ := by
  have hd : 0 < |e - r| := abs_pos.2 (sub_ne_zero.2 h.symm)
  have hre : Continuous fun w : ℂ => |w.re| := by fun_prop
  have hsub : threeSides r e ⊆ Icc (-2) 2 ×ℂ uIcc r e := by
    rintro w (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨abs_le.1 h1.le, h2⟩
    · exact ⟨abs_le.1 h1, h2 ▸ left_mem_uIcc⟩
  have hcl : IsClosed (threeSides r e) :=
    ((isClosed_eq hre continuous_const).inter (isClosed_Icc.preimage Complex.continuous_im)).union
      ((isClosed_le hre continuous_const).inter
        (isClosed_eq Complex.continuous_im continuous_const))
  have him : ∀ w ∈ threeSides r e, |w.im - r| ≤ |e - r| := fun w hw =>
    abs_sub_left_of_mem_uIcc (hsub hw).2
  have hf : ∀ w : ℂ, |w.re * (1 + |w.im - r|)| = |w.re| * (1 + |w.im - r|) := fun w => by
    rw [abs_mul, abs_of_pos (add_pos_of_pos_of_nonneg one_pos (abs_nonneg (w.im - r)))]
  refine IsArc.of_isCompact ((isCompact_Icc.reProdIm isCompact_uIcc).of_isClosed_subset hcl hsub)
    (f := fun w => w.re * (1 + |w.im - r|)) (by fun_prop) ?_
    (Or.inl ⟨by norm_num, right_mem_uIcc⟩) (Or.inl ⟨by norm_num, right_mem_uIcc⟩)
    (by nlinarith) ?_
  · intro w hw v hv hwv
    have hwv : w.re * (1 + |w.im - r|) = v.re * (1 + |v.im - r|) := hwv
    have h1 := congrArg abs hwv
    rw [hf, hf] at h1
    have h2 : |w.im - r| = |v.im - r| := by
      have h3 := abs_nonneg (w.im - r)
      have h4 := abs_nonneg (v.im - r)
      rcases hw with ⟨h5, -⟩ | ⟨h5, h6⟩ <;> rcases hv with ⟨h7, -⟩ | ⟨h7, h8⟩
      · rw [h5, h7] at h1
        linarith
      · rw [h5, h8, sub_self, abs_zero] at h1
        rw [h8, sub_self, abs_zero]
        linarith
      · rw [h7, h6, sub_self, abs_zero] at h1
        rw [h6, sub_self, abs_zero]
        linarith
      · rw [h6, h8]
    refine Complex.ext ?_ ?_
    · rw [h2] at hwv
      exact mul_right_cancel₀ (by positivity) hwv
    · have h3 := (hsub hw).2
      have h4 := (hsub hv).2
      rcases le_total r e with h5 | h5
      · have h3 : w.im ∈ uIcc r e := h3
        have h4 : v.im ∈ uIcc r e := h4
        rw [uIcc_of_le h5] at h3 h4
        rw [abs_of_nonneg (sub_nonneg.2 h3.1), abs_of_nonneg (sub_nonneg.2 h4.1)] at h2
        linarith
      · have h3 : w.im ∈ uIcc r e := h3
        have h4 : v.im ∈ uIcc r e := h4
        rw [uIcc_of_ge h5] at h3 h4
        rw [abs_of_nonpos (sub_nonpos.2 h3.2), abs_of_nonpos (sub_nonpos.2 h4.2)] at h2
        linarith
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨w, hw, rfl⟩
      have h1 : |w.re * (1 + |w.im - r|)| ≤ 2 * (1 + |e - r|) := by
        rw [hf]
        exact mul_le_mul (abs_le.2 (hsub hw).1) (by linarith [him w hw]) (by positivity) two_pos.le
      rw [abs_le] at h1
      exact ⟨by linarith [h1.1], h1.2⟩
    · have hy' : |y| ≤ 2 * (1 + |e - r|) := abs_le.2 ⟨by linarith [hy.1], hy.2⟩
      rcases le_or_gt |y| 2 with h1 | h1
      · exact ⟨⟨y, r⟩, Or.inr ⟨h1, rfl⟩, by simp⟩
      · have hy0 : 0 < |y| := two_pos.trans h1
        have h2 : |2 * y / (|y|)| = 2 := by
          rw [abs_div, abs_mul, abs_abs, abs_two, mul_div_assoc, div_self hy0.ne', mul_one]
        set θ := (|y| / 2 - 1) / |e - r| with hθ
        have h3 : 0 ≤ θ := div_nonneg (by linarith) hd.le
        have h4 : θ ≤ 1 := (div_le_one hd).2 (by linarith)
        refine ⟨⟨2 * y / |y|, r + θ * (e - r)⟩, Or.inl ⟨h2, ?_⟩, ?_⟩
        · rw [← segment_eq_uIcc]
          refine ⟨1 - θ, θ, sub_nonneg.2 h4, h3, sub_add_cancel _ _, ?_⟩
          simp only [smul_eq_mul]
          ring
        · have h5 : |r + θ * (e - r) - r| = |y| / 2 - 1 := by
            rw [add_sub_cancel_left, abs_mul, abs_of_nonneg h3, div_mul_cancel₀ _ hd.ne']
          change 2 * y / |y| * (1 + |r + θ * (e - r) - r|) = y
          rw [h5]
          field_simp
          ring

/-- Two discs along an arc at one level form a disc. -/
theorem IsDiscAlong.union_level {X : Type*} [TopologicalSpace X] [T2Space X] {D P : Set (X × ℝ)}
    {K L A : Set X} {x y : X} {s : ℝ} (hD : IsDiscAlong D (K ×ˢ {s}))
    (hP : IsDiscAlong P (L ×ˢ {s})) (hA : IsArc A x y) (hAK : A ⊆ K) (hAL : A ⊆ L)
    (h : ∀ z t, (z, t) ∈ D → (z, t) ∈ P → z ∈ A ∧ t = s) {K' : Set X}
    (hK : K' ⊆ (K ∪ L) \ (A \ {x, y})) : IsDiscAlong (D ∪ P) (K' ×ˢ {s}) := by
  refine (hD.union hP (isArc_horizontal hA s) (prod_mono_left hAK) (prod_mono_left hAL)
    fun x hx => h x.1 x.2 hx.1 hx.2).mono ?_
  rintro ⟨z, t⟩ ⟨hz, rfl⟩
  obtain ⟨h1, h2⟩ := hK hz
  refine ⟨h1.imp (⟨·, rfl⟩) (⟨·, rfl⟩), fun h3 => h2 ⟨h3.1.1, fun h4 => h3.2 ?_⟩⟩
  exact h4.imp (congrArg (·, t)) (congrArg (·, t))

/-- A segment at the distance `|x|` from the imaginary axis. -/
theorem isArc_segment (x : ℝ) {a b : ℝ} (h : a < b) :
    IsArc {w : ℂ | w.re = x ∧ w.im ∈ Icc a b} ⟨x, a⟩ ⟨x, b⟩ := by
  have hγ : Continuous fun y : ℝ => (⟨x, y⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (f := fun y : ℝ => (x, y)) (by fun_prop)
  convert IsArc.of_Icc h hγ.continuousOn fun y _ y' _ h => congrArg Complex.im h using 1
  ext w
  exact ⟨fun h => ⟨w.im, h.2, Complex.ext h.1.symm rfl⟩, by
    rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩⟩

/-- A rectangle at one level is a disc. -/
theorem isDiscAlong_rectangle {p q : ℝ} (h : p < q) (s : ℝ) :
    IsDiscAlong ({w : ℂ | |w.re| ≤ 2 ∧ w.im ∈ Icc p q} ×ˢ {s})
      ({w : ℂ | |w.re| ≤ 2 ∧ w.im ∈ Icc p q ∧ (|w.re| = 2 ∨ w.im = p ∨ w.im = q)} ×ˢ {s}) := by
  have hA : IsArc (Icc (-2 : ℝ) 2) (-2) 2 := by
    simpa using IsArc.of_Icc (a := (-2 : ℝ)) (b := 2) (by norm_num) (γ := id) continuousOn_id
      Function.injective_id.injOn
  let f : ℝ × ℝ → ℂ × ℝ := fun x => (⟨x.1, x.2⟩, s)
  have hf : Continuous f := Continuous.prodMk Complex.equivRealProdCLM.symm.continuous
    continuous_const
  have hi : Function.Injective f := fun x y h => by
    have h1 := congrArg Prod.fst h
    exact Prod.ext (congrArg Complex.re h1) (congrArg Complex.im h1)
  have h1 := (isDiscAlong_strip hA h).image hf.continuousOn hi.injOn
  have h2 : f '' (Icc (-2) 2 ×ˢ Icc p q) = {w : ℂ | |w.re| ≤ 2 ∧ w.im ∈ Icc p q} ×ˢ {s} := by
    ext ⟨w, t⟩
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact ⟨⟨abs_le.2 hx.1, hx.2⟩, rfl⟩
    · rintro ⟨hw, rfl⟩
      exact ⟨(w.re, w.im), ⟨abs_le.1 hw.1, hw.2⟩, rfl⟩
  rw [h2] at h1
  refine h1.mono ?_
  rintro ⟨w, t⟩ ⟨⟨hw, hw', h3⟩, rfl⟩
  refine ⟨(w.re, w.im), ?_, rfl⟩
  rcases h3 with h3 | h3
  · exact Or.inr ⟨((abs_eq two_pos.le).1 h3).symm, hw'⟩
  · exact Or.inl ⟨abs_le.1 hw, h3⟩

/-- The surface that consists of two walls, which are cut open below the level `s`, and of a lid at
this level. -/
def straightSaddle (a p q b c s d : ℝ) : Set (ℂ × ℝ) :=
  {w : ℂ | w.re = -2 ∧ w.im ∈ Icc a b} ×ˢ Icc s d ∪ {w : ℂ | |w.re| ≤ 2 ∧ w.im ∈ Icc p q} ×ˢ {s} ∪
    {w : ℂ | w.re = 2 ∧ w.im ∈ Icc a b} ×ˢ Icc s d ∪ threeSides p a ×ˢ Icc c s ∪
    threeSides q b ×ˢ Icc c s

/-- The surface that consists of two walls with a lid between them is a disc. -/
theorem nonempty_straightSaddle_homeomorph {a p q b c s d : ℝ} (ha : a < p) (hpq : p < q)
    (hb : q < b) (hc : c < s) (hs : s < d) :
    Nonempty (straightSaddle a p q b c s d ≃ₜ closedBall (0 : ℂ) 1) := by
  have hab : a < b := ha.trans (hpq.trans hb)
  have h1 : ∀ x : ℝ, IsDiscAlong ({w : ℂ | w.re = x ∧ w.im ∈ Icc a b} ×ˢ Icc s d)
      ({w : ℂ | w.re = x ∧ w.im ∈ Icc a b} ×ˢ {s}) := fun x =>
    (isDiscAlong_strip (isArc_segment x hab) hs).mono fun y hy => Or.inl ⟨hy.1, Or.inl hy.2⟩
  have h2 : ∀ {r e : ℝ}, r ≠ e → IsDiscAlong (threeSides r e ×ˢ Icc c s) (threeSides r e ×ˢ {s}) :=
    fun h => (isDiscAlong_strip (isArc_threeSides h) hc).mono fun y hy => Or.inl ⟨hy.1, Or.inr hy.2⟩
  have h3 := (h1 (-2)).union_level (isDiscAlong_rectangle hpq s) (isArc_segment (-2) hpq)
    (K' := {w | w.re = -2 ∧ w.im ∈ Icc a b ∧ w.im ∉ Ioo p q ∨
      |w.re| ≤ 2 ∧ (w.im = p ∨ w.im = q) ∨ w.re = 2 ∧ w.im ∈ Icc p q})
    (by simp only [ofPred_subset_ofPred, mem_Icc]; grind)
    (by simp only [ofPred_subset_ofPred, mem_Icc]; grind)
    (by simp only [mem_prod, mem_ofPred_eq, mem_Icc, mem_singleton_iff]; grind)
    (by
      simp only [subset_def, mem_ofPred_eq, Set.mem_sdiff, mem_union, mem_Icc, mem_Ioo,
        mem_insert_iff, mem_singleton_iff, Complex.ext_iff]
      grind)
  have h4 := h3.union_level (h1 2) (isArc_segment 2 hpq) (K' := threeSides p a ∪ threeSides q b)
    (by clear h1 h2 h3; simp only [ofPred_subset_ofPred, mem_Icc]; grind)
    (by clear h1 h2 h3; simp only [ofPred_subset_ofPred, mem_Icc]; grind)
    (by
      clear h1 h2 h3
      simp only [mem_union, mem_prod, mem_ofPred_eq, mem_Icc, mem_singleton_iff]
      grind)
    (by
      clear h1 h2 h3
      simp only [subset_def, mem_ofPred_eq, Set.mem_sdiff, mem_union, mem_Icc, mem_Ioo, threeSides,
        uIcc_of_ge ha.le, uIcc_of_le hb.le, mem_insert_iff, mem_singleton_iff, Complex.ext_iff,
        abs_eq (zero_le_two (α := ℝ)), abs_le]
      grind)
  have hd : ∀ w ∈ threeSides q b, w ∉ threeSides p a := by
    clear h1 h2 h3 h4
    simp only [threeSides, mem_ofPred_eq, uIcc_of_ge ha.le, uIcc_of_le hb.le, mem_Icc]
    grind
  have h5 := h4.union_level (h2 ha.ne') (isArc_threeSides ha.ne') (K' := threeSides q b)
    subset_union_left subset_rfl
    (by
      clear h1 h2 h3 h4
      simp only [mem_union, mem_prod, mem_ofPred_eq, mem_Icc, mem_singleton_iff]
      grind)
    fun w hw => ⟨Or.inl (Or.inr hw), fun h => hd w hw h.1⟩
  have h6 := h5.union_level (h2 hb.ne) (isArc_threeSides hb.ne) (K' := ∅) subset_rfl subset_rfl
    (by
      clear h1 h2 h3 h4 h5
      simp only [mem_union, mem_prod, mem_ofPred_eq, mem_Icc, mem_singleton_iff]
      grind) (empty_subset _)
  exact h6.nonempty_homeomorph

end BarNatan
