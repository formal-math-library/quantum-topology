/-
Discs that are glued along arcs of their rims.
-/
import Canon.Lemmas.BordismPresentation.Model.Fill.Planar
import Canon.Lemmas.BordismPresentation.Model.Rigidity.Attach
import Canon.Lemmas.NormalSurfaces.BallCells.DiscJoins

/-!
# Discs glued along arcs

A surface that is made of discs, one after the other glued to the earlier ones along one arc of the
rims, is a disc.  The pieces here are strips over arcs, and walls over circles with lids.

## Main definitions

* `BarNatan.IsDiscAlong A J`: the set `A` is a disc, and `J` is a part of its rim.

## Main results

* `BarNatan.IsDiscAlong.union`: two discs along an arc.
* `BarNatan.isDiscAlong_strip`, `BarNatan.isDiscAlong_lid`: strips and lids.
-/

open Set Metric Topology
open BallCut (IsBallPair)
open Jordan (IsArc)

noncomputable section

namespace BarNatan

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A B J J' L : Set X} {x y : X}

/-- The set `A` is a disc, and the set `J` is a part of its rim. -/
def IsDiscAlong (A J : Set X) : Prop := ∃ R, IsBallPair ℂ A R ∧ J ⊆ A ∩ R

namespace IsDiscAlong

theorem mono (h : IsDiscAlong A J) (hJ : J' ⊆ J) : IsDiscAlong A J' :=
  h.imp fun _ hR => ⟨hR.1, hJ.trans hR.2⟩

theorem subset (h : IsDiscAlong A J) : J ⊆ A := by
  obtain ⟨R, -, h⟩ := h
  exact h.trans inter_subset_left

theorem nonempty_homeomorph (h : IsDiscAlong A J) : Nonempty (A ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨R, ⟨e, -⟩, -⟩ := h
  exact ⟨e⟩

theorem isCompact (h : IsDiscAlong A J) : IsCompact A := by
  obtain ⟨R, h, -⟩ := h
  exact h.isCompact

theorem isConnected (h : IsDiscAlong A J) : IsConnected A := by
  obtain ⟨R, h, -⟩ := h
  exact h.isConnected

/-- **Two discs along an arc** of both rims form a disc. -/
theorem union [T2Space X] (hA : IsDiscAlong A J) (hB : IsDiscAlong B J') (hL : IsArc L x y)
    (hLJ : L ⊆ J) (hLJ' : L ⊆ J') (hAB : A ∩ B ⊆ L) :
    IsDiscAlong (A ∪ B) ((J ∪ J') \ (L \ {x, y})) := by
  have h1 := hA.subset
  have h2 := hB.subset
  obtain ⟨R, hA, hJ⟩ := hA
  obtain ⟨R', hB, hJ'⟩ := hB
  have hE : IsBallPair ℝ L {x, y} := BordismPresentation.Rigidity.isBallPair_of_isArc hL
    (inter_eq_right.2 (insert_subset hL.left_mem (singleton_subset_iff.2 hL.right_mem)))
  refine ⟨_, NormalSurfaces.isBallPair_union_of_arc hA hB hE
    (hAB.antisymm (subset_inter (hLJ.trans h1) (hLJ'.trans h2)))
    (hLJ.trans (hJ.trans inter_subset_right)) (hLJ'.trans (hJ'.trans inter_subset_right)), ?_⟩
  exact subset_inter (sdiff_subset.trans (union_subset_union h1 h2))
    (sdiff_subset_sdiff_left (union_subset_union hJ hJ'))

/-- A continuous map that is injective on a disc carries it to a disc. -/
theorem image [T2Space Y] (h : IsDiscAlong A J) {f : X → Y} (hf : ContinuousOn f A)
    (hi : InjOn f A) : IsDiscAlong (f '' A) (f '' J) := by
  obtain ⟨R, hA, hJ⟩ := h
  exact ⟨_, BordismPresentation.Model.Fill.isBallPair_image_of_injOn hA hf hi,
    subset_inter (image_mono (hJ.trans inter_subset_left)) (image_mono hJ)⟩

end IsDiscAlong

/-- The strip over an arc is a disc. -/
theorem isDiscAlong_strip [T2Space X] (hA : IsArc A x y) {s t : ℝ} (hst : s < t) :
    IsDiscAlong (A ×ˢ Icc s t) (A ×ˢ {s, t} ∪ {x, y} ×ˢ Icc s t) := by
  obtain ⟨γ, hγ, hi, rfl, rfl, rfl⟩ := hA
  let f : ℂ → X × ℝ := fun z => (γ z.re, z.im)
  have hbox : IsDiscAlong {z : ℂ | z.re ∈ Icc 0 1 ∧ z.im ∈ Icc s t}
      {z | (z.re ∈ Icc 0 1 ∧ z.im ∈ Icc s t) ∧ (z.re = 0 ∨ z.re = 1 ∨ z.im = s ∨ z.im = t)} :=
    ⟨_, BordismPresentation.Model.Fill.isBallPair_between one_pos (u := fun _ => s)
      (v := fun _ => t) continuousOn_const continuousOn_const (fun _ _ => hst.le) fun _ _ => hst,
      fun _ hz => hz⟩
  have h := hbox.image (f := f) ((hγ.comp Complex.continuous_re.continuousOn
    fun _ hz => hz.1).prodMk Complex.continuous_im.continuousOn) fun z hz w hw h =>
    Complex.ext (hi hz.1 hw.1 (congrArg Prod.fst h)) (congrArg Prod.snd h)
  have e : f '' {z : ℂ | z.re ∈ Icc 0 1 ∧ z.im ∈ Icc s t} = (γ '' Icc 0 1) ×ˢ Icc s t := by
    ext ⟨_, r⟩
    constructor
    · rintro ⟨z, hz, e⟩
      rw [← e]
      exact ⟨mem_image_of_mem γ hz.1, hz.2⟩
    · rintro ⟨⟨q, hq, rfl⟩, hr⟩
      exact ⟨⟨q, r⟩, ⟨hq, hr⟩, rfl⟩
  rw [e] at h
  refine h.mono ?_
  rintro ⟨_, r⟩ (⟨⟨q, hq, rfl⟩, hr⟩ | ⟨hq, hr⟩)
  · refine ⟨⟨q, r⟩, ⟨⟨hq, ?_⟩, .inr (.inr hr)⟩, rfl⟩
    rcases hr with rfl | rfl
    exacts [left_mem_Icc.2 hst.le, right_mem_Icc.2 hst.le]
  · rcases hq with h | h
    · exact ⟨⟨0, r⟩, ⟨⟨left_mem_Icc.2 zero_le_one, hr⟩, .inl rfl⟩, Prod.ext h.symm rfl⟩
    · exact ⟨⟨1, r⟩, ⟨⟨right_mem_Icc.2 zero_le_one, hr⟩, .inr (.inl rfl)⟩, Prod.ext h.symm rfl⟩

/-- The wall over the boundary of a disc, closed by the disc at its upper end, is a disc. -/
theorem isDiscAlong_lid (g : ℂ ≃ₜ ℂ) {s t : ℝ} (hst : s < t) :
    IsDiscAlong ((g '' sphere 0 1) ×ˢ Icc s t ∪ (g '' closedBall 0 1) ×ˢ {t})
      ((g '' sphere 0 1) ×ˢ {s}) := by
  let m : ℂ → ℝ := fun w => max 1 (2 * ‖w‖)
  let f : ℂ → ℂ × ℝ := fun w => (g ((2 / m w : ℝ) * w), t - (t - s) * (m w - 1))
  have hm : ∀ w, 0 < m w := fun w => lt_max_of_lt_left one_pos
  have hball : IsDiscAlong (closedBall (0 : ℂ) 1) (sphere 0 1) :=
    ⟨sphere 0 1, ⟨Homeomorph.refl _, fun x => mem_sphere_zero_iff_norm⟩,
      subset_inter sphere_subset_closedBall subset_rfl⟩
  have hmc : Continuous m := by fun_prop
  have hf : Continuous f := by
    refine Continuous.prodMk (g.continuous.comp ?_) (by fun_prop)
    exact (Complex.continuous_ofReal.comp (continuous_const.div hmc fun w => (hm w).ne')).mul
      continuous_id
  have hi : InjOn f (closedBall 0 1) := fun w _ w' _ h => by
    have h1 : m w = m w' := by
      have := congrArg Prod.snd h
      simp only [f] at this
      exact sub_left_injective (mul_left_cancel₀ (sub_pos.2 hst).ne' (sub_right_injective this))
    have h2 := g.injective (congrArg Prod.fst h)
    rw [h1] at h2
    refine mul_left_cancel₀ ?_ h2
    exact_mod_cast (div_pos two_pos (hm w')).ne'
  have hts : 0 < t - s := sub_pos.2 hst
  have hwall : ∀ u ∈ sphere (0 : ℂ) 1, ∀ r ∈ Icc s t, ∃ w ∈ closedBall (0 : ℂ) 1,
      f w = (g u, r) ∧ (r = s → w ∈ sphere 0 1) := fun u hu r hr => by
    rw [mem_sphere_zero_iff_norm] at hu
    set c := 1 + (t - r) / (t - s) with hc
    have h1 : 1 ≤ c := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hr.2) hts.le)
    have h2 : c ≤ 2 := by
      have := (div_le_one hts).2 (sub_le_sub_left hr.1 t)
      linarith
    have hn : ‖((c / 2 : ℝ) : ℂ) * u‖ = c / 2 := by
      rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hmw : m (((c / 2 : ℝ) : ℂ) * u) = c := by
      simp only [m, hn]
      rw [mul_div_cancel₀ _ two_ne_zero, max_eq_right h1]
    refine ⟨((c / 2 : ℝ) : ℂ) * u, ?_, Prod.ext ?_ ?_, fun hrs => ?_⟩
    · rw [mem_closedBall_zero_iff, hn]
      linarith
    · simp only [f, hmw, ← mul_assoc, ← Complex.ofReal_mul]
      rw [div_mul_div_cancel₀ (by linarith), div_self two_ne_zero, Complex.ofReal_one, one_mul]
    · simp only [f, hmw]
      rw [hc, add_sub_cancel_left, mul_div_cancel₀ _ hts.ne', sub_sub_cancel]
    · rw [mem_sphere_zero_iff_norm, hn, hc, hrs, div_self hts.ne']
      norm_num
  have e : f '' closedBall 0 1 =
      (g '' sphere 0 1) ×ˢ Icc s t ∪ (g '' closedBall 0 1) ×ˢ {t} := by
    ext ⟨z, r⟩
    constructor
    · rintro ⟨w, hw, e⟩
      rw [mem_closedBall_zero_iff] at hw
      rw [← e]
      rcases le_total (2 * ‖w‖) 1 with h1 | h1
      · refine .inr ⟨mem_image_of_mem g ?_, ?_⟩
        · simpa [m, max_eq_left h1] using h1
        · simp [f, m, max_eq_left h1]
      · refine .inl ⟨mem_image_of_mem g ?_, ?_⟩
        · have : ‖w‖ ≠ 0 := fun h0 => by
            rw [h0] at h1
            linarith
          rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_pos two_pos (hm w)).le]
          simp only [m, max_eq_right h1]
          field_simp
        · simp only [f, m, max_eq_right h1]
          constructor <;> nlinarith
    · rintro (⟨⟨u, hu, rfl⟩, hr⟩ | ⟨⟨u, hu, rfl⟩, rfl⟩)
      · obtain ⟨w, hw, h, -⟩ := hwall u hu r hr
        exact ⟨w, hw, h⟩
      · rw [mem_closedBall_zero_iff] at hu
        have hmw : m (u / 2) = 1 := by
          simp only [m, norm_div, Complex.norm_ofNat]
          rw [mul_div_cancel₀ _ two_ne_zero, max_eq_left hu]
        refine ⟨u / 2, ?_, Prod.ext ?_ ?_⟩
        · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_ofNat]
          linarith [norm_nonneg u]
        · simp only [f, hmw, div_one, Complex.ofReal_ofNat]
          rw [mul_div_cancel₀ _ two_ne_zero]
        · simp [f, hmw]
  rw [← e]
  refine (hball.image hf.continuousOn hi).mono ?_
  rintro ⟨_, r⟩ ⟨⟨u, hu, rfl⟩, rfl⟩
  obtain ⟨w, -, h, hw⟩ := hwall u hu r (left_mem_Icc.2 hst.le)
  exact ⟨w, hw rfl, h⟩

end BarNatan
