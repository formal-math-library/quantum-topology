/-
Normal charts of arcs which are parallel to a surface.
-/
import Canon.Lemmas.FloerAnalysis.MOV.ParallelArcs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Normal charts of arcs parallel to a surface

An arc in one side `A` of a collared surface has a normal chart over a parametrisation `σ` of a
piece of the surface when a parametrisation of an open set of the manifold by space reads the
side as the lower half space, is the collar over `σ` in a box about the shadow `[-1, 1]` of the
first axis, and reads the arc as one fixed profile: two vertical segments over the ends `±1` of
the shadow and a smooth cap below.  Two arcs with normal charts over the same parametrisation of
the surface differ by an isotopy supported in the interior of the side.

## Main definitions and results

* `FloerAnalysis.MOV.arcProfile`: the profile.
* `FloerAnalysis.MOV.IsNormalChart`: normal charts.
* `FloerAnalysis.MOV.IsNormalChart.exists_isotopy`: arcs with normal charts over one
  parametrisation are isotopic rel the surface.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV


/-- The horizontal coordinates of a point of space. -/
def horizontal (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[q 0, q 1]

/-- The horizontal stretch of the cap at height `z` over its centre: it makes the unit circle
vertical for `|z| ≤ 1 / 2` and leaves it alone for `3 / 4 ≤ |z|`. -/
def capStretch (z : ℝ) : ℝ :=
  Real.smoothTransition (9 / 5 - 16 / 5 * z ^ 2) / Real.sqrt (max (1 - z ^ 2) (7 / 16)) +
    (1 - Real.smoothTransition (9 / 5 - 16 / 5 * z ^ 2))

/-- The profile of an arc: the verticals over `±1` from the surface down to depth `4` and the
lower half of the stretched circle of radius one about depth `4`. -/
def arcProfile : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 1 = 0 ∧ ((|q 0| = 1 ∧ q 2 ∈ Icc (-4 : ℝ) 0) ∨
    (q 2 ≤ -4 ∧ (q 0 / capStretch (q 2 + 4)) ^ 2 + (q 2 + 4) ^ 2 = 1))}

theorem capStretch_pos (z : ℝ) : 0 < capStretch z := by
  unfold capStretch
  set β := Real.smoothTransition (9 / 5 - 16 / 5 * z ^ 2)
  have h0 : 0 ≤ β := Real.smoothTransition.nonneg _
  have h1 : β ≤ 1 := Real.smoothTransition.le_one _
  have hs : 0 < Real.sqrt (max (1 - z ^ 2) (7 / 16)) :=
    Real.sqrt_pos.2 (lt_max_of_lt_right (by norm_num))
  rcases h1.lt_or_eq with h1 | h1
  · exact add_pos_of_nonneg_of_pos (div_nonneg h0 hs.le) (by linarith)
  · rw [h1]; positivity

theorem continuous_capStretch : Continuous capStretch := by
  unfold capStretch
  exact (((Real.smoothTransition.contDiff (n := 0)).continuous.comp (by fun_prop)).div (by fun_prop)
    fun z => (Real.sqrt_pos.2 (lt_max_of_lt_right (by norm_num))).ne').add
    (continuous_const.sub ((Real.smoothTransition.contDiff (n := 0)).continuous.comp (by fun_prop)))

/-- The stretched circle stays in the unit strip. -/
theorem capStretch_mul_sqrt_le (z : ℝ) : capStretch z * Real.sqrt (1 - z ^ 2) ≤ 1 := by
  unfold capStretch
  set β := Real.smoothTransition (9 / 5 - 16 / 5 * z ^ 2)
  have h0 : 0 ≤ β := Real.smoothTransition.nonneg _
  have h1 : β ≤ 1 := Real.smoothTransition.le_one _
  have hr : Real.sqrt (1 - z ^ 2) ≤ 1 :=
    Real.sqrt_le_one.2 (by nlinarith [sq_nonneg z])
  have hr0 := Real.sqrt_nonneg (1 - z ^ 2)
  by_cases hz : 9 / 16 ≤ z ^ 2
  · have hβ : β = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simpa [hβ] using hr
  · push Not at hz
    have hpos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.2 (by linarith)
    rw [max_eq_left (by linarith), add_mul, div_mul_cancel₀ _ hpos.ne']
    nlinarith

/-- The bounds of the profile. -/
theorem bounds_of_mem_arcProfile {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ arcProfile) :
    |q 0| ≤ 1 ∧ q 1 = 0 ∧ -5 ≤ q 2 ∧ q 2 ≤ 0 := by
  obtain ⟨hy, ⟨hx, h1, h2⟩ | ⟨h1, h2⟩⟩ := hq
  · exact ⟨hx.le, hy, by linarith, h2⟩
  · have hp := capStretch_pos (q 2 + 4)
    refine ⟨le_trans ?_ (capStretch_mul_sqrt_le (q 2 + 4)), hy,
      by nlinarith [sq_nonneg (q 0 / capStretch (q 2 + 4))], by linarith⟩
    refine le_of_eq ?_
    rw [← h2]
    simp only [add_sub_cancel_right]
    rw [Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hp, mul_div_cancel₀ _ hp.ne']

/-- The profile is compact. -/
theorem isCompact_arcProfile : IsCompact arcProfile := by
  have hc : Continuous fun q : EuclideanSpace ℝ (Fin 3) =>
      (q 0 / capStretch (q 2 + 4)) ^ 2 + (q 2 + 4) ^ 2 :=
    (((PiLp.continuous_apply 2 _ 0).div
      (continuous_capStretch.comp ((PiLp.continuous_apply 2 _ 2).add continuous_const))
        fun q => (capStretch_pos _).ne').pow 2).add
      (((PiLp.continuous_apply 2 _ 2).add continuous_const).pow 2)
  have hclosed : IsClosed arcProfile :=
    (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const).inter
      (((isClosed_eq (PiLp.continuous_apply 2 _ 0).abs continuous_const).inter
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 2))).union
      ((isClosed_le (PiLp.continuous_apply 2 _ 2) continuous_const).inter
        (isClosed_eq hc continuous_const)))
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 6).of_isClosed_subset hclosed
    fun q hq => ?_
  obtain ⟨hx, hy, hz, hz'⟩ := bounds_of_mem_arcProfile hq
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, hy]
  nlinarith [sq_abs (q 0), abs_nonneg (q 0)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Type*}

/-- The parametrisation `ψ` is a *normal chart* of the arc `a` in the side `A` of the collar `u`,
over the parametrisation `σ` of the surface, of box size `η`: a parametrisation of an open set of
the manifold by space, with a smooth inverse, which reads `A` as the lower half space, agrees
with the collar over `σ` in the box of size `η` about the shadow and carries the profile onto
the arc. -/
structure IsNormalChart (u : S × ℝ → M) (A : Set M) (σ : EuclideanSpace ℝ (Fin 2) → S) (η : ℝ)
    (a : Set M)
    (ψ : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  /-- The box has positive size. -/
  eta_pos : 0 < η
  /-- The chart is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ
  /-- The chart covers an open set. -/
  isOpen_range : IsOpen (range ψ)
  /-- The chart has a smooth inverse. -/
  exists_leftInverse : ∃ g : M → EuclideanSpace ℝ (Fin 3), (∀ q, g (ψ q) = q) ∧
    ∀ x ∈ range ψ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x
  /-- The side is the lower half space. -/
  mem_iff : ∀ q, ψ q ∈ A ↔ q 2 ≤ 0
  /-- In the box the chart is the collar over the parametrisation of the surface. -/
  eq_box : ∀ q, |q 0| < 1 + η → |q 1| < η → |q 2| < η → ψ q = u (σ (horizontal q), q 2)
  /-- The profile is carried onto the arc. -/
  image_eq : ψ '' arcProfile = a

variable {u : S × ℝ → M} {A : Set M} {σ : EuclideanSpace ℝ (Fin 2) → S} {η η' : ℝ} {a a' : Set M}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M}

namespace IsNormalChart

/-- The lower half space lands in the interior of the side. -/
theorem mem_interior (h : IsNormalChart u A σ η a ψ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q 2 < 0) :
    ψ q ∈ interior A := by
  obtain ⟨g, hg, hgs⟩ := h.exists_leftInverse
  have ho : IsOpen (range ψ ∩ g ⁻¹' {p | p 2 < 0}) :=
    ContinuousOn.isOpen_inter_preimage (fun x hx => (hgs x hx).continuousAt.continuousWithinAt)
      h.isOpen_range (isOpen_lt (PiLp.continuous_apply 2 _ 2) continuous_const)
  refine interior_maximal ?_ ho ⟨mem_range_self q, by simpa [hg] using hq⟩
  rintro _ ⟨⟨p, rfl⟩, hp⟩
  exact (h.mem_iff p).2 (by simpa [hg] using (show g (ψ p) 2 < 0 from hp).le)

/-- **Arcs with normal charts over one parametrisation of the surface are isotopic rel the
surface.** The isotopy is supported in a compact subset of the interior of the side and of the
two charts. -/
theorem exists_isotopy [T2Space M] [IsManifold (𝓡 3) ∞ M] (h : IsNormalChart u A σ η a ψ)
    (h' : IsNormalChart u A σ η' a' ψ') :
    ∃ (Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (L : Set M),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ IsCompact L ∧ L ⊆ interior A ∧ L ⊆ range ψ ∪ range ψ' ∧
      (∀ t, ∀ x ∉ L, Φ t x = x) ∧ Φ 1 '' a = a' := by
  obtain ⟨g, hg, hgs⟩ := h.exists_leftInverse
  obtain ⟨g', hg', hgs'⟩ := h'.exists_leftInverse
  set e := min (min η η') 1
  have he : 0 < e := lt_min (lt_min h.eta_pos h'.eta_pos) one_pos
  have hee : e ≤ η ∧ e ≤ η' ∧ e ≤ 1 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  set P := arcProfile ∩ {q | q 2 ≤ -(e / 2)}
  have hP : IsCompact P :=
    isCompact_arcProfile.inter_right (isClosed_le (PiLp.continuous_apply 2 _ 2) continuous_const)
  have hP0 : ∀ q ∈ P, q 2 < 0 := fun q hq => lt_of_le_of_lt hq.2 (by linarith)
  obtain ⟨p, k, C, hp, hk, hC, hC0, hl, hr, hp0, hid, hkeep, hlayer⟩ :=
    exists_verticalPress hP hP0 he
  obtain ⟨Φ₁, hΦ₁, -, h10, h1out, h1v⟩ :=
    exists_isotopy_press (I := 𝓡 3) h.contMDiff h.isOpen_range hg hgs hC hp hk hl hr hp0 hid
  obtain ⟨Φ₂, -, hΦ₂, h20, h2out, h2v⟩ :=
    exists_isotopy_press (I := 𝓡 3) h'.contMDiff h'.isOpen_range hg' hgs' hC hp hk hl hr hp0 hid
  -- the press takes the whole profile into the box
  have hz : ∀ q ∈ arcProfile, -e < p (1, q) 2 ∧ p (1, q) 2 ≤ 0 := fun q hq => by
    by_cases hlow : q 2 ≤ -(e / 2)
    · exact ⟨(hlayer q ⟨hq, hlow⟩).1, (hlayer q ⟨hq, hlow⟩).2.le⟩
    push Not at hlow
    obtain ⟨hy, ⟨hx, -, hz0⟩ | ⟨hz4, -⟩⟩ := hq
    swap
    · linarith
    set line : ℝ → EuclideanSpace ℝ (Fin 3) := fun z => !₂[q 0, q 1, z]
    have hline : Continuous line := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)
    have hqline : line (q 2) = q := PiLp.ext fun i => by fin_cases i <;> simp [line]
    set f : ℝ → ℝ := fun z => p (1, line z) 2
    have hfc : Continuous f :=
      (PiLp.continuous_apply 2 _ 2).comp (hp.continuous.comp (continuous_const.prodMk hline))
    have hfinj : Injective f := fun z z' e' => by
      have h1 : p (1, line z) = p (1, line z') := PiLp.ext fun i => by
        fin_cases i
        · exact (hkeep 1 _).1.trans
            (((hkeep 1 (line z')).1).trans (by simp [line])).symm
        · exact (hkeep 1 _).2.trans
            (((hkeep 1 (line z')).2).trans (by simp [line])).symm
        · exact e'
      have h2 := (hl 1 (line z)).symm.trans ((congrArg (fun v => k (1, v)) h1).trans (hl 1 _))
      simpa [line] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h2
    have hfix : ∀ z, 0 ≤ z → f z = z := fun z hz => by
      have : line z ∉ C := fun hmem => absurd (hC0 _ hmem) (by simpa [line] using hz)
      simp [f, hid 1 _ this, line]
    have hmono : StrictMono f := by
      rcases hfc.strictMono_of_inj hfinj with hm | hm
      · exact hm
      · have := hm (show (0 : ℝ) < 1 by norm_num)
        rw [hfix 0 le_rfl, hfix 1 zero_le_one] at this
        linarith
    have hfq : f (q 2) = p (1, q) 2 := by simp [f, hqline]
    have hmem : line (-(e / 2)) ∈ P :=
      ⟨⟨by simpa [line] using hy, .inl ⟨by simpa [line] using hx,
        by simp [line]; exact ⟨by linarith [hee.2.2], by linarith⟩⟩⟩, by simp [line]⟩
    rw [← hfq]
    exact ⟨(hlayer _ hmem).1.trans_le (hmono.monotone hlow.le),
      (hmono.monotone hz0).trans (hfix 0 le_rfl).le⟩
  have hbox : ∀ q ∈ arcProfile, ψ (p (1, q)) = ψ' (p (1, q)) := fun q hq => by
    obtain ⟨hx, hy, -, -⟩ := bounds_of_mem_arcProfile hq
    have hp1 : p (1, q) 1 = 0 := (hkeep 1 q).2.trans hy
    have hp2 : |p (1, q) 2| < e := abs_lt.2 ⟨(hz q hq).1, lt_of_le_of_lt (hz q hq).2 he⟩
    rw [h.eq_box _ (by rw [(hkeep 1 q).1]; linarith [h.eta_pos])
        (by rw [hp1, abs_zero]; exact h.eta_pos) (hp2.trans_le hee.1),
      h'.eq_box _ (by rw [(hkeep 1 q).1]; linarith [h'.eta_pos])
        (by rw [hp1, abs_zero]; exact h'.eta_pos) (hp2.trans_le hee.2.1)]
  refine ⟨fun t => (Φ₁ t).trans (Φ₂ t).symm, ψ '' C ∪ ψ' '' C,
    hΦ₂.comp (contMDiff_fst.prodMk hΦ₁), fun x => ?_,
    (hC.image h.contMDiff.continuous).union (hC.image h'.contMDiff.continuous), ?_,
    union_subset_union (image_subset_range _ _) (image_subset_range _ _), fun t x hx => ?_, ?_⟩
  · show (Φ₂ 0).symm (Φ₁ 0 x) = x
    rw [h10]
    exact (congrArg _ (h20 x).symm).trans ((Φ₂ 0).symm_apply_apply x)
  · rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    exacts [h.mem_interior (hC0 q hq), h'.mem_interior (hC0 q hq)]
  · show (Φ₂ t).symm (Φ₁ t x) = x
    rw [h1out t x fun hh => hx (.inl hh)]
    exact (congrArg _ (h2out t x fun hh => hx (.inr hh)).symm).trans ((Φ₂ t).symm_apply_apply x)
  · rw [← h.image_eq, ← h'.image_eq, image_image]
    refine image_congr fun q hq => ?_
    show (Φ₂ 1).symm (Φ₁ 1 (ψ q)) = ψ' q
    rw [h1v, hbox q hq, ← h2v]
    exact (Φ₂ 1).symm_apply_apply _

end IsNormalChart

end FloerAnalysis.MOV

end
