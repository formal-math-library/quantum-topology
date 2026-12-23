/-
Motions of the unit square which straighten an arc.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.TietzeExtension

/-!
# Straightening an arc in a square

An arc inside the unit square which meets each horizontal line at most once is carried to a vertical
line by a motion of the square which fixes the sides; the height of one of its points can be given.

In the coordinates `log (u / (1 - u))`, in which the open square becomes the plane, the motion is a
horizontal shear followed by a vertical one.

## Main definitions

* `DefectTQFT.FRS.unitSlide t`: the homeomorphism of the unit interval which in the coordinate
  `log (u / (1 - u))` is the translation by `t`.

## Main results

* `DefectTQFT.FRS.exists_squareMove`: the motion.
-/

open Set Function Topology

noncomputable section

namespace DefectTQFT.FRS

/-- The homeomorphism of the unit interval which in the coordinate `log (u / (1 - u))` is the
translation by `t`. -/
def unitSlide (t u : ℝ) : ℝ := Real.exp t * u / (1 - u + Real.exp t * u)

variable {s t u v : ℝ}

theorem unitSlide_denom_pos (hu : u ∈ Icc (0 : ℝ) 1) : 0 < 1 - u + Real.exp t * u := by
  rcases hu.1.eq_or_lt with rfl | h
  · simp
  · have := mul_pos (Real.exp_pos t) h
    linarith [hu.2]

@[simp]
theorem unitSlide_zero_left (u : ℝ) : unitSlide 0 u = u := by simp [unitSlide]

@[simp]
theorem unitSlide_zero_right (t : ℝ) : unitSlide t 0 = 0 := by simp [unitSlide]

@[simp]
theorem unitSlide_one_right (t : ℝ) : unitSlide t 1 = 1 := by simp [unitSlide]

theorem unitSlide_mem (hu : u ∈ Icc (0 : ℝ) 1) : unitSlide t u ∈ Icc (0 : ℝ) 1 := by
  have h := unitSlide_denom_pos (t := t) hu
  exact ⟨div_nonneg (mul_nonneg (Real.exp_pos t).le hu.1) h.le,
    (div_le_one h).2 (by linarith [hu.2])⟩

theorem unitSlide_unitSlide (hu : u ∈ Icc (0 : ℝ) 1) :
    unitSlide s (unitSlide t u) = unitSlide (s + t) u := by
  have h := unitSlide_denom_pos (t := t) hu
  have h' := unitSlide_denom_pos (t := s + t) hu
  have h'' := unitSlide_denom_pos (t := s) (unitSlide_mem (t := t) hu)
  have e : 1 - unitSlide t u + Real.exp s * unitSlide t u =
      (1 - u + Real.exp (s + t) * u) / (1 - u + Real.exp t * u) := by
    rw [unitSlide, Real.exp_add]
    field_simp
    ring
  rw [unitSlide, e, unitSlide, unitSlide, Real.exp_add]
  rw [Real.exp_add] at h'
  field_simp

/-- The inner points of the interval are carried to each other. -/
theorem exists_unitSlide (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    unitSlide (Real.log (v * (1 - u) / ((1 - v) * u))) u = v := by
  have h1 : 0 < 1 - u := by linarith [hu.2]
  have h2 : 0 < 1 - v := by linarith [hv.2]
  have h3 := hu.1
  have h4 := hv.1
  rw [unitSlide, Real.exp_log (by positivity)]
  have e : 1 - u + v * (1 - u) / ((1 - v) * u) * u = (1 - u) / (1 - v) := by
    field_simp
    ring
  rw [e]
  field_simp

theorem strictMonoOn_unitSlide (t : ℝ) : StrictMonoOn (unitSlide t) (Icc 0 1) := by
  intro u hu v hv huv
  have h := unitSlide_denom_pos (t := t) hu
  have h' := unitSlide_denom_pos (t := t) hv
  rw [unitSlide, unitSlide, div_lt_div_iff₀ h h']
  nlinarith [Real.exp_pos t]

theorem continuousOn_unitSlide : ContinuousOn (uncurry unitSlide) (univ ×ˢ Icc 0 1) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => (unitSlide_denom_pos hp.2).ne'

/-- The closed unit square and its horizontal and vertical shears. -/
theorem bijOn_shear (τ σ : ℝ → ℝ) :
    BijOn (fun z : ℝ × ℝ => (unitSlide (τ z.2) z.1, unitSlide (σ (unitSlide (τ z.2) z.1)) z.2))
      (Icc 0 1 ×ˢ Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) := by
  refine BijOn.mk (fun z hz => ⟨unitSlide_mem hz.1, unitSlide_mem hz.2⟩) ?_ ?_
  · intro z hz w hw h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    have e2 : z.2 = w.2 := (strictMonoOn_unitSlide _).injOn hz.2 hw.2 h2
    rw [e2] at h1
    exact Prod.ext ((strictMonoOn_unitSlide _).injOn hz.1 hw.1 h1) e2
  · intro z hz
    have h2 : unitSlide (-σ z.1) z.2 ∈ Icc (0 : ℝ) 1 := unitSlide_mem hz.2
    refine ⟨(unitSlide (-τ (unitSlide (-σ z.1) z.2)) z.1, unitSlide (-σ z.1) z.2),
      ⟨unitSlide_mem hz.1, h2⟩, ?_⟩
    have e1 : unitSlide (τ (unitSlide (-σ z.1) z.2))
        (unitSlide (-τ (unitSlide (-σ z.1) z.2)) z.1) = z.1 := by
      rw [unitSlide_unitSlide hz.1, add_neg_cancel, unitSlide_zero_left]
    ext
    · exact e1
    · simp only [e1]
      rw [unitSlide_unitSlide hz.2, add_neg_cancel, unitSlide_zero_left]

/-- **An arc in the square is straightened.**  If the arc `γ` meets each horizontal line at most
once, a motion `g` of the square, which fixes the sides, carries it to the vertical line through the
inner point `p`, the given point `γ s₀` to `p`, and keeps the order of the heights. -/
theorem exists_squareMove {γ : ℝ → ℝ × ℝ} {K : Set ℝ} (hK : IsCompact K) (hγ : ContinuousOn γ K)
    (hm : MapsTo γ K (Ioo 0 1 ×ˢ Ioo 0 1)) (hinj : InjOn (fun s => (γ s).2) K) {s₀ : ℝ}
    (hs₀ : s₀ ∈ K) {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    ∃ g : ℝ → ℝ × ℝ → ℝ × ℝ, ContinuousOn (uncurry g) (univ ×ˢ (Icc 0 1 ×ˢ Icc 0 1)) ∧
      (∀ k, BijOn (g k) (Icc 0 1 ×ˢ Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1)) ∧ (∀ z, g 0 z = z) ∧
      (∀ k, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, z ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 →
        g k z = z) ∧
      ∃ κ : ℝ → ℝ, StrictMonoOn κ (Icc 0 1) ∧ ContinuousOn κ (Icc 0 1) ∧ κ (γ s₀).2 = p.2 ∧
        ∀ s ∈ K, g 1 (γ s) = (p.1, κ (γ s).2) := by
  have hγ1 : ContinuousOn (fun s => (γ s).1) K := continuous_fst.comp_continuousOn hγ
  have hγ2 : ContinuousOn (fun s => (γ s).2) K := continuous_snd.comp_continuousOn hγ
  have hp1 : 0 < 1 - p.1 := by linarith [hp.1.2]
  -- the horizontal shear
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have he : IsClosedEmbedding fun s : K => (γ s).2 :=
    hγ2.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hinj)
  have hL : Continuous fun s : K => Real.log (p.1 * (1 - (γ s).1) / ((1 - p.1) * (γ s).1)) := by
    have h1 : Continuous fun s : K => (γ s).1 := hγ1.domRestrict
    have h2 : ∀ s : K, 0 < (γ s).1 ∧ 0 < 1 - (γ s).1 := fun s =>
      ⟨(hm s.2).1.1, by linarith [(hm s.2).1.2]⟩
    refine Continuous.log (Continuous.div (by fun_prop) (by fun_prop) fun s => ?_) fun s => ?_
    · exact (mul_pos hp1 (h2 s).1).ne'
    · exact (div_pos (mul_pos hp.1.1 (h2 s).2) (mul_pos hp1 (h2 s).1)).ne'
  obtain ⟨τ₀, hτ₀⟩ := ContinuousMap.exists_extension he ⟨_, hL⟩
  have hd : Disjoint ({0, 1} : Set ℝ) ((fun s => (γ s).2) '' K) := disjoint_right.2 <| by
    rintro _ ⟨s, hs, rfl⟩ (h | h)
    exacts [(hm hs).2.1.ne' h, (hm hs).2.2.ne h]
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_continuous_zero_one_of_isClosed (Finite.isClosed (by simp))
    (hK.image_of_continuousOn hγ2).isClosed hd
  have hτ : ∀ s ∈ K, unitSlide (χ (γ s).2 * τ₀ (γ s).2) (γ s).1 = p.1 := fun s hs => by
    have h1 : τ₀ (γ s).2 = _ := DFunLike.congr_fun hτ₀ (⟨s, hs⟩ : K)
    rw [hχ1 (mem_image_of_mem _ hs), Pi.one_apply, one_mul, h1]
    exact exists_unitSlide (hm hs).1 hp.1
  -- the vertical shear
  set c : ℝ := Real.log (p.2 * (1 - (γ s₀).2) / ((1 - p.2) * (γ s₀).2))
  set σ : ℝ → ℝ := fun u => c * (u * (1 - u)) / (p.1 * (1 - p.1)) with hσ
  have hσp : σ p.1 = c := mul_div_cancel_right₀ _ (mul_pos hp.1.1 hp1).ne'
  have hσc : Continuous σ := by fun_prop
  refine ⟨fun k z => (unitSlide (k * (χ z.2 * τ₀ z.2)) z.1,
    unitSlide (k * σ (unitSlide (k * (χ z.2 * τ₀ z.2)) z.1)) z.2), ?_,
    fun k => bijOn_shear (fun y => k * (χ y * τ₀ y)) fun x => k * σ x, fun z => by simp,
    fun k z hz hz' => ?_, unitSlide (σ p.1), strictMonoOn_unitSlide _,
    continuousOn_unitSlide.comp (f := fun u => (σ p.1, u)) (by fun_prop)
      fun u hu => ⟨mem_univ _, hu⟩, ?_, fun s hs => ?_⟩
  · have h1 : ContinuousOn (fun q : ℝ × ℝ × ℝ => unitSlide (q.1 * (χ q.2.2 * τ₀ q.2.2)) q.2.1)
        (univ ×ˢ (Icc 0 1 ×ˢ Icc 0 1)) :=
      continuousOn_unitSlide.comp (f := fun q : ℝ × ℝ × ℝ => (q.1 * (χ q.2.2 * τ₀ q.2.2), q.2.1))
        (by fun_prop) fun q hq => ⟨mem_univ _, hq.2.1⟩
    exact h1.prodMk (continuousOn_unitSlide.comp (f := fun q : ℝ × ℝ × ℝ =>
      (q.1 * σ (unitSlide (q.1 * (χ q.2.2 * τ₀ q.2.2)) q.2.1), q.2.2))
        ((continuousOn_fst.mul (hσc.comp_continuousOn h1)).prodMk (by fun_prop))
        fun q hq => ⟨mem_univ _, hq.2.2⟩)
  · have h : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1 := by
      by_contra! h
      exact hz' ⟨⟨lt_of_le_of_ne hz.1.1 h.1.symm, lt_of_le_of_ne hz.1.2 h.2.1⟩,
        lt_of_le_of_ne hz.2.1 h.2.2.1.symm, lt_of_le_of_ne hz.2.2 h.2.2.2⟩
    obtain ⟨x, y⟩ := z
    dsimp only at h ⊢
    rcases h with rfl | rfl | rfl | rfl
    · simp [hσ]
    · simp [hσ]
    · simp [hχ0 (show (0 : ℝ) ∈ ({0, 1} : Set ℝ) by simp)]
    · simp [hχ0 (show (1 : ℝ) ∈ ({0, 1} : Set ℝ) by simp)]
  · rw [hσp]
    exact exists_unitSlide (hm hs₀).2 hp.2
  · simp only [one_mul, hτ s hs]

end DefectTQFT.FRS
