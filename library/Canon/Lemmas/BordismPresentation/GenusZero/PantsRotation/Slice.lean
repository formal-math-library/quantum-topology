/-
Maps defined through two parametrisations with the same fibres.
-/
import Canon.Lemmas.Surface.EncirclingSeams
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Maps of plane regions defined by parametrisations

Two continuous parametrisations of compact type with the same fibres induce a homeomorphism
between their images.  This is used for regions of the plane swept out by vertical segments which
are divided at two knots, and for caps of a disc.

## Main results

* `BordismPresentation.GenusZero.exists_map_of_fibres`: the induced map.
* `BordismPresentation.GenusZero.slice_image`, `slice_eq_iff`: image and fibres of the
  parametrisation of a region between two graphs by segments with two knots.
-/

open Set
open Surface.Planar (clamp clamp_of_mem clamp_of_le_zero clamp_of_one_le continuous_clamp)

noncomputable section

namespace BordismPresentation.GenusZero

/-- Two continuous maps of a compact set with the same fibres induce a homeomorphism between the
images. -/
theorem exists_map_of_fibres {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [T2Space β] [Nonempty α] {K : Set α} (hK : IsCompact K)
    {P : α → β} {Q : α → γ} (hP : ContinuousOn P K) (hQ : ContinuousOn Q K)
    (h : ∀ a ∈ K, ∀ b ∈ K, P a = P b ↔ Q a = Q b) :
    ∃ F : β → γ, ContinuousOn F (P '' K) ∧ InjOn F (P '' K) ∧ F '' (P '' K) = Q '' K ∧
      ∀ a ∈ K, F (P a) = Q a := by
  classical
  have hF : ∀ a ∈ K, Q (Function.invFunOn P K (P a)) = Q a := fun a ha =>
    (h _ (Function.invFunOn_mem ⟨a, ha, rfl⟩) a ha).1 (Function.invFunOn_eq ⟨a, ha, rfl⟩)
  refine ⟨fun y => Q (Function.invFunOn P K y), ?_, ?_, ?_, hF⟩
  · rw [continuousOn_iff_isClosed]
    intro C hC
    obtain ⟨u, hu, he⟩ := (continuousOn_iff_isClosed.1 hQ) C hC
    refine ⟨P '' (u ∩ K), ((hK.inter_left hu).image_of_continuousOn
      (hP.mono inter_subset_right)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, a, ha, rfl⟩
      refine ⟨⟨a, ?_, rfl⟩, a, ha, rfl⟩
      rw [← he]
      exact ⟨by simpa [hF a ha] using hy, ha⟩
    · rintro ⟨⟨a, ha, rfl⟩, hy⟩
      refine ⟨?_, hy⟩
      rw [← he] at ha
      simpa [hF a ha.2] using ha.1
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ he
    replace he : Q (Function.invFunOn P K (P a)) = Q (Function.invFunOn P K (P b)) := he
    rw [hF a ha, hF b hb] at he
    exact (h a ha b hb).2 he
  · rw [image_image]
    exact image_congr hF

/-- Clamping to the unit interval is monotone. -/
theorem monotone_clamp : Monotone Surface.Planar.clamp := fun _ _ h =>
  max_le_max_left 0 (min_le_min_left 1 h)

/-- The height at time `s` in `[0, 3]` of the segment with knots `k`. -/
def height (k : Fin 4 → ℝ → ℝ) (x s : ℝ) : ℝ :=
  k 0 x + (k 1 x - k 0 x) * clamp s + (k 2 x - k 1 x) * clamp (s - 1) +
    (k 3 x - k 2 x) * clamp (s - 2)

/-- The parametrisation by vertical segments with knots `k` over the abscissae `ξ x`. -/
def slice (ξ : ℝ → ℝ) (k : Fin 4 → ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  ⟨ξ p.1, height k p.1 p.2⟩

theorem continuousOn_slice {a b : ℝ} {ξ : ℝ → ℝ} (hξ : Continuous ξ) {k : Fin 4 → ℝ → ℝ}
    (hk : ∀ i, Continuous (k i)) : ContinuousOn (slice ξ k) (Icc a b ×ˢ Icc (0 : ℝ) 3) := by
  have hi : ∀ i, Continuous fun p : ℝ × ℝ => k i p.1 := fun i => (hk i).comp continuous_fst
  have hh : Continuous fun p : ℝ × ℝ => height k p.1 p.2 := by
    unfold height
    have := continuous_clamp
    have := hi 0
    have := hi 1
    have := hi 2
    have := hi 3
    fun_prop
  have hc : Continuous fun p : ℝ × ℝ => (ξ p.1 : ℂ) + (height k p.1 p.2 : ℂ) * Complex.I := by
    fun_prop
  refine (hc.congr fun p => ?_).continuousOn
  apply Complex.ext <;> simp [slice]

variable {k k' : Fin 4 → ℝ → ℝ} {x s t : ℝ}

theorem height_zero (k : Fin 4 → ℝ → ℝ) (x : ℝ) : height k x 0 = k 0 x := by
  rw [height, clamp_of_le_zero (le_refl (0 : ℝ)),
    clamp_of_le_zero (by norm_num : (0 : ℝ) - 1 ≤ 0),
    clamp_of_le_zero (by norm_num : (0 : ℝ) - 2 ≤ 0)]
  ring

theorem height_three (k : Fin 4 → ℝ → ℝ) (x : ℝ) : height k x 3 = k 3 x := by
  simp [height, clamp_of_one_le (by norm_num : (1 : ℝ) ≤ 3),
    clamp_of_one_le (by norm_num : (1 : ℝ) ≤ 3 - 1),
    clamp_of_one_le (by norm_num : (1 : ℝ) ≤ 3 - 2)]

/-- Between the middle knots the height is linear. -/
theorem height_middle (h1 : 1 ≤ s) (h2 : s ≤ 2) :
    height k x s = k 1 x + (k 2 x - k 1 x) * (s - 1) := by
  rw [height, clamp_of_one_le h1, clamp_of_mem (v := s - 1) ⟨(by linarith), (by linarith)⟩,
    clamp_of_le_zero (v := s - 2) (by linarith)]
  ring

/-- Two times give the same height exactly when, in each of the three layers, they agree after
clamping or the layer is degenerate. -/
theorem height_eq_iff (h01 : k 0 x ≤ k 1 x) (h12 : k 1 x ≤ k 2 x) (h23 : k 2 x ≤ k 3 x) :
    height k x s = height k x t ↔
      (k 0 x = k 1 x ∨ clamp s = clamp t) ∧
        (k 1 x = k 2 x ∨ clamp (s - 1) = clamp (t - 1)) ∧
          (k 2 x = k 3 x ∨ clamp (s - 2) = clamp (t - 2)) := by
  wlog hst : s ≤ t generalizing s t
  · rw [eq_comm, this (le_of_not_ge hst), eq_comm (a := clamp t), eq_comm
      (a := clamp (t - 1)), eq_comm (a := clamp (t - 2))]
  have m0 := monotone_clamp hst
  have m1 := monotone_clamp (sub_le_sub_right hst 1)
  have m2 := monotone_clamp (sub_le_sub_right hst 2)
  have p0 := mul_nonneg (sub_nonneg.2 h01) (sub_nonneg.2 m0)
  have p1 := mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 m1)
  have p2 := mul_nonneg (sub_nonneg.2 h23) (sub_nonneg.2 m2)
  constructor
  · intro h
    simp only [height] at h
    have e0 : (k 1 x - k 0 x) * (clamp t - clamp s) = 0 := by nlinarith
    have e1 : (k 2 x - k 1 x) * (clamp (t - 1) - clamp (s - 1)) = 0 := by nlinarith
    have e2 : (k 3 x - k 2 x) * (clamp (t - 2) - clamp (s - 2)) = 0 := by nlinarith
    exact ⟨(mul_eq_zero.1 e0).imp (fun h => (sub_eq_zero.1 h).symm)
        (fun h => (sub_eq_zero.1 h).symm),
      (mul_eq_zero.1 e1).imp (fun h => (sub_eq_zero.1 h).symm) (fun h => (sub_eq_zero.1 h).symm),
      (mul_eq_zero.1 e2).imp (fun h => (sub_eq_zero.1 h).symm) (fun h => (sub_eq_zero.1 h).symm)⟩
  · rintro ⟨h0 | h0, h1 | h1, h2 | h2⟩ <;> simp [height, h0, h1, h2]

/-- Two slice parametrisations with degenerate layers in the same places have the same fibres. -/
theorem slice_eq_iff {a b : ℝ} {ξ ξ' : ℝ → ℝ} (hξ : InjOn ξ (Icc a b)) (hξ' : InjOn ξ' (Icc a b))
    (hk : ∀ x ∈ Icc a b, k 0 x ≤ k 1 x ∧ k 1 x ≤ k 2 x ∧ k 2 x ≤ k 3 x)
    (hk' : ∀ x ∈ Icc a b, k' 0 x ≤ k' 1 x ∧ k' 1 x ≤ k' 2 x ∧ k' 2 x ≤ k' 3 x)
    (h : ∀ x ∈ Icc a b, (k 0 x = k 1 x ↔ k' 0 x = k' 1 x) ∧ (k 1 x = k 2 x ↔ k' 1 x = k' 2 x) ∧
      (k 2 x = k 3 x ↔ k' 2 x = k' 3 x)) :
    ∀ p ∈ Icc a b ×ˢ Icc (0 : ℝ) 3, ∀ q ∈ Icc a b ×ˢ Icc (0 : ℝ) 3,
      slice ξ k p = slice ξ k q ↔ slice ξ' k' p = slice ξ' k' q := by
  rintro ⟨x, s⟩ ⟨hx, -⟩ ⟨y, t⟩ ⟨hy, -⟩
  simp only [slice, Complex.ext_iff, hξ.eq_iff hx hy, hξ'.eq_iff hx hy]
  refine and_congr_right fun e => ?_
  subst e
  obtain ⟨a0, a1, a2⟩ := hk x hx
  obtain ⟨b0, b1, b2⟩ := hk' x hx
  obtain ⟨e0, e1, e2⟩ := h x hx
  rw [height_eq_iff a0 a1 a2, height_eq_iff b0 b1 b2, e0, e1, e2]

/-- The image of a slice parametrisation is the region between the outer knots. -/
theorem slice_image {a b c d : ℝ} {ξ : ℝ → ℝ} (hξ : ξ '' Icc a b = Icc c d)
    {lo hi : ℝ → ℝ} (hlo : ∀ x ∈ Icc a b, k 0 x = lo (ξ x))
    (hhi : ∀ x ∈ Icc a b, k 3 x = hi (ξ x))
    (hk : ∀ x ∈ Icc a b, k 0 x ≤ k 1 x ∧ k 1 x ≤ k 2 x ∧ k 2 x ≤ k 3 x) :
    slice ξ k '' (Icc a b ×ˢ Icc (0 : ℝ) 3) =
      {z : ℂ | z.re ∈ Icc c d ∧ z.im ∈ Icc (lo z.re) (hi z.re)} := by
  ext z
  constructor
  · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
    obtain ⟨h0, h1, h2⟩ := hk x hx
    have m : ∀ {v w : ℝ}, v ≤ w → clamp v ≤ clamp w := fun h => monotone_clamp h
    refine ⟨hξ.subset (mem_image_of_mem ξ hx), ?_, ?_⟩
    · show lo (ξ x) ≤ height k x s
      rw [← hlo x hx, ← height_zero k x]
      simp only [height]
      nlinarith [m hs.1, m (sub_le_sub_right hs.1 1), m (sub_le_sub_right hs.1 2)]
    · show height k x s ≤ hi (ξ x)
      rw [← hhi x hx, ← height_three k x]
      simp only [height]
      nlinarith [m hs.2, m (sub_le_sub_right hs.2 1), m (sub_le_sub_right hs.2 2)]
  · rintro ⟨hre, him⟩
    obtain ⟨x, hx, hxz⟩ := hξ.symm.subset hre
    have hc : Continuous fun s => height k x s := by
      unfold height
      have := continuous_clamp
      fun_prop
    obtain ⟨s, hs, hsz⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 3) hc.continuousOn
      (show z.im ∈ Icc (height k x 0) (height k x 3) by
        rwa [height_zero, height_three, hlo x hx, hhi x hx, hxz])
    exact ⟨(x, s), ⟨hx, hs⟩, Complex.ext hxz hsz⟩

end BordismPresentation.GenusZero
