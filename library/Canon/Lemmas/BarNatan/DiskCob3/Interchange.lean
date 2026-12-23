/-
Cobordisms that are vertical off disjoint parts of the disc commute.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Basic

/-!
# The interchange of cobordisms over disjoint parts of the disc

A cobordism may be vertical off a closed part of the disc.  Two cobordisms that are vertical off
disjoint closed parts can be moved past each other: it does not matter which one is on top.

## Main definitions

* `BarNatan.DiskCob3.IsVerticalOff V C`: the surface `C` is vertical over the points off `V`.

## Main results

* `BarNatan.DiskCob3.homMk_comp_homMk_comm`: such cobordisms commute.
* `BarNatan.DiskCob3.exists_patch`, `BarNatan.DiskCob3.IsCobordism.patch`: smoothings and
  cobordisms are patched from pieces over open sets.
* `BarNatan.DiskCob3.IsCobordism.exists_square`: the other two sides of the square.
-/

open Set Metric Topology CategoryTheory

namespace BarNatan

/-- An increasing function of the interval that moves the upper half down to the lower half, up to
small pieces at the ends, and that is the identity off the interval. -/
theorem exists_lowering {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ (∀ t ∉ Ioo (0 : ℝ) 1, φ t = t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, max 0 (2 * t - 1) = min 1 (2 * φ t) ∨
        max 0 (2 * t - 1) ≤ ε ∧ min 1 (2 * φ t) ≤ ε ∨
          1 - ε ≤ max 0 (2 * t - 1) ∧ 1 - ε ≤ min 1 (2 * φ t) := by
  let T : ℝ → ℝ := fun t => max 0 (min (t / (1 + ε)) (min (1 / 2) ((1 - t) / ε)))
  have hε' : 0 < 1 + ε := by linarith
  have hT : Continuous T := by fun_prop
  have hle : ∀ t, 0 ≤ t → t ≤ 1 → T t = min (t / (1 + ε)) (min (1 / 2) ((1 - t) / ε)) :=
    fun t ht ht' => max_eq_right (le_min (by positivity)
      (le_min (by norm_num) (div_nonneg (by linarith) hε.le)))
  refine ⟨fun t => t - T t, by fun_prop, fun s t hst => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : T t ≤ T s + (t - s) / (1 + ε) := by
      have h0 : 0 ≤ (t - s) / (1 + ε) := div_nonneg (by linarith) hε'.le
      refine max_le (by linarith [le_max_left 0 (min (s / (1 + ε)) (min (1 / 2) ((1 - s) / ε)))]) ?_
      have h1 : min (s / (1 + ε)) (min (1 / 2) ((1 - s) / ε)) ≤ T s := le_max_right _ _
      have h2 := min_le_left (t / (1 + ε)) (min (1 / 2) ((1 - t) / ε))
      have h3 := min_le_right (t / (1 + ε)) (min (1 / 2) ((1 - t) / ε))
      have h4 := min_le_left (1 / 2) ((1 - t) / ε)
      have h5 := min_le_right (1 / 2) ((1 - t) / ε)
      rcases min_choice (s / (1 + ε)) (min (1 / 2) ((1 - s) / ε)) with h | h
      · rw [h] at h1
        have : t / (1 + ε) = s / (1 + ε) + (t - s) / (1 + ε) := by ring
        linarith
      · rw [h] at h1
        rcases min_choice (1 / 2) ((1 - s) / ε) with h | h
        · rw [h] at h1
          linarith
        · rw [h] at h1
          have : (1 - t) / ε ≤ (1 - s) / ε := by gcongr
          linarith
    have h2 : (t - s) / (1 + ε) < t - s := div_lt_self (by linarith) (by linarith)
    change s - T s < t - T t
    linarith
  · have : T t = 0 := by
      refine max_eq_left ?_
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
      rcases ht with ht | ht
      · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg ht hε'.le)
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le))
    change t - T t = t
    rw [this, sub_zero]
  · change _ = min 1 (2 * (t - T t)) ∨ _ ∧ min 1 (2 * (t - T t)) ≤ _ ∨ _ ∧ _ ≤ min 1 (2 * (t - T t))
    rw [hle t ht.1 ht.2]
    rcases le_total t ((1 + ε) / 2) with h | h
    · have h1 : t / (1 + ε) ≤ 1 / 2 := by
        rw [div_le_iff₀ hε']
        linarith
      have h2 : 1 / 2 ≤ (1 - t) / ε := by
        rw [le_div_iff₀ hε]
        linarith
      have h3 : t ≤ (1 + ε) * (t / (1 + ε)) := (mul_div_cancel₀ t hε'.ne').ge
      rw [min_eq_left (a := 1 / 2) h2, min_eq_left h1]
      exact Or.inr (Or.inl ⟨max_le hε.le (by linarith), (min_le_right _ _).trans (by nlinarith)⟩)
    · have h1 : 1 / 2 ≤ t / (1 + ε) := by
        rw [le_div_iff₀ hε']
        linarith
      rcases le_total t (1 - ε / 2) with h' | h'
      · have h2 : 1 / 2 ≤ (1 - t) / ε := by
          rw [le_div_iff₀ hε]
          linarith
        rw [min_eq_left (a := 1 / 2) h2, min_eq_right h1, max_eq_right (by linarith),
          min_eq_right (by linarith)]
        exact Or.inl (by ring)
      · have h2 := (min_le_right (t / (1 + ε)) (min (1 / 2) ((1 - t) / ε))).trans (min_le_left _ _)
        exact Or.inr (Or.inr ⟨le_max_of_le_right (by linarith),
          le_min (by linarith) (by linarith)⟩)

/-- Increasing functions of the line, one over each point of the disc, that are the identity off the
interval and over the circle, form a homeomorphism. -/
theorem exists_fibrewise {ψ : ℂ × ℝ → ℝ} (hψ : Continuous ψ)
    (hmono : ∀ z, StrictMono fun t => ψ (z, t))
    (hfix : ∀ p ∉ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1, ψ p = p.2) :
    ∃ h : (ℂ × ℝ) ≃ₜ (ℂ × ℝ), ∀ p, h p = (p.1, ψ p) := by
  suffices hb : Function.Bijective fun p : ℂ × ℝ => (p.1, ψ p) from
    ⟨(IsHomeomorph.of_eq_off_isCompact (by fun_prop) hb
      ((isCompact_closedBall 0 1).prod isCompact_Icc) fun p hp => Prod.ext rfl (hfix p fun h => hp
        ⟨ball_subset_closedBall h.1, Ioo_subset_Icc_self h.2⟩)).homeomorph, fun _ => rfl⟩
  refine ⟨fun ⟨z, s⟩ ⟨w, t⟩ h => ?_, fun ⟨z, y⟩ => ?_⟩
  · obtain rfl : z = w := congrArg Prod.fst h
    exact Prod.ext rfl ((hmono z).injective (congrArg Prod.snd h))
  · have h0 : ψ (z, min 0 y) = min 0 y := hfix _ fun h => (min_le_left 0 y).not_gt h.2.1
    have h1 : ψ (z, max 1 y) = max 1 y := hfix _ fun h => (le_max_left 1 y).not_gt h.2.2
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (f := fun t => ψ (z, t))
      ((min_le_right 0 y).trans (le_max_right 1 y)) (by fun_prop)
      ⟨h0.trans_le (min_le_right 0 y), (le_max_right 1 y).trans_eq h1.symm⟩
    exact ⟨(z, t), Prod.ext rfl ht⟩

namespace DiskCob3

open EmbeddedCob3 (stack)
open CylinderCobordism (solidCylinder)

/-- The surface `C` is vertical over the points of the disc off `V`. -/
def IsVerticalOff (V : Set ℂ) (C : Set (ℂ × ℝ)) : Prop :=
  ∀ z ∉ V, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (z, s) ∈ C → (z, t) ∈ C

variable {B : Set ℂ} {S S₁ S₂ T : DiskCob3 B} {C C' D D' : Set (ℂ × ℝ)} {V V' : Set ℂ}

/-- Near the top and near the bottom a cobordism is vertical. -/
theorem IsCobordism.exists_ends (hC : IsCobordism S S₁ C) : ∃ ε > 0, ε ≤ 1 / 2 ∧
    (∀ z t, 1 - ε ≤ t → t ≤ 1 → ((z, t) ∈ C ↔ z ∈ S.curve)) ∧
      ∀ z t, 0 ≤ t → t ≤ ε → ((z, t) ∈ C ↔ z ∈ S₁.curve) := by
  obtain ⟨ε, hε, h⟩ := hC.exists_top
  obtain ⟨ε', hε', h'⟩ := hC.exists_bottom
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hε hε')
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hδ'
  exact ⟨min δ (1 / 2), lt_min hδ (by norm_num), min_le_right _ _,
    fun z t ht ht' => h z t (by linarith [min_le_left δ (1 / 2)]) ht',
    fun z t ht ht' => h' z t ht (by linarith [min_le_left δ (1 / 2)])⟩

/-- Over the points where a cobordism is vertical, all its levels are its edges. -/
theorem IsCobordism.mem_iff_of_isVerticalOff (hC : IsCobordism S S₁ C) (vC : IsVerticalOff V C)
    {z : ℂ} (hz : z ∉ V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((z, t) ∈ C ↔ z ∈ S.curve) ∧ ((z, t) ∈ C ↔ z ∈ S₁.curve) := by
  obtain ⟨ε, hε, -, ht', hb⟩ := hC.exists_ends
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [← ht' z 1 (by linarith) le_rfl, ← hb z 0 le_rfl hε.le]
  exact ⟨⟨vC z hz _ ht _ h1, vC z hz _ h1 _ ht⟩, ⟨vC z hz _ ht _ h0, vC z hz _ h0 _ ht⟩⟩

/-- Over the points where a cobordism is vertical, its two edges are the same. -/
theorem IsCobordism.mem_curve_iff_of_isVerticalOff (hC : IsCobordism S S₁ C)
    (vC : IsVerticalOff V C) {z : ℂ} (hz : z ∉ V) : z ∈ S.curve ↔ z ∈ S₁.curve :=
  have h := hC.mem_iff_of_isVerticalOff vC hz (t := 0) ⟨le_rfl, zero_le_one⟩
  h.1.symm.trans h.2

/-- Where the lower cobordism is vertical, the stack is the upper one, moved up. -/
theorem mem_stack_iff_upper (hC : IsCobordism S S₁ C) (hD : IsCobordism S₁ T D) {z : ℂ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (z, s) ∈ D → (z, t) ∈ D) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (z, t) ∈ stack C D ↔ (z, max 0 (2 * t - 1)) ∈ C := by
  obtain ⟨ε, hε, -, -, hb⟩ := hC.exists_ends
  obtain ⟨ε', hε', -, ht', -⟩ := hD.exists_ends
  have h1 : (z, 1) ∈ D ↔ (z, 0) ∈ C :=
    (ht' z 1 (by linarith) le_rfl).trans (hb z 0 le_rfl hε.le).symm
  have ht1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases lt_trichotomy t (1 / 2) with h2 | rfl | h2
  · have h3 : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
    rw [EmbeddedCob3.mem_stack_of_lt hC.subset_solidCylinder h2, max_eq_left (by linarith), ← h1]
    exact ⟨h _ h3 _ ht1, h _ ht1 _ h3⟩
  · rw [EmbeddedCob3.mem_stack]
    norm_num
    exact h1.1
  · rw [EmbeddedCob3.mem_stack_of_gt hD.subset_solidCylinder h2, max_eq_right (by linarith)]

/-- Where the upper cobordism is vertical, the stack is the lower one, moved down. -/
theorem mem_stack_iff_lower (hC : IsCobordism S S₁ C) (hD : IsCobordism S₁ T D) {z : ℂ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (z, s) ∈ C → (z, t) ∈ C) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (z, t) ∈ stack C D ↔ (z, min 1 (2 * t)) ∈ D := by
  obtain ⟨ε, hε, -, -, hb⟩ := hC.exists_ends
  obtain ⟨ε', hε', -, ht', -⟩ := hD.exists_ends
  have h1 : (z, 1) ∈ D ↔ (z, 0) ∈ C :=
    (ht' z 1 (by linarith) le_rfl).trans (hb z 0 le_rfl hε.le).symm
  have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rcases lt_trichotomy t (1 / 2) with h2 | rfl | h2
  · rw [EmbeddedCob3.mem_stack_of_lt hC.subset_solidCylinder h2, min_eq_right (by linarith)]
  · rw [EmbeddedCob3.mem_stack]
    norm_num
    exact h1.2
  · have h3 : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    rw [EmbeddedCob3.mem_stack_of_gt hD.subset_solidCylinder h2, min_eq_left (by linarith), h1]
    exact ⟨h _ h3 _ ht0, h _ ht0 _ h3⟩

/-- Near the wall a cobordism is vertical. -/
theorem IsCobordism.exists_wall (hC : IsCobordism S S₁ C) : ∃ r < 1, ∀ z : ℂ, r < ‖z‖ →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (z, s) ∈ C → (z, t) ∈ C := by
  obtain ⟨r, hr, h⟩ := hC.exists_radial
  refine ⟨r, hr, fun z hz s hs t ht hzs => ?_⟩
  have hz' := (EmbeddedCob3.mem_solidCylinder.1 (hC.subset_solidCylinder hzs)).1
  exact (h z t hz hz' ht.1 ht.2).2 ((h z s hz hz' hs.1 hs.2).1 hzs)

/-- **Cobordisms over disjoint parts of the disc commute.** The cobordisms `C` and `C'` are vertical
off `V` and agree over `V`, and `D` and `D'` are vertical off `V'` and agree over `V'`. -/
theorem isotopic_stack_comm (hV : IsClosed V) (hV' : IsClosed V') (hd : Disjoint V V')
    (hC : IsCobordism S S₁ C) (hD : IsCobordism S₁ T D) (hD' : IsCobordism S S₂ D')
    (hC' : IsCobordism S₂ T C') (vC : IsVerticalOff V C) (vC' : IsVerticalOff V C')
    (vD : IsVerticalOff V' D) (vD' : IsVerticalOff V' D')
    (hCC' : ∀ z ∈ V, ∀ t, (z, t) ∈ C ↔ (z, t) ∈ C')
    (hDD' : ∀ z ∈ V', ∀ t, (z, t) ∈ D ↔ (z, t) ∈ D') :
    Isotopic (stack C D) (stack D' C') := by
  obtain ⟨ε₁, hε₁, hε₁', ht₁, hb₁⟩ := hC.exists_ends
  obtain ⟨ε₂, hε₂, -, ht₂, hb₂⟩ := hD.exists_ends
  obtain ⟨φ, hφ, hmono, hfix, hφ'⟩ := exists_lowering (lt_min hε₁ hε₂)
    ((min_le_left ε₁ ε₂).trans hε₁')
  have hεl := min_le_left ε₁ ε₂
  have hεr := min_le_right ε₁ ε₂
  obtain ⟨r₁, hr₁, w₁⟩ := hC.exists_wall
  obtain ⟨r₂, hr₂, w₂⟩ := hD.exists_wall
  obtain ⟨r₃, hr₃, w₃⟩ := hC'.exists_wall
  obtain ⟨r₄, hr₄, w₄⟩ := hD'.exists_wall
  obtain ⟨r, hr, hr1⟩ := exists_between (max_lt (max_lt hr₁ hr₂) (max_lt hr₃ hr₄))
  obtain ⟨hr12, hr34⟩ := max_lt_iff.1 hr
  obtain ⟨hr₁, hr₂⟩ := max_lt_iff.1 hr12
  obtain ⟨hr₃, hr₄⟩ := max_lt_iff.1 hr34
  obtain ⟨u, hu0, hu1, hu⟩ := exists_continuous_zero_one_of_isClosed hV hV' hd
  -- the heights
  let c : ℂ → ℝ := fun z => max 0 (min 1 ((1 - ‖z‖) / (1 - r)))
  have hc : Continuous c := by fun_prop
  have hc0 : ∀ z, 0 ≤ c z := fun z => le_max_left _ _
  have hc1 : ∀ z, c z ≤ 1 := fun z => max_le zero_le_one (min_le_left _ _)
  let ψ : ℂ × ℝ → ℝ := fun p => (1 - c p.1) * p.2 + (c p.1 * (1 - u p.1) * φ p.2 +
    c p.1 * u p.1 * (1 - φ (1 - p.2)))
  have hψ : Continuous ψ := by fun_prop
  have hψmono : ∀ z, StrictMono fun t => ψ (z, t) := fun z s t hst => by
    have h1 := hmono hst
    have h2 := hmono (sub_lt_sub_left hst 1)
    obtain ⟨m, hm, hm'⟩ := exists_between (lt_min (sub_pos.2 hst)
      (lt_min (sub_pos.2 h1) (sub_pos.2 h2)))
    obtain ⟨h3, h4⟩ := lt_min_iff.1 hm'
    obtain ⟨h4, h5⟩ := lt_min_iff.1 h4
    have h6 := mul_le_mul_of_nonneg_left h3.le (sub_nonneg.2 (hc1 z))
    have h7 := mul_le_mul_of_nonneg_left h4.le (mul_nonneg (hc0 z) (sub_nonneg.2 (hu z).2))
    have h8 := mul_le_mul_of_nonneg_left h5.le (mul_nonneg (hc0 z) (hu z).1)
    change (1 - c z) * s + (c z * (1 - u z) * φ s + c z * u z * (1 - φ (1 - s))) <
      (1 - c z) * t + (c z * (1 - u z) * φ t + c z * u z * (1 - φ (1 - t)))
    nlinarith
  have hψfix : ∀ p ∉ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1, ψ p = p.2 := by
    rintro ⟨z, t⟩ hp
    change (1 - c z) * t + (c z * (1 - u z) * φ t + c z * u z * (1 - φ (1 - t))) = t
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · have ht : t ∉ Ioo (0 : ℝ) 1 := fun ht => hp ⟨hz, ht⟩
      rw [hfix t ht, hfix (1 - t) fun ht' => ht ⟨by linarith [ht'.2], by linarith [ht'.1]⟩]
      ring
    · have : c z = 0 := by
        rw [mem_ball_zero_iff, not_lt] at hz
        exact max_eq_left ((min_le_right _ _).trans
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
      rw [this]
      ring
  have hψI : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, ψ (z, t) ∈ Icc (0 : ℝ) 1 := fun z t ht => by
    have h0 : ψ (z, 0) ≤ ψ (z, t) := (hψmono z).monotone ht.1
    have h1 : ψ (z, t) ≤ ψ (z, 1) := (hψmono z).monotone ht.2
    rw [hψfix (z, 0) fun h => lt_irrefl _ h.2.1] at h0
    rw [hψfix (z, 1) fun h => lt_irrefl _ h.2.2] at h1
    exact ⟨h0, h1⟩
  have hcr : ∀ z, ‖z‖ ≤ r → c z = 1 := fun z hz => by
    have h1 : 1 ≤ (1 - ‖z‖) / (1 - r) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    exact (max_eq_right (le_min zero_le_one (zero_le_one.trans h1))).trans (min_eq_left h1)
  obtain ⟨h, hh⟩ := exists_fibrewise hψ hψmono hψfix
  have hfixh : ∀ p ∉ openCylinder, h p = p := fun p hp =>
    (hh p).trans (Prod.ext rfl (hψfix p fun h => hp (mem_interior_solidCylinder.2
      ⟨mem_ball_zero_iff.1 h.1, h.2⟩)))
  have key : ∀ p, h p ∈ stack D' C' ↔ p ∈ stack C D := by
    rintro ⟨z, t⟩
    by_cases hp : (z, t) ∈ solidCylinder
    · have ht : t ∈ Icc (0 : ℝ) 1 := hp.2
      have ht' := hψI z t ht
      have hI : ∀ x : ℝ, x ≤ 1 → max 0 x ∈ Icc (0 : ℝ) 1 := fun x hx =>
        ⟨le_max_left _ _, max_le zero_le_one hx⟩
      have hI' : ∀ x : ℝ, 0 ≤ x → min 1 x ∈ Icc (0 : ℝ) 1 := fun x hx =>
        ⟨le_min zero_le_one hx, min_le_left _ _⟩
      rw [hh]
      by_cases hz : r < ‖z‖ ∨ z ∉ V ∧ z ∉ V'
      · -- all four are vertical
        have v₁ := hz.elim (fun h => w₁ z (hr₁.trans h)) fun h => vC z h.1
        have v₂ := hz.elim (fun h => w₂ z (hr₂.trans h)) fun h => vD z h.2
        have v₃ := hz.elim (fun h => w₃ z (hr₃.trans h)) fun h => vC' z h.1
        have v₄ := hz.elim (fun h => w₄ z (hr₄.trans h)) fun h => vD' z h.2
        have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
        have h2 := hI (2 * t - 1) (by linarith [ht.2])
        have h3 := hI (2 * ψ (z, t) - 1) (by linarith [ht'.2])
        rw [mem_stack_iff_upper hD' hC' v₃ ht', mem_stack_iff_upper hC hD v₂ ht]
        have h4 : (z, 1) ∈ C ↔ (z, 1) ∈ D' := by
          obtain ⟨_, h, -, h', -⟩ := hC.exists_ends
          obtain ⟨_, k, -, k', -⟩ := hD'.exists_ends
          rw [h' z 1 (by linarith) le_rfl, k' z 1 (by linarith) le_rfl]
        exact ⟨fun h => v₁ _ h1 _ h2 (h4.2 (v₄ _ h3 _ h1 h)),
          fun h => v₄ _ h1 _ h3 (h4.1 (v₁ _ h2 _ h1 h))⟩
      · rw [not_or, not_lt, not_and_or, not_not, not_not] at hz
        obtain ⟨hzr, hz | hz⟩ := hz
        · -- over `V` the upper half is moved down
          have hz' : z ∉ V' := disjoint_left.1 hd hz
          have h1 : ψ (z, t) = φ t := by
            change (1 - c z) * t + (c z * (1 - u z) * φ t + c z * u z * (1 - φ (1 - t))) = φ t
            rw [hcr z hzr, hu0 hz, Pi.zero_apply]
            ring
          rw [mem_stack_iff_lower hD' hC' (vD' z hz') ht', mem_stack_iff_upper hC hD (vD z hz') ht,
            ← hCC' z hz, h1]
          have h2 := hI (2 * t - 1) (by linarith [ht.2])
          have h3 := hI' (2 * φ t) (by linarith [h1 ▸ ht'.1])
          rcases hφ' t ht with h | ⟨h, h'⟩ | ⟨h, h'⟩
          · rw [h]
          · rw [hb₁ z _ h3.1 (h'.trans hεl), hb₁ z _ h2.1 (h.trans hεl)]
          · rw [ht₁ z _ (by linarith) h3.2, ht₁ z _ (by linarith) h2.2]
        · -- over `V'` the lower half is moved up
          have hz' : z ∉ V := disjoint_right.1 hd hz
          have h1 : ψ (z, t) = 1 - φ (1 - t) := by
            change (1 - c z) * t + (c z * (1 - u z) * φ t + c z * u z * (1 - φ (1 - t))) = _
            rw [hcr z hzr, hu1 hz, Pi.one_apply]
            ring
          have e1 : min 1 (2 * t) = 1 - max 0 (2 * (1 - t) - 1) := by
            rw [← min_sub_sub_left]
            congr 1 <;> ring
          have e2 : max 0 (2 * (1 - φ (1 - t)) - 1) = 1 - min 1 (2 * φ (1 - t)) := by
            rw [← max_sub_sub_left]
            congr 1 <;> ring
          rw [mem_stack_iff_upper hD' hC' (vC' z hz') ht', mem_stack_iff_lower hC hD (vC z hz') ht,
            ← hDD' z hz, h1, e1, e2]
          have h2 := hI (2 * (1 - t) - 1) (by linarith [ht.1])
          have h3 := hI' (2 * φ (1 - t)) (by linarith [h1 ▸ ht'.2])
          rcases hφ' (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ with h | ⟨h, h'⟩ | ⟨h, h'⟩
          · rw [h]
          · rw [ht₂ z _ (by linarith) (by linarith [h3.1]),
              ht₂ z _ (by linarith) (by linarith [h2.1])]
          · rw [hb₂ z _ (by linarith [h3.2]) (by linarith),
              hb₂ z _ (by linarith [h2.2]) (by linarith)]
    · have h1 : (z, t) ∉ openCylinder := fun h => hp (openCylinder_subset h)
      rw [hfixh _ h1]
      exact iff_of_false (fun h' => hp ((hD'.stack hC').subset_solidCylinder h'))
        fun h' => hp ((hC.stack hD).subset_solidCylinder h')
  refine isotopic_iff.2 ⟨h, hfixh, ?_⟩
  ext p
  rw [← h.apply_symm_apply p, key, h.injective.mem_set_image]

/-- **Cobordisms over disjoint parts of the disc commute**, as morphisms. -/
theorem homMk_comp_homMk_comm (hV : IsClosed V) (hV' : IsClosed V') (hd : Disjoint V V')
    (hC : IsCobordism S S₁ C) (hD : IsCobordism S₁ T D) (hD' : IsCobordism S S₂ D')
    (hC' : IsCobordism S₂ T C') (vC : IsVerticalOff V C) (vC' : IsVerticalOff V C')
    (vD : IsVerticalOff V' D) (vD' : IsVerticalOff V' D')
    (hCC' : ∀ z ∈ V, ∀ t, (z, t) ∈ C ↔ (z, t) ∈ C')
    (hDD' : ∀ z ∈ V', ∀ t, (z, t) ∈ D ↔ (z, t) ∈ D') :
    homMk C hC ≫ homMk D hD = homMk D' hD' ≫ homMk C' hC' := by
  rw [homMk_comp_homMk, homMk_comp_homMk, homMk_eq_homMk]
  exact isotopic_stack_comm hV hV' hd hC hD hD' hC' vC vC' vD vD' hCC' hDD'

/-! ### Patching -/

section Patch

variable {O₁ O₂ : Set ℂ} {T₁ T₂ : DiskCob3 B} {C₁ C₂ : Set (ℂ × ℝ)}

/-- Two smoothings that agree where two open sets overlap form a smoothing. -/
theorem exists_patch (h₁ : IsOpen O₁) (h₂ : IsOpen O₂) (hO : O₁ ∪ O₂ = univ)
    (h : ∀ z ∈ O₁ ∩ O₂, z ∈ S₁.curve ↔ z ∈ S₂.curve) : ∃ S : DiskCob3 B,
      (∀ z ∈ O₁, z ∈ S.curve ↔ z ∈ S₁.curve) ∧ ∀ z ∈ O₂, z ∈ S.curve ↔ z ∈ S₂.curve := by
  let A : Set ℂ := S₁.curve ∩ O₁ ∪ S₂.curve ∩ O₂
  have e₁ : ∀ z ∈ O₁, z ∈ A ↔ z ∈ S₁.curve := fun z hz =>
    ⟨fun h' => h'.elim And.left fun h' => (h z ⟨hz, h'.2⟩).2 h'.1, fun h' => Or.inl ⟨h', hz⟩⟩
  have e₂ : ∀ z ∈ O₂, z ∈ A ↔ z ∈ S₂.curve := fun z hz =>
    ⟨fun h' => h'.elim (fun h' => (h z ⟨h'.2, hz⟩).1 h'.1) And.left, fun h' => Or.inr ⟨h', hz⟩⟩
  have hz : ∀ z, z ∈ O₁ ∨ z ∈ O₂ := fun z => hO.ge (mem_univ z)
  refine ⟨⟨A, isSmoothing_of_radial S₁.finite S₁.subset_sphere ?_
    (union_subset (inter_subset_left.trans S₁.subset_closedBall)
      (inter_subset_left.trans S₂.subset_closedBall)) ?_ fun z hzA hz1 => ?_⟩, e₁, e₂⟩
  · have : Aᶜ = O₁ ∩ S₁.curveᶜ ∪ O₂ ∩ S₂.curveᶜ := by
      ext z
      constructor
      · exact fun h' => (hz z).imp (fun hz => ⟨hz, fun h1 => h' ((e₁ z hz).2 h1)⟩)
          fun hz => ⟨hz, fun h1 => h' ((e₂ z hz).2 h1)⟩
      · rintro (h' | h')
        exacts [fun h1 => h'.2 ((e₁ z h'.1).1 h1), fun h1 => h'.2 ((e₂ z h'.1).1 h1)]
    rw [← isOpen_compl_iff, this]
    exact (h₁.inter S₁.isCompact.isClosed.isOpen_compl).union
      (h₂.inter S₂.isCompact.isClosed.isOpen_compl)
  · obtain ⟨r₁, hr₁, k₁⟩ := exists_radial S₁
    obtain ⟨r₂, hr₂, k₂⟩ := exists_radial S₂
    refine ⟨max r₁ r₂, max_lt hr₁ hr₂, fun z hr hz1 => ?_⟩
    obtain ⟨hr₁, hr₂⟩ := max_lt_iff.1 hr
    rcases hz z with hz | hz
    exacts [(e₁ z hz).trans (k₁ z hr₁ hz1), (e₂ z hz).trans (k₂ z hr₂ hz1)]
  · rcases hz z with hz | hz
    · refine (S₁.isFlat z ((e₁ z hz).1 hzA) hz1).of_inter_eq h₁ hz ?_
      ext w
      exact and_congr_left fun hw => (e₁ w hw).symm
    · refine (S₂.isFlat z ((e₂ z hz).1 hzA) hz1).of_inter_eq h₂ hz ?_
      ext w
      exact and_congr_left fun hw => (e₂ w hw).symm

/-- A surface that is a cobordism over each of two open sets is a cobordism. -/
theorem IsCobordism.patch (h₁ : IsOpen O₁) (h₂ : IsOpen O₂) (hO : O₁ ∪ O₂ = univ)
    (hC₁ : IsCobordism S₁ T₁ C₁) (hC₂ : IsCobordism S₂ T₂ C₂)
    (e₁ : ∀ z ∈ O₁, (z ∈ S.curve ↔ z ∈ S₁.curve) ∧ (z ∈ T.curve ↔ z ∈ T₁.curve) ∧
      ∀ t, (z, t) ∈ C ↔ (z, t) ∈ C₁)
    (e₂ : ∀ z ∈ O₂, (z ∈ S.curve ↔ z ∈ S₂.curve) ∧ (z ∈ T.curve ↔ z ∈ T₂.curve) ∧
      ∀ t, (z, t) ∈ C ↔ (z, t) ∈ C₂) : IsCobordism S T C := by
  have hz : ∀ z, z ∈ O₁ ∨ z ∈ O₂ := fun z => hO.ge (mem_univ z)
  refine .of_radial ?_ ?_ ?_ ?_ ?_ ?_
  · have : Cᶜ = O₁ ×ˢ univ ∩ C₁ᶜ ∪ O₂ ×ˢ univ ∩ C₂ᶜ := by
      ext ⟨z, t⟩
      constructor
      · exact fun h' => (hz z).imp
          (fun hz => ⟨⟨hz, trivial⟩, fun h1 => h' (((e₁ z hz).2.2 t).2 h1)⟩)
          fun hz => ⟨⟨hz, trivial⟩, fun h1 => h' (((e₂ z hz).2.2 t).2 h1)⟩
      · rintro (h' | h')
        exacts [fun h1 => h'.2 (((e₁ z h'.1.1).2.2 t).1 h1),
          fun h1 => h'.2 (((e₂ z h'.1.1).2.2 t).1 h1)]
    rw [← isOpen_compl_iff, this]
    exact ((h₁.prod isOpen_univ).inter hC₁.isCompact.isClosed.isOpen_compl).union
      ((h₂.prod isOpen_univ).inter hC₂.isCompact.isClosed.isOpen_compl)
  · rintro ⟨z, t⟩ h
    rcases hz z with hz | hz
    exacts [hC₁.subset_solidCylinder (((e₁ z hz).2.2 t).1 h),
      hC₂.subset_solidCylinder (((e₂ z hz).2.2 t).1 h)]
  · obtain ⟨ε₁, hε₁, k₁⟩ := hC₁.exists_top
    obtain ⟨ε₂, hε₂, k₂⟩ := hC₂.exists_top
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun z t ht ht' => ?_⟩
    have h1 := min_le_left ε₁ ε₂
    have h2 := min_le_right ε₁ ε₂
    rcases hz z with hz | hz
    · rw [(e₁ z hz).2.2, (e₁ z hz).1, k₁ z t (by linarith) ht']
    · rw [(e₂ z hz).2.2, (e₂ z hz).1, k₂ z t (by linarith) ht']
  · obtain ⟨ε₁, hε₁, k₁⟩ := hC₁.exists_bottom
    obtain ⟨ε₂, hε₂, k₂⟩ := hC₂.exists_bottom
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun z t ht ht' => ?_⟩
    have h1 := min_le_left ε₁ ε₂
    have h2 := min_le_right ε₁ ε₂
    rcases hz z with hz | hz
    · rw [(e₁ z hz).2.2, (e₁ z hz).2.1, k₁ z t ht (by linarith)]
    · rw [(e₂ z hz).2.2, (e₂ z hz).2.1, k₂ z t ht (by linarith)]
  · obtain ⟨r₁, hr₁, k₁⟩ := hC₁.exists_radial
    obtain ⟨r₂, hr₂, k₂⟩ := hC₂.exists_radial
    refine ⟨max r₁ r₂, max_lt hr₁ hr₂, fun z t hr hz1 ht ht' => ?_⟩
    obtain ⟨hr₁, hr₂⟩ := max_lt_iff.1 hr
    rcases hz z with hz | hz
    exacts [((e₁ z hz).2.2 t).trans (k₁ z t hr₁ hz1 ht ht'),
      ((e₂ z hz).2.2 t).trans (k₂ z t hr₂ hz1 ht ht')]
  · rintro ⟨z, t⟩ h hp
    rcases hz z with hz | hz
    · refine (hC₁.isFlat _ (((e₁ z hz).2.2 t).1 h) hp).of_inter_eq (h₁.prod isOpen_univ)
        ⟨hz, trivial⟩ ?_
      ext ⟨w, s⟩
      exact and_congr_left fun hw => ((e₁ w hw.1).2.2 s).symm
    · refine (hC₂.isFlat _ (((e₂ z hz).2.2 t).1 h) hp).of_inter_eq (h₂.prod isOpen_univ)
        ⟨hz, trivial⟩ ?_
      ext ⟨w, s⟩
      exact and_congr_left fun hw => ((e₂ w hw.1).2.2 s).symm

/-- Two cobordisms that agree where two open sets overlap form a cobordism. -/
theorem IsCobordism.exists_patch (h₁ : IsOpen O₁) (h₂ : IsOpen O₂) (hO : O₁ ∪ O₂ = univ)
    (hC₁ : IsCobordism S₁ T₁ C₁) (hC₂ : IsCobordism S₂ T₂ C₂)
    (h : ∀ z ∈ O₁ ∩ O₂, ∀ t, (z, t) ∈ C₁ ↔ (z, t) ∈ C₂)
    (e₁ : ∀ z ∈ O₁, (z ∈ S.curve ↔ z ∈ S₁.curve) ∧ (z ∈ T.curve ↔ z ∈ T₁.curve))
    (e₂ : ∀ z ∈ O₂, (z ∈ S.curve ↔ z ∈ S₂.curve) ∧ (z ∈ T.curve ↔ z ∈ T₂.curve)) :
    ∃ C, IsCobordism S T C ∧ (∀ z ∈ O₁, ∀ t, (z, t) ∈ C ↔ (z, t) ∈ C₁) ∧
      ∀ z ∈ O₂, ∀ t, (z, t) ∈ C ↔ (z, t) ∈ C₂ := by
  let A : Set (ℂ × ℝ) := C₁ ∩ Prod.fst ⁻¹' O₁ ∪ C₂ ∩ Prod.fst ⁻¹' O₂
  have k₁ : ∀ z ∈ O₁, ∀ t, (z, t) ∈ A ↔ (z, t) ∈ C₁ := fun z hz t =>
    ⟨fun h' => h'.elim And.left fun h' => (h z ⟨hz, h'.2⟩ t).2 h'.1, fun h' => Or.inl ⟨h', hz⟩⟩
  have k₂ : ∀ z ∈ O₂, ∀ t, (z, t) ∈ A ↔ (z, t) ∈ C₂ := fun z hz t =>
    ⟨fun h' => h'.elim (fun h' => (h z ⟨h'.2, hz⟩ t).1 h'.1) And.left, fun h' => Or.inr ⟨h', hz⟩⟩
  exact ⟨A, .patch h₁ h₂ hO hC₁ hC₂ (fun z hz => ⟨(e₁ z hz).1, (e₁ z hz).2, k₁ z hz⟩)
    fun z hz => ⟨(e₂ z hz).1, (e₂ z hz).2, k₂ z hz⟩, k₁, k₂⟩

end Patch

/-- Two cobordisms from one smoothing that are vertical off disjoint closed parts of the disc are
two sides of a square: each of them is continued by the other one. -/
theorem IsCobordism.exists_square (hV : IsClosed V) (hV' : IsClosed V') (hd : Disjoint V V')
    (hC : IsCobordism S S₁ C) (hD' : IsCobordism S S₂ D') (vC : IsVerticalOff V C)
    (vD' : IsVerticalOff V' D') :
    ∃ (T : DiskCob3 B) (C' D : Set (ℂ × ℝ)), (∀ z ∉ V', z ∈ T.curve ↔ z ∈ S₁.curve) ∧
      (∀ z ∉ V, z ∈ T.curve ↔ z ∈ S₂.curve) ∧ IsCobordism S₂ T C' ∧ IsCobordism S₁ T D ∧
        IsVerticalOff V C' ∧ IsVerticalOff V' D ∧ (∀ z ∈ V, ∀ t, (z, t) ∈ C ↔ (z, t) ∈ C') ∧
          ∀ z ∈ V', ∀ t, (z, t) ∈ D ↔ (z, t) ∈ D' := by
  have e₁ : ∀ z ∉ V, z ∈ S.curve ↔ z ∈ S₁.curve := fun z =>
    hC.mem_curve_iff_of_isVerticalOff vC
  have e₂ : ∀ z ∉ V', z ∈ S.curve ↔ z ∈ S₂.curve := fun z =>
    hD'.mem_curve_iff_of_isVerticalOff vD'
  have hO : V'ᶜ ∪ Vᶜ = univ := by
    rw [← compl_inter, hd.symm.inter_eq, compl_empty]
  obtain ⟨T, hT₁, hT₂⟩ := DiskCob3.exists_patch hV'.isOpen_compl hV.isOpen_compl hO
    fun z hz => (e₁ z hz.2).symm.trans (e₂ z hz.1)
  have q₁ : ∀ z ∈ V'ᶜ ∩ Vᶜ, ∀ t, (z, t) ∈ C ↔ (z, t) ∈ EmbeddedCob3.curtain S₂.curve := by
    intro z hz t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rw [(hC.mem_iff_of_isVerticalOff vC hz.2 ht).1, e₂ z hz.1]
      exact (and_iff_left ht).symm
    · exact iff_of_false (fun h => ht (hC.subset_solidCylinder h).2) fun h => ht h.2
  have q₂ : ∀ z ∈ V'ᶜ ∩ Vᶜ, ∀ t, (z, t) ∈ EmbeddedCob3.curtain S₁.curve ↔ (z, t) ∈ D' := by
    intro z hz t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rw [(hD'.mem_iff_of_isVerticalOff vD' hz.1 ht).1, e₁ z hz.2]
      exact and_iff_left ht
    · exact iff_of_false (fun h => ht h.2) fun h => ht (hD'.subset_solidCylinder h).2
  obtain ⟨C', hC', hC'₁, hC'₂⟩ := IsCobordism.exists_patch (S := S₂) (T := T) hV'.isOpen_compl
    hV.isOpen_compl hO hC (isCobordism_curtain S₂) q₁ (fun z hz => ⟨(e₂ z hz).symm, hT₁ z hz⟩)
    fun z hz => ⟨Iff.rfl, hT₂ z hz⟩
  obtain ⟨D, hD, hD₁, hD₂⟩ := IsCobordism.exists_patch (S := S₁) (T := T) hV'.isOpen_compl
    hV.isOpen_compl hO (isCobordism_curtain S₁) hD' q₂ (fun z hz => ⟨Iff.rfl, hT₁ z hz⟩)
    fun z hz => ⟨(e₁ z hz).symm, hT₂ z hz⟩
  exact ⟨T, C', D, hT₁, hT₂, hC', hD,
    fun z hz s hs t ht h => (hC'₂ z hz t).2 ⟨((hC'₂ z hz s).1 h).1, ht⟩,
    fun z hz s hs t ht h => (hD₁ z hz t).2 ⟨((hD₁ z hz s).1 h).1, ht⟩,
    fun z hz t => (hC'₁ z (disjoint_left.1 hd hz) t).symm,
    fun z hz t => hD₂ z (disjoint_right.1 hd hz) t⟩

end DiskCob3

end BarNatan
