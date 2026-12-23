/-
One side of the simple knot: all loops are products of the core loop and the loop round the chord.
-/
import Canon.Lemmas.FloerApplications.LensSpace.BergeGroup.SideGeneration

/-!
# The loops of one side

Two short accesses to one point of the side differ by the core loop and the loop round the chord.
Every path of the side is cut into pieces over boxes of coordinates on which the accesses form a
continuous family, so the loop it closes with two accesses is a product of these two loops.

## Main results

* `FarFloer.LensBerge.Datum.loopClass_admissible_mem`: two short accesses to one point.
* `FarFloer.LensBerge.Datum.loopClass_trans_mem_of_path`: a path of the side between accesses.
* `FarFloer.LensBerge.Datum.exists_admissible`: every point of the side has a short access.
-/

open Set Real unitInterval
open scoped Topology

noncomputable section

namespace FarFloer.LensBerge

/-- Turns compose. -/
theorem deck_mul_deck_neg (p : ℕ) (q M : ℤ) : deck p q M * deck p q (-M) = 1 := by
  rw [deck, deck, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast
  ring

namespace Datum

variable {L : Type} [TopologicalSpace L] {d : Datum} {f : S3 → L}
  (hf : IsQuotientProjection d.p d.q f)
include hf

omit hf [TopologicalSpace L] in
/-- Two segments of good pairs with a common end cover the segment between their other ends. -/
theorem sideGood_hull {a a' c₁ A : ℝ} {ζ : ℂ} (h : ∀ A ∈ uIcc a c₁, (A, ζ) ∈ d.sideGood f)
    (h' : ∀ A ∈ uIcc a' c₁, (A, ζ) ∈ d.sideGood f)
    (hA : A ∈ Icc (min (min a a') c₁) (max (max a a') c₁)) : (A, ζ) ∈ d.sideGood f := by
  by_cases h1 : A ∈ uIcc a c₁
  · exact h A h1
  · refine h' A ?_
    simp only [uIcc, mem_Icc, min_le_iff, le_max_iff] at hA h1 ⊢
    grind

/-- Two short accesses over angles on either side of `0` to one point differ by the generators. -/
theorem loopClass_centred_mem {H : Subgroup (FundamentalGroup (d.Exterior f) (d.base hf))}
    (hm : d.meridianClass hf ∈ H) {a a' : ℝ} {c : ℝ × ℂ} (ha : a ∈ Ioo (-(2 * π / d.p)) 0)
    (ha' : a' ∈ Ioo 0 (2 * π / d.p)) (hs : ∀ A ∈ uIcc a c.1, (A, c.2) ∈ d.sideGood f)
    (hs' : ∀ A ∈ uIcc a' c.1, (A, c.2) ∈ d.sideGood f) {y : d.Exterior f}
    (hy : (y : L) = f (sidePoint c)) (h : d.IsAccess f a c) (h' : d.IsAccess f a' c) :
    loopClass (d.accessClass hf h' hy) (d.accessClass hf h hy) ∈ H := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  have hj : ∃ j : ℤ, a ∈ Ioo (2 * π * j / d.p) (2 * π * (j + 1) / d.p) :=
    ⟨-1, by simpa [neg_div] using ha.1, by simpa using ha.2⟩
  have hj' : ∃ j : ℤ, a' ∈ Ioo (2 * π * j / d.p) (2 * π * (j + 1) / d.p) :=
    ⟨0, by simpa using ha'.1, by simpa using ha'.2⟩
  have hgood : ∀ A ∈ Icc (min (min a a') c.1) (max (max a a') c.1), (A, c.2) ∈ d.sideGood f :=
    fun A hA => sideGood_hull hs hs' hA
  have hlo : min (min a a') c.1 ≤ a ∧ min (min a a') c.1 ≤ a' ∧ min (min a a') c.1 ≤ c.1 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have hhi : a ≤ max (max a a') c.1 ∧ a' ≤ max (max a a') c.1 ∧ c.1 ≤ max (max a a') c.1 :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  -- move the end to `A = 0`
  let c₁ : C(I, ℝ × ℂ) := ⟨fun t => (c.1 + t * (0 - c.1), c.2), by fun_prop⟩
  have hc₁ : ∀ t, (c₁ t).1 ∈ Icc (min (min a a') c.1) (max (max a a') c.1) := fun t =>
    (convex_Icc _ _).add_smul_sub_mem ⟨hlo.2.2, hhi.2.2⟩
      ⟨hlo.1.trans ha.2.le, ha'.1.le.trans hhi.2.1⟩ t.2
  have hsub : ∀ t, ∀ x ∈ Icc (min (min a a') c.1) (max (max a a') c.1),
      ∀ A ∈ uIcc x (c₁ t).1, (A, (c₁ t).2) ∈ d.sideGood f := fun t x hx A hA =>
    hgood A (uIcc_subset_Icc hx (hc₁ t) hA)
  have e₁ := d.loopClass_access_family hf c₁
    (fun t => d.isAccess_of_good hf hj' (hsub t a' ⟨hlo.2.1, hhi.2.1⟩))
    (fun t => d.isAccess_of_good hf hj (hsub t a ⟨hlo.1, hhi.1⟩))
    (fun t => d.notMem_of_sideGood (hgood _ (hc₁ t))) (y := y)
    (y' := ⟨f (sidePoint (c₁ 1)), d.notMem_of_sideGood (hgood _ (hc₁ 1))⟩)
    (by simpa [c₁] using hy) rfl
  rw [d.accessClass_congr hf rfl (show c = c₁ 0 by simp [c₁]) h'
      (d.isAccess_of_good hf hj' (hsub 0 a' ⟨hlo.2.1, hhi.2.1⟩)) hy (by simpa [c₁] using hy),
    d.accessClass_congr hf rfl (show c = c₁ 0 by simp [c₁]) h
      (d.isAccess_of_good hf hj (hsub 0 a ⟨hlo.1, hhi.1⟩)) hy (by simpa [c₁] using hy), e₁]
  have hz : c₁ 1 = (0, c.2) := by simp [c₁]
  -- shrink to `|ζ| ≤ 1`
  let s : I → ℝ := fun t => 1 + t * ((max 1 ‖c.2‖)⁻¹ - 1)
  have hm1 : 1 ≤ max 1 ‖c.2‖ := le_max_left _ _
  have hinv : (max 1 ‖c.2‖)⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ hm1⟩
  have hsI : ∀ t, s t ∈ Icc (0 : ℝ) 1 := fun t => by
    constructor <;> simp only [s] <;> nlinarith [t.2.1, t.2.2, hinv.1, hinv.2]
  let c₂ : C(I, ℝ × ℂ) := ⟨fun t => (0, (s t : ℂ) * c.2), by simp only [s]; fun_prop⟩
  have hgood₂ : ∀ t, ∀ A ∈ Icc (min (min a a') c.1) (max (max a a') c.1),
      (A, (c₂ t).2) ∈ d.sideGood f := by
    intro t A hA
    rcases le_or_gt ‖c.2‖ 1 with hn | hn
    · simpa [c₂, s, max_eq_left hn] using hgood A hA
    · refine d.sideGood_smul (hgood A hA) (hsI t) ?_
      have hm2 : max 1 ‖c.2‖ = ‖c.2‖ := max_eq_right hn.le
      have hi : ‖c.2‖⁻¹ * ‖c.2‖ = 1 := inv_mul_cancel₀ (by linarith)
      simp only [s, hm2]
      nlinarith [t.2.1, t.2.2]
  have h0I : (0 : ℝ) ∈ Icc (min (min a a') c.1) (max (max a a') c.1) :=
    ⟨hlo.1.trans ha.2.le, ha'.1.le.trans hhi.2.1⟩
  have hsub₂ : ∀ t, ∀ x ∈ Icc (min (min a a') c.1) (max (max a a') c.1),
      ∀ A ∈ uIcc x (c₂ t).1, (A, (c₂ t).2) ∈ d.sideGood f := fun t x hx A hA =>
    hgood₂ t A (uIcc_subset_Icc hx h0I hA)
  let y₂ : d.Exterior f := ⟨f (sidePoint (c₂ 1)), d.notMem_of_sideGood (hgood₂ 1 0 h0I)⟩
  have h12 : c₁ 1 = c₂ 0 := by simp [hz, c₂, s]
  have e₂ := d.loopClass_access_family hf c₂
    (fun t => d.isAccess_of_good hf hj' (hsub₂ t a' ⟨hlo.2.1, hhi.2.1⟩))
    (fun t => d.isAccess_of_good hf hj (hsub₂ t a ⟨hlo.1, hhi.1⟩))
    (fun t => d.notMem_of_sideGood (hgood₂ t 0 h0I))
    (y := ⟨f (sidePoint (c₁ 1)), d.notMem_of_sideGood (hgood _ (hc₁ 1))⟩) (y' := y₂)
    (by simp [h12]) rfl
  rw [d.accessClass_congr hf rfl h12 _ (d.isAccess_of_good hf hj' (hsub₂ 0 a' ⟨hlo.2.1, hhi.2.1⟩))
      _ (by simp [h12]),
    d.accessClass_congr hf rfl h12 _ (d.isAccess_of_good hf hj (hsub₂ 0 a ⟨hlo.1, hhi.1⟩))
      _ (by simp [h12]), e₂]
  -- move the angles to `±π/p`
  set ξ := (s 1 : ℂ) * c.2
  have hξ : ‖ξ‖ ≤ 1 := by
    simp only [ξ, s, Icc.coe_one, one_mul, add_sub_cancel, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hinv.1]
    rw [inv_mul_le_iff₀ (by linarith), mul_one]
    exact le_max_right _ _
  have hξ0 : ((0 : ℝ), ξ) ∉ d.sideKnot f := d.notMem_of_sideGood (hgood₂ 1 0 h0I)
  have hpos : 0 < π / d.p := by positivity
  have hπ : π / d.p < 2 * π / d.p := (div_lt_div_iff_of_pos_right hp).2 (by linarith [pi_pos])
  have hx' : ∀ x ∈ uIcc a' (π / d.p), d.IsAccess f x (0, ξ) := fun x hx => by
    have := (convex_Ioo (0 : ℝ) (2 * π / d.p)).ordConnected.uIcc_subset ha' ⟨hpos, hπ⟩ hx
    exact d.isAccess_slice hf this.1.ne' (by rw [abs_of_pos this.1]; exact this.2) hξ hξ0
  have hx : ∀ x ∈ uIcc a (-(π / d.p)), d.IsAccess f x (0, ξ) := fun x hx => by
    have := (convex_Ioo (-(2 * π / d.p)) (0 : ℝ)).ordConnected.uIcc_subset ha
      ⟨by linarith, by linarith⟩ hx
    exact d.isAccess_slice hf this.2.ne (by rw [abs_of_neg this.2]; linarith [this.1]) hξ hξ0
  have hy₂ : ((y₂ : d.Exterior f) : L) = f (sidePoint (0, ξ)) := rfl
  rw [show d.accessClass hf _ _ = _ from d.accessClass_eq_of_segment hf hx' hξ0 hy₂,
    show d.accessClass hf _ _ = _ from d.accessClass_eq_of_segment hf hx hξ0 hy₂]
  exact d.loopClass_slice_mem hf hm hξ hξ0 hy₂ _ _

/-- Short accesses to one pair differ by the generators. -/
theorem loopClass_same_mem {H : Subgroup (FundamentalGroup (d.Exterior f) (d.base hf))}
    (hκ : FundamentalGroup.fromPath (d.coreLoop hf 1) ∈ H) (hm : d.meridianClass hf ∈ H)
    {a a' : ℝ} {c : ℝ × ℂ} (ha : d.Admissible f a c) (ha' : d.Admissible f a' c)
    {y : d.Exterior f} (hy : (y : L) = f (sidePoint c)) :
    loopClass (d.accessClass hf (d.isAccess_of_good hf ha.2.1 ha.2.2) hy)
      (d.accessClass hf (d.isAccess_of_good hf ha'.2.1 ha'.2.2) hy) ∈ H := by
  wlog hle : a ≤ a' generalizing a a'
  · rw [← inv_loopClass]
    exact H.inv_mem (this ha' ha (not_le.1 hle).le)
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  obtain ⟨hw, ⟨j, hj⟩, hs⟩ := ha
  obtain ⟨hw', ⟨j', hj'⟩, hs'⟩ := ha'
  have hwidth : a' - a < 2 * π / d.p := by
    rw [show 2 * π / d.p = π / d.p + π / d.p by ring]
    linarith [(abs_lt.1 hw).1, (abs_lt.1 hw').2]
  have hcmp : j ≤ j' ∧ j' ≤ j + 1 := by
    have hstep : ∀ m n : ℝ, 2 * π * m / d.p < 2 * π * n / d.p ↔ m < n := fun m n => by
      rw [div_lt_div_iff_of_pos_right hp, mul_lt_mul_iff_right₀ (by positivity)]
    have h1 : (j : ℝ) < j' + 1 := (hstep _ _).1 (hj.1.trans_le (hle.trans hj'.2.le))
    have h2 : (j' : ℝ) < j + 2 := (hstep _ _).1 (by
      calc 2 * π * j' / d.p < a' := hj'.1
        _ < a + 2 * π / d.p := by linarith
        _ < 2 * π * (j + 1) / d.p + 2 * π / d.p := by linarith [hj.2]
        _ = 2 * π * (j + 2) / d.p := by ring)
    norm_cast at h1 h2
    omega
  have hc := d.notMem_of_sideGood (hs c.1 right_mem_uIcc)
  rcases hcmp.1.eq_or_lt with rfl | hlt
  · rw [d.accessClass_eq_of_segment hf (fun x hx => d.isAccess_of_good hf
      ⟨j, (convex_Ioo _ _).ordConnected.uIcc_subset hj hj' hx⟩ fun A hA =>
        sideGood_hull hs hs' ?_) hc hy, loopClass_self]
    · exact H.one_mem
    · simp only [uIcc, mem_Icc, min_le_iff, le_max_iff] at hA hx ⊢
      grind
  obtain rfl : j' = j + 1 := by omega
  -- translate the lattice point between the angles to `0`
  set M : ℤ := j + 1
  let c' : ℝ × ℂ := (c.1 + 2 * π * (-M : ℤ) / d.p, deck d.p d.q (-M) * c.2)
  have hb : a + 2 * π * (-M : ℤ) / d.p ∈ Ioo (-(2 * π / d.p)) 0 := by
    constructor
    · refine lt_of_eq_of_lt ?_ (add_lt_add_left hj.1 _)
      simp only [M]; push_cast; ring
    · refine lt_of_lt_of_eq (add_lt_add_left hj.2 _) ?_
      simp only [M]; push_cast; ring
  have hb' : a' + 2 * π * (-M : ℤ) / d.p ∈ Ioo 0 (2 * π / d.p) := by
    constructor
    · refine lt_of_eq_of_lt ?_ (add_lt_add_left hj'.1 _)
      simp only [M]; push_cast; ring
    · refine lt_of_lt_of_eq (add_lt_add_left hj'.2 _) ?_
      simp only [M]; push_cast; ring
  have hshift : ∀ {x : ℝ}, (∀ A ∈ uIcc x c.1, (A, c.2) ∈ d.sideGood f) →
      ∀ A ∈ uIcc (x + 2 * π * (-M : ℤ) / d.p) c'.1, (A, c'.2) ∈ d.sideGood f := by
    intro x hx A hA
    have h1 : A - 2 * π * (-M : ℤ) / d.p ∈ uIcc x c.1 := by
      simp only [c', uIcc, mem_Icc, min_le_iff, le_max_iff] at hA ⊢
      rcases hA with ⟨h1 | h1, h2 | h2⟩ <;> constructor <;>
        first | (left; linarith) | (right; linarith)
    simpa [c'] using d.sideGood_deck hf (hx _ h1) (-M)
  have hy' : (y : L) = f (sidePoint c') :=
    hy.trans ((hf.side_eq_iff d.p_pos).2 ⟨-M, rfl, rfl⟩)
  have hc1 : c.1 = c'.1 + 2 * π * M / d.p := by simp only [c']; push_cast; ring
  have hc2 : c.2 = deck d.p d.q M * c'.2 := by
    simp only [c']; rw [← mul_assoc, deck_mul_deck_neg, one_mul]
  have ea : ∀ x : ℝ, x + 2 * π * (-M : ℤ) / d.p + 2 * π * M / d.p = x := fun x => by
    push_cast; ring
  have hA := d.isAccess_of_good hf ⟨-1, by simpa [neg_div] using hb.1, by simpa using hb.2⟩
    (hshift hs)
  have hA' := d.isAccess_of_good hf ⟨0, by simpa using hb'.1, by simpa using hb'.2⟩ (hshift hs')
  have ia : d.IsAccess f (a + 2 * π * (-M : ℤ) / d.p + 2 * π * M / d.p) c := by
    rw [ea]; exact d.isAccess_of_good hf ⟨j, hj⟩ hs
  have ia' : d.IsAccess f (a' + 2 * π * (-M : ℤ) / d.p + 2 * π * M / d.p) c := by
    rw [ea]; exact d.isAccess_of_good hf ⟨_, hj'⟩ hs'
  rw [d.accessClass_congr hf (ea a).symm rfl _ ia hy hy,
    d.accessClass_congr hf (ea a').symm rfl _ ia' hy hy,
    ← d.accessClass_deck hf M hc1 hc2 hA ia hy' hy,
    ← d.accessClass_deck hf M hc1 hc2 hA' ia' hy' hy,
    loopClass_trans_left]
  have hM := d.coreLoop_mem hf hκ M
  refine H.mul_mem (H.mul_mem (H.inv_mem hM) ?_) hM
  rw [← inv_loopClass]
  exact H.inv_mem (d.loopClass_centred_mem hf hm hb hb' (hshift hs) (hshift hs') hy' _ _)

/-- Short accesses to one point differ by the generators. -/
theorem loopClass_admissible_mem {H : Subgroup (FundamentalGroup (d.Exterior f) (d.base hf))}
    (hκ : FundamentalGroup.fromPath (d.coreLoop hf 1) ∈ H) (hm : d.meridianClass hf ∈ H)
    {a a' : ℝ} {c c' : ℝ × ℂ} (ha : d.Admissible f a c) (ha' : d.Admissible f a' c')
    {y : d.Exterior f} (hy : (y : L) = f (sidePoint c)) (hy' : (y : L) = f (sidePoint c')) :
    loopClass (d.accessClass hf (d.isAccess_of_good hf ha.2.1 ha.2.2) hy)
      (d.accessClass hf (d.isAccess_of_good hf ha'.2.1 ha'.2.2) hy') ∈ H := by
  obtain ⟨M, h1, h2⟩ := (hf.side_eq_iff d.p_pos).1 (hy.symm.trans hy')
  have ha'' : d.Admissible f (a + 2 * π * M / d.p) c' := by
    obtain ⟨hw, ⟨j, hj⟩, hs⟩ := ha
    refine ⟨by rw [h1]; simpa using hw, ⟨j + M, ?_⟩, fun A hA => ?_⟩
    · constructor
      · refine lt_of_eq_of_lt ?_ (add_lt_add_left hj.1 _)
        push_cast; ring
      · refine lt_of_lt_of_eq (add_lt_add_left hj.2 _) ?_
        push_cast; ring
    · have h3 : A - 2 * π * M / d.p ∈ uIcc a c.1 := by
        simp only [h1, uIcc, mem_Icc, min_le_iff, le_max_iff] at hA ⊢
        rcases hA with ⟨h1 | h1, h2 | h2⟩ <;> constructor <;>
          first | (left; linarith) | (right; linarith)
      simpa [h2] using d.sideGood_deck hf (hs _ h3) M
  have hM := d.coreLoop_mem hf hκ M
  have key := d.loopClass_same_mem hf hκ hm ha'' ha' hy'
  rw [← d.accessClass_deck hf M h1 h2 (d.isAccess_of_good hf ha.2.1 ha.2.2)
    (d.isAccess_of_good hf ha''.2.1 ha''.2.2) hy hy', loopClass_trans_left_one] at key
  exact (H.mul_mem_cancel_right hM).1 key

/-- Every point of the side has a box of pairs round it with a continuous choice of short
accesses. -/
theorem exists_box [T2Space L] {y : d.Exterior f} (hy : y ∈ d.sideOpen f) :
    ∃ (V : Set (ℝ × ℂ)) (α : ℝ × ℂ → ℝ), IsOpen V ∧ Continuous α ∧
      InjOn (fun c => f (sidePoint c)) V ∧ (∀ c ∈ V, d.Admissible f (α c) c) ∧
      ∃ c ∈ V, (y : L) = f (sidePoint c) := by
  obtain ⟨c₀, hc₀, hy₀⟩ := hy
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  set j : ℤ := ⌊c₀.1 * d.p / (2 * π)⌋
  let c : ℝ × ℂ := (c₀.1 + 2 * π * (-j : ℤ) / d.p, deck d.p d.q (-j) * c₀.2)
  have hc : c ∈ d.sideGood f := d.sideGood_deck hf hc₀ (-j)
  have hyc : (y : L) = f (sidePoint c) :=
    hy₀.trans ((hf.side_eq_iff d.p_pos).2 ⟨-j, rfl, rfl⟩)
  have hc1 : c.1 ∈ Ico 0 (2 * π / d.p) := by
    have h1 := Int.floor_le (c₀.1 * d.p / (2 * π))
    have h2 := Int.lt_floor_add_one (c₀.1 * d.p / (2 * π))
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity)] at h2
    simp only [c]
    push_cast
    constructor
    · rw [show c₀.1 + 2 * π * -(j : ℝ) / d.p = (c₀.1 * d.p - j * (2 * π)) / d.p by field_simp; ring]
      exact div_nonneg (by linarith) hp.le
    · rw [show c₀.1 + 2 * π * -(j : ℝ) / d.p = (c₀.1 * d.p - j * (2 * π)) / d.p by field_simp; ring,
        div_lt_div_iff_of_pos_right hp]
      linarith
  have hinj : ∀ (V : Set (ℝ × ℂ)) (lo : ℝ), (∀ c ∈ V, c.1 ∈ Ioo lo (lo + 2 * π / d.p)) →
      InjOn (fun c => f (sidePoint c)) V := by
    intro V lo hV u hu w hw e
    obtain ⟨M, h1, h2⟩ := (hf.side_eq_iff d.p_pos).1 e
    have hu' := hV u hu
    have hw' := hV w hw
    obtain rfl : M = 0 := by
      have ha : |(M : ℝ)| < 1 := by
        have : |w.1 - u.1| < 2 * π / d.p :=
          abs_lt.2 ⟨by linarith [hu'.2, hw'.1], by linarith [hu'.1, hw'.2]⟩
        rw [h1, show u.1 + 2 * π * M / d.p - u.1 = M * (2 * π / d.p) by ring, abs_mul,
          abs_of_pos (show 0 < 2 * π / (d.p : ℝ) by positivity)] at this
        exact (mul_lt_iff_lt_one_left (by positivity)).1 this
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast ha)
    exact (Prod.ext (by simpa using h1) (by simpa [deck] using h2)).symm
  rcases hc1.1.eq_or_lt with h0 | h0
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (d.isOpen_sideGood hf) c hc
    set ρ : ℝ := min (ε / 2) (π / (2 * d.p))
    have hρ : 0 < ρ := by positivity
    refine ⟨Ioo (-ρ) ρ ×ˢ Metric.ball c.2 (ε / 2), fun _ => ρ, isOpen_Ioo.prod Metric.isOpen_ball,
      continuous_const, hinj _ (-ρ) fun u hu => ⟨hu.1.1, ?_⟩, fun u hu => ?_, c, ?_, hyc⟩
    · have : ρ ≤ π / (2 * d.p) := min_le_right _ _
      have e : π / (2 * d.p) = π / d.p / 2 := by ring
      have : 0 < π / (d.p : ℝ) := by positivity
      linarith [hu.1.2, show 2 * π / (d.p : ℝ) = π / d.p + π / d.p by ring]
    · have hρ2 : ρ ≤ π / d.p / 2 := by
        rw [show π / d.p / 2 = π / (2 * d.p) by ring]; exact min_le_right _ _
      have hπp : 0 < π / (d.p : ℝ) := by positivity
      refine ⟨abs_lt.2 ⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩,
        ⟨0, by simpa using hρ, ?_⟩, fun A hA => hball ?_⟩
      · simp only [Int.cast_zero, zero_add, mul_one]
        linarith [show 2 * π / (d.p : ℝ) = π / d.p + π / d.p by ring]
      · have hA' : A ∈ Icc (-ρ) ρ :=
          uIcc_subset_Icc ⟨by linarith, le_rfl⟩ (Ioo_subset_Icc_self hu.1) hA
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨?_, (Metric.mem_ball.1 hu.2).trans (by linarith)⟩
        rw [Real.dist_eq, ← h0, sub_zero]
        linarith [abs_le.2 ⟨hA'.1, hA'.2⟩, min_le_left (ε / 2) (π / (2 * (d.p : ℝ)))]
    · refine ⟨?_, Metric.mem_ball_self (by positivity)⟩
      rw [← h0]
      exact ⟨by linarith, hρ⟩
  · refine ⟨d.sideGood f ∩ (Ioo 0 (2 * π / d.p) ×ˢ univ), Prod.fst,
      (d.isOpen_sideGood hf).inter (isOpen_Ioo.prod isOpen_univ), continuous_fst,
      hinj _ 0 fun u hu => by simpa using hu.2.1, fun u hu => ?_, c,
      ⟨hc, ⟨h0, hc1.2⟩, trivial⟩, hyc⟩
    refine ⟨by simp [div_pos pi_pos hp], ⟨0, by simpa using hu.2.1.1, by simpa using hu.2.1.2⟩,
      fun A hA => ?_⟩
    obtain rfl : A = u.1 := by simpa using hA
    exact hu.1

/-- Every point of the side has a short access. -/
theorem exists_admissible [T2Space L] {y : d.Exterior f} (hy : y ∈ d.sideOpen f) :
    ∃ a c, d.Admissible f a c ∧ (y : L) = f (sidePoint c) := by
  obtain ⟨V, α, -, -, -, hV, c, hc, e⟩ := d.exists_box hf hy
  exact ⟨α c, c, hV c hc, e⟩

/-- A path of the side closed up by two short accesses is a product of the generators. -/
theorem loopClass_trans_mem_of_path [T2Space L]
    {H : Subgroup (FundamentalGroup (d.Exterior f) (d.base hf))}
    (hκ : FundamentalGroup.fromPath (d.coreLoop hf 1) ∈ H) (hm : d.meridianClass hf ∈ H)
    {z z' : d.Exterior f} (γ : Path z z') (hγ : ∀ t, γ t ∈ d.sideOpen f)
    {a a' : ℝ} {c c' : ℝ × ℂ} (ha : d.Admissible f a c) (ha' : d.Admissible f a' c')
    (hz : (z : L) = f (sidePoint c)) (hz' : (z' : L) = f (sidePoint c')) :
    loopClass ((d.accessClass hf (d.isAccess_of_good hf ha.2.1 ha.2.2) hz).trans
        (Path.Homotopic.Quotient.mk γ))
      (d.accessClass hf (d.isAccess_of_good hf ha'.2.1 ha'.2.2) hz') ∈ H := by
  choose V α hV hαc hinj hadm cy hcy hycy using fun y : d.sideOpen f => d.exists_box hf y.2
  let η : ∀ y : d.sideOpen f, Path.Homotopic.Quotient (d.base hf) (y : d.Exterior f) := fun y =>
    d.accessClass hf (d.isAccess_of_good hf (hadm y _ (hcy y)).2.1 (hadm y _ (hcy y)).2.2) (hycy y)
  let U : d.sideOpen f → Set (d.Exterior f) := fun y =>
    Subtype.val ⁻¹' ((fun c => f (sidePoint c)) '' V y)
  have hU : ∀ y, IsOpen (U y) := fun y =>
    ((hf.isOpenMap.comp isOpenMap_sidePoint) _ (hV y)).preimage continuous_subtype_val
  -- a piece over one box
  have piece : ∀ (y : d.sideOpen f) (u w : d.sideOpen f) (p : Path (u : d.Exterior f) w),
      (∀ t, p t ∈ U y) → loopClass ((η u).trans (Path.Homotopic.Quotient.mk p)) (η w) ∈ H := by
    intro y u w p hp
    let F : V y → L := fun c => f (sidePoint c.1)
    have hemb : Topology.IsOpenEmbedding F :=
      .of_continuous_injective_isOpenMap
        ((hf.continuous.comp continuous_sidePoint).comp continuous_subtype_val)
        (fun c c' e => Subtype.ext (hinj y c.2 c'.2 e))
        ((hf.isOpenMap.comp isOpenMap_sidePoint).domRestrict (hV y))
    choose g hgV hg using hp
    have hgc : Continuous fun t => (⟨g t, hgV t⟩ : V y) := by
      rw [hemb.isEmbedding.continuous_iff,
        show F ∘ (fun t => (⟨g t, hgV t⟩ : V y)) = fun t => (p t : L) from funext hg]
      exact continuous_subtype_val.comp p.continuous
    let ℓ : C(I, ℝ × ℂ) := ⟨g, continuous_subtype_val.comp hgc⟩
    let αℓ : C(I, ℝ) := ⟨fun t => α y (g t), (hαc y).comp ℓ.continuous⟩
    have hacc : ∀ t, d.IsAccess f (αℓ t) (ℓ t) := fun t =>
      d.isAccess_of_good hf (hadm y _ (hgV t)).2.1 (hadm y _ (hgV t)).2.2
    have hfree : ∀ t, ℓ t ∉ d.sideKnot f := fun t =>
      d.notMem_of_sideGood ((hadm y _ (hgV t)).2.2 _ right_mem_uIcc)
    have hu : ((u : d.Exterior f) : L) = f (sidePoint (ℓ 0)) :=
      (congrArg Subtype.val p.source).symm.trans (hg 0).symm
    have hw : ((w : d.Exterior f) : L) = f (sidePoint (ℓ 1)) :=
      (congrArg Subtype.val p.target).symm.trans (hg 1).symm
    have e := d.accessClass_trans_of_family hf αℓ ℓ hacc hfree hu hw
    rw [show d.sideClass hf ℓ hfree hu hw = Path.Homotopic.Quotient.mk p from
      congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext (hg t)))] at e
    rw [← loopClass_mul _ ((d.accessClass hf (hacc 0) hu).trans (Path.Homotopic.Quotient.mk p))]
    refine H.mul_mem ?_ ?_
    · rw [e]
      exact d.loopClass_admissible_mem hf hκ hm (hadm y _ (hgV 1)) (hadm w _ (hcy w)) hw (hycy w)
    · rw [loopClass_trans_right]
      exact d.loopClass_admissible_mem hf hκ hm (hadm u _ (hcy u)) (hadm y _ (hgV 0)) (hycy u) hu
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun y => γ ⁻¹' U y) (fun y => (hU y).preimage γ.continuous) (by
      intro s _
      exact mem_iUnion.2 ⟨⟨γ s, hγ s⟩, cy ⟨γ s, hγ s⟩, hcy _, (hycy _).symm⟩)
  let P : I → d.sideOpen f := fun s => ⟨γ s, hγ s⟩
  have key : ∀ m : ℕ, loopClass ((η (P 0)).trans
      (Path.Homotopic.Quotient.mk (γ.subpath 0 (t m)))) (η (P (t m))) ∈ H := by
    intro m
    induction m with
    | zero =>
      rw [ht0, Path.subpath_self, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl, loopClass_self]
      exact H.one_mem
    | succ m ih =>
      obtain ⟨y, hy⟩ := ht m
      have hr : ∀ s, γ.subpath (t m) (t (m + 1)) s ∈ U y := fun s => by
        have : γ.subpath (t m) (t (m + 1)) s ∈ range (γ.subpath (t m) (t (m + 1))) :=
          mem_range_self s
        rw [Path.range_subpath_of_le _ _ _ (htm (Nat.le_succ m))] at this
        obtain ⟨u, hu, hu'⟩ := this
        rw [← hu']
        exact hy hu
      rw [← Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath γ 0 (t m) (t (m + 1))⟩,
        Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc,
        ← loopClass_mul _ ((η (P (t m))).trans
          (Path.Homotopic.Quotient.mk (γ.subpath (t m) (t (m + 1)))))]
      refine H.mul_mem (piece y (P (t m)) (P (t (m + 1))) _ hr) ?_
      rw [loopClass_trans_right]
      exact ih
  have h := key n
  rw [hn n le_rfl, Path.subpath_zero_one] at h
  have gen : ∀ (u w : d.sideOpen f) (hu : (u : d.Exterior f) = z) (hw : (w : d.Exterior f) = z'),
      loopClass ((η u).trans (Path.Homotopic.Quotient.mk (γ.cast hu hw))) (η w) ∈ H →
      loopClass ((d.accessClass hf (d.isAccess_of_good hf ha.2.1 ha.2.2) hz).trans
          (Path.Homotopic.Quotient.mk γ))
        (d.accessClass hf (d.isAccess_of_good hf ha'.2.1 ha'.2.2) hz') ∈ H := by
    intro u w hu hw
    subst hu hw
    intro h
    rw [← loopClass_mul _ (η w)]
    refine H.mul_mem (d.loopClass_admissible_mem hf hκ hm (hadm w _ (hcy w)) ha' (hycy w) hz') ?_
    rw [← loopClass_mul _ ((η u).trans (Path.Homotopic.Quotient.mk γ))]
    refine H.mul_mem (by simpa using h) ?_
    rw [loopClass_trans_right]
    exact d.loopClass_admissible_mem hf hκ hm ha (hadm u _ (hcy u)) hz (hycy u)
  exact gen (P 0) (P 1) γ.source γ.target h

end Datum

end FarFloer.LensBerge
