/-
The tower domains are layered, so their group is read on the four kinds of slices.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.DeepLayers
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.TowerDomain

/-!
# The group of a tower domain

A tower domain is star-shaped below the radius `0.62`, where its slices are `e ≥ 2`; it retracts
radially onto the slice `k ≥ 1` at the radius `0.67` and, above its slices `g ≥ 2`, onto the slice
`h ≥ 1` at the radius `0.84`.  So it is simply connected as soon as homomorphisms on the two
layers that agree on the loops of `g ≥ 2`, the deeper one trivial on those of `e ≥ 2`, are
trivial.

## Main results

* `FarFloer.HaydenSundberg.IsTowerPair.isSimplyConnected_towerFun`.
-/

open Set Metric unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

open FundamentalGroup

/-- The four-dimensional Euclidean space, in which the ball lies. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

namespace IsTowerPair

variable {δ : ℝ} {e e' k k' g g' h : E4 → ℝ} {χ χ' ψ ψ' : E4 → E4}
  (H : IsTowerPair δ e e' k k' g g' h χ χ' ψ ψ')

include H in
/-- In the middle column a point is in the domain exactly when its direction is off the column. -/
theorem towerFun_column_middle_iff {y : E4} (h₀ : 64/100 ≤ ‖y‖) (h₁ : ‖y‖ ≤ 70/100) :
    0 ≤ towerFun e k g h y ↔ 1 ≤ k (sliceDir y) := by
  rw [towerFun_eq (by linarith), towerMix_deep (by linarith), towerLevel_column_middle h₀ h₁,
    sub_nonneg]
  exact H.one_le_blend_inner_iff (norm_sliceDir (norm_pos_iff.1 (by linarith)))
    (sliceStep_nonneg _ _ _) (sliceStep_le_one _ _ _)

include H in
/-- In the outer slab a point is in the domain exactly when its direction is off the slab. -/
theorem towerFun_slab_outer_iff {y : E4} (h₀ : 72/100 ≤ ‖y‖) (h₁ : ‖y‖ ≤ 78/100) :
    0 ≤ towerFun e k g h y ↔ 2 ≤ g (sliceDir y) := by
  rw [towerFun_eq (by linarith), towerMix_middle (by linarith) (by linarith),
    towerLevel_slab_outer h₀ h₁, sub_nonneg]
  exact (H.two_le_blend_middle_iff (norm_sliceDir (norm_pos_iff.1 (by linarith)))
    (sliceStep_nonneg _ _ _) (sliceStep_le_one _ _ _)).1

include H in
/-- In the outer column a point is in the domain exactly when its direction is off the column. -/
theorem towerFun_column_outer_iff {y : E4} (h₀ : 80/100 ≤ ‖y‖) (h₁ : ‖y‖ ≤ 88/100) :
    0 ≤ towerFun e k g h y ↔ 1 ≤ h (sliceDir y) := by
  rw [towerFun_eq (by linarith), towerMix_shallow (by linarith), towerLevel_column_outer h₀ h₁,
    sub_nonneg]
  exact H.one_le_blend_outer_iff (norm_sliceDir (norm_pos_iff.1 (by linarith)))
    (sliceStep_nonneg _ _ _) (sliceStep_le_one _ _ _)

include H in
/-- Between the inner slab and the end of the outer one the directions in the domain are off the
middle column. -/
theorem one_le_middle_of_nonneg {y : E4} (h₀ : 58/100 ≤ ‖y‖) (h₁ : ‖y‖ ≤ 78/100)
    (hy : 0 ≤ towerFun e k g h y) : 1 ≤ k (sliceDir y) := by
  have hu := norm_sliceDir (norm_pos_iff.1 (show 0 < ‖y‖ by linarith))
  rcases le_or_gt ‖y‖ (73/100) with h₂ | h₂
  · rw [towerFun_eq (by linarith), towerMix_deep h₂] at hy
    exact (H.one_le_blend_inner_iff hu (sliceStep_nonneg _ _ _) (sliceStep_le_one _ _ _)).1
      (by linarith [one_le_towerLevel h₀])
  · linarith [(H.two_le_blend_middle_iff hu (t := 0) le_rfl zero_le_one).2.1
      ((H.towerFun_slab_outer_iff (by linarith) h₁).1 hy)]

include H in
/-- From the outer slab on the directions in the domain are off the outer column. -/
theorem one_le_outer_of_nonneg {y : E4} (h₀ : 72/100 ≤ ‖y‖)
    (hy : 0 ≤ towerFun e k g h y) : 1 ≤ h (sliceDir y) := by
  have hu := norm_sliceDir (norm_pos_iff.1 (show 0 < ‖y‖ by linarith))
  rcases le_or_gt ‖y‖ (78/100) with h₁ | h₁
  · exact (H.one_le_blend_outer_iff hu (t := 0) le_rfl zero_le_one).1
      (by rw [blend_zero]; linarith [(H.towerFun_slab_outer_iff h₀ h₁).1 hy])
  · rw [towerFun_eq (by linarith), towerMix_shallow (by linarith)] at hy
    exact (H.one_le_blend_outer_iff hu (sliceStep_nonneg _ _ _) (sliceStep_le_one _ _ _)).1
      (by linarith [one_le_towerLevel (show 58/100 ≤ ‖y‖ by linarith)])

include H in
/-- The radial segment to the middle column stays in the domain. -/
theorem towerFun_nonneg_segment_middle {y : E4} (h₀ : 58/100 < ‖y‖) (h₁ : ‖y‖ < 78/100)
    (hy : 0 ≤ towerFun e k g h y) {ρ : ℝ} (hρ : ρ ∈ uIcc ‖y‖ (67/100)) :
    0 ≤ towerFun e k g h (ρ • sliceDir y) := by
  have hu := norm_sliceDir (norm_pos_iff.1 (show 0 < ‖y‖ by linarith))
  have hk := H.one_le_middle_of_nonneg h₀.le h₁.le hy
  have hρ' : 58/100 < ρ ∧ ρ < 78/100 := by
    rcases mem_uIcc.1 hρ with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith
  have hn : ‖ρ • sliceDir y‖ = ρ := by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [hρ'.1])]
  have hd : sliceDir (ρ • sliceDir y) = sliceDir y := by
    rw [sliceDir_smul (by linarith [hρ'.1]), sliceDir_of_norm hu]
  by_cases c₁ : ρ ∈ Icc (64/100 : ℝ) (70/100)
  · rw [H.towerFun_column_middle_iff (hn.ge.trans' c₁.1) (hn.le.trans c₁.2), hd]
    exact hk
  rcases mem_uIcc.1 hρ with ⟨a, b⟩ | ⟨a, b⟩
  · -- below the column
    have c₂ : ρ < 64/100 := not_le.1 fun c => c₁ ⟨c, by linarith⟩
    rw [towerFun_eq (by linarith), towerMix_deep (by linarith),
      sliceStep_eq_zero (by norm_num) (by linarith), blend_zero] at hy
    rw [towerFun_eq (by rw [hn]; linarith), hn, hd, towerMix_deep (by linarith),
      sliceStep_eq_zero (by norm_num) (by linarith), blend_zero]
    linarith [towerLevel_anti_deep h₀.le a (show ρ ≤ 70/100 by linarith)]
  · -- above it
    have c₂ : 70/100 < ρ := not_le.1 fun c => c₁ ⟨by linarith, c⟩
    have key : towerLevel ρ ≤ k (sliceDir y) := by
      rcases le_or_gt ‖y‖ (72/100) with c₃ | c₃
      · rw [towerFun_eq (by linarith), towerMix_middle (by linarith) (by linarith),
          sliceStep_eq_zero (by norm_num) (by linarith), blend_zero] at hy
        linarith [towerLevel_mono_middle (show 64/100 ≤ ρ by linarith) b (by linarith)]
      · linarith [(H.two_le_blend_middle_iff hu (t := 0) le_rfl zero_le_one).2.1
          ((H.towerFun_slab_outer_iff c₃.le h₁.le).1 hy),
          towerLevel_le_two (show ρ ≤ 88/100 by linarith)]
    rcases le_or_gt (72/100) ρ with c₃ | c₃
    · rw [H.towerFun_slab_outer_iff (hn.ge.trans' c₃) (hn.le.trans hρ'.2.le), hd]
      have h2 := towerLevel_slab_outer c₃ hρ'.2.le
      exact (H.two_le_blend_middle_iff hu (t := 0) le_rfl zero_le_one).2.2 (by linarith)
    · rw [towerFun_eq (by rw [hn]; linarith), hn, hd, towerMix_middle (by linarith) (by linarith),
        sliceStep_eq_zero (by norm_num) (by linarith), blend_zero]
      linarith

include H in
/-- The radial segment to the outer column stays in the domain. -/
theorem towerFun_nonneg_segment_outer {y : E4} (h₀ : 72/100 < ‖y‖)
    (hy : 0 ≤ towerFun e k g h y) {ρ : ℝ} (hρ : ρ ∈ uIcc ‖y‖ (84/100)) :
    0 ≤ towerFun e k g h (ρ • sliceDir y) := by
  have hu := norm_sliceDir (norm_pos_iff.1 (show 0 < ‖y‖ by linarith))
  have hh := H.one_le_outer_of_nonneg h₀.le hy
  have hρ' : 72/100 < ρ := by rcases mem_uIcc.1 hρ with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
  have hn : ‖ρ • sliceDir y‖ = ρ := by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hd : sliceDir (ρ • sliceDir y) = sliceDir y := by
    rw [sliceDir_smul (by linarith), sliceDir_of_norm hu]
  by_cases c₁ : ρ ∈ Icc (80/100 : ℝ) (88/100)
  · rw [H.towerFun_column_outer_iff (hn.ge.trans' c₁.1) (hn.le.trans c₁.2), hd]
    exact hh
  rcases mem_uIcc.1 hρ with ⟨a, b⟩ | ⟨a, b⟩
  · -- below the column
    have c₂ : ρ < 80/100 := not_le.1 fun c => c₁ ⟨c, by linarith⟩
    rcases le_or_gt ‖y‖ (78/100) with c₃ | c₃
    · have hg := (H.towerFun_slab_outer_iff h₀.le c₃).1 hy
      rcases le_or_gt ρ (78/100) with c₄ | c₄
      · rw [H.towerFun_slab_outer_iff (hn.ge.trans' hρ'.le) (hn.le.trans c₄), hd]
        exact hg
      · rw [towerFun_eq (by rw [hn]; linarith), hn, hd, towerMix_shallow (by linarith),
          sliceStep_eq_zero (by norm_num) (by linarith), blend_zero]
        linarith [towerLevel_le_two (show ρ ≤ 88/100 by linarith)]
    · rw [towerFun_eq (by linarith), towerMix_shallow (by linarith),
        sliceStep_eq_zero (by norm_num) (by linarith), blend_zero] at hy
      rw [towerFun_eq (by rw [hn]; linarith), hn, hd, towerMix_shallow (by linarith),
        sliceStep_eq_zero (by norm_num) (by linarith), blend_zero]
      linarith [towerLevel_anti_shallow h₀.le a (show ρ ≤ 88/100 by linarith)]
  · -- above it
    have c₂ : 88/100 < ρ := not_le.1 fun c => c₁ ⟨by linarith, c⟩
    rw [towerFun_eq (by linarith), towerMix_shallow (by linarith),
      sliceStep_eq_one (by norm_num) (by linarith), blend_one] at hy
    rw [towerFun_eq (by rw [hn]; linarith), hn, hd, towerMix_shallow (by linarith),
      sliceStep_eq_one (by norm_num) (by linarith), blend_one]
    linarith [towerLevel_mono_outer (show 80/100 ≤ ρ by linarith) b]

include H in
/-- **A tower domain is simply connected** when homomorphisms on its two columns that agree off
its outer slab, the inner one trivial off the inner slab, are trivial. -/
theorem isSimplyConnected_towerFun
    (hcE : IsPathConnected (sphere (0 : E4) 1 \ {u | e u < 2}))
    (hcG : IsPathConnected (sphere (0 : E4) 1 \ {u | g u < 2}))
    (hcK : IsPathConnected (sphere (0 : E4) 1 \ {u | k u < 1}))
    (hcΓ : IsPathConnected (sphere (0 : E4) 1 \ {u | h u < 1}))
    (w : E4) (hwΓ : w ∈ sphere (0 : E4) 1 \ {u | h u < 1})
    (hwK : w ∈ sphere (0 : E4) 1 \ {u | k u < 1}) (hwG : 2 ≤ g w) (hwE : 2 ≤ e w)
    (hkill : ∀ {G : Type} [Group G]
        (φ : FundamentalGroup _ (⟨w, hwΓ⟩ : ↥(sphere (0 : E4) 1 \ {u | h u < 1})) →* G)
        (φ₁ : FundamentalGroup _ (⟨w, hwK⟩ : ↥(sphere (0 : E4) 1 \ {u | k u < 1})) →* G),
      (∀ (q : Path (⟨w, hwΓ⟩ : ↥(sphere (0 : E4) 1 \ {u | h u < 1})) ⟨w, hwΓ⟩)
        (q' : Path (⟨w, hwK⟩ : ↥(sphere (0 : E4) 1 \ {u | k u < 1})) ⟨w, hwK⟩),
        (∀ t, 2 ≤ g (q t)) → (∀ t, (q' t : E4) = q t) →
          φ (fromPath (Path.Homotopic.Quotient.mk q)) =
            φ₁ (fromPath (Path.Homotopic.Quotient.mk q'))) →
      (∀ q' : Path (⟨w, hwK⟩ : ↥(sphere (0 : E4) 1 \ {u | k u < 1})) ⟨w, hwK⟩,
        (∀ t, 2 ≤ e (q' t)) → φ₁ (fromPath (Path.Homotopic.Quotient.mk q')) = 1) →
      φ = 1 ∧ φ₁ = 1) :
    IsSimplyConnected {y | 0 ≤ towerFun e k g h y} := by
  have hcoe : ∀ {x : E4}, x ∈ sphere (0 : E4) 1 → ∀ {r : ℝ}, 0 < r →
      ‖r • x‖ = r ∧ sliceDir (r • x) = x := fun hx _ hr => norm_smul_mem_sphere hx hr
  have hseg : ∀ (y : E4) (c : ℝ) (s : I),
      (1 - (s : ℝ)) * ‖y‖ + s * c ∈ uIcc ‖y‖ c := fun y c s => by
    rw [← segment_eq_uIcc]
    exact ⟨1 - s, s, sub_nonneg.2 s.2.2, s.2.1, by ring, by simp⟩
  refine isSimplyConnected_of_deep_layers (Γ := {u | h u < 1}) (G := {u | g u < 2})
    (K := {u | k u < 1}) (E := {u | e u < 2}) (a₁ := 58/100) (b₁ := 62/100) (a := 72/100)
    (b := 78/100) (r₁ := 67/100) (r₀ := 84/100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
    (H.towerFun_inner (by rw [norm_zero]; norm_num)).le ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcE hcG hcK hcΓ w hwΓ
    hwK (not_lt.2 hwG) (not_lt.2 hwE) fun φ φ₁ h₁ h₂ =>
      hkill φ φ₁ (fun q q' hq he => h₁ q q' (fun t => not_lt.2 (hq t)) he)
        fun q' hq' => h₂ q' fun t => not_lt.2 (hq' t)
  · intro y ⟨hy, hyb⟩ s t hs ht hst
    rw [smul_zero, zero_add]
    have hn : ‖t • y‖ ≤ ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
      exact mul_le_of_le_one_left (norm_nonneg y) (by linarith)
    refine ⟨?_, show ‖t • y‖ < _ from hn.trans_lt hyb⟩
    rcases le_or_gt ‖t • y‖ (55/100) with hi | hi
    · exact (H.towerFun_inner hi).le
    have ht₀ : 0 < t := by
      rcases ht.eq_or_lt with rfl | h'
      · rw [zero_smul, norm_zero] at hi; linarith
      · exact h'
    have hyb' : ‖y‖ < 62/100 := hyb
    show 0 ≤ towerFun e k g h (t • y)
    have hy' : 0 ≤ towerFun e k g h y := hy
    rw [towerFun_eq (by linarith), towerMix_deep (by linarith),
      sliceStep_eq_zero (by norm_num) (by linarith), blend_zero] at hy'
    rw [towerFun_eq (by linarith), towerMix_deep (by linarith),
      sliceStep_eq_zero (by norm_num) (by linarith), blend_zero, sliceDir_smul ht₀]
    linarith [towerLevel_mono_inner hn hyb'.le]
  · intro x hx r hr
    obtain ⟨h₁, h₂⟩ := hcoe hx (r := r) (by linarith [hr.1])
    show 0 ≤ towerFun e k g h (r • x) ↔ ¬ e x < 2
    rw [towerFun_eq (by linarith [hr.1, h₁]), h₁, h₂, towerMix_deep (by linarith [hr.2]),
      sliceStep_eq_zero (by norm_num) (by linarith [hr.2]), blend_zero,
      towerLevel_slab_inner hr.1.le hr.2.le, sub_nonneg, not_lt]
  · intro x hx
    obtain ⟨h₁, h₂⟩ := hcoe hx.1 (show (0 : ℝ) < 67/100 by norm_num)
    show 0 ≤ towerFun e k g h ((67/100 : ℝ) • x)
    rw [H.towerFun_column_middle_iff (by rw [h₁]; norm_num) (by rw [h₁]; norm_num), h₂]
    exact not_lt.1 hx.2
  · exact fun y hy hyr => ⟨not_lt.2 (H.one_le_middle_of_nonneg hyr.1.le hyr.2.le hy),
      fun s => H.towerFun_nonneg_segment_middle hyr.1 hyr.2 hy (hseg y _ s)⟩
  · intro x hx r hr
    obtain ⟨h₁, h₂⟩ := hcoe hx (r := r) (by linarith [hr.1])
    show 0 ≤ towerFun e k g h (r • x) ↔ ¬ g x < 2
    rw [H.towerFun_slab_outer_iff (h₁.ge.trans' hr.1.le) (h₁.le.trans hr.2.le), h₂, not_lt]
  · intro x hx
    obtain ⟨h₁, h₂⟩ := hcoe hx.1 (show (0 : ℝ) < 84/100 by norm_num)
    show 0 ≤ towerFun e k g h ((84/100 : ℝ) • x)
    rw [H.towerFun_column_outer_iff (by rw [h₁]; norm_num) (by rw [h₁]; norm_num), h₂]
    exact not_lt.1 hx.2
  · exact fun y hy hyr => ⟨not_lt.2 (H.one_le_outer_of_nonneg hyr.le hy),
      fun s => H.towerFun_nonneg_segment_outer hyr hy (hseg y _ s)⟩

end IsTowerPair

end FarFloer.HaydenSundberg

end
