/-
Shrinking a triangulated bipyramid into itself in barycentric weights.
-/
import Canon.Models.BipyramidComplements
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Shrinking a block of tetrahedra

The tetrahedra of a block have their corners among five points, each leaving out one point outside
a set `B`; in weights on the five points they are the weights with a zero outside `B`, and the
boundary of the block is where also a weight in `B` vanishes.  A small flow from larger weights to
smaller ones in `B` carries the block onto its points with all weights in `B` at least `1 / 100`,
keeping the zeros outside `B` and the set of largest weights.

## Main definitions and results

* `Canon.GluingSpines.blockSet`, `rimSet`: the block and the rim of its dual spine.
* `Canon.GluingSpines.shrink`: the shrinking.
* `Canon.GluingSpines.injective_shrink`, `exists_shrink_eq`: it is injective and onto.
-/

noncomputable section

open Set Finset BipyramidSpines

namespace Canon.GluingSpines

variable {B : Finset (Fin 5)} {v w : Fin 5 → ℝ} {i j : Fin 5}

/-- The weights of the block: a weight outside `B` vanishes. -/
def blockSet (B : Finset (Fin 5)) : Set (Fin 5 → ℝ) :=
  {w | IsWeight w ∧ ∃ j, j ∉ B ∧ w j = 0}

/-- The rim of the dual spine of the block: the largest weight is attained twice and weights
outside and inside `B` vanish. -/
def rimSet (B : Finset (Fin 5)) : Set (Fin 5 → ℝ) :=
  {w | w ∈ blockSet B ∧ IsTopTwice w ∧ ∃ k, k ∈ B ∧ w k = 0}

/-- The flow into the weight `i`: what the larger ones pay when `i` is in `B`, less what it pays to
the smaller ones in `B`. -/
def shift (B : Finset (Fin 5)) (w : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  (if i ∈ B then ∑ j, max (w j - w i) 0 else 0) - ∑ j ∈ B, max (w i - w j) 0

/-- The shrinking of the block. -/
def shrink (B : Finset (Fin 5)) (w : Fin 5 → ℝ) : Fin 5 → ℝ :=
  w + (1 / 100 : ℝ) • shift B w

/-- The value of the shrinking. -/
theorem shrink_apply (B : Finset (Fin 5)) (w : Fin 5 → ℝ) (i : Fin 5) :
    shrink B w i = w i + 1 / 100 * shift B w i := by
  simp [shrink]

/-- A sum of five terms at most `c` is at most `5 * c`. -/
theorem sum_le_five {s : Finset (Fin 5)} {f : Fin 5 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j ∈ s, f j ≤ c) : ∑ j ∈ s, f j ≤ 5 * c := by
  refine (s.sum_le_card_nsmul f c h).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  exact_mod_cast (s.card_le_univ).trans (by simp)

/-- The flows balance. -/
theorem sum_shift (B : Finset (Fin 5)) (w : Fin 5 → ℝ) : ∑ i, shift B w i = 0 := by
  simp only [shift, sum_sub_distrib, sub_eq_zero]
  rw [sum_comm (s := univ) (t := B), sum_ite_mem, Finset.univ_inter]

/-- The shrinking keeps the sum. -/
theorem sum_shrink (B : Finset (Fin 5)) (w : Fin 5 → ℝ) : ∑ i, shrink B w i = ∑ i, w i := by
  simp only [shrink_apply, sum_add_distrib, ← mul_sum, sum_shift, mul_zero, add_zero]

/-- The flow is Lipschitz. -/
theorem abs_shift_sub_le (B : Finset (Fin 5)) (v w : Fin 5 → ℝ) (i : Fin 5) :
    |shift B v i - shift B w i| ≤ 20 * ‖v - w‖ := by
  have hb : ∀ j, |v j - w j| ≤ ‖v - w‖ := fun j ↦ norm_le_pi_norm (v - w) j
  have hd : ∀ a b : Fin 5, |max (v a - v b) 0 - max (w a - w b) 0| ≤ 2 * ‖v - w‖ := fun a b ↦ by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show v a - v b - (w a - w b) = (v a - w a) - (v b - w b) by ring]
    linarith [abs_sub (v a - w a) (v b - w b), hb a, hb b]
  have h₁ : |(if i ∈ B then ∑ j, max (v j - v i) 0 else 0) -
      (if i ∈ B then ∑ j, max (w j - w i) 0 else 0)| ≤ 5 * (2 * ‖v - w‖) := by
    split_ifs
    · rw [← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_five (by positivity) fun j _ ↦ hd j i)
    · simp only [sub_self, abs_zero]
      positivity
  have h₂ : |∑ j ∈ B, max (v i - v j) 0 - ∑ j ∈ B, max (w i - w j) 0| ≤ 5 * (2 * ‖v - w‖) := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_five (by positivity) fun j _ ↦ hd i j)
  rw [shift, shift, sub_sub_sub_comm]
  linarith [abs_sub ((if i ∈ B then ∑ j, max (v j - v i) 0 else 0) -
    (if i ∈ B then ∑ j, max (w j - w i) 0 else 0))
    (∑ j ∈ B, max (v i - v j) 0 - ∑ j ∈ B, max (w i - w j) 0)]

/-- The shrinking is injective. -/
theorem injective_shrink (B : Finset (Fin 5)) : Function.Injective (shrink B) := by
  intro v w h
  have key : ‖v - w‖ ≤ 1 / 5 * ‖v - w‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have hi := congrFun h i
    rw [shrink_apply, shrink_apply] at hi
    rw [Pi.sub_apply, Real.norm_eq_abs,
      show v i - w i = -(1 / 100) * (shift B v i - shift B w i) by linarith, abs_mul]
    norm_num
    linarith [abs_shift_sub_le B v w i]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

/-- An outside weight which is zero stays zero. -/
theorem shift_eq_zero (hw : ∀ k, 0 ≤ w k) (hj : j ∉ B) (h : w j = 0) : shift B w j = 0 := by
  rw [shift, if_neg hj, sum_eq_zero fun k _ ↦ max_eq_right (by rw [h]; linarith [hw k]), sub_zero]

/-- A weight pays at most five times itself. -/
theorem neg_mul_le_shift (hw : ∀ k, 0 ≤ w k) (i : Fin 5) : -(5 * w i) ≤ shift B w i := by
  have h₁ : 0 ≤ (if i ∈ B then ∑ j, max (w j - w i) 0 else 0) := by
    split_ifs
    exacts [sum_nonneg fun _ _ ↦ le_max_right _ _, le_rfl]
  have h₂ : ∑ j ∈ B, max (w i - w j) 0 ≤ 5 * w i :=
    sum_le_five (hw i) fun j _ ↦ max_le (by linarith [hw j]) (hw i)
  rw [shift]
  linarith

/-- A weight in `B` gets at least one less ten times itself. -/
theorem le_shift_of_mem (hw : IsWeight w) (hi : i ∈ B) : 1 - 10 * w i ≤ shift B w i := by
  have h₁ : 1 - 5 * w i ≤ ∑ j, max (w j - w i) 0 :=
    le_trans (by simp [sum_sub_distrib, hw.2]) (sum_le_sum fun j _ ↦ le_max_left _ _)
  have h₂ : ∑ j ∈ B, max (w i - w j) 0 ≤ 5 * w i :=
    sum_le_five (hw.1 i) fun j _ ↦ max_le (by linarith [hw.1 j]) (hw.1 i)
  rw [shift, if_pos hi]
  linarith

/-- A vanishing weight in `B` gets one. -/
theorem shift_eq_one (hw : IsWeight w) (hi : i ∈ B) (h : w i = 0) : shift B w i = 1 := by
  rw [shift, if_pos hi, sum_eq_zero (s := B) fun k _ ↦ max_eq_right (by rw [h]; linarith [hw.1 k]),
    sub_zero, sum_congr rfl fun k _ ↦ max_eq_left (by rw [h, sub_zero]; exact hw.1 k)]
  simpa [h] using hw.2

/-- The shrinking keeps weights. -/
theorem isWeight_shrink (hw : IsWeight w) : IsWeight (shrink B w) := by
  refine ⟨fun i ↦ ?_, (sum_shrink B w).trans hw.2⟩
  rw [shrink_apply]
  linarith [neg_mul_le_shift (B := B) hw.1 i, hw.1 i]

/-- An outside weight is zero after shrinking exactly when it was zero. -/
theorem shrink_eq_zero_iff (hw : IsWeight w) (hj : j ∉ B) : shrink B w j = 0 ↔ w j = 0 := by
  rw [shrink_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [shift_eq_zero hw.1 hj h, h]; norm_num⟩
  linarith [neg_mul_le_shift (B := B) hw.1 j, hw.1 j]

/-- The shrinking keeps the block. -/
theorem shrink_mem_blockSet (hw : w ∈ blockSet B) : shrink B w ∈ blockSet B :=
  ⟨isWeight_shrink hw.1, hw.2.imp fun _ h ↦ ⟨h.1, (shrink_eq_zero_iff hw.1 h.1).2 h.2⟩⟩

/-- The weights in `B` are at least `1 / 100` after shrinking. -/
theorem le_shrink_of_mem (hw : IsWeight w) (hi : i ∈ B) :
    1 / 100 + 9 / 10 * w i ≤ shrink B w i := by
  rw [shrink_apply]
  linarith [le_shift_of_mem hw hi]

/-- They are `1 / 100` exactly where they vanished. -/
theorem shrink_eq_depth_iff (hw : IsWeight w) (hi : i ∈ B) :
    shrink B w i = 1 / 100 ↔ w i = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [shrink_apply, shift_eq_one hw hi h, h]; norm_num⟩
  linarith [le_shrink_of_mem hw hi, hw.1 i]

/-- At a largest weight the difference to another one shrinks at most by a tenth. -/
theorem sub_shrink_ge (hi : ∀ k, w k ≤ w i) (j : Fin 5) :
    9 / 10 * (w i - w j) ≤ shrink B w i - shrink B w j := by
  have hij : 0 ≤ w i - w j := sub_nonneg.2 (hi j)
  have h₁ : (if i ∈ B then ∑ k, max (w k - w i) 0 else 0) = 0 := by
    split_ifs
    exacts [sum_eq_zero fun k _ ↦ max_eq_right (sub_nonpos.2 (hi k)), rfl]
  have h₂ : (if j ∈ B then ∑ k, max (w k - w j) 0 else 0) ≤ 5 * (w i - w j) := by
    split_ifs
    · exact sum_le_five hij fun k _ ↦ max_le (by linarith [hi k]) hij
    · positivity
  have h₃ : ∑ k ∈ B, max (w i - w k) 0 - ∑ k ∈ B, max (w j - w k) 0 ≤ 5 * (w i - w j) := by
    rw [← sum_sub_distrib]
    refine sum_le_five hij fun k _ ↦ sub_le_iff_le_add.2 (max_le ?_ ?_)
    · linarith [le_max_left (w j - w k) 0]
    · linarith [le_max_right (w j - w k) 0]
  rw [shrink_apply, shrink_apply, shift, shift, h₁]
  linarith

/-- The shrinking keeps the largest weights, and their being equal. -/
theorem shrink_eq_of_top (hi : ∀ k, w k ≤ w i) (h : w j = w i) :
    shrink B w j = shrink B w i := by
  refine le_antisymm ?_ ?_
  · linarith [sub_shrink_ge (B := B) hi j]
  · linarith [sub_shrink_ge (B := B) (i := j) (fun k ↦ h ▸ hi k) i]

/-- The largest weight is attained twice after shrinking exactly when it was before. -/
theorem isTopTwice_shrink_iff (B : Finset (Fin 5)) (w : Fin 5 → ℝ) :
    IsTopTwice (shrink B w) ↔ IsTopTwice w := by
  obtain ⟨i, hi⟩ := Finite.exists_max w
  have hi' : ∀ k, shrink B w k ≤ shrink B w i := fun k ↦ by
    linarith [sub_shrink_ge (B := B) hi k, hi k]
  have key : ∀ {v : Fin 5 → ℝ} {i : Fin 5}, (∀ k, v k ≤ v i) →
      (IsTopTwice v ↔ ∃ k, k ≠ i ∧ v k = v i) := by
    intro v i hv
    refine ⟨fun ⟨a, b, hab, he, ha⟩ ↦ ?_, fun ⟨k, hk, he⟩ ↦ ⟨i, k, hk.symm, he.symm, hv⟩⟩
    have hai : v a = v i := le_antisymm (hv a) (ha i)
    rcases eq_or_ne a i with rfl | hne
    · exact ⟨b, hab.symm, he.symm⟩
    · exact ⟨a, hne, hai⟩
  rw [key hi, key hi']
  refine exists_congr fun k ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ ?_, fun h ↦ shrink_eq_of_top hi h⟩
  linarith [sub_shrink_ge (B := B) hi k, hi k]

/-- Every point of the block with all weights in `B` at least `1 / 100` is shrunk from the
block. -/
theorem exists_shrink_eq {y : Fin 5 → ℝ} (hy : y ∈ blockSet B)
    (hyB : ∀ i ∈ B, 1 / 100 ≤ y i) : ∃ w ∈ blockSet B, shrink B w = y := by
  let Φ : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun w ↦ y - (1 / 100 : ℝ) • shift B w
  have hK : ContractingWith (1 / 5) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
    refine (dist_pi_le_iff (by positivity)).2 fun i ↦ ?_
    simp only [Φ, Real.dist_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show y i - 1 / 100 * shift B v i - (y i - 1 / 100 * shift B w i) =
      -(1 / 100) * (shift B v i - shift B w i) by ring, abs_mul, dist_eq_norm]
    norm_num
    linarith [abs_shift_sub_le B v w i]
  obtain ⟨w, hw⟩ : ∃ w, Φ w = w := ⟨_, hK.fixedPoint_isFixedPt⟩
  have heq : shrink B w = y := by
    funext i
    have := congrFun hw i
    simp only [Φ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [shrink_apply]
    linarith
  have hsum : ∑ i, w i = 1 := by rw [← sum_shrink B w, heq, hy.1.2]
  have hnn : ∀ k, 0 ≤ w k := by
    obtain ⟨i, hi⟩ := Finite.exists_min w
    refine fun k ↦ le_trans ?_ (hi k)
    by_contra! hneg
    have hout : ∑ j ∈ B, max (w i - w j) 0 = 0 :=
      sum_eq_zero fun j _ ↦ max_eq_right (sub_nonpos.2 (hi j))
    have heqi := congrFun heq i
    rw [shrink_apply, shift, hout, sub_zero] at heqi
    by_cases hiB : i ∈ B
    · rw [if_pos hiB, sum_congr rfl fun j _ ↦ max_eq_left (sub_nonneg.2 (hi j))] at heqi
      simp [sum_sub_distrib, hsum] at heqi
      linarith [hyB i hiB]
    · rw [if_neg hiB] at heqi
      linarith [hy.1.1 i]
  refine ⟨w, ⟨⟨hnn, hsum⟩, hy.2.imp fun j h ↦ ⟨h.1, ?_⟩⟩, heq⟩
  exact (shrink_eq_zero_iff ⟨hnn, hsum⟩ h.1).1 (by rw [heq]; exact h.2)

end Canon.GluingSpines
