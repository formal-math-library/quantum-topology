import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Transport
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Tropical

/-!
# Words that return, bounded errors and compatible points

A word can be undone by a word in the same edges that gives back the graph and the coordinates
exactly. The tropical flips change bounded errors into bounded errors and are linear on the
combinations with non-negative coefficients of compatible points, that is points of the `A`-space
that do not cross and have pairing zero.

## Main definitions

* `undo`: the word that undoes a word.
* `Compatible`: two points of the `A`-space without crossings and with pairing zero.

## Main statements

* `flips_append_undo`, `tropXChart_append_undo`, `tropAChart_append_undo`.
* `abs_tropXChart_sub_le`: the chart changes are Lipschitz.
* `Compatible.chart`, `tropXChart_sum`: compatibility holds in every chart, and there the chart
  changes are linear.
-/

namespace ConjectureProofs.FGDuality.StableChart

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Function

variable {E : Type*}

/-- The word that undoes a word: every edge three times, in the opposite order. -/
def undo : List E → List E
  | [] => []
  | k :: w => undo w ++ [k, k, k]

/-- The undoing word uses the same edges. -/
theorem mem_undo {e : E} {w : List E} : e ∈ undo w ↔ e ∈ w := by
  induction w with
  | nil => simp [undo]
  | cons k w ih =>
    simp only [undo, List.mem_append, ih, List.mem_cons, List.not_mem_nil]
    tauto

variable [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- Four flips at one edge give back the graph. -/
theorem flip_four (k : E) : (((Γ.flip k).flip k).flip k).flip k = Γ := by
  by_cases h : Γ.IsLoop k
  · simp only [flip_of_isLoop Γ k h]
  have h2 := not_isLoop_flip _ k (not_isLoop_flip _ k h)
  rw [flip_flip _ k h] at h2 ⊢
  rw [flip_flip _ k h2]
  refine eq_of_rot_eq ?_
  simp [TrivalentRibbonGraph.conj, mul_assoc]

/-- The undoing word gives back the graph. -/
theorem flips_append_undo (w : List E) : flips Γ (w ++ undo w) = Γ := by
  induction w generalizing Γ with
  | nil => rfl
  | cons k w ih =>
    rw [undo, List.cons_append, flips_cons, ← List.append_assoc, flips_append, ih]
    exact flip_four Γ k

/-- The undoing word gives back the coordinates of an `X`-point. -/
theorem tropXChart_append_undo (x : E → ℤ) (w : List E) :
    tropXChart Γ x (w ++ undo w) = x := by
  induction w generalizing Γ x with
  | nil => rfl
  | cons k w ih =>
    show tropXChart (Γ.flip k) (tropXFlip Γ k x) (w ++ (undo w ++ [k, k, k])) = x
    rw [← List.append_assoc, tropXChart_append, flips_append_undo, ih]
    simp only [tropXChart]
    rw [tropXFlip_tropXFlip Γ k x, tropXFlip_tropXFlip ((Γ.flip k).flip k) k x]

/-- The undoing word gives back the coordinates of an `A`-point. -/
theorem tropAChart_append_undo (a : E → ℤ) (w : List E) :
    tropAChart Γ a (w ++ undo w) = a := by
  induction w generalizing Γ a with
  | nil => rfl
  | cons k w ih =>
    show tropAChart (Γ.flip k) (tropAFlip Γ k a) (w ++ (undo w ++ [k, k, k])) = a
    rw [← List.append_assoc, tropAChart_append, flips_append_undo, ih]
    simp only [tropAChart]
    rw [tropAFlip_tropAFlip Γ k a, tropAFlip_tropAFlip ((Γ.flip k).flip k) k a]

/-- One flip multiplies a bound on an error by at most five. -/
theorem abs_tropXFlip_sub_le (k : E) {x y : E → ℤ} {B : ℤ} (h : ∀ e, |x e - y e| ≤ B) (e : E) :
    |tropXFlip Γ k x e - tropXFlip Γ k y e| ≤ 5 * B := by
  have hk := abs_le.1 (h k)
  have he := abs_le.1 (h e)
  have hB : 0 ≤ B := (abs_nonneg _).trans (h k)
  by_cases hl : Γ.IsLoop k
  · rw [tropXFlip_of_isLoop Γ k hl, tropXFlip_of_isLoop Γ k hl, abs_le]
    omega
  by_cases hek : e = k
  · subst hek
    rw [tropXFlip_self Γ e hl, tropXFlip_self Γ e hl, abs_le]
    omega
  rw [tropXFlip_apply Γ k hl x e hek, tropXFlip_apply Γ k hl y e hek, abs_le]
  constructor <;> split_ifs <;> omega

/-- A word of flips keeps a bound on an error up to a factor. -/
theorem abs_tropXChart_sub_le (w : List E) : ∀ {Γ : TrivalentRibbonGraph E} {x y : E → ℤ} {B : ℤ},
    (∀ e, |x e - y e| ≤ B) →
      ∀ e, |tropXChart Γ x w e - tropXChart Γ y w e| ≤ 5 ^ w.length * B := by
  induction w with
  | nil =>
    intro Γ x y B h e
    simpa [tropXChart] using h e
  | cons k w ih =>
    intro Γ x y B h e
    refine (ih (abs_tropXFlip_sub_le Γ k h) e).trans (le_of_eq ?_)
    rw [List.length_cons, pow_succ, mul_assoc]

/-- A sum with non-negative coefficients of numbers without opposite signs has as positive part
the sum of the positive parts. -/
theorem max_zero_sum {ι : Type*} [Fintype ι] {c t : ι → ℤ} (hc : ∀ i, 0 ≤ c i)
    (ht : ∀ i j, 0 ≤ t i * t j) : max 0 (∑ i, c i * t i) = ∑ i, c i * max 0 (t i) := by
  by_cases hp : ∃ i, 0 < t i
  · obtain ⟨i, hi⟩ := hp
    have hn : ∀ j, 0 ≤ t j := fun j => nonneg_of_mul_nonneg_right (ht i j) hi
    rw [max_eq_right (Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (hn j))]
    exact Finset.sum_congr rfl fun j _ => by rw [max_eq_right (hn j)]
  · have hn : ∀ j, t j ≤ 0 := fun j => not_lt.1 fun hj => hp ⟨j, hj⟩
    rw [max_eq_left (Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hc j) (hn j)),
      Finset.sum_eq_zero fun j _ => by rw [max_eq_left (hn j), mul_zero]]

/-- The flip is linear on combinations with non-negative coefficients of points without opposite
signs at the flipped edge. -/
theorem tropXFlip_sum (k : E) {ι : Type*} [Fintype ι] {c : ι → ℤ} {s : ι → E → ℤ}
    (hc : ∀ i, 0 ≤ c i) (hs : ∀ i j, 0 ≤ s i k * s j k) :
    tropXFlip Γ k (∑ i, c i • s i) = ∑ i, c i • tropXFlip Γ k (s i) := by
  by_cases hl : Γ.IsLoop k
  · simp only [tropXFlip_of_isLoop Γ k hl]
  have hp := max_zero_sum hc hs
  have hn := max_zero_sum (t := fun i => -s i k) hc fun i j => by
    rw [neg_mul_neg]; exact hs i j
  simp only [mul_neg, Finset.sum_neg_distrib] at hn
  funext e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases he : e = k
  · subst he
    simp only [tropXFlip_self Γ e hl, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_neg,
      Finset.sum_neg_distrib]
  simp only [tropXFlip_apply Γ k hl _ e he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hp, hn,
    mul_add, mul_sub, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  · congr 1; congr 1 <;> split_ifs <;> simp
  · congr 1 <;> split_ifs <;> simp

variable [Fintype E]

/-- The coordinate of the second point is not negative where that of the first is positive. -/
theorem coord_nonneg_of_leftRightNonneg {x v : E → ℤ} (h : LeftRightNonneg Γ x v) {k : E}
    (hk : 0 < x k) : 0 ≤ v k := by
  simpa [segmentSum_zero] using h ((k, false), 0) hk 0 (by simp)

/-- The coordinate of the second point is not positive where that of the first is negative. -/
theorem coord_nonpos_of_rightLeftNonpos {x v : E → ℤ} (h : RightLeftNonpos Γ x v) {k : E}
    (hk : x k < 0) : v k ≤ 0 := by
  simpa [segmentSum_zero] using h ((k, false), -1) (show x k ≤ -1 by omega) 0 (by simp)

/-- Two `X`-points that satisfy the criterion for each other have no opposite signs. -/
theorem mul_nonneg_of_leftRightNonneg {x y : E → ℤ} (h : LeftRightNonneg Γ x y)
    (h' : LeftRightNonneg Γ y x) (k : E) : 0 ≤ x k * y k := by
  rcases lt_trichotomy (x k) 0 with hx | hx | hx
  · refine mul_nonneg_of_nonpos_of_nonpos hx.le (not_lt.1 fun hy => ?_)
    exact absurd (coord_nonneg_of_leftRightNonneg Γ h' hy) (by omega)
  · rw [hx, zero_mul]
  · exact mul_nonneg hx.le (coord_nonneg_of_leftRightNonneg Γ h hx)

/-- Two points of the `A`-space that do not cross and have pairing zero. -/
structure Compatible (Γ : TrivalentRibbonGraph E) (a b : E → ℤ) : Prop where
  /-- No segment of the first crosses the second. -/
  left : LeftRightNonneg Γ (shear Γ a) (shear Γ b)
  /-- No segment of the second crosses the first. -/
  right : LeftRightNonneg Γ (shear Γ b) (shear Γ a)
  /-- The pairing of the two points vanishes. -/
  pairing_eq : pairing a (shear Γ b) = 0

variable {Γ} {a b : E → ℤ}

/-- Compatibility is symmetric. -/
theorem Compatible.symm (h : Compatible Γ a b) : Compatible Γ b a :=
  ⟨h.right, h.left, by rw [pairing_shear_comm, h.pairing_eq, neg_zero]⟩

/-- The shears of compatible points have no opposite signs. -/
theorem Compatible.mul_nonneg (h : Compatible Γ a b) (k : E) :
    0 ≤ shear Γ a k * shear Γ b k :=
  mul_nonneg_of_leftRightNonneg Γ h.left h.right k

/-- Compatible points stay compatible under a flip. -/
theorem Compatible.flip (h : Compatible Γ a b) (k : E) :
    Compatible (Γ.flip k) (tropAFlip Γ k a) (tropAFlip Γ k b) := by
  by_cases hk : Γ.IsLoop k
  · rwa [flip_of_isLoop Γ k hk, tropAFlip_of_isLoop Γ k hk, tropAFlip_of_isLoop Γ k hk]
  refine ⟨?_, ?_, ?_⟩
  · rw [shear_tropAFlip, shear_tropAFlip]
    exact h.left.flip hk (h.mul_nonneg k)
  · rw [shear_tropAFlip, shear_tropAFlip]
    exact h.right.flip hk (h.symm.mul_nonneg k)
  · rw [shear_tropAFlip, pairing_flip_of_mul_nonneg Γ k hk, h.pairing_eq]
    rcases mul_nonneg_iff.1 (h.mul_nonneg k) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Or.inl ⟨h2, h1⟩, Or.inr ⟨h2, h1⟩]

/-- Compatible points are compatible in every chart. -/
theorem Compatible.chart (h : Compatible Γ a b) (w : List E) :
    Compatible (flips Γ w) (tropAChart Γ a w) (tropAChart Γ b w) := by
  induction w generalizing Γ a b with
  | nil => exact h
  | cons k w ih => exact ih (h.flip k)

/-- The chart changes are linear on combinations with non-negative coefficients of compatible
points. -/
theorem tropXChart_sum {ι : Type*} [Fintype ι] {c : ι → ℤ} (hc : ∀ i, 0 ≤ c i) :
    ∀ (w : List E) {Γ : TrivalentRibbonGraph E} {g : ι → E → ℤ},
      (∀ i j, Compatible Γ (g i) (g j)) →
      tropXChart Γ (∑ i, c i • shear Γ (g i)) w =
        ∑ i, c i • shear (flips Γ w) (tropAChart Γ (g i) w) := by
  intro w
  induction w with
  | nil => exact fun _ => rfl
  | cons k w ih =>
    intro Γ g hg
    show tropXChart (Γ.flip k) (tropXFlip Γ k _) w = _
    rw [tropXFlip_sum Γ k hc fun i j => (hg i j).mul_nonneg k]
    simp only [← shear_tropAFlip]
    exact ih fun i j => (hg i j).flip k

end ConjectureProofs.FGDuality.StableChart
