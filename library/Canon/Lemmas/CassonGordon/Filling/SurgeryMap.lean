/-
Regluing all tubes about the cores at once.
-/
import Canon.Lemmas.CassonGordon.Filling.Reglue

/-!
# Regluing all the tubes

Thin punctured tubes about the cores of different holes are disjoint, so matrices, one for each
hole, give one map of space which is the identity away from the tubes.  On the open handlebody
without the cores and without the boundaries of the tubes it is a diffeomorphism.

## Main definitions and results

* `Knot.CassonGordon.Filling.tubeMap`, `Knot.CassonGordon.Filling.seamSet`.
* `Knot.CassonGordon.Filling.exists_thinRadius`: radii for which the tubes are disjoint and lie
  in the open handlebody.
-/

open Set Surface.StandardModel
open scoped ContDiff Topology

noncomputable section

namespace Knot.CassonGordon.Filling

variable {g : ℕ}

/-- Radii for which the closed tubes are disjoint and lie in the open handlebody. -/
def IsThinRadius (g : ℕ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ i : Fin g, δ ≤ coreRadius g / 2 ∧ ∀ q, ‖toCore i q‖ ≤ δ → defect g q < 0

/-- A point of a core. -/
theorem toCore_torusPoint_zero (i : Fin g) : toCore i (torusPoint i 1 0) = 0 :=
  toCore_torusPoint i norm_one (by rw [norm_zero]; exact coreRadius_pos i)

/-- Thin radii exist. -/
theorem exists_thinRadius (g : ℕ) : ∃ δ, IsThinRadius g δ := by
  obtain ⟨ε, hε, h⟩ := exists_tubeRadius g
  exact ⟨ε, hε, fun i => ⟨(h i (torusPoint i 1 0)
    (by rw [toCore_torusPoint_zero, norm_zero]; exact hε.le)).1, fun q hq => (h i q hq).2⟩⟩

namespace IsThinRadius

variable {δ : ℝ} {i j : Fin g} {q : E3}

/-- A smaller radius is thin. -/
theorem mono (h : IsThinRadius g δ) {δ' : ℝ} (h0 : 0 < δ') (hle : δ' ≤ δ) : IsThinRadius g δ' :=
  ⟨h0, fun i => ⟨hle.trans (h.2 i).1, fun q hq => (h.2 i).2 q (hq.trans hle)⟩⟩

/-- A thin radius is smaller than the radius of the cores. -/
theorem le_coreRadius (h : IsThinRadius g δ) (i : Fin g) : δ ≤ coreRadius g :=
  (h.2 i).1.trans (half_le_self (coreRadius_pos i).le)

/-- A point is near one core at most. -/
theorem lt_norm_toCore (h : IsThinRadius g δ) (hij : i ≠ j) (hi : ‖toCore i q‖ ≤ δ) :
    δ < ‖toCore j q‖ :=
  calc δ < coreRadius g := (h.2 i).1.trans_lt (half_lt_self (coreRadius_pos i))
    _ ≤ (toCore j q).re := coreRadius_le_re_toCore hij (hi.trans (h.2 i).1)
    _ ≤ ‖toCore j q‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)

/-- Punctured tubes are disjoint. -/
theorem eq_of_mem (h : IsThinRadius g δ) (hi : q ∈ punctured i δ) (hj : q ∈ punctured j δ) :
    i = j := by
  by_contra hij
  exact (h.lt_norm_toCore hij hi.2.le).not_ge hj.2.le

end IsThinRadius

open Classical in
/-- The map which reglues every punctured tube and fixes the other points. -/
def tubeMap (δ : ℝ) (P : Fin g → Matrix (Fin 2) (Fin 2) ℤ) (q : E3) : E3 :=
  if h : ∃ i, q ∈ punctured i δ then reglue h.choose (P h.choose) q else q

/-- The open handlebody without the cores and the boundaries of the tubes. -/
def seamSet (g : ℕ) (δ : ℝ) : Set E3 :=
  {q | (defect g q < 0 ∧ ∀ i : Fin g, δ < ‖toCore i q‖) ∨ ∃ i : Fin g, q ∈ punctured i δ}

/-- The seam is open. -/
theorem isOpen_seamSet (g : ℕ) (δ : ℝ) : IsOpen (seamSet g δ) := by
  have hc : IsOpen {q : E3 | ∀ i : Fin g, δ < ‖toCore i q‖} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_toCore i).norm
  have hp : IsOpen {q : E3 | ∃ i : Fin g, q ∈ punctured i δ} := by
    simp only [ofPred_exists]
    exact isOpen_iUnion fun i => isOpen_punctured i δ
  exact ((isOpen_lt (contDiff_defect g).continuous continuous_const).inter hc).union hp

variable {δ : ℝ} {P : Fin g → Matrix (Fin 2) (Fin 2) ℤ} {q : E3}

/-- Points of the seam are in the open handlebody. -/
theorem defect_neg_of_mem_seamSet (h : IsThinRadius g δ) (hq : q ∈ seamSet g δ) :
    defect g q < 0 := by
  rcases hq with hq | ⟨i, hi⟩
  · exact hq.1
  · exact (h.2 i).2 q hi.2.le

/-- Points of the seam are off the cores. -/
theorem toCore_ne_zero_of_mem_seamSet (h : IsThinRadius g δ) (hq : q ∈ seamSet g δ) (i : Fin g) :
    toCore i q ≠ 0 := by
  intro h0
  rcases hq with hq | ⟨j, hj⟩
  · have := hq.2 i
    rw [h0, norm_zero] at this
    exact h.1.not_gt this
  · rcases eq_or_ne i j with rfl | hij
    · exact toCore_ne_zero hj h0
    · exact (h.lt_norm_toCore hij (by rw [h0, norm_zero]; exact h.1.le)).not_ge hj.2.le

/-- On a tube the map is the regluing. -/
theorem tubeMap_of_mem (h : IsThinRadius g δ) {i : Fin g} (hq : q ∈ punctured i δ) :
    tubeMap δ P q = reglue i (P i) q := by
  have he : ∃ i, q ∈ punctured i δ := ⟨i, hq⟩
  rw [tubeMap, dif_pos he, h.eq_of_mem he.choose_spec hq]

/-- Off the tubes the map is the identity. -/
theorem tubeMap_of_notMem (hq : ∀ i : Fin g, q ∉ punctured i δ) : tubeMap δ P q = q :=
  dif_neg fun ⟨i, hi⟩ => hq i hi

/-- Off the closed tubes the map is the identity. -/
theorem tubeMap_of_lt (hq : ∀ i : Fin g, δ < ‖toCore i q‖) : tubeMap δ P q = q :=
  tubeMap_of_notMem fun i hi => (hq i).not_gt hi.2

/-- The map keeps the seam. -/
theorem tubeMap_mem (h : IsThinRadius g δ) (hq : q ∈ seamSet g δ) :
    tubeMap δ P q ∈ seamSet g δ := by
  rcases hq with hq | ⟨i, hi⟩
  · rw [tubeMap_of_lt hq.2]
    exact Or.inl hq
  · rw [tubeMap_of_mem h hi]
    exact Or.inr ⟨i, reglue_mem (h.le_coreRadius i) (P i) hi⟩

/-- The inverse matrices give the inverse map. -/
theorem tubeMap_inv_tubeMap (h : IsThinRadius g δ) (hP : ∀ i, IsUnit (P i).det)
    (hq : q ∈ seamSet g δ) : tubeMap δ (fun i => (P i)⁻¹) (tubeMap δ P q) = q := by
  rcases hq with hq | ⟨i, hi⟩
  · rw [tubeMap_of_lt hq.2, tubeMap_of_lt hq.2]
  · rw [tubeMap_of_mem h hi, tubeMap_of_mem h (reglue_mem (h.le_coreRadius i) (P i) hi),
      reglue_inv_reglue (h.le_coreRadius i) (hP i) hi]

/-- The map is the inverse of that of the inverse matrices. -/
theorem tubeMap_tubeMap_inv (h : IsThinRadius g δ) (hP : ∀ i, IsUnit (P i).det)
    (hq : q ∈ seamSet g δ) : tubeMap δ P (tubeMap δ (fun i => (P i)⁻¹) q) = q := by
  rcases hq with hq | ⟨i, hi⟩
  · rw [tubeMap_of_lt hq.2, tubeMap_of_lt hq.2]
  · rw [tubeMap_of_mem h hi, tubeMap_of_mem h (reglue_mem (h.le_coreRadius i) _ hi),
      reglue_reglue_inv (h.le_coreRadius i) (hP i) hi]

/-- Near a point off the closed tubes the map is the identity. -/
theorem tubeMap_eventuallyEq_id (hq : ∀ i : Fin g, δ < ‖toCore i q‖) :
    tubeMap δ P =ᶠ[𝓝 q] id := by
  filter_upwards [Filter.eventually_all.2 fun i =>
    (isOpen_lt continuous_const (continuous_toCore i).norm).mem_nhds (hq i)] with p hp
  exact tubeMap_of_lt hp

/-- Near a point of a tube the map is the regluing. -/
theorem tubeMap_eventuallyEq_reglue (h : IsThinRadius g δ) {i : Fin g}
    (hq : q ∈ punctured i δ) : tubeMap δ P =ᶠ[𝓝 q] reglue i (P i) := by
  filter_upwards [(isOpen_punctured i δ).mem_nhds hq] with p hp using tubeMap_of_mem h hp

/-- The map is smooth on the seam. -/
theorem contDiffAt_tubeMap (h : IsThinRadius g δ) (hq : q ∈ seamSet g δ) :
    ContDiffAt ℝ ∞ (tubeMap δ P) q := by
  rcases hq with hq | ⟨i, hi⟩
  · exact contDiffAt_id.congr_of_eventuallyEq (tubeMap_eventuallyEq_id hq.2)
  · exact (contDiffAt_reglue (h.le_coreRadius i) (P i) hi).congr_of_eventuallyEq
      (tubeMap_eventuallyEq_reglue h hi)

/-- Positive regluings give a positive Jacobian on the seam. -/
theorem det_fderiv_tubeMap_pos (h : IsThinRadius g δ)
    (hpos : ∀ i, ∀ q ∈ punctured i δ, 0 < (fderiv ℝ (reglue i (P i)) q).det)
    (hq : q ∈ seamSet g δ) : 0 < (fderiv ℝ (tubeMap δ P) q).det := by
  rcases hq with hq | ⟨i, hi⟩
  · rw [(tubeMap_eventuallyEq_id hq.2).fderiv_eq, fderiv_id, ContinuousLinearMap.det,
      ContinuousLinearMap.coe_id, LinearMap.det_id]
    exact one_pos
  · rw [(tubeMap_eventuallyEq_reglue h hi).fderiv_eq]
    exact hpos i q hi

end Knot.CassonGordon.Filling
