/-
Changes of heights over the plane, and a push of a lower bridge across a kite.
-/
import Canon.Diagram.Polygonal
import Canon.Lemmas.BranchedCover.BridgeLink.Proofs.VerticalBridge
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.LinearCombination

/-!
# Moving bridges over the plane

Heights over the shadow of a compact set can be changed by a homeomorphism of space that keeps
the vertical lines, as long as the change agrees over double points.  A bridge below a straight
segment is pushed by a homeomorphism, which keeps all points that are not below the plane or not
over a kite around the segment, to the bridge below the two sides of a tent over the segment.

## Main statements

* `BranchedCover.BridgeLink.exists_homeomorph_heights`,
  `BranchedCover.BridgeLink.exists_homeomorph_tent`.
-/

open Set Diagram

noncomputable section

namespace BranchedCover.BridgeLink

theorem atHeight_shadow (x : EuclideanSpace ℝ (Fin 3)) : atHeight (polygonShadow x) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

theorem continuous_polygonShadow : Continuous polygonShadow :=
  (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)

/-- **Change of heights.**  The points of a compact set move along the vertical lines to the
heights `F`, when `F - b z` agrees over points with one shadow, for a positive function `b` of
the plane. -/
theorem exists_homeomorph_heights {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : ContinuousOn F K) {b : ℝ × ℝ → ℝ}
    (hbc : Continuous b) (hb : ∀ p, 0 < b p)
    (h : ∀ x ∈ K, ∀ y ∈ K, polygonShadow x = polygonShadow y →
      F x - b (polygonShadow x) * x 2 = F y - b (polygonShadow y) * y 2) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      ∀ x ∈ K, Φ x = atHeight (polygonShadow x) (F x) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  set Q := polygonShadow '' K
  have hQ : IsCompact Q := hK.image continuous_polygonShadow
  let π : K → Q := fun x => ⟨polygonShadow x.1, x.1, x.2, rfl⟩
  have hπ : Continuous π := (continuous_polygonShadow.comp continuous_subtype_val).subtype_mk _
  have hsurj : Function.Surjective π := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  choose s hs using hsurj
  let u : K → ℝ := fun x => F x.1 - b (polygonShadow x.1) * x.1 2
  have hu : Continuous u := (continuousOn_iff_continuous_domRestrict.1 hF).sub
    ((hbc.comp (continuous_polygonShadow.comp continuous_subtype_val)).mul
      ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val))
  have hκ : Continuous (u ∘ s) := by
    refine ((hπ.isClosedMap.isQuotientMap hπ fun q => ⟨s q, hs q⟩).continuous_iff).2 (hu.congr ?_)
    intro x
    exact h _ x.2 _ (s (π x)).2 (congrArg Subtype.val (hs (π x))).symm
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hQ.isClosed ⟨u ∘ s, hκ⟩
  refine ⟨⟨⟨fun x => atHeight (polygonShadow x) (b (polygonShadow x) * x 2 + G (polygonShadow x)),
      fun y => atHeight (polygonShadow y) ((y 2 - G (polygonShadow y)) / b (polygonShadow y)), fun x => ?_,
      fun x => ?_⟩,
    continuous_atHeight continuous_polygonShadow
      (((hbc.comp continuous_polygonShadow).mul (PiLp.continuous_apply 2 _ 2)).add
        (G.continuous.comp continuous_polygonShadow)),
    continuous_atHeight continuous_polygonShadow
      (((PiLp.continuous_apply 2 _ 2).sub (G.continuous.comp continuous_polygonShadow)).div
        (hbc.comp continuous_polygonShadow) fun x => (hb _).ne')⟩, fun x hx => ?_⟩
  · show atHeight (polygonShadow x)
      ((b (polygonShadow x) * x 2 + G (polygonShadow x) - G (polygonShadow x)) / b (polygonShadow x)) = x
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (hb _).ne', atHeight_shadow]
  · show atHeight (polygonShadow x)
      (b (polygonShadow x) * ((x 2 - G (polygonShadow x)) / b (polygonShadow x)) + G (polygonShadow x)) = x
    rw [mul_div_cancel₀ _ (hb _).ne', sub_add_cancel, atHeight_shadow]
  · have hGx : G (polygonShadow x) = u (s (π ⟨x, hx⟩)) :=
      congrFun (congrArg DFunLike.coe hG) (π ⟨x, hx⟩)
    have := h _ hx _ (s (π ⟨x, hx⟩)).2 (congrArg Subtype.val (hs (π ⟨x, hx⟩))).symm
    show atHeight (polygonShadow x) (b (polygonShadow x) * x 2 + G (polygonShadow x)) = _
    rw [hGx]
    simp only [u]
    rw [← this]
    ring_nf

/-- The least of three numbers, or zero when that is negative. -/
def clampMin (s a b : ℝ) : ℝ :=
  max 0 (min s (min a b))

theorem clampMin_eq {s a b a' b' D : ℝ} (hD : clampMin s a b = D) (ha : D ≤ a ↔ D ≤ a')
    (ha0 : a ≤ D ↔ a' ≤ D) (hb : D ≤ b ↔ D ≤ b') (hb0 : b ≤ D ↔ b' ≤ D) :
    clampMin s a' b' = D := by
  subst hD
  unfold clampMin at *
  rcases le_or_gt (min s (min a b)) 0 with h | h
  · rw [max_eq_left h] at *
    rw [min_le_iff, min_le_iff, ha0, hb0, ← min_le_iff, ← min_le_iff] at h
    rw [max_eq_left h]
  · rw [max_eq_right h.le] at *
    have h1 : min s (min a b) ≤ min s (min a' b') :=
      le_min (min_le_left _ _) (le_min (ha.1 ((min_le_right _ _).trans (min_le_left _ _)))
        (hb.1 ((min_le_right _ _).trans (min_le_right _ _))))
    have h2 : min s (min a' b') ≤ min s (min a b) := by
      rcases min_choice s (min a b) with e | e
      · rw [e]; exact min_le_left _ _
      rcases min_choice a b with e' | e'
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (ha0.1 (by rw [e, e']))
      · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (hb0.1 (by rw [e, e']))
    rw [le_antisymm h2 h1, max_eq_right h.le]

theorem clampMin_of_nonpos {s a b : ℝ} (h : s ≤ 0 ∨ a ≤ 0 ∨ b ≤ 0) : clampMin s a b = 0 :=
  max_eq_left (by simpa [min_le_iff] using h)

/-- The height of the tent over a point of the axis. -/
def tentHeight (u : ℝ) : ℝ :=
  max 0 (1 - |u|)

/-- How far the push moves at most, at a depth. -/
def tentShift (c u z : ℝ) : ℝ :=
  c * max 0 (min (tentHeight u) (-4 * z))

/-- How far the push moves a point. -/
def pushAmount (c w : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  clampMin (tentShift c (x 0) (x 2)) (c / w * (x 1 + w * tentHeight (x 0)))
    (c / (c + w) * ((c + w) * tentHeight (x 0) - x 1))

/-- How far the push back moves a point. -/
def pullAmount (c w : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  clampMin (tentShift c (x 0) (x 2)) (c / (c + w) * (x 1 + w * tentHeight (x 0)))
    (c / w * ((c + w) * tentHeight (x 0) - x 1))

/-- A point moved along the second axis. -/
def slide (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  atHeight (x 0, x 1 + t) (x 2)

theorem slide_slide (x : EuclideanSpace ℝ (Fin 3)) (t t' : ℝ) :
    slide (slide x t) t' = slide x (t + t') := by
  simp [slide, atHeight, add_assoc]

theorem slide_zero (x : EuclideanSpace ℝ (Fin 3)) : slide x 0 = x := by
  ext i
  fin_cases i <;> simp [slide, atHeight]

theorem continuous_pushAmount (c w : ℝ) : Continuous (pushAmount c w) := by
  unfold pushAmount clampMin tentShift tentHeight; fun_prop

theorem continuous_pullAmount (c w : ℝ) : Continuous (pullAmount c w) := by
  unfold pullAmount clampMin tentShift tentHeight; fun_prop

variable {c w : ℝ} (hc : 0 < c) (hw : 0 < w)

include hc hw in
theorem pullAmount_slide (x : EuclideanSpace ℝ (Fin 3)) :
    pullAmount c w (slide x (pushAmount c w x)) = pushAmount c w x := by
  set D := pushAmount c w x with hD
  set A := x 1 + w * tentHeight (x 0)
  set B := (c + w) * tentHeight (x 0) - x 1
  have hcw : 0 < c + w := by linarith
  have e1 : c / (c + w) * (x 1 + D + w * tentHeight (x 0)) - D = w / (c + w) * (c / w * A - D) := by
    simp only [A]; field_simp; ring
  have e2 : c / w * ((c + w) * tentHeight (x 0) - (x 1 + D)) - D =
      (c + w) / w * (c / (c + w) * B - D) := by
    simp only [B]; field_simp; ring
  have p1 : 0 < w / (c + w) := div_pos hw hcw
  have p2 : 0 < (c + w) / w := div_pos hcw hw
  refine clampMin_eq (a := c / w * A) (b := c / (c + w) * B) hD.symm ?_ ?_ ?_ ?_ <;>
    simp [slide, atHeight] <;> constructor <;> intro h <;> nlinarith

include hc hw in
theorem pushAmount_slide (x : EuclideanSpace ℝ (Fin 3)) :
    pushAmount c w (slide x (-pullAmount c w x)) = pullAmount c w x := by
  set D := pullAmount c w x with hD
  set A := x 1 + w * tentHeight (x 0)
  set B := (c + w) * tentHeight (x 0) - x 1
  have hcw : 0 < c + w := by linarith
  have e1 : c / w * (x 1 + -D + w * tentHeight (x 0)) - D = (c + w) / w * (c / (c + w) * A - D) := by
    simp only [A]; field_simp; ring
  have e2 : c / (c + w) * ((c + w) * tentHeight (x 0) - (x 1 + -D)) - D =
      w / (c + w) * (c / w * B - D) := by
    simp only [B]; field_simp; ring
  have p1 : 0 < w / (c + w) := div_pos hw hcw
  have p2 : 0 < (c + w) / w := div_pos hcw hw
  refine clampMin_eq (a := c / (c + w) * A) (b := c / w * B) hD.symm ?_ ?_ ?_ ?_ <;>
    simp [slide, atHeight] <;> constructor <;> intro h <;> nlinarith

include hc hw in
/-- **The push across a kite.**  A homeomorphism of space keeps all points that are not below
the plane or not over the kite between `(±1, 0)`, `(0, -w)` and `(0, c + w)`, and pushes the
bridge below the segment from `(-1, 0)` to `(1, 0)` to the bridge below the tent of height `c`. -/
theorem exists_homeomorph_tent :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      (∀ x, 0 ≤ x 2 → Φ x = x) ∧
      (∀ x, x 1 ≤ -(w * tentHeight (x 0)) ∨ (c + w) * tentHeight (x 0) ≤ x 1 → Φ x = x) ∧
      ∀ u : ℝ, Φ (atHeight (u, 0) (-(tentHeight u / 4))) =
        atHeight (u, c * tentHeight u) (-(tentHeight u / 4)) := by
  refine ⟨⟨⟨fun x => slide x (pushAmount c w x), fun x => slide x (-pullAmount c w x),
      fun x => ?_, fun x => ?_⟩, ?_, ?_⟩, fun x hx => ?_, fun x hx => ?_, fun u => ?_⟩
  · show slide (slide x (pushAmount c w x)) (-pullAmount c w (slide x (pushAmount c w x))) = x
    rw [pullAmount_slide hc hw, slide_slide, add_neg_cancel, slide_zero]
  · show slide (slide x (-pullAmount c w x)) (pushAmount c w (slide x (-pullAmount c w x))) = x
    rw [pushAmount_slide hc hw, slide_slide, neg_add_cancel, slide_zero]
  · exact continuous_atHeight ((PiLp.continuous_apply 2 _ 0).prodMk
      ((PiLp.continuous_apply 2 _ 1).add (continuous_pushAmount c w))) (PiLp.continuous_apply 2 _ 2)
  · exact continuous_atHeight ((PiLp.continuous_apply 2 _ 0).prodMk
      ((PiLp.continuous_apply 2 _ 1).add (continuous_pullAmount c w).neg))
      (PiLp.continuous_apply 2 _ 2)
  · show slide x (pushAmount c w x) = x
    rw [pushAmount, clampMin_of_nonpos (Or.inl ?_), slide_zero]
    refine mul_nonpos_of_nonneg_of_nonpos hc.le (max_le le_rfl ?_)
    exact (min_le_right _ _).trans (by linarith)
  · show slide x (pushAmount c w x) = x
    rw [pushAmount, clampMin_of_nonpos (Or.inr ?_), slide_zero]
    rcases hx with hx | hx
    · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    · exact Or.inr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  · show slide _ (pushAmount c w _) = _
    have ht : 0 ≤ tentHeight u := le_max_left _ _
    have hs : pushAmount c w (atHeight (u, 0) (-(tentHeight u / 4))) = c * tentHeight u := by
      have e1 : c / w * (0 + w * tentHeight u) = c * tentHeight u := by field_simp; ring
      have e2 : c / (c + w) * ((c + w) * tentHeight u - 0) = c * tentHeight u := by
        have : c + w ≠ 0 := by linarith
        field_simp; ring
      have e3 : -4 * -(tentHeight u / 4) = tentHeight u := by ring
      show clampMin (c * max 0 (min (tentHeight u) (-4 * -(tentHeight u / 4))))
        (c / w * (0 + w * tentHeight u)) (c / (c + w) * ((c + w) * tentHeight u - 0)) = _
      rw [e1, e2, e3, min_self, max_eq_right ht, clampMin, min_self, min_self]
      exact max_eq_right (mul_nonneg hc.le ht)
    rw [hs]
    simp [slide, atHeight]

end BranchedCover.BridgeLink
