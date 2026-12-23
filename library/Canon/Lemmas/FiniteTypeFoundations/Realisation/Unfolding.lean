/-
A connected open part of the plane unfolded into the model surface.
-/
import Canon.FiniteTypeFoundations.FiniteType.Realisation
import Canon.Lemmas.FiniteTypeFoundations.Realisation.HandleCharts

/-!
# A planar part of the boundary of a cobordism

The plane coordinate `x + L i` is unfolded onto the model surface: `L` runs from the top square
over the front face to the bottom square.  A box which meets no handle, together with round rings
about the handles, is an open connected part of the plane on which this extends to a continuous
injective map carrying ellipses in the rings to the curves of the colours.

## Main results

* `FiniteTypeFoundations.Unfolding.unfolding_mem`, `continuousOn_unfolding`, `injOn_unfolding`.
* `FiniteTypeFoundations.Unfolding.unfolding_topCircle`, `unfolding_bottomCircle`.
* `FiniteTypeFoundations.Unfolding.isOpen_unfoldDomain`, `isPreconnected_unfoldDomain`.
-/

open Set

noncomputable section

namespace FiniteTypeFoundations.Unfolding

variable {g f : ℕ}

/-- A plane vector scaled by `a` horizontally and by `b` vertically. -/
def scalePlane (a b : ℝ) (u : ℂ) : ℂ :=
  ⟨a * u.re, b * u.im⟩

/-- The coordinates about the parallel of top handle `i` of a point of the plane. -/
def topCoord (i : Fin g) (ζ : ℂ) : ℂ :=
  ⟨3 * (((g : ℝ) + 1) / 2 * (ζ.re + 1) - ((i : ℕ) + 1)), 3 * (ζ.im - 1)⟩

/-- The coordinates about the right foot of bottom handle `j` of a point of the plane. -/
def bottomCoord (j : Fin f) (ζ : ℂ) : ℂ :=
  ⟨((f : ℝ) + 1) / 2 * (ζ.re + 1) - ((j : ℕ) + 1) - 1 / 4, -(ζ.im + 3)⟩

/-- The centre of the ellipse of top handle `i`. -/
def topCentre (i : Fin g) : ℂ :=
  ⟨2 * (((i : ℕ) : ℝ) + 1) / ((g : ℝ) + 1) - 1, 1⟩

/-- The centre of the ellipse of bottom handle `j`. -/
def bottomCentre (j : Fin f) : ℂ :=
  ⟨2 * (((j : ℕ) : ℝ) + 1 + 1 / 4) / ((f : ℝ) + 1) - 1, -3⟩

theorem continuous_scalePlane (a b : ℝ) : Continuous (scalePlane a b) := by
  have : scalePlane a b = fun u : ℂ =>
      ((a * u.re : ℝ) : ℂ) + ((b * u.im : ℝ) : ℂ) * Complex.I := by
    funext u
    exact Complex.ext (by simp [scalePlane]) (by simp [scalePlane])
  rw [this]
  fun_prop

theorem topCoord_topCentre (i : Fin g) (u : ℂ) :
    topCoord i (topCentre i + scalePlane (2 / (3 * ((g : ℝ) + 1))) (1 / 3) u) = u := by
  have : ((g : ℝ) + 1) ≠ 0 := by positivity
  apply Complex.ext <;> simp [topCoord, topCentre, scalePlane]
  field_simp
  ring

theorem bottomCoord_bottomCentre (j : Fin f) (u : ℂ) :
    bottomCoord j (bottomCentre j + scalePlane (1 / (8 * ((f : ℝ) + 1))) (1 / 16) u) =
      ((1 / 16 : ℝ) : ℂ) * (starRingEnd ℂ) u := by
  have : ((f : ℝ) + 1) ≠ 0 := by positivity
  apply Complex.ext <;> simp [bottomCoord, bottomCentre, scalePlane]
  field_simp
  ring

theorem continuous_topCoord (i : Fin g) : Continuous (topCoord i) := by
  have : topCoord i = fun ζ : ℂ =>
      ((3 * (((g : ℝ) + 1) / 2 * (ζ.re + 1) - ((i : ℕ) + 1)) : ℝ) : ℂ) +
      ((3 * (ζ.im - 1) : ℝ) : ℂ) * Complex.I := by
    funext ζ
    exact Complex.ext (by simp [topCoord]) (by simp [topCoord])
  rw [this]
  fun_prop

theorem continuous_bottomCoord (j : Fin f) : Continuous (bottomCoord j) := by
  have : bottomCoord j = fun ζ : ℂ =>
      ((((f : ℝ) + 1) / 2 * (ζ.re + 1) - ((j : ℕ) + 1) - 1 / 4 : ℝ) : ℂ) +
      ((-(ζ.im + 3) : ℝ) : ℂ) * Complex.I := by
    funext ζ
    exact Complex.ext (by simp [bottomCoord]) (by simp [bottomCoord])
  rw [this]
  fun_prop

theorem eq_of_topCoord_eq {i : Fin g} {ζ ξ : ℂ} (h : topCoord i ζ = topCoord i ξ) : ζ = ξ := by
  have hg : (0 : ℝ) < ((g : ℝ) + 1) / 2 := by positivity
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [topCoord] at h0 h1
  exact Complex.ext (by nlinarith) (by linarith)

theorem eq_of_bottomCoord_eq {j : Fin f} {ζ ξ : ℂ} (h : bottomCoord j ζ = bottomCoord j ξ) :
    ζ = ξ := by
  have hf : (0 : ℝ) < ((f : ℝ) + 1) / 2 := by positivity
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [bottomCoord] at h0 h1
  exact Complex.ext (by nlinarith) (by linarith)

/-- Two top handles are three apart in their coordinates. -/
theorem three_le_norm_topCoord_add {i k : Fin g} (h : i ≠ k) (ζ : ℂ) :
    3 ≤ ‖topCoord i ζ‖ + ‖topCoord k ζ‖ := by
  refine le_trans ?_ (norm_sub_le _ _)
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  have e : (topCoord i ζ - topCoord k ζ).re = 3 * (((k : ℕ) : ℝ) - ((i : ℕ) : ℝ)) := by
    simp [topCoord]
    ring
  rw [e, abs_mul, abs_of_pos (three_pos : (0 : ℝ) < 3)]
  linarith [one_le_abs_index_sub (Ne.symm h)]

/-- Two right feet are one apart in their coordinates. -/
theorem one_le_norm_bottomCoord_add {j k : Fin f} (h : j ≠ k) (ζ : ℂ) :
    1 ≤ ‖bottomCoord j ζ‖ + ‖bottomCoord k ζ‖ := by
  refine le_trans ?_ (norm_sub_le _ _)
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  have e : (bottomCoord j ζ - bottomCoord k ζ).re = ((k : ℕ) : ℝ) - ((j : ℕ) : ℝ) := by
    simp [bottomCoord]
  rw [e]
  exact one_le_abs_index_sub (Ne.symm h)

/-- The top square, the front face and the bottom square laid out along `L`. -/
def layOut (ζ : ℂ) : Space :=
  !₂[ζ.re, -1 + max 0 ζ.im + max 0 (-2 - ζ.im), max (-1) (min 1 (1 + ζ.im))]

theorem layOut_injective : Function.Injective layOut := fun ζ ξ h => by
  have h0 : ζ.re = ξ.re := congrArg (fun q : Space => q 0) h
  have h1 : -1 + max 0 ζ.im + max 0 (-2 - ζ.im) = -1 + max 0 ξ.im + max 0 (-2 - ξ.im) :=
    congrArg (fun q : Space => q 1) h
  have h2 : max (-1) (min 1 (1 + ζ.im)) = max (-1) (min 1 (1 + ξ.im)) :=
    congrArg (fun q : Space => q 2) h
  have key : ∀ L : ℝ,
      (0 ≤ L ∧ max 0 L + max 0 (-2 - L) = L ∧ max (-1) (min 1 (1 + L)) = 1) ∨
      (-2 < L ∧ L < 0 ∧ max 0 L + max 0 (-2 - L) = 0 ∧ max (-1) (min 1 (1 + L)) = 1 + L) ∨
      (L ≤ -2 ∧ max 0 L + max 0 (-2 - L) = -2 - L ∧ max (-1) (min 1 (1 + L)) = -1) := fun L => by
    rcases le_or_gt 0 L with h | h
    · refine .inl ⟨h, ?_, ?_⟩
      · rw [max_eq_right h, max_eq_left (by linarith : -2 - L ≤ 0), add_zero]
      · rw [min_eq_left (by linarith), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    rcases le_or_gt L (-2) with h' | h'
    · refine .inr (.inr ⟨h', ?_, ?_⟩)
      · rw [max_eq_left h.le, max_eq_right (by linarith : 0 ≤ -2 - L), zero_add]
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    · refine .inr (.inl ⟨h', h, ?_, ?_⟩)
      · rw [max_eq_left h.le, max_eq_left (by linarith : -2 - L ≤ 0), add_zero]
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  refine Complex.ext h0 ?_
  rcases key ζ.im with ⟨a, b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, b, c⟩ <;>
    rcases key ξ.im with ⟨a₁, b₁, c₁⟩ | ⟨a₁, a₁', b₁, c₁⟩ | ⟨a₁, b₁, c₁⟩ <;>
    rw [c, c₁] at h2 <;> linarith

theorem layOut_of_nonneg {ζ : ℂ} (h : 0 ≤ ζ.im) : layOut ζ = !₂[ζ.re, -1 + ζ.im, 1] := by
  rw [layOut, max_eq_right h, max_eq_left (by linarith : -2 - ζ.im ≤ 0), add_zero,
    min_eq_left (by linarith), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]

theorem layOut_of_le {ζ : ℂ} (h : ζ.im ≤ -2) : layOut ζ = !₂[ζ.re, -3 - ζ.im, -1] := by
  rw [layOut, max_eq_left (by linarith : ζ.im ≤ 0), max_eq_right (by linarith : 0 ≤ -2 - ζ.im),
    min_eq_right (by linarith), max_eq_left (by linarith)]
  ext k
  fin_cases k <;> simp
  ring

theorem layOut_eq_handlePoint_top (i : Fin g) {ζ : ℂ} (h : 0 ≤ ζ.im) :
    layOut ζ = handlePoint i ((topCoord i ζ).re / 3) ((topCoord i ζ).im / 3) 0 + vertical := by
  have : ((g : ℝ) + 1) ≠ 0 := by positivity
  rw [layOut_of_nonneg h]
  ext k
  fin_cases k <;> simp [handlePoint, vertical, topCoord]
  · field_simp
    ring
  · ring

theorem layOut_eq_handlePoint_bottom (j : Fin f) {ζ : ℂ} (h : ζ.im ≤ -2) :
    layOut ζ = handlePoint j (1 / 4 + (bottomCoord j ζ).re) (bottomCoord j ζ).im 0 - vertical := by
  have : ((f : ℝ) + 1) ≠ 0 := by positivity
  rw [layOut_of_le h]
  ext k
  fin_cases k <;> simp [handlePoint, vertical, bottomCoord]
  · field_simp
    ring
  · ring

open Classical in
/-- The correction near the parallel of top handle `i`. -/
def topShift (i : Fin g) (ζ : ℂ) : Space :=
  if ‖topCoord i ζ‖ < 3 / 2 then topPoint i (topChart (topCoord i ζ)) -
    handlePoint i ((topCoord i ζ).re / 3) ((topCoord i ζ).im / 3) 0 else 0

/-- The correction near the right foot of bottom handle `j`. -/
def bottomShift (j : Fin f) (ζ : ℂ) : Space :=
  bottomPoint j (bottomCoord j ζ) -
    handlePoint j (1 / 4 + (bottomCoord j ζ).re) (bottomCoord j ζ).im 0

/-- The unfolding of the plane into space. -/
def unfolding (g f : ℕ) (ζ : ℂ) : Space :=
  layOut ζ + ∑ i : Fin g, topShift i ζ + ∑ j : Fin f, bottomShift j ζ

/-- The box which meets no handle. -/
def freeBox : Set ℂ :=
  {ζ | ζ.re ∈ Ioo (-1 : ℝ) 1 ∧ ζ.im ∈ Ioo (-(29 / 10) : ℝ) (7 / 10)}

/-- The ring about the parallel of top handle `i`. -/
def topRing (i : Fin g) : Set ℂ :=
  {ζ | ‖topCoord i ζ‖ ∈ Ioo (7 / 10 : ℝ) (29 / 20)}

/-- The ring about the right foot of bottom handle `j`. -/
def bottomRing (j : Fin f) : Set ℂ :=
  {ζ | ‖bottomCoord j ζ‖ ∈ Ioo (7 / 160 : ℝ) (11 / 50)}

/-- The part of the plane that is unfolded. -/
def unfoldDomain (g f : ℕ) : Set ℂ :=
  freeBox ∪ (⋃ i : Fin g, topRing i) ∪ ⋃ j : Fin f, bottomRing j

theorem isOpen_unfoldDomain (g f : ℕ) : IsOpen (unfoldDomain g f) :=
  ((((isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)).union
      (isOpen_iUnion fun i => isOpen_Ioo.preimage (continuous_topCoord i).norm)).union
        (isOpen_iUnion fun j => isOpen_Ioo.preimage (continuous_bottomCoord j).norm))

theorem freeBox_subset : freeBox ⊆ unfoldDomain g f :=
  subset_union_left.trans subset_union_left

theorem topRing_subset (i : Fin g) : topRing i ⊆ unfoldDomain g f :=
  ((subset_iUnion topRing i).trans subset_union_right).trans subset_union_left

theorem bottomRing_subset (j : Fin f) : bottomRing j ⊆ unfoldDomain g f :=
  (subset_iUnion bottomRing j).trans subset_union_right

/-- The height of a point of a top ring. -/
theorem im_bounds_of_topRing {i : Fin g} {ζ : ℂ} (h : ‖topCoord i ζ‖ < 3 / 2) :
    1 / 2 < ζ.im ∧ ζ.im < 3 / 2 := by
  have := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h)
  simp only [topCoord] at this
  constructor <;> linarith

/-- The height of a point of a bottom ring. -/
theorem im_bounds_of_bottomRing {j : Fin f} {ζ : ℂ} {r : ℝ} (h : ‖bottomCoord j ζ‖ < r) :
    -3 - r < ζ.im ∧ ζ.im < -3 + r := by
  have := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h)
  simp only [bottomCoord] at this
  constructor <;> linarith

/-- In the domain the coordinates about every top handle are away from the centre, and in reach
of the chart when they are small. -/
theorem topCoord_facts {ζ : ℂ} (hζ : ζ ∈ unfoldDomain g f) (i : Fin g) :
    7 / 10 < ‖topCoord i ζ‖ ∧ (‖topCoord i ζ‖ < 29 / 20 ∨ (topCoord i ζ).im < -(9 / 10) ∨
      3 / 2 < ‖topCoord i ζ‖) := by
  have hlow : (topCoord i ζ).im < -(9 / 10) → 7 / 10 < ‖topCoord i ζ‖ := fun h =>
    lt_of_lt_of_le (by linarith [neg_le_abs (topCoord i ζ).im]) (Complex.abs_im_le_norm _)
  rcases hζ with (⟨-, -, h⟩ | h) | h
  · have : (topCoord i ζ).im < -(9 / 10) := by simp only [topCoord]; linarith
    exact ⟨hlow this, .inr (.inl this)⟩
  · obtain ⟨k, h1, h2⟩ := mem_iUnion.1 h
    rcases eq_or_ne i k with rfl | hik
    · exact ⟨h1, .inl h2⟩
    · have := three_le_norm_topCoord_add hik ζ
      exact ⟨by linarith, .inr (.inr (by linarith))⟩
  · obtain ⟨k, -, h2⟩ := mem_iUnion.1 h
    have : (topCoord i ζ).im < -(9 / 10) := by
      have := (im_bounds_of_bottomRing h2).2
      simp only [topCoord]
      linarith
    exact ⟨hlow this, .inr (.inl this)⟩

theorem mem_topDomain {ζ : ℂ} (hζ : ζ ∈ unfoldDomain g f) {i : Fin g}
    (h : ‖topCoord i ζ‖ ≤ 3 / 2) : topCoord i ζ ∈ topDomain := by
  obtain ⟨h1, h2⟩ := topCoord_facts hζ i
  exact ⟨h1, h, h2.imp id fun h3 => h3.resolve_right h.not_gt⟩

/-- In the domain the coordinates about every right foot are away from the centre. -/
theorem bottomCoord_facts {ζ : ℂ} (hζ : ζ ∈ unfoldDomain g f) (j : Fin f) :
    1 / 24 < ‖bottomCoord j ζ‖ ∧ (‖bottomCoord j ζ‖ < 1 / 12 → ‖bottomCoord j ζ‖ < 11 / 50) := by
  refine ⟨?_, fun h => h.trans (by norm_num)⟩
  have hfar : -(29 / 10) < ζ.im → 1 / 24 < ‖bottomCoord j ζ‖ := fun h => by
    refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
    refine lt_of_lt_of_le ?_ (neg_le_abs _)
    simp only [bottomCoord]
    linarith
  rcases hζ with (⟨-, h, -⟩ | h) | h
  · exact hfar h
  · obtain ⟨k, -, h2⟩ := mem_iUnion.1 h
    exact hfar (by linarith [(im_bounds_of_topRing (h2.trans (by norm_num))).1])
  · obtain ⟨k, h1, h2⟩ := mem_iUnion.1 h
    rcases eq_or_ne j k with rfl | hjk
    · linarith
    · linarith [one_le_norm_bottomCoord_add hjk ζ]

theorem topShift_eq_zero {i : Fin g} {ζ : ℂ} (h : 3 / 2 ≤ ‖topCoord i ζ‖) :
    topShift i ζ = 0 :=
  if_neg h.not_gt

theorem bottomShift_eq_zero {j : Fin f} {ζ : ℂ} (h : 1 / 12 ≤ ‖bottomCoord j ζ‖) :
    bottomShift j ζ = 0 := by
  rw [bottomShift, bottomPoint_of_le h, sub_self]

theorem bottomShift_eq_zero_of_im {j : Fin f} {ζ : ℂ} (h : -(29 / 10) ≤ ζ.im) :
    bottomShift j ζ = 0 := by
  refine bottomShift_eq_zero ((Complex.abs_im_le_norm _).trans' ?_)
  refine le_trans ?_ (neg_le_abs _)
  simp only [bottomCoord]
  linarith

/-- Near the parallel of top handle `i` the unfolding is the lift of the chart. -/
theorem unfolding_top {ζ : ℂ} {i : Fin g} (h : ‖topCoord i ζ‖ < 3 / 2) :
    unfolding g f ζ = topPoint i (topChart (topCoord i ζ)) + vertical := by
  have hL := (im_bounds_of_topRing h).1
  rw [unfolding, Finset.sum_eq_single i
      (fun k _ hk => topShift_eq_zero (by linarith [three_le_norm_topCoord_add hk ζ])) (by simp),
    Finset.sum_eq_zero (fun j _ => bottomShift_eq_zero_of_im (by linarith)), topShift, if_pos h,
    layOut_eq_handlePoint_top i (by linarith)]
  abel

/-- In the middle of the right foot of bottom handle `j` the unfolding climbs the tube. -/
theorem unfolding_bottom {ζ : ℂ} {j : Fin f} (h : ‖bottomCoord j ζ‖ < 11 / 50) :
    unfolding g f ζ = bottomPoint j (bottomCoord j ζ) - vertical := by
  have hL := (im_bounds_of_bottomRing h).2
  rw [unfolding, Finset.sum_eq_zero (s := Finset.univ) (f := fun i => topShift i ζ)
      (fun i _ => topShift_eq_zero (i := i) ?_),
    Finset.sum_eq_single j (fun k _ hk => bottomShift_eq_zero
      (by linarith [one_le_norm_bottomCoord_add hk ζ])) (by simp),
    bottomShift, layOut_eq_handlePoint_bottom j (by linarith)]
  · abel
  · refine (Complex.abs_im_le_norm _).trans' ?_
    refine le_trans ?_ (neg_le_abs _)
    simp only [topCoord]
    linarith

/-- Away from the parallels and the right feet the unfolding lays the plane out. -/
theorem unfolding_far {ζ : ℂ} (ht : ∀ i : Fin g, 3 / 2 ≤ ‖topCoord i ζ‖)
    (hb : ∀ j : Fin f, 1 / 12 ≤ ‖bottomCoord j ζ‖) : unfolding g f ζ = layOut ζ := by
  rw [unfolding, Finset.sum_eq_zero fun i _ => topShift_eq_zero (ht i),
    Finset.sum_eq_zero fun j _ => bottomShift_eq_zero (hb j), add_zero, add_zero]

/-- The three kinds of points of the domain. -/
theorem domain_cases {ζ : ℂ} (hζ : ζ ∈ unfoldDomain g f) :
    (∃ i : Fin g, ‖topCoord i ζ‖ < 3 / 2) ∨ (∃ j : Fin f, ‖bottomCoord j ζ‖ < 1 / 12) ∨
      ((∀ i : Fin g, 3 / 2 ≤ ‖topCoord i ζ‖) ∧ (∀ j : Fin f, 1 / 12 ≤ ‖bottomCoord j ζ‖) ∧
        (ζ ∈ freeBox ∨ ∃ j : Fin f, ζ ∈ bottomRing j)) := by
  by_cases h1 : ∃ i : Fin g, ‖topCoord i ζ‖ < 3 / 2
  · exact .inl h1
  by_cases h2 : ∃ j : Fin f, ‖bottomCoord j ζ‖ < 1 / 12
  · exact .inr (.inl h2)
  push Not at h1 h2
  refine .inr (.inr ⟨h1, h2, ?_⟩)
  rcases hζ with (h | h) | h
  · exact .inl h
  · obtain ⟨i, -, hi⟩ := mem_iUnion.1 h
    linarith [h1 i]
  · exact .inr (mem_iUnion.1 h)

theorem unfolding_mem {ζ : ℂ} (hζ : ζ ∈ unfoldDomain g f) :
    unfolding g f ζ ∈ modelSurface g f := by
  rcases domain_cases hζ with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨ht, hb, h⟩
  · rw [unfolding_top hi]
    exact .inl (.inl ⟨_, topPoint_topChart_mem (mem_topDomain hζ hi.le), rfl⟩)
  · have := bottomCoord_facts hζ j
    rw [unfolding_bottom (this.2 hj)]
    exact .inr ⟨_, bottomPoint_mem this.1 (this.2 hj), rfl⟩
  rcases h with ⟨hx, hL⟩ | ⟨j, h1, h2⟩
  · rw [unfolding_far ht hb]
    have hx' : |ζ.re| ≤ 1 := abs_le.2 ⟨hx.1.le, hx.2.le⟩
    have hfeet : ∀ {k : ℕ} (y : ℝ), 1 / 12 ≤ |y| → ∀ i : Fin k,
        (1 / 12 : ℝ) ^ 2 ≤ coreDistSq k i !₂[ζ.re, y, 0] := fun y hy i => by
      refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
      show (1 / 12 : ℝ) ^ 2 ≤ y ^ 2
      rw [← sq_abs y]
      gcongr
    rcases le_or_gt ζ.im (-2) with hb' | hb'
    · refine .inr ⟨!₂[ζ.re, -3 - ζ.im, 0], ⟨hx',
        abs_le.2 ⟨by simp; linarith, by simp; linarith [hL.1]⟩,
        le_rfl, .inl ⟨rfl, hfeet _ ?_⟩⟩, ?_⟩
      · linarith [hL.1, neg_le_abs (-3 - ζ.im)]
      · rw [layOut_of_le hb']
        ext k
        fin_cases k <;> simp [vertical]
    rcases le_or_gt ζ.im 0 with ha | ha
    · refine .inl (.inr ⟨?_, ?_⟩)
      · show max |ζ.re| |-1 + max 0 ζ.im + max 0 (-2 - ζ.im)| = 1
        rw [max_eq_left ha, max_eq_left (by linarith : -2 - ζ.im ≤ 0)]
        norm_num [hx']
      · show |max (-1) (min 1 (1 + ζ.im))| ≤ 1
        exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    · refine .inl (.inl ⟨!₂[ζ.re, -1 + ζ.im, 0], ⟨hx', abs_le.2 ⟨by simp; linarith,
        by simp; linarith [hL.2]⟩, le_rfl, .inl ⟨rfl, hfeet _ ?_⟩⟩, ?_⟩)
      · linarith [hL.2, neg_le_abs (-1 + ζ.im)]
      · rw [layOut_of_nonneg ha.le]
        ext k
        fin_cases k <;> simp [vertical]
  · rw [unfolding_bottom h2]
    exact .inr ⟨_, bottomPoint_mem ((by norm_num : (1 / 24 : ℝ) < 7 / 160).trans h1) h2, rfl⟩

theorem continuous_layOut : Continuous layOut := by
  unfold layOut
  fun_prop

theorem continuousOn_unfolding : ContinuousOn (unfolding g f) (unfoldDomain g f) := by
  refine (continuous_layOut.continuousOn.add (continuousOn_finsetSum _ fun i _ => ?_)).add
    (continuousOn_finsetSum _ fun j _ => ?_)
  · have hne : ∀ ζ ∈ unfoldDomain g f, topCoord i ζ ∈ ({0}ᶜ : Set ℂ) := fun ζ hζ h => by
      have := (topCoord_facts hζ i).1
      rw [mem_singleton_iff.1 h, norm_zero] at this
      norm_num at this
    have hlin : Continuous fun ζ : ℂ =>
        handlePoint i ((topCoord i ζ).re / 3) ((topCoord i ζ).im / 3) 0 := by
      have hF : Continuous fun w : ℂ => handlePoint i (w.re / 3) (w.im / 3) 0 := by
        unfold handlePoint
        fun_prop
      exact hF.comp (continuous_topCoord i)
    have hnear : ContinuousOn (fun ζ : ℂ => topPoint i (topChart (topCoord i ζ)) -
        handlePoint i ((topCoord i ζ).re / 3) ((topCoord i ζ).im / 3) 0) (unfoldDomain g f) :=
      ((continuous_topPoint i).comp_continuousOn (continuousOn_topChart.comp
        (continuous_topCoord i).continuousOn hne)).sub hlin.continuousOn
    refine ContinuousOn.if (fun ζ hζ => ?_) (hnear.mono inter_subset_left) continuousOn_const
    have hr : ‖topCoord i ζ‖ = 3 / 2 :=
      frontier_lt_subset_eq (continuous_topCoord i).norm continuous_const hζ.2
    obtain ⟨-, h | h | h⟩ := topCoord_facts hζ.1 i
    · linarith
    · rw [topPoint_topChart_of_norm_eq hr h, sub_self]
    · linarith
  · have hne : ∀ ζ ∈ unfoldDomain g f, bottomCoord j ζ ∈ ({0}ᶜ : Set ℂ) := fun ζ hζ h => by
      have := (bottomCoord_facts hζ j).1
      rw [mem_singleton_iff.1 h, norm_zero] at this
      norm_num at this
    have hlin : Continuous fun ζ : ℂ =>
        handlePoint j (1 / 4 + (bottomCoord j ζ).re) (bottomCoord j ζ).im 0 := by
      have hF : Continuous fun v : ℂ => handlePoint j (1 / 4 + v.re) v.im 0 := by
        unfold handlePoint
        fun_prop
      exact hF.comp (continuous_bottomCoord j)
    exact ((continuousOn_bottomPoint j).comp (continuous_bottomCoord j).continuousOn hne).sub
      hlin.continuousOn

/-- Where the unfolding lies near a parallel. -/
theorem top_spec {ζ : ℂ} (hζ : ζ ∈ unfoldDomain g f) {i : Fin g} (h : ‖topCoord i ζ‖ < 3 / 2) :
    1 ≤ unfolding g f ζ 2 ∧ -(1 / 2) < unfolding g f ζ 1 ∧
      |handleCoord g i (unfolding g f ζ)| < 1 / 2 := by
  have hn := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt
    (norm_topChart_lt (topCoord_facts hζ i).1 h))
  have hn' := (Complex.abs_re_le_norm _).trans_lt (norm_topChart_lt (topCoord_facts hζ i).1 h)
  obtain ⟨e0, e1, e2⟩ := topPoint_apply i (topChart (topCoord i ζ))
  rw [unfolding_top h]
  refine ⟨?_, ?_, ?_⟩
  · simp [vertical, e2]
    linarith [handleLift_nonneg (topChart (topCoord i ζ))]
  · simp [vertical, e1]
    linarith
  · have e : handleCoord g i (topPoint i (topChart (topCoord i ζ)) + vertical) =
        handleCoord g i (topPoint i (topChart (topCoord i ζ))) := by
      simp [handleCoord, vertical]
    rw [e, e0, abs_div, abs_of_pos (three_pos : (0 : ℝ) < 3)]
    linarith

/-- Where the unfolding lies on a tube at the bottom. -/
theorem bottom_spec {ζ : ℂ} (hζ : ζ ∈ unfoldDomain g f) {j : Fin f}
    (h : ‖bottomCoord j ζ‖ < 1 / 12) :
    unfolding g f ζ 2 ∈ Ioo (-1 : ℝ) 0 ∧ |unfolding g f ζ 1| ≤ 1 / 12 ∧
      |handleCoord f j (unfolding g f ζ)| < 1 / 2 := by
  obtain ⟨h24, h'⟩ := bottomCoord_facts hζ j
  obtain ⟨⟨u0, u1⟩, R0, R1, hsq⟩ := climb_spread h24 h
  obtain ⟨e0, e1, e2⟩ := bottomPoint_apply j (bottomCoord j ζ)
  have hs := Real.sin_pos_of_pos_of_lt_pi u0 u1
  have hs1 := Real.sin_le_one (climb ‖bottomCoord j ζ‖)
  rw [unfolding_bottom (h' h)]
  refine ⟨?_, ?_, ?_⟩
  · simp only [PiLp.sub_apply, e2, vertical, Matrix.cons_val, mem_Ioo]
    constructor <;> nlinarith
  · simp only [PiLp.sub_apply, e1, vertical, Matrix.cons_val, sub_zero]
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    nlinarith [sq_nonneg (spread ‖bottomCoord j ζ‖ * (bottomCoord j ζ).re)]
  · have e : handleCoord f j (bottomPoint j (bottomCoord j ζ) - vertical) =
        handleCoord f j (bottomPoint j (bottomCoord j ζ)) := by
      simp [handleCoord, vertical]
    rw [e, e0, abs_mul, abs_of_nonneg (by linarith :
      (0 : ℝ) ≤ 1 / 4 + spread ‖bottomCoord j ζ‖ * (bottomCoord j ζ).re)]
    nlinarith [Real.abs_cos_le_one (climb ‖bottomCoord j ζ‖),
      abs_nonneg (Real.cos (climb ‖bottomCoord j ζ‖))]

theorem injOn_unfolding : InjOn (unfolding g f) (unfoldDomain g f) := by
  -- a point near a parallel is no other laid out point
  have hTC : ∀ ζ ∈ unfoldDomain g f, ∀ ξ ∈ unfoldDomain g f, ∀ i : Fin g,
      ‖topCoord i ζ‖ < 3 / 2 → (∀ k : Fin g, 3 / 2 ≤ ‖topCoord k ξ‖) →
      (∀ k : Fin f, 1 / 12 ≤ ‖bottomCoord k ξ‖) → unfolding g f ζ ≠ unfolding g f ξ := by
    intro ζ hζ ξ hξ i hi ht hb e
    obtain ⟨hz, hy, -⟩ := top_spec hζ hi
    rw [e, unfolding_far ht hb] at hz hy
    simp only [layOut, Matrix.cons_val] at hz hy
    have hL : 0 ≤ ξ.im := by
      rcases le_max_iff.1 hz with h | h
      · norm_num at h
      · linarith [(le_min_iff.1 h).2]
    rw [unfolding_far ht hb, layOut_eq_handlePoint_top i hL, unfolding_top hi] at e
    have e' := add_right_cancel e
    have e0 := congrArg (handleCoord g i) e'
    have e1 : topPoint i (topChart (topCoord i ζ)) 1 = _ := congrArg (fun q : Space => q 1) e'
    rw [(topPoint_apply i _).1, handleCoord_handlePoint, sub_self, add_zero] at e0
    rw [(topPoint_apply i _).2.1] at e1
    have : topChart (topCoord i ζ) = topCoord i ξ :=
      Complex.ext (by linarith) (by simp [handlePoint] at e1; linarith)
    exact absurd (this ▸ norm_topChart_lt (topCoord_facts hζ i).1 hi) (ht i).not_gt
  have hBC : ∀ ζ ∈ unfoldDomain g f, ∀ ξ : ℂ, ∀ j : Fin f, ‖bottomCoord j ζ‖ < 1 / 12 →
      (∀ k : Fin g, 3 / 2 ≤ ‖topCoord k ξ‖) →
      (∀ k : Fin f, 1 / 12 ≤ ‖bottomCoord k ξ‖) → unfolding g f ζ ≠ unfolding g f ξ := by
    intro ζ hζ ξ j hj ht hb e
    obtain ⟨⟨hz, hz'⟩, hy, -⟩ := bottom_spec hζ hj
    rw [e, unfolding_far ht hb] at hz hz' hy
    simp only [layOut, Matrix.cons_val] at hz hz' hy
    have hz1 : -1 < min 1 (1 + ξ.im) := (lt_max_iff.1 hz).resolve_left (lt_irrefl _)
    have hz2 : min 1 (1 + ξ.im) < 0 := lt_of_le_of_lt (le_max_right _ _) hz'
    have h1 := (lt_min_iff.1 hz1).2
    have h2 : 1 + ξ.im < 0 := (min_lt_iff.1 hz2).resolve_left (by norm_num)
    rw [max_eq_left (by linarith : ξ.im ≤ 0), max_eq_left (by linarith : -2 - ξ.im ≤ 0)] at hy
    norm_num at hy
  intro ζ hζ ξ hξ e
  rcases domain_cases hζ with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨ht, hb, -⟩ <;>
    rcases domain_cases hξ with ⟨k, hk⟩ | ⟨l, hl⟩ | ⟨ht', hb', -⟩
  · obtain ⟨-, -, h1⟩ := top_spec hζ hi
    obtain ⟨-, -, h2⟩ := top_spec hξ hk
    rw [e] at h1
    obtain rfl : i = k := by
      by_contra hik
      linarith [one_le_abs_handleCoord_add hik (unfolding g f ξ)]
    rw [unfolding_top hi, unfolding_top hk] at e
    have e' := add_right_cancel e
    refine eq_of_topCoord_eq (injective_topChart (topCoord_facts hζ i).1 (topCoord_facts hξ i).1 ?_)
    obtain ⟨a0, a1, -⟩ := topPoint_apply i (topChart (topCoord i ζ))
    obtain ⟨b0, b1, -⟩ := topPoint_apply i (topChart (topCoord i ξ))
    rw [e'] at a0 a1
    exact Complex.ext (by linarith) (by linarith)
  · have h1 := (top_spec hζ hi).1
    rw [e] at h1
    linarith [(bottom_spec hξ hl).1.2]
  · exact absurd e (hTC ζ hζ ξ hξ i hi ht' hb')
  · have h1 := (top_spec hξ hk).1
    rw [← e] at h1
    linarith [(bottom_spec hζ hj).1.2]
  · obtain ⟨-, -, h1⟩ := bottom_spec hζ hj
    obtain ⟨-, -, h2⟩ := bottom_spec hξ hl
    rw [e] at h1
    obtain rfl : j = l := by
      by_contra hjl
      linarith [one_le_abs_handleCoord_add hjl (unfolding g f ξ)]
    obtain ⟨a, a'⟩ := bottomCoord_facts hζ j
    obtain ⟨b, b'⟩ := bottomCoord_facts hξ j
    rw [unfolding_bottom (a' hj), unfolding_bottom (b' hl)] at e
    exact eq_of_bottomCoord_eq
      (bottomPoint_injOn j ⟨a, hj⟩ ⟨b, hl⟩ (sub_left_injective e))
  · exact absurd e (hBC ζ hζ ξ j hj ht' hb')
  · exact absurd e.symm (hTC ξ hξ ζ hζ k hk ht hb)
  · exact absurd e.symm (hBC ξ hξ ζ l hl ht hb)
  · rw [unfolding_far ht hb, unfolding_far ht' hb'] at e
    exact layOut_injective e

/-- **The ellipse of a top handle goes to the parallel.** -/
theorem unfolding_topCircle (i : Fin g) (t : ℝ) :
    topCentre i + scalePlane (2 / (3 * ((g : ℝ) + 1))) (1 / 3) (Complex.exp (t * Complex.I)) ∈
      topRing i ∧
    unfolding g f (topCentre i + scalePlane (2 / (3 * ((g : ℝ) + 1))) (1 / 3)
      (Complex.exp (t * Complex.I))) = (colourCurve (g := g) (f := f) (.inl i) t : Space) := by
  refine ⟨?_, ?_⟩
  · show ‖topCoord i _‖ ∈ Ioo (7 / 10 : ℝ) (29 / 20)
    rw [topCoord_topCentre, Complex.norm_exp_ofReal_mul_I]
    norm_num
  · rw [unfolding_top (i := i) (
      by rw [topCoord_topCentre, Complex.norm_exp_ofReal_mul_I]; norm_num),
      topCoord_topCentre, topPoint_topChart_circle]
    rfl

/-- **The ellipse of a bottom handle goes to the meridian, run backwards.** -/
theorem unfolding_bottomCircle (j : Fin f) (t : ℝ) :
    bottomCentre j + scalePlane (1 / (8 * ((f : ℝ) + 1))) (1 / 16)
      (Complex.exp (-t * Complex.I)) ∈ bottomRing j ∧
    unfolding g f (bottomCentre j + scalePlane (1 / (8 * ((f : ℝ) + 1))) (1 / 16)
      (Complex.exp (-t * Complex.I))) = (colourCurve (g := g) (f := f) (.inr j) t : Space) := by
  have hc : (starRingEnd ℂ) (Complex.exp (-t * Complex.I)) = Complex.exp (t * Complex.I) := by
    rw [← Complex.exp_conj]
    simp
  have hn : ‖((1 / 16 : ℝ) : ℂ) * Complex.exp (t * Complex.I)‖ = 1 / 16 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real]
    norm_num
  refine ⟨?_, ?_⟩
  · show ‖bottomCoord j _‖ ∈ Ioo (7 / 160 : ℝ) (11 / 50)
    rw [bottomCoord_bottomCentre, hc, hn]
    norm_num
  · rw [unfolding_bottom (j := j) (by rw [bottomCoord_bottomCentre, hc, hn]; norm_num),
      bottomCoord_bottomCentre, hc, bottomPoint_circle]
    rfl

/-- **The domain is connected.** -/
theorem isPreconnected_unfoldDomain (g f : ℕ) : IsPreconnected (unfoldDomain g f) := by
  have hbox : IsPreconnected freeBox :=
    (((convex_Ioo (-1 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Ioo (-(29 / 10) : ℝ) (7 / 10)).linear_preimage Complex.imLm)).isPreconnected
  have hring : ∀ {a b : ℝ}, 0 < a →
      IsPreconnected {w : ℂ | ‖w‖ ∈ Ioo a b} := by
    intro a b ha
    have : {w : ℂ | ‖w‖ ∈ Ioo a b} =
        (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioo a b ×ˢ univ) := by
      ext w
      simp only [mem_image, mem_prod, mem_univ, and_true, Prod.exists]
      constructor
      · intro h
        exact ⟨‖w‖, Complex.arg w, h, Complex.norm_mul_exp_arg_mul_I w⟩
      · rintro ⟨r, θ, h, rfl⟩
        simpa [norm_mul, Complex.norm_exp_ofReal_mul_I, abs_of_pos (ha.trans h.1)] using h
    rw [this]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  have htop : ∀ i : Fin g, IsPreconnected (freeBox ∪ topRing i) := fun i => by
    have hpre : IsPreconnected (topRing i) := by
      have : topRing i = (fun u => topCentre i + scalePlane (2 / (3 * ((g : ℝ) + 1))) (1 / 3) u) ''
          {w : ℂ | ‖w‖ ∈ Ioo (7 / 10 : ℝ) (29 / 20)} := by
        ext ζ
        constructor
        · exact fun h => ⟨topCoord i ζ, h, eq_of_topCoord_eq (topCoord_topCentre i _)⟩
        · rintro ⟨u, hu, rfl⟩
          show ‖topCoord i _‖ ∈ Ioo (7 / 10 : ℝ) (29 / 20)
          rwa [topCoord_topCentre]
      rw [this]
      exact (hring (by norm_num)).image _
          (continuous_const.add (continuous_scalePlane _ _)).continuousOn
    refine hbox.union' ⟨topCentre i + scalePlane (2 / (3 * ((g : ℝ) + 1))) (1 / 3)
      (((6 / 5 : ℝ) : ℂ) * -Complex.I), ⟨?_, ?_⟩, ?_⟩ hpre
    · have h1 : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
      have h0 : (0 : ℝ) < (g : ℝ) + 1 := by positivity
      simp [topCentre, scalePlane]
      rw [sub_lt_iff_lt_add, div_lt_iff₀ h0]
      exact ⟨by positivity, by linarith⟩
    · simp [topCentre, scalePlane]
      norm_num
    · show ‖topCoord i _‖ ∈ Ioo (7 / 10 : ℝ) (29 / 20)
      rw [topCoord_topCentre]
      simp
      norm_num
  have hbot : ∀ j : Fin f, IsPreconnected (freeBox ∪ bottomRing j) := fun j => by
    have hpre : IsPreconnected (bottomRing j) := by
      have : bottomRing j =
          (fun u => bottomCentre j + scalePlane (1 / (8 * ((f : ℝ) + 1))) (1 / 16) u) ''
          {w : ℂ | ‖w‖ ∈ Ioo (7 / 10 : ℝ) (88 / 25)} := by
        ext ζ
        constructor
        · intro h
          refine ⟨(16 : ℝ) * (starRingEnd ℂ) (bottomCoord j ζ), ?_,
              eq_of_bottomCoord_eq (j := j) ?_⟩
          · obtain ⟨h1, h2⟩ := h
            show ‖_‖ ∈ Ioo (7 / 10 : ℝ) (88 / 25)
            rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
            exact ⟨by linarith, by linarith⟩
          · rw [bottomCoord_bottomCentre]
            rw [map_mul, Complex.conj_ofReal, Complex.conj_conj]
            push_cast
            ring
        · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
          show ‖bottomCoord j _‖ ∈ Ioo (7 / 160 : ℝ) (11 / 50)
          rw [bottomCoord_bottomCentre, norm_mul, RCLike.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (by norm_num)]
          exact ⟨by linarith, by linarith⟩
      rw [this]
      exact (hring (by norm_num)).image _
          (continuous_const.add (continuous_scalePlane _ _)).continuousOn
    refine hbox.union' ⟨bottomCentre j + scalePlane (1 / (8 * ((f : ℝ) + 1))) (1 / 16)
      (((3 : ℝ) : ℂ) * Complex.I), ⟨?_, ?_⟩, ?_⟩ hpre
    · have h1 : ((j : ℕ) : ℝ) + 1 ≤ f := by exact_mod_cast j.isLt
      have h0 : (0 : ℝ) < (f : ℝ) + 1 := by positivity
      simp [bottomCentre, scalePlane]
      rw [sub_lt_iff_lt_add, div_lt_iff₀ h0]
      exact ⟨by positivity, by linarith⟩
    · simp [bottomCentre, scalePlane]
      norm_num
    · show ‖bottomCoord j _‖ ∈ Ioo (7 / 160 : ℝ) (11 / 50)
      rw [bottomCoord_bottomCentre]
      simp
      norm_num
  refine isPreconnected_of_forall (⟨0, -1⟩ : ℂ) fun ζ hζ => ?_
  have h0 : (⟨0, -1⟩ : ℂ) ∈ freeBox := ⟨by norm_num, by norm_num⟩
  rcases hζ with (h | h) | h
  · exact ⟨freeBox, freeBox_subset, h0, h, hbox⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact ⟨_, union_subset freeBox_subset (topRing_subset i), .inl h0, .inr hi, htop i⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact ⟨_, union_subset freeBox_subset (bottomRing_subset j), .inl h0, .inr hj, hbot j⟩

end FiniteTypeFoundations.Unfolding
