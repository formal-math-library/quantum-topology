/-
Tests of boxes in Euclidean space.
-/
import Canon.Lemmas.FactorizationHomology.BoxOperad.Box
import Mathlib.Analysis.BoxIntegral.Box.Basic

/-!
# Tests of boxes in Euclidean space

The cube is a box, and so is every product of non-empty bounded open intervals, in one way only.
Boxes correspond, with their order, to the boxes of Mathlib; inclusions of boxes are read in their
parametrisations by the cube.  The tests of the set of points alone are in `Box/Core/Sanity.lean`.
-/

namespace FactorizationHomology

namespace RnBox

/-- **Example.** The box with centre `0` and half sides `1` is the cube. -/
theorem exists_set_eq_openCube (n : ℕ) :
    ∃ a : RnBox n, a.center = 0 ∧ a.radius = 1 ∧ a.set = InfinityCat.openCube n :=
  ⟨⟨0, 1, fun _ => one_pos⟩, rfl, rfl, Set.ext fun x =>
    RnBox.mem_set.trans (by simp [RnBox.lo, RnBox.hi, InfinityCat.mem_openCube_iff])⟩

/-- Each product of non-empty bounded open intervals is the set of exactly one box. -/
theorem existsUnique_set_eq {n : ℕ} (l h : Fin n → ℝ) (hlh : ∀ i, l i < h i) :
    ∃! a : RnBox n, a.set = Set.univ.pi fun i => Set.Ioo (l i) (h i) := by
  refine ⟨ofEnds l h hlh, ?_, fun b hb => set_injective (hb.trans ?_)⟩
  · simp only [RnBox.set, lo_ofEnds, hi_ofEnds]
  · simp only [RnBox.set, lo_ofEnds, hi_ofEnds]

/-- **Example.** The sides may differ: the box `(1, 5) × (-1, 0)`. -/
theorem exists_box_sides :
    ∃ a : RnBox 2, a.center = ![3, -1 / 2] ∧ a.radius = ![2, 1 / 2] ∧
      a.lo = ![1, -1] ∧ a.hi = ![5, 0] :=
  ⟨⟨![3, -1 / 2], ![2, 1 / 2], fun i => by fin_cases i <;> norm_num⟩, rfl, rfl,
    funext fun i => by fin_cases i <;> norm_num [RnBox.lo],
    funext fun i => by fin_cases i <;> norm_num [RnBox.hi]⟩

/-- A box is not empty, not a point and not the whole line. -/
theorem set_ne (a : RnBox 1) :
    a.set ≠ ∅ ∧ (∀ x, a.set ≠ {x}) ∧ a.set ≠ Set.univ := by
  have hr := a.radius_pos 0
  refine ⟨Set.nonempty_iff_ne_empty.1 ⟨_, a.center_mem⟩, fun x hx => ?_, fun hu => ?_⟩
  · have h1 : a.center ∈ ({x} : Set _) := hx ▸ a.center_mem
    have hmem : (fun _ => a.center 0 + a.radius 0 / 2) ∈ a.set := RnBox.mem_set.2 fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [RnBox.lo, RnBox.hi]
      constructor <;> linarith
    rw [hx] at hmem
    have h := congrFun ((Set.mem_singleton_iff.1 hmem).trans (Set.mem_singleton_iff.1 h1).symm) 0
    linarith
  · have h : (fun i => a.hi i) ∈ a.set := hu ▸ Set.mem_univ _
    exact lt_irrefl _ (RnBox.mem_set.1 h 0).2

/-! ### Inclusion -/

/-- Boxes are the boxes of Mathlib with the same ends, in the same order. -/
theorem exists_orderIso_boxIntegral (n : ℕ) :
    ∃ e : RnBox n ≃o BoxIntegral.Box (Fin n),
      ∀ a, (e a).lower = a.lo ∧ (e a).upper = a.hi := by
  let e : RnBox n ≃ BoxIntegral.Box (Fin n) :=
    { toFun := fun a => ⟨a.lo, a.hi, a.lo_lt_hi⟩
      invFun := fun b => ofEnds b.lower b.upper b.lower_lt_upper
      left_inv := fun a => ext_ends (lo_ofEnds _ _ _) (hi_ofEnds _ _ _)
      right_inv := fun b => by ext; simp [BoxIntegral.Box.mem_def] }
  refine ⟨⟨e, fun {a b} => BoxIntegral.Box.le_iff_bounds.trans ?_⟩, fun a => ⟨rfl, rfl⟩⟩
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

/-- The sets of boxes form a basis of the topology. -/
theorem isTopologicalBasis_range_set (n : ℕ) :
    TopologicalSpace.IsTopologicalBasis (Set.range (set : RnBox n → Set (Fin n → ℝ))) :=
  TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ ⟨a, ha⟩ => ha ▸ a.isOpen_set)
    fun x U hx hU => by
      obtain ⟨a, ha, hsub⟩ := exists_mem_subset hU hx
      exact ⟨a.set, ⟨a, rfl⟩, ha ▸ a.center_mem, hsub⟩

/-- Inclusion is not total: two boxes of the same size side by side. -/
theorem exists_not_le : ∃ a b : RnBox 1, ¬a ≤ b ∧ ¬b ≤ a ∧ Disjoint a.set b.set := by
  refine ⟨⟨0, 1, fun _ => one_pos⟩, ⟨2, 1, fun _ => one_pos⟩, fun h => ?_, fun h => ?_, ?_⟩
  · have := (h 0).1; norm_num [lo] at this
  · have := (h 0).2; norm_num [hi] at this
  · rw [Set.disjoint_left]
    intro x hx hy
    have h1 := (mem_set.1 hx 0).2
    have h2 := (mem_set.1 hy 0).1
    norm_num [lo, hi] at h1 h2
    linarith

/-- The join of two boxes is the least box with both sets of points in it. -/
theorem sup_le_iff_set_subset (n : ℕ) (a b c : RnBox n) :
    a ⊔ b ≤ c ↔ a.set ⊆ c.set ∧ b.set ⊆ c.set := by
  rw [sup_le_iff, set_subset_iff, set_subset_iff]

/-- The join of `(0, 1)` and `(2, 3)` is `(0, 3)`. -/
theorem sup_example (a b : RnBox 1) (ha : a.lo 0 = 0 ∧ a.hi 0 = 1)
    (hb : b.lo 0 = 2 ∧ b.hi 0 = 3) : (a ⊔ b).center 0 = 3 / 2 ∧ (a ⊔ b).radius 0 = 3 / 2 := by
  change (min (a.lo 0) (b.lo 0) + max (a.hi 0) (b.hi 0)) / 2 = 3 / 2 ∧
    (max (a.hi 0) (b.hi 0) - min (a.lo 0) (b.lo 0)) / 2 = 3 / 2
  rw [ha.1, ha.2, hb.1, hb.2]
  norm_num

/-! ### Parametrisations -/

/-- The parametrisation takes the centre and the corners of the cube to those of the box. -/
theorem param_center_corners (n : ℕ) (a : RnBox n) :
    a.param 0 = a.center ∧ a.param 1 = a.hi ∧ a.param (-1) = a.lo := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> simp [param, lo, hi] <;> ring

/-- **Example.** The embedding of `(1, 5) × (-1, 0)` in `(-1, 7) × (-2, 2)` halves and quarters the
sides, and moves the centre down by a quarter in the second coordinate. -/
theorem emb_example (a b : RnBox 2) (h : a ≤ b) (hac : a.center = ![3, -1 / 2])
    (har : a.radius = ![2, 1 / 2]) (hbc : b.center = ![3, 0]) (hbr : b.radius = ![4, 2]) :
    (emb h).scale = ![1 / 2, 1 / 4] ∧ (emb h).shift = ![0, -1 / 4] := by
  rw [scale_emb, shift_emb]
  constructor <;> funext i <;> fin_cases i <;> norm_num [hac, har, hbc, hbr]

/-- A box in the cube, read as a box of `ℝⁿ`, has as points the image of its embedding. -/
theorem set_ofRectEmb_eq_image (n : ℕ) (c : InfinityCat.RectEmb n) :
    (ofRectEmb c).set = c.toFun '' InfinityCat.openCube n :=
  set_ofRectEmb c

/-- As an open subset in any universe, a box has the points of the box. -/
theorem up_mem_openSet_iff (n : ℕ) (a : RnBox n) (x : Fin n → ℝ) :
    ULift.up x ∈ a.openSet ↔ ∀ i, a.lo i < x i ∧ x i < a.hi i :=
  mem_set

end RnBox

end FactorizationHomology
