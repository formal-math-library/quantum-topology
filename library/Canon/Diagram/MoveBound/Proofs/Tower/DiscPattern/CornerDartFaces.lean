/-
Darts as corners and sides of truncated tetrahedra.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.CornerForms

/-!
# Darts at corners of truncated tetrahedra

The darts of a patterned complex are read as the flags of finitely many truncated tetrahedra in a
space: a dart has a cell, a corner of it and a side of it at the corner, kept along rims.  Then its
regions are the sides and its cells the polytopes, as at a corner three darts have the three sides
and every point is reached from a corner along edges.

## Main definitions

* `LowDimensionalTopology.Tower.IsCornerDarts`: the conditions on cells, corners and sides.

## Main results

* `LowDimensionalTopology.Tower.IsCornerDarts.facet_eq`, `LowDimensionalTopology.Tower.IsCornerDarts.segment_eq`: the
  regions and edges.
-/

open Set NormalSurfaces NormalSurfaces.Retriangulate NormalSurfaces.Knottedness

noncomputable section

namespace LowDimensionalTopology.Tower

variable {ι : Type*} {L : ι → Fin 4 → ℝ}

variable [Fintype ι] [DecidableEq ι]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The darts of a complex as corners with sides of truncated tetrahedra placed by `e`. -/
structure IsCornerDarts {X : Type*} (Q : PatternedComplex) (L : X → ι → Fin 4 → ℝ)
    (e : X → (Fin 4 → ℝ) →ₗ[ℝ] E) (cellOf : Fin Q.size → X) (corner : Fin Q.size → Fin 4 → ℝ)
    (side : Fin Q.size → Fin 4 ⊕ ι) : Prop where
  /-- The bodies are truncated tetrahedra. -/
  separated : ∀ p, IsSeparatedCuts (L p)
  /-- The placings are injective. -/
  injective : ∀ p, Function.Injective (e p)
  /-- A dart has a corner with its side there. -/
  exists_corner : ∀ d, ∃ j : CutCorner (L (cellOf d)),
    cutPoint (L (cellOf d)) j = corner d ∧ side d ∈ cutSides (L (cellOf d)) j
  /-- An edge is in one cell. -/
  cellOf_flip : ∀ d, cellOf (Q.flip d) = cellOf d
  /-- A tail is in one cell. -/
  cellOf_rot : ∀ d, cellOf (Q.rot d) = cellOf d
  /-- A tail is one corner. -/
  corner_rot : ∀ d, corner (Q.rot d) = corner d
  /-- The side is kept along a rim. -/
  side_next : ∀ d, side (Q.next d) = side d
  /-- The sides at an edge differ. -/
  side_flip_ne : ∀ d, side (Q.flip d) ≠ side d
  /-- An edge has two ends. -/
  corner_flip_ne : ∀ d, corner (Q.flip d) ≠ corner d
  /-- Cell, corner and side name one dart. -/
  eq_of : ∀ d d', cellOf d = cellOf d' → corner d = corner d' → side d = side d' → d = d'
  /-- Every corner has a dart. -/
  exists_dart : ∀ p (j : CutCorner (L p)), ∃ d, cellOf d = p ∧ corner d = cutPoint (L p) j
  /-- A glued dart runs the other way. -/
  glue_flip : ∀ d, Q.kind d = .glued →
    e (cellOf (Q.glue d)) (corner (Q.glue d)) = e (cellOf d) (corner (Q.flip d))
  /-- An inner point of a polytope is in no other. -/
  cell_meet : ∀ p p' y y', y ∈ cutBody (L p) → y' ∈ cutBody (L p') → e p y = e p' y' →
    (∀ i, 0 < cutForm (L p) i y) → p = p'
  /-- An inner point of a side is in the glued side alone. -/
  side_meet : ∀ d p' y y', y ∈ cutBody (L (cellOf d)) → y' ∈ cutBody (L p') →
    e (cellOf d) y = e p' y' →
    (∀ i, cutForm (L (cellOf d)) i y = 0 ↔ i = side d) →
    p' = cellOf d ∨ Q.kind d = .glued ∧ p' = cellOf (Q.glue d) ∧
      ∀ i, cutForm (L p') i y' = 0 → i = side (Q.glue d)

namespace IsCornerDarts

variable {X : Type*} {Q : PatternedComplex} {L : X → ι → Fin 4 → ℝ}
  {e : X → (Fin 4 → ℝ) →ₗ[ℝ] E} {cellOf : Fin Q.size → X} {corner : Fin Q.size → Fin 4 → ℝ}
  {side : Fin Q.size → Fin 4 ⊕ ι} (H : IsCornerDarts Q L e cellOf corner side)
include H

omit [Fintype ι] in
/-- The turn reads the side of the flipped dart. -/
theorem side_rot (d : Fin Q.size) : side (Q.rot d) = side (Q.flip d) := by
  rw [← Q.next_flip d, H.side_next]

omit [Fintype ι] in
/-- A tail is in the body of its cell. -/
theorem corner_mem (d : Fin Q.size) : corner d ∈ cutBody (L (cellOf d)) := by
  obtain ⟨j, hj, -⟩ := H.exists_corner d
  exact hj ▸ cutPoint_mem_cutBody j

omit [Fintype ι] in
/-- A side vanishes at its corner. -/
theorem side_zero (d : Fin Q.size) : cutForm (L (cellOf d)) (side d) (corner d) = 0 := by
  obtain ⟨j, hj, hs⟩ := H.exists_corner d
  exact hj ▸ (cutForm_cutPoint j _).1 hs

omit [Fintype ι] in
/-- The three darts at a tail have the three sides of the corner. -/
theorem exists_triple (d : Fin Q.size) : ∃ j : CutCorner (L (cellOf d)),
    cutPoint (L (cellOf d)) j = corner d ∧
    cutSides (L (cellOf d)) j = {side d, side (Q.rot d), side (Q.rot (Q.rot d))} ∧
    side (Q.rot d) ≠ side d ∧ side (Q.rot (Q.rot d)) ≠ side d ∧
    side (Q.rot (Q.rot d)) ≠ side (Q.rot d) := by
  obtain ⟨j, hj, hs⟩ := H.exists_corner d
  have hz : ∀ i, cutForm (L (cellOf d)) i (corner d) = 0 → i ∈ cutSides (L (cellOf d)) j :=
    fun i hi => by_contra fun hn => ((cutForm_cutPoint j i).2 hn).ne' (hj ▸ hi)
  have h1 := H.side_zero (Q.rot d)
  rw [H.cellOf_rot, H.corner_rot] at h1
  have h2 := H.side_zero (Q.rot (Q.rot d))
  rw [H.cellOf_rot, H.cellOf_rot, H.corner_rot, H.corner_rot] at h2
  have hne : ∀ u, side (Q.rot u) ≠ side u := fun u h => Q.rot_ne u
    (H.eq_of _ _ (H.cellOf_rot u) (H.corner_rot u) h)
  have hne' : side (Q.rot (Q.rot d)) ≠ side d := fun h => hne (Q.rot (Q.rot d))
    (by rw [Q.rot_rot_rot, h])
  refine ⟨j, hj, (Finset.eq_of_subset_of_card_le ?_ ?_).symm, hne d, hne', hne _⟩
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hs, hz _ h1, hz _ h2⟩
  · rw [card_cutSides]
    exact (Finset.card_eq_three.2 ⟨_, _, _, (hne d).symm, hne'.symm, (hne _).symm, rfl⟩).ge

omit [Fintype ι] in
/-- **Darts at one corner of a cell are turns of one another.** -/
theorem eq_turn {d d' : Fin Q.size} (hc : cellOf d' = cellOf d) (hp : corner d' = corner d) :
    d' = d ∨ d' = Q.rot d ∨ d' = Q.rot (Q.rot d) := by
  obtain ⟨j, hj, hsides, -⟩ := H.exists_triple d
  have hm : side d' ∈ cutSides (L (cellOf d)) j := by
    refine by_contra fun hn => ((cutForm_cutPoint j _).2 hn).ne' ?_
    rw [hj, ← hp, ← hc]
    exact H.side_zero d'
  simp only [hsides, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h
  · exact Or.inl (H.eq_of _ _ hc hp h)
  · exact Or.inr (Or.inl (H.eq_of _ _ (by rw [hc, H.cellOf_rot])
      (by rw [hp, H.corner_rot]) h))
  · exact Or.inr (Or.inr (H.eq_of _ _ (by rw [hc, H.cellOf_rot, H.cellOf_rot])
      (by rw [hp, H.corner_rot, H.corner_rot]) h))

omit [Fintype ι] in
/-- Two sides at the head of a dart, and the third is positive. -/
theorem head_forms (d : Fin Q.size) :
    cutForm (L (cellOf d)) (side d) (corner (Q.flip d)) = 0 ∧
    cutForm (L (cellOf d)) (side (Q.rot d)) (corner (Q.flip d)) = 0 ∧
    0 < cutForm (L (cellOf d)) (side (Q.rot (Q.rot d))) (corner (Q.flip d)) := by
  have h1 := H.side_zero (Q.rot (Q.flip d))
  rw [H.cellOf_rot, H.corner_rot, H.cellOf_flip, H.side_rot, Q.flip_flip] at h1
  have h2 := H.side_zero (Q.flip d)
  rw [H.cellOf_flip, ← H.side_rot] at h2
  have hm := H.corner_mem (Q.flip d)
  rw [H.cellOf_flip] at hm
  refine ⟨h1, h2, (hm.2 _).lt_of_ne' fun h3 => ?_⟩
  obtain ⟨j, hj, hsides, -⟩ := H.exists_triple d
  refine H.corner_flip_ne d ((eq_cutPoint_of_cutSides j hm.1 fun i hi => ?_).trans hj)
  simp only [hsides, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> assumption

omit [Fintype ι] in
/-- **A point is a combination of the three edges at a corner.** -/
theorem exists_combination (d : Fin Q.size) {y : Fin 4 → ℝ} (hy : y ∈ sumOne) :
    ∃ a b c : ℝ, y - corner d = a • (corner (Q.flip d) - corner d) +
        b • (corner (Q.flip (Q.rot d)) - corner d) +
        c • (corner (Q.flip (Q.rot (Q.rot d))) - corner d) ∧
      a * cutForm (L (cellOf d)) (side (Q.rot (Q.rot d))) (corner (Q.flip d)) =
        cutForm (L (cellOf d)) (side (Q.rot (Q.rot d))) y ∧
      b * cutForm (L (cellOf d)) (side d) (corner (Q.flip (Q.rot d))) =
        cutForm (L (cellOf d)) (side d) y ∧
      c * cutForm (L (cellOf d)) (side (Q.rot d)) (corner (Q.flip (Q.rot (Q.rot d)))) =
        cutForm (L (cellOf d)) (side (Q.rot d)) y := by
  obtain ⟨j, hj, hsides, -⟩ := H.exists_triple d
  obtain ⟨a1, a2, a3⟩ := H.head_forms d
  obtain ⟨b1, b2, b3⟩ := H.head_forms (Q.rot d)
  obtain ⟨c1, c2, c3⟩ := H.head_forms (Q.rot (Q.rot d))
  simp only [H.cellOf_rot, Q.rot_rot_rot] at b1 b2 b3 c1 c2 c3
  refine ⟨cutForm (L (cellOf d)) (side (Q.rot (Q.rot d))) y /
      cutForm (L (cellOf d)) (side (Q.rot (Q.rot d))) (corner (Q.flip d)),
    cutForm (L (cellOf d)) (side d) y / cutForm (L (cellOf d)) (side d) (corner (Q.flip (Q.rot d))),
    cutForm (L (cellOf d)) (side (Q.rot d)) y /
      cutForm (L (cellOf d)) (side (Q.rot d)) (corner (Q.flip (Q.rot (Q.rot d)))),
    sub_eq_zero.1 (eq_zero_of_cutSides j ?_ fun i hi => ?_),
    div_mul_cancel₀ _ a3.ne', div_mul_cancel₀ _ b3.ne', div_mul_cancel₀ _ c3.ne'⟩
  · have hone : ∀ u, sumMap (corner u) = 1 := fun u =>
      (sumMap_apply _).trans (H.corner_mem u).1
    rw [← sumMap_apply]
    simp only [map_sub, map_add, map_smul, hone, sub_self, smul_zero, add_zero, sub_zero]
    rw [sumMap_apply, show ∑ b, y b = 1 from hy, sub_self]
  · have h0 : cutForm (L (cellOf d)) i (corner d) = 0 := hj ▸ (cutForm_cutPoint j i).1 hi
    rw [← formMap_apply]
    simp only [map_sub, map_add, map_smul, formMap_apply, h0, sub_zero, smul_eq_mul]
    simp only [hsides, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · simp [a1, c2, div_mul_cancel₀ _ b3.ne']
    · simp [a2, b1, div_mul_cancel₀ _ c3.ne']
    · simp [b2, c1, div_mul_cancel₀ _ a3.ne']

omit H in
/-- The coefficient of an edge at a point of the body. -/
theorem coeff_nonneg {a u w : ℝ} (h : a * u = w) (hu : 0 < u) (hw : 0 ≤ w) : 0 ≤ a :=
  nonneg_of_mul_nonneg_left (h ▸ hw) hu

omit [Fintype ι] in
/-- **An affine function below its value at a point falls along an edge at the corner.**
If the side of the dart vanishes at the point, that edge is on the side. -/
theorem exists_descent (d : Fin Q.size) {y : Fin 4 → ℝ} (hy : y ∈ cutBody (L (cellOf d)))
    (f : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (hlt : f y < f (corner d)) :
    f (corner (Q.flip d)) < f (corner d) ∨
    f (corner (Q.flip (Q.rot (Q.rot d)))) < f (corner d) ∨
    cutForm (L (cellOf d)) (side d) y ≠ 0 ∧ f (corner (Q.flip (Q.rot d))) < f (corner d) := by
  obtain ⟨a, b, c, he, ha, hb, hc⟩ := H.exists_combination d hy.1
  obtain ⟨-, -, a3⟩ := H.head_forms d
  obtain ⟨-, -, b3⟩ := H.head_forms (Q.rot d)
  obtain ⟨-, -, c3⟩ := H.head_forms (Q.rot (Q.rot d))
  simp only [H.cellOf_rot, Q.rot_rot_rot] at b3 c3
  have ha0 := coeff_nonneg ha a3 (hy.2 _)
  have hb0 := coeff_nonneg hb b3 (hy.2 _)
  have hc0 := coeff_nonneg hc c3 (hy.2 _)
  have e := congrArg f he
  simp only [map_sub, map_add, map_smul, smul_eq_mul] at e
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  by_cases hz : cutForm (L (cellOf d)) (side d) y = 0
  · have : b = 0 := (mul_eq_zero.1 (hb.trans hz)).resolve_right b3.ne'
    subst this
    nlinarith
  · have := h3 hz
    nlinarith

omit [Fintype ι] in
/-- The corner of least sum of the forms of a corner is that corner. -/
theorem exists_eq_of_closed {d₀ : Fin Q.size} (j : CutCorner (L (cellOf d₀)))
    (C : Fin Q.size → Prop) (hd₀ : C d₀) (hC : ∀ u, C u → cellOf u = cellOf d₀)
    (hstep : ∀ u, C u → corner u ≠ cutPoint (L (cellOf d₀)) j →
      ∀ f : (Fin 4 → ℝ) →ₗ[ℝ] ℝ, f (cutPoint (L (cellOf d₀)) j) < f (corner u) →
        ∃ u', C u' ∧ f (corner u') < f (corner u)) :
    ∃ u, C u ∧ corner u = cutPoint (L (cellOf d₀)) j := by
  classical
  let f : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := ∑ i ∈ cutSides (L (cellOf d₀)) j, formMap (L (cellOf d₀)) i
  have hf : ∀ z, f z = ∑ i ∈ cutSides (L (cellOf d₀)) j, cutForm (L (cellOf d₀)) i z := fun z => by
    simp [f, formMap_apply]
  obtain ⟨u, hu, hmin⟩ := (Finset.univ.filter C).exists_min_image (fun u => f (corner u))
    ⟨d₀, by simp [hd₀]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hmin
  refine ⟨u, hu, by_contra fun hne => ?_⟩
  have hm := H.corner_mem u
  rw [hC u hu] at hm
  have h0 : f (cutPoint (L (cellOf d₀)) j) = 0 := by
    rw [hf]
    exact Finset.sum_eq_zero fun i hi => (cutForm_cutPoint j i).1 hi
  have hlt : f (cutPoint (L (cellOf d₀)) j) < f (corner u) := by
    rw [h0, hf]
    refine (Finset.sum_nonneg fun i _ => hm.2 i).lt_of_ne' fun h => hne ?_
    exact eq_cutPoint_of_cutSides j hm.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => hm.2 i).1 h)
  obtain ⟨u', hu', hlt'⟩ := hstep u hu hne f hlt
  exact absurd (hmin u' hu') (not_le.2 hlt')

omit [Fintype ι] in
/-- The cell is kept by turns and flips. -/
theorem cellOf_eq_of_cellSetoid {d d' : Fin Q.size} (hd : Q.cellSetoid d d') :
    cellOf d = cellOf d' := by
  have hle : Q.cellSetoid ≤ Setoid.ker cellOf := StateCircles.circleSetoid_le
    (fun u => Setoid.ker_def.2 (H.cellOf_rot u).symm)
    fun u => Setoid.ker_def.2 (H.cellOf_flip u).symm
  exact hle hd

omit [Fintype ι] in
/-- **The darts of one cell are those over one polytope.** -/
theorem cellSetoid_iff {d d' : Fin Q.size} : Q.cellSetoid d d' ↔ cellOf d = cellOf d' := by
  refine ⟨H.cellOf_eq_of_cellSetoid, fun hd => ?_⟩
  obtain ⟨j, hj, -⟩ := H.exists_triple d'
  obtain ⟨j', hj'⟩ : ∃ j' : CutCorner (L (cellOf d)), cutPoint _ j' = corner d' := by
    rw [hd]; exact ⟨j, hj⟩
  have hrot : ∀ u, Q.cellSetoid u (Q.rot u) := StateCircles.circleSetoid_left Q.rot Q.flip
  have hflip : ∀ u, Q.cellSetoid u (Q.flip u) := StateCircles.circleSetoid_right Q.rot Q.flip
  obtain ⟨u, hu, hue⟩ := H.exists_eq_of_closed j' (Q.cellSetoid d) (Setoid.refl' _ d)
    (fun u hu => (H.cellOf_eq_of_cellSetoid hu).symm) fun u hu _ f hlt => by
      have hy : cutPoint (L (cellOf d)) j' ∈ cutBody (L (cellOf u)) := by
        rw [← H.cellOf_eq_of_cellSetoid hu]; exact cutPoint_mem_cutBody j'
      have hr := Setoid.trans' _ hu (hrot u)
      have hrr := Setoid.trans' _ hr (hrot (Q.rot u))
      rcases H.exists_descent u hy f hlt with h | h | ⟨-, h⟩
      · exact ⟨_, Setoid.trans' _ hu (hflip u), h⟩
      · exact ⟨_, Setoid.trans' _ hrr (hflip _), h⟩
      · exact ⟨_, Setoid.trans' _ hr (hflip _), h⟩
  rw [hj'] at hue
  rcases H.eq_turn ((H.cellOf_eq_of_cellSetoid hu).symm.trans hd) hue with rfl | rfl | rfl
  · exact hu
  · exact Setoid.trans' _ hu (Setoid.symm' _ (hrot d'))
  · exact Setoid.trans' _ hu (Setoid.symm' _ (Setoid.trans' _ (hrot d') (hrot _)))

omit [Fintype ι] in
/-- The side and cell are kept along a rim. -/
theorem eq_of_sameRegion {d d' : Fin Q.size} (hd : Q.SameRegion d d') :
    cellOf d' = cellOf d ∧ side d' = side d := by
  obtain ⟨k, rfl⟩ := hd.exists_nat_pow_eq
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih ⟨k, by simp⟩
    rw [pow_succ', Equiv.Perm.mul_apply]
    refine ⟨?_, by rw [H.side_next, h2]⟩
    rw [PatternedComplex.next_apply, H.cellOf_rot, H.cellOf_flip, h1]

omit [Fintype ι] in
/-- **The darts of one region are those over one side of a polytope.** -/
theorem sameRegion_iff {d d' : Fin Q.size} :
    Q.SameRegion d d' ↔ cellOf d' = cellOf d ∧ side d' = side d := by
  refine ⟨H.eq_of_sameRegion, fun ⟨hc, hs⟩ => ?_⟩
  obtain ⟨j, hj, -⟩ := H.exists_triple d'
  obtain ⟨j', hj'⟩ : ∃ j' : CutCorner (L (cellOf d)), cutPoint _ j' = corner d' := by
    rw [← hc]; exact ⟨j, hj⟩
  have hz : cutForm (L (cellOf d)) (side d) (cutPoint (L (cellOf d)) j') = 0 := by
    rw [hj', ← hs, ← hc]; exact H.side_zero d'
  obtain ⟨u, hu, hue⟩ := H.exists_eq_of_closed j' (Q.SameRegion d)
    (Equiv.Perm.SameCycle.refl _ _) (fun u hu => (H.eq_of_sameRegion hu).1) fun u hu _ f hlt => by
      obtain ⟨h1, h2⟩ := H.eq_of_sameRegion hu
      have hy : cutPoint (L (cellOf d)) j' ∈ cutBody (L (cellOf u)) := by
        rw [h1]; exact cutPoint_mem_cutBody j'
      rcases H.exists_descent u hy f hlt with h | h | ⟨h, -⟩
      · refine ⟨Q.next u, hu.trans (Equiv.Perm.SameCycle.refl _ _).apply_right, ?_⟩
        rwa [PatternedComplex.next_apply, H.corner_rot]
      · have e : Q.next (Q.flip (Q.rot (Q.rot u))) = u := by rw [Q.next_flip, Q.rot_rot_rot]
        refine ⟨_, hu.trans ?_, h⟩
        exact (Equiv.Perm.sameCycle_apply_left.1 (e.symm ▸ Equiv.Perm.SameCycle.refl _ u :
          Q.next.SameCycle (Q.next (Q.flip (Q.rot (Q.rot u)))) u)).symm
      · exact absurd (by rw [h1, h2]; exact hz) h
  obtain ⟨h1, h2⟩ := H.eq_of_sameRegion hu
  exact H.eq_of u d' (h1.trans hc.symm) (hue.trans hj') (h2.trans hs.symm) ▸ hu

omit [Fintype ι] in
/-- The corners with a given side in a cell are the tails of the darts there. -/
theorem image_corner_face (d : Fin Q.size) :
    corner '' {u | Q.SameRegion d u} = cutPoint (L (cellOf d)) ''
      {j | ∀ i ∈ ({side d} : Set _), i ∈ cutSides (L (cellOf d)) j} := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨h1, h2⟩ := H.eq_of_sameRegion hu
    obtain ⟨j, hj, hs⟩ : ∃ j : CutCorner (L (cellOf d)), cutPoint _ j = corner u ∧
        side d ∈ cutSides _ j := by
      rw [← h1, ← h2]; exact H.exists_corner u
    exact ⟨j, fun i hi => (mem_singleton_iff.1 hi).symm ▸ hs, hj⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨u, hu, hue⟩ := H.exists_dart _ j
    have hz : cutForm (L (cellOf u)) (side d) (corner u) = 0 := by
      rw [hu, hue]; exact (cutForm_cutPoint j _).1 (hj _ rfl)
    obtain ⟨j', hj', hsides, -⟩ := H.exists_triple u
    have hm : side d ∈ cutSides (L (cellOf u)) j' :=
      by_contra fun hn => ((cutForm_cutPoint j' _).2 hn).ne' (hj'.symm ▸ hz)
    simp only [hsides, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact ⟨u, H.sameRegion_iff.2 ⟨hu, h.symm⟩, hue⟩
    · exact ⟨Q.rot u, H.sameRegion_iff.2 ⟨(H.cellOf_rot u).trans hu, h.symm⟩,
        (H.corner_rot u).trans hue⟩
    · exact ⟨Q.rot (Q.rot u),
        H.sameRegion_iff.2 ⟨((H.cellOf_rot _).trans (H.cellOf_rot u)).trans hu, h.symm⟩,
        ((H.corner_rot _).trans (H.corner_rot u)).trans hue⟩

omit [Fintype ι] in
/-- The corners of a cell are the tails of its darts. -/
theorem image_corner_cell (d : Fin Q.size) :
    corner '' {u | Q.cellSetoid d u} = range (cutPoint (L (cellOf d))) := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j : CutCorner (L (cellOf d)), cutPoint _ j = corner u := by
      rw [H.cellSetoid_iff.1 hu]
      exact ⟨_, (H.exists_triple u).choose_spec.1⟩
    exact ⟨j, hj⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨u, hu, hue⟩ := H.exists_dart _ j
    exact ⟨u, H.cellSetoid_iff.2 hu.symm, hue⟩

/-- **A facet is a side of its polytope.** -/
theorem facet_eq (d : Fin Q.size) :
    facet Q (fun u => e (cellOf u) (corner u)) d = e (cellOf d) ''
      {y | y ∈ cutBody (L (cellOf d)) ∧ cutForm (L (cellOf d)) (side d) y = 0} := by
  have hS : {y | y ∈ cutBody (L (cellOf d)) ∧ cutForm (L (cellOf d)) (side d) y = 0} =
      {y | y ∈ cutBody (L (cellOf d)) ∧
        ∀ i ∈ ({side d} : Set _), cutForm (L (cellOf d)) i y = 0} := by simp
  rw [facet, regionCorners, hS, face_eq_convexHull (H.separated _), ← H.image_corner_face,
    LinearMap.image_convexHull, image_image]
  exact congrArg _ (image_congr fun u hu => by rw [(H.eq_of_sameRegion hu).1])

/-- **A cell is its polytope.** -/
theorem cellBody_eq (d : Fin Q.size) :
    cellBody Q (fun u => e (cellOf u) (corner u)) d = e (cellOf d) '' cutBody (L (cellOf d)) := by
  have hS : cutBody (L (cellOf d)) = {y | y ∈ cutBody (L (cellOf d)) ∧
      ∀ i ∈ (∅ : Set (Fin 4 ⊕ ι)), cutForm (L (cellOf d)) i y = 0} := by simp
  rw [cellBody, cellCorners, hS, face_eq_convexHull (H.separated _)]
  simp only [mem_empty_iff_false, false_imp_iff, implies_true, ofPred_true, image_univ]
  rw [← H.image_corner_cell, LinearMap.image_convexHull, image_image]
  exact congrArg _ (image_congr fun u hu => by rw [← H.cellSetoid_iff.1 hu])

/-- An edge of a polytope is where two sides vanish. -/
theorem segment_eq (d : Fin Q.size) :
    {y | y ∈ cutBody (L (cellOf d)) ∧ cutForm (L (cellOf d)) (side d) y = 0 ∧
      cutForm (L (cellOf d)) (side (Q.flip d)) y = 0} =
      segment ℝ (corner d) (corner (Q.flip d)) := by
  obtain ⟨a1, a2, a3⟩ := H.head_forms d
  obtain ⟨j, hj, hsides, -⟩ := H.exists_triple d
  rw [H.side_rot] at a2
  have hS : {y | y ∈ cutBody (L (cellOf d)) ∧ cutForm (L (cellOf d)) (side d) y = 0 ∧
      cutForm (L (cellOf d)) (side (Q.flip d)) y = 0} =
      {y | y ∈ cutBody (L (cellOf d)) ∧
        ∀ i ∈ ({side d, side (Q.flip d)} : Set _), cutForm (L (cellOf d)) i y = 0} := by simp
  rw [hS, face_eq_convexHull (H.separated _), ← convexHull_pair]
  refine congrArg _ (Subset.antisymm ?_ ?_)
  · rintro _ ⟨j', hj', rfl⟩
    have z1 := (cutForm_cutPoint j' _).1 (hj' _ (mem_insert _ _))
    have z2 := (cutForm_cutPoint j' _).1 (hj' _ (mem_insert_of_mem _ rfl))
    obtain ⟨a, b, c, he, ha, hb, hc⟩ := H.exists_combination d (cutPoint_mem (L := L (cellOf d)) j')
    obtain ⟨-, -, b3⟩ := H.head_forms (Q.rot d)
    obtain ⟨-, -, c3⟩ := H.head_forms (Q.rot (Q.rot d))
    simp only [H.cellOf_rot, Q.rot_rot_rot] at b3 c3
    rw [z1] at hb
    rw [← H.side_rot] at z2
    rw [z2] at hc
    have hb0 : b = 0 := (mul_eq_zero.1 hb).resolve_right b3.ne'
    have hc0 : c = 0 := (mul_eq_zero.1 hc).resolve_right c3.ne'
    subst hb0 hc0
    simp only [zero_smul, add_zero] at he
    have ha0 := coeff_nonneg ha a3 ((cutPoint_mem_cutBody j').2 _)
    rcases eq_or_ne a 0 with rfl | hane
    · left
      rw [zero_smul, sub_eq_zero] at he
      exact he
    right
    rw [mem_singleton_iff]
    have hapos : 0 < a := ha0.lt_of_ne' hane
    have hlin : ∀ i, cutForm (L (cellOf d)) i (cutPoint (L (cellOf d)) j') =
        (1 - a) * cutForm (L (cellOf d)) i (corner d) +
          a * cutForm (L (cellOf d)) i (corner (Q.flip d)) := fun i => by
      have := congrArg (formMap (L (cellOf d)) i) he
      simp only [map_sub, map_smul, formMap_apply, smul_eq_mul] at this
      linarith
    obtain ⟨jh, hjh, hjhs, -⟩ := H.exists_triple (Q.flip d)
    obtain ⟨jh', hjh'⟩ : ∃ jh' : CutCorner (L (cellOf d)), cutPoint _ jh' = corner (Q.flip d) :=
      by rw [← H.cellOf_flip d]; exact ⟨jh, hjh⟩
    rcases le_or_gt a 1 with hle | hgt
    · refine (eq_cutPoint_of_cutSides j' (hjh' ▸ cutPoint_mem jh') fun i hi => ?_).symm
      have h0 := hlin i
      rw [(cutForm_cutPoint j' i).1 hi] at h0
      have hm := H.corner_mem (Q.flip d)
      rw [H.cellOf_flip] at hm
      nlinarith [(H.corner_mem d).2 i, hm.2 i]
    · rw [← hjh']
      refine eq_cutPoint_of_cutSides jh' (cutPoint_mem j') fun i hi => ?_
      have h0 := (cutForm_cutPoint jh' i).1 hi
      rw [hjh'] at h0
      have h1 := hlin i
      rw [h0, mul_zero, add_zero] at h1
      nlinarith [(cutPoint_mem_cutBody j').2 i, (H.corner_mem d).2 i]
  · rintro _ (rfl | rfl)
    · refine ⟨j, ?_, hj⟩
      rintro i (rfl | rfl) <;> simp [hsides, H.side_rot]
    · obtain ⟨jh, hjh⟩ : ∃ jh : CutCorner (L (cellOf d)), cutPoint _ jh = corner (Q.flip d) := by
        rw [← H.cellOf_flip d]; exact ⟨_, (H.exists_triple (Q.flip d)).choose_spec.1⟩
      refine ⟨jh, ?_, hjh⟩
      rintro i (rfl | rfl) <;> refine by_contra fun hn => ((cutForm_cutPoint jh _).2 hn).ne' ?_ <;>
        rw [hjh] <;> assumption

omit [Fintype ι] in
/-- An inner point of an edge has no other side vanishing. -/
theorem eq_side_of_mem_openSegment (d : Fin Q.size) {y : Fin 4 → ℝ}
    (hy : y ∈ openSegment ℝ (corner d) (corner (Q.flip d))) {i : Fin 4 ⊕ ι}
    (hi : cutForm (L (cellOf d)) i y = 0) : i = side d ∨ i = side (Q.flip d) := by
  obtain ⟨a, b, ha, hb, -, rfl⟩ := hy
  obtain ⟨j, hj, hsides, -⟩ := H.exists_triple d
  have hm := H.corner_mem (Q.flip d)
  rw [H.cellOf_flip] at hm
  have h1 := (H.corner_mem d).2 i
  have h2 := hm.2 i
  rw [← formMap_apply, map_add, map_smul, map_smul, formMap_apply, formMap_apply,
    smul_eq_mul, smul_eq_mul] at hi
  have z1 : cutForm (L (cellOf d)) i (corner d) = 0 := by nlinarith
  have z2 : cutForm (L (cellOf d)) i (corner (Q.flip d)) = 0 := by nlinarith
  have hm' : i ∈ cutSides (L (cellOf d)) j :=
    by_contra fun hn => ((cutForm_cutPoint j i).2 hn).ne' (hj.symm ▸ z1)
  simp only [hsides, Finset.mem_insert, Finset.mem_singleton] at hm'
  rcases hm' with h | h | rfl
  · exact Or.inl h
  · exact Or.inr (h.trans (H.side_rot d))
  · exact absurd z2 (H.head_forms d).2.2.ne'

end IsCornerDarts

end LowDimensionalTopology.Tower
