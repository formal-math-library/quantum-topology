/-
The boundary of the oriented regions of a disoriented surface.
-/
import Canon.ClarkMorrisonWalker.Surface
import Mathlib.Tactic

/-!
# Boundary chains of regions

The circles and intervals of the ends and the seams are the edges of a disoriented surface: those of
the ends are directed by their orientations, a seam arc from its exit to its entry.  If the regions
are oriented as the ends ask, so that they induce the orientation of the target and the reverse of
that of the source, each of them has a chain of edges as boundary.

## Main definitions

* `ClarkMorrisonWalker.SurfaceTest.edgeBoundary`: the boundary of an edge.
* `ClarkMorrisonWalker.SurfaceTest.regionBoundary`: the boundary of a region.

## Main results

* `ClarkMorrisonWalker.SurfaceTest.finsum_edgeBoundary`: an edge runs from one mark to another.
* `ClarkMorrisonWalker.SurfaceTest.regionBoundary_cycle_iff`: the boundaries of the regions are
  cycles just if the two regions along any seam arc induce one direction on it.
-/

namespace ClarkMorrisonWalker.SurfaceTest

open Sum

variable {S T : DisorientedSmoothing} (Y : DisorientedSurface S T)

/-- The circles and intervals of both ends and the seams: what the regions have on their
boundary. -/
abbrev Edge : Type :=
  (S.Circle ⊕ S.Source × Bool) ⊕ (T.Circle ⊕ T.Source × Bool) ⊕ Y.Seam

open scoped Classical in
/-- The boundary of an edge: the mark at which it ends less the one at which it starts. -/
noncomputable def edgeBoundary : Edge Y → EndMark S T → ℤ
  | inl (inl _), _ => 0
  | inl (inr x), m => (if m = inl (inr (S.interval x).1) then 1 else 0) -
      if m = inl (inl x.1) then 1 else 0
  | inr (inl (inl _)), _ => 0
  | inr (inl (inr x)), m => (if m = inr (inr (T.interval x).1) then 1 else 0) -
      if m = inr (inl x.1) then 1 else 0
  | inr (inr z), m => if Y.seamOf m = z then (if m.isEntry then 1 else -1) else 0

open scoped Classical in
/-- Whether a piece of boundary is on a region, as a number. -/
noncomputable def incidence (r : Y.Region) (p : BoundaryPiece S T Y.Seam) : ℤ :=
  if Y.regionOf p = r then 1 else 0

/-- The boundary of a region as a chain of edges, if it is oriented as the ends ask, so that the
boundary runs through the target along its orientation and through the source against it, and runs
along a seam side `x` in the direction of the seam or against it, as the sign `o x` says. -/
noncomputable def regionBoundary (o : Y.Seam × Bool → ℤˣ) (r : Y.Region) : Edge Y → ℤ
  | inl (inl c) => -incidence Y r (inl c)
  | inl (inr x) => -incidence Y r (sidePiece Y.seamOf (inl (inl x.1)) x.2)
  | inr (inl (inl c)) => incidence Y r (inr (inl c))
  | inr (inl (inr x)) => incidence Y r (sidePiece Y.seamOf (inr (inl x.1)) x.2)
  | inr (inr z) => ∑ b, o (z, b) * incidence Y r (inr (inr (z, b)))

/-- An edge leads from a mark to a mark. -/
theorem finsum_edgeBoundary (e : Edge Y) : ∑ᶠ m, edgeBoundary Y e m = 0 := by
  classical
  have := Fintype.ofFinite (EndMark S T)
  rw [finsum_eq_sum_of_fintype]
  rcases e with (c | x) | (c | x) | z
  · exact Finset.sum_const_zero
  · simp [edgeBoundary]
  · exact Finset.sum_const_zero
  · simp [edgeBoundary]
  · rcases Y.seam_ends z with h | ⟨a, b, ha, hb, h⟩
    · simp [edgeBoundary, h]
    · have hab : a ≠ b := fun hab => by simp [hab, hb] at ha
      simp only [edgeBoundary, h]
      rw [← Finset.sum_filter, Finset.filter_or, Finset.filter_eq', Finset.filter_eq',
        if_pos (Finset.mem_univ a), if_pos (Finset.mem_univ b), Finset.sum_union (by simpa using hab)]
      simp [ha, hb]

/-- Two seam sides joined by an interval are on the same regions. -/
theorem incidence_step (r : Y.Region) {m m' : EndMark S T} {b b' : Bool}
    (h : IntervalStep Y.seamOf (sidePiece Y.seamOf m b) (sidePiece Y.seamOf m' b')) :
    incidence Y r (sidePiece Y.seamOf m b) = incidence Y r (sidePiece Y.seamOf m' b') := by
  rw [incidence, incidence, Y.regionOf_step _ _ h]

/-- The boundary of the boundary of a region at a mark. -/
theorem finsum_regionBoundary_mul (o : Y.Seam × Bool → ℤˣ) (r : Y.Region) (m : EndMark S T) :
    ∑ᶠ e, regionBoundary Y o r e * edgeBoundary Y e m = (if m.isEntry then 1 else -1) *
      ∑ b, ((o (Y.seamOf m, b) : ℤ) - 1) * incidence Y r (sidePiece Y.seamOf m b) := by
  classical
  have := Fintype.ofFinite S.Circle
  have := Fintype.ofFinite T.Circle
  have := Fintype.ofFinite S.Source
  have := Fintype.ofFinite T.Source
  have := Fintype.ofFinite S.Sink
  have := Fintype.ofFinite T.Sink
  have := Fintype.ofFinite Y.Seam
  have hS : ∀ x : S.Source × Bool, incidence Y r (sidePiece Y.seamOf (inl (inl x.1)) x.2) =
      incidence Y r (sidePiece Y.seamOf (inl (inr (S.interval x).1)) (S.interval x).2) := fun x =>
    incidence_step Y r (.inl ⟨x, rfl, rfl⟩)
  have hT : ∀ x : T.Source × Bool, incidence Y r (sidePiece Y.seamOf (inr (inl x.1)) x.2) =
      incidence Y r (sidePiece Y.seamOf (inr (inr (T.interval x).1)) (T.interval x).2) := fun x =>
    incidence_step Y r (.inr ⟨x, rfl, rfl⟩)
  rw [finsum_eq_sum_of_fintype]
  simp only [Fintype.sum_sum_type, regionBoundary, edgeBoundary, mul_zero, Finset.sum_const_zero,
    zero_add, mul_ite, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rcases m with (s | t) | (s | t)
  · simp [Fintype.sum_prod_type, EndMark.isEntry, sidePiece]
    ring
  · have h := Equiv.sum_comp S.interval fun y =>
      if t = y.1 then -incidence Y r (sidePiece Y.seamOf (inl (inr y.1)) y.2) else 0
    simp only [hS]
    simp [Fintype.sum_prod_type, EndMark.isEntry, sidePiece] at h ⊢
    linarith
  · simp [Fintype.sum_prod_type, EndMark.isEntry, sidePiece]
    ring
  · have h := Equiv.sum_comp T.interval fun y =>
      if t = y.1 then incidence Y r (sidePiece Y.seamOf (inr (inr y.1)) y.2) else 0
    simp only [hT]
    simp [Fintype.sum_prod_type, EndMark.isEntry, sidePiece] at h ⊢
    linarith

/-- The boundary of each region is a cycle just if both sides of each seam arc are directed as the
seam is. -/
theorem regionBoundary_cycle_iff (o : Y.Seam × Bool → ℤˣ) :
    (∀ r m, ∑ᶠ e, regionBoundary Y o r e * edgeBoundary Y e m = 0) ↔
      ∀ m b, o (Y.seamOf m, b) = 1 := by
  simp only [finsum_regionBoundary_mul]
  refine ⟨fun h m b => ?_, fun h r m => by simp [h]⟩
  have h1 := h (Y.regionOf (sidePiece Y.seamOf m b)) m
  rw [mul_eq_zero, or_iff_right (by split_ifs <;> simp)] at h1
  have h2 : ∀ c, (o (Y.seamOf m, c) : ℤ) = 1 ∨ (o (Y.seamOf m, c) : ℤ) = -1 := fun c =>
    (Int.units_eq_one_or (o (Y.seamOf m, c))).imp (congrArg Units.val) (congrArg Units.val)
  have h3 : ∀ c, 0 ≤ incidence Y (Y.regionOf (sidePiece Y.seamOf m b))
      (sidePiece Y.seamOf m c) := fun c => by
    rw [incidence]
    split_ifs <;> simp
  have h4 : incidence Y (Y.regionOf (sidePiece Y.seamOf m b)) (sidePiece Y.seamOf m b) = 1 :=
    if_pos rfl
  rw [Fintype.sum_bool] at h1
  refine (Int.units_eq_one_or _).resolve_right fun hb => ?_
  have h5 : (o (Y.seamOf m, b) : ℤ) = -1 := congrArg Units.val hb
  cases b
  · rw [h4, h5] at h1
    rcases h2 true with h6 | h6 <;> rw [h6] at h1 <;> linarith [h3 true]
  · rw [h4, h5] at h1
    rcases h2 false with h6 | h6 <;> rw [h6] at h1 <;> linarith [h3 false]

end ClarkMorrisonWalker.SurfaceTest
