import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Faces of convex polytopes

The convex hull of a finite set is a convex polytope.  Each of its extreme points is exposed:
it is the only point of the polytope at which some continuous linear form is largest.  The
polytope is the convex hull of its extreme points.  The non-empty exposed subsets of a closed
interval of the real line are its two end points and the interval itself.
-/

open Set

section Polytope

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]

/-- An extreme point of the convex hull of a finite set is an exposed point of it. -/
theorem isExposed_singleton_of_mem_extremePoints_convexHull {s : Set E} (hs : s.Finite) {x : E}
    (hx : x ∈ (convexHull ℝ s).extremePoints ℝ) : IsExposed ℝ (convexHull ℝ s) {x} := by
  have hxs : x ∈ s := extremePoints_convexHull_subset hx
  have hxt : x ∉ convexHull ℝ (s \ {x}) := fun h =>
    ((convex_convexHull ℝ s).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.1 hx).2
      (convexHull_mono (sdiff_subset_sdiff_left (subset_convexHull ℝ s)) h)
  obtain ⟨f, u, hfx, hfu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((hs.subset sdiff_subset).isClosed_convexHull ℝ) hxt
  have key : ∀ z ∈ convexHull ℝ s, f x ≤ f z ∧ (f z ≤ f x → z = x) := by
    intro z hz
    rcases (s \ {x}).eq_empty_or_nonempty with hne | hne
    · have hsx : s = {x} := Subset.antisymm (Set.sdiff_eq_empty.1 hne)
        (singleton_subset_iff.2 hxs)
      rw [hsx, convexHull_singleton] at hz
      rw [mem_singleton_iff.1 hz]
      exact ⟨le_rfl, fun _ => rfl⟩
    · rw [← insert_sdiff_self_of_mem hxs, convexHull_insert hne, convexJoin_singleton_left]
        at hz
      obtain ⟨w, hw, a, b, ha, hb, hab, rfl⟩ := mem_iUnion₂.1 hz
      have hfw : f x < f w := hfx.trans (hfu w hw)
      have hfz : f (a • x + b • w) = f x + b * (f w - f x) := by
        have ha' : a = 1 - b := by linarith
        simp only [map_add, map_smul, smul_eq_mul, ha']
        ring
      rw [hfz]
      refine ⟨by nlinarith, fun h => ?_⟩
      have hb0 : b = 0 := by
        by_contra hb0
        have : 0 < b * (f w - f x) := mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) (sub_pos.2 hfw)
        linarith
      have ha1 : a = 1 := by linarith
      rw [hb0, ha1, one_smul, zero_smul, add_zero]
  intro _
  refine ⟨-f, Subset.antisymm ?_ ?_⟩
  · rintro _ rfl
    exact ⟨subset_convexHull ℝ s hxs, fun z hz => neg_le_neg (key z hz).1⟩
  · rintro z ⟨hz, hmax⟩
    exact (key z hz).2 (neg_le_neg_iff.1 (hmax x (subset_convexHull ℝ s hxs)))

/-- The convex hull of a finite set is the convex hull of its extreme points. -/
theorem convexHull_extremePoints_convexHull {s : Set E} (hs : s.Finite) :
    convexHull ℝ ((convexHull ℝ s).extremePoints ℝ) = convexHull ℝ s := by
  have h := closure_convexHull_extremePoints (hs.isCompact_convexHull ℝ) (convex_convexHull ℝ s)
  rwa [((hs.subset extremePoints_convexHull_subset).isClosed_convexHull ℝ).closure_eq] at h

end Polytope

section Interval

/-- A non-empty exposed subset of a closed interval of the real line is one of its end points
or the whole interval. -/
theorem IsExposed.eq_of_Icc {a b : ℝ} {f : Set ℝ} (h : IsExposed ℝ (Icc a b) f)
    (hf : f.Nonempty) (hab : a ≤ b) : f = {a} ∨ f = {b} ∨ f = Icc a b := by
  obtain ⟨l, rfl⟩ := h hf
  have hl : ∀ y : ℝ, l y = y * l 1 := fun y => by
    have := l.map_smul y 1
    rwa [smul_eq_mul, mul_one, smul_eq_mul] at this
  rcases lt_trichotomy (l 1) 0 with h1 | h1 | h1
  · refine Or.inl (Subset.antisymm ?_ ?_)
    · rintro x ⟨hx, hmax⟩
      have := hmax a (left_mem_Icc.2 hab)
      rw [hl a, hl x] at this
      exact le_antisymm (by nlinarith) hx.1
    · intro x hx
      rw [mem_singleton_iff.1 hx]
      refine ⟨left_mem_Icc.2 hab, fun y hy => ?_⟩
      rw [hl y, hl a]
      nlinarith [hy.1]
  · refine Or.inr (Or.inr (Subset.antisymm (fun x hx => hx.1) fun x hx => ⟨hx, fun y _ => ?_⟩))
    rw [hl y, hl x, h1, mul_zero, mul_zero]
  · refine Or.inr (Or.inl (Subset.antisymm ?_ ?_))
    · rintro x ⟨hx, hmax⟩
      have := hmax b (right_mem_Icc.2 hab)
      rw [hl b, hl x] at this
      exact le_antisymm hx.2 (by nlinarith)
    · intro x hx
      rw [mem_singleton_iff.1 hx]
      refine ⟨right_mem_Icc.2 hab, fun y hy => ?_⟩
      rw [hl y, hl b]
      nlinarith [hy.2]

/-- The left end point of a closed interval of the real line is an exposed point of it. -/
theorem isExposed_Icc_left {a b : ℝ} (hab : a ≤ b) : IsExposed ℝ (Icc a b) {a} := fun _ =>
  ⟨-ContinuousLinearMap.id ℝ ℝ, Subset.antisymm
    (fun x hx => by
      rw [mem_singleton_iff.1 hx]
      exact ⟨left_mem_Icc.2 hab, fun y hy => neg_le_neg hy.1⟩)
    (fun x hx => le_antisymm (neg_le_neg_iff.1 (hx.2 a (left_mem_Icc.2 hab))) hx.1.1)⟩

/-- The right end point of a closed interval of the real line is an exposed point of it. -/
theorem isExposed_Icc_right {a b : ℝ} (hab : a ≤ b) : IsExposed ℝ (Icc a b) {b} := fun _ =>
  ⟨ContinuousLinearMap.id ℝ ℝ, Subset.antisymm
    (fun x hx => by
      rw [mem_singleton_iff.1 hx]
      exact ⟨right_mem_Icc.2 hab, fun y hy => hy.2⟩)
    (fun x hx => le_antisymm hx.1.2 (hx.2 b (right_mem_Icc.2 hab)))⟩

end Interval
