/-
The longitudes of a bottom-top tangle as its parallels, closed along the face.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Loops
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The longitude of a component of a bottom-top tangle

The source closes a component by a small arc in the `x` direction between its end points.  The
longitude of the library is the parallel of the component closed by such an arc, joined to the base
point.

## Main result

* `FiniteTypeFoundations.BottomTopTangle.longitude_homotopic`: the two loops are homotopic.
-/

open Set TopManifold
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations.BottomTopTangle

variable {g f : ℕ} (T : BottomTopTangle g f) (a : ArcIndex g f)

/-- The end points of a component lie on the face. -/
theorem endX_mem_Icc (i : ArcIndex g f) (d : Bool) : i.endX d ∈ Icc (-1 : ℝ) 1 := by
  have h : ∀ (n : ℕ) (j : Fin n) (r : Bool), pairPoint n j r ∈ Icc (-1 : ℝ) 1 := fun n j r => by
    have h1 : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
    have h2 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    constructor
    · rw [pairPoint, le_sub_iff_add_le, le_div_iff₀ h3]
      cases r <;> simp <;> nlinarith
    · rw [pairPoint, sub_le_iff_le_add, div_le_iff₀ h3]
      cases r <;> simp <;> nlinarith
  rcases i with j | j <;> exact h _ _ _

/-- The part of a face in front of the feet. -/
def front : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) (-(1 / 12))

/-- The map of the front part of a face to the exterior. -/
def frontMap (top : Bool) : C(front, T.exterior) where
  toFun p := ⟨T.param (facePoint top p.1.1 p.1.2), T.param_mem_exterior _ p.2.2.1 p.2.2.2⟩
  continuous_toFun := by
    refine (T.param.continuous.comp ?_).subtype_mk _
    exact (continuous_facePoint top).comp continuous_subtype_val

/-- Any two paths in the front part are homotopic. -/
theorem simplyConnectedSpace_front : SimplyConnectedSpace front := by
  have : ContractibleSpace front :=
    ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) (-(1 / 12)))).contractibleSpace
      ⟨(0, -1), by norm_num, by norm_num⟩
  infer_instance

/-- The point of the front part in front of an end of the component `a`. -/
def frontEnd (d : Bool) : front :=
  ⟨(a.endX d, -(1 / 12)), endX_mem_Icc a d, by norm_num, le_rfl⟩

/-- The segment in the `x` direction between the points in front of the two ends. -/
def frontSegment : Path (frontEnd a true) (frontEnd a false) where
  toFun t := ⟨((1 - (t : ℝ)) * a.endX true + (t : ℝ) * a.endX false, -(1 / 12)),
    convex_Icc (-1 : ℝ) 1 (endX_mem_Icc a true) (endX_mem_Icc a false) (by linarith [t.2.2]) t.2.1
      (by ring), by norm_num, le_rfl⟩
  continuous_toFun := by fun_prop
  source' := by simp [frontEnd]
  target' := by simp [frontEnd]

/-- The small arc in the `x` direction, along the face in front of the end points, from the final
point of the component `a` to its initial point. -/
def smallArc : Path (T.endFront a true) (T.endFront a false) :=
  (frontSegment a).map (T.frontMap a.isTop).continuous

/-- The segment from the base point to the point in front of an end. -/
def frontApproach (d : Bool) :
    Path (⟨(0, -1), by norm_num, by norm_num⟩ : front) (frontEnd a d) where
  toFun t := ⟨((t : ℝ) * a.endX d, -1 + (t : ℝ) * (11 / 12)), by
    have h := endX_mem_Icc a d
    constructor <;> nlinarith [t.2.1, t.2.2, h.1, h.2], by linarith [t.2.1], by linarith [t.2.2]⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    simp [frontEnd]
    norm_num

/-- The longitude of a component is its parallel, closed by the small arc in the `x` direction. -/
theorem longitude_homotopic : (T.longitude a).Homotopic
    (((T.approach a false).trans ((T.parallel a).trans (T.smallArc a))).trans
      (T.approach a false).symm) := by
  have := simplyConnectedSpace_front
  have h := (SimplyConnectedSpace.paths_homotopic (frontApproach a true).symm
    ((frontSegment a).trans (frontApproach a false).symm)).map (T.frontMap a.isTop)
  rw [Path.map_trans, ← Path.map_symm, ← Path.map_symm] at h
  have h' : (T.approach a true).symm.Homotopic
      ((T.smallArc a).trans (T.approach a false).symm) := h
  refine ((Path.Homotopic.refl _).hcomp h').trans ?_
  refine Path.Homotopic.trans ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩ ?_
  exact Path.Homotopic.hcomp ⟨Path.Homotopy.transAssoc _ _ _⟩ (Path.Homotopic.refl _)

end FiniteTypeFoundations.BottomTopTangle
