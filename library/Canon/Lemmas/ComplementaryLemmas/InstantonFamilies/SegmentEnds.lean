/-
The two ends of a segment as an oriented boundary.
-/
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Manifold.OrientedBoundary

/-!
# The boundary of a segment

The boundary of the segment `[0, 1]`, oriented outward normal first, is its right end with the sign
`+` and its left end with the sign `-`.

## Main definitions and results

* `ComplementaryLemmas.SegmentEnds`: the two ends, as a manifold of dimension zero.
* `ComplementaryLemmas.SegmentEnds.isBoundary`: they are the oriented boundary of the segment.
-/

open scoped Manifold ContDiff
open Module Set

noncomputable section

namespace ComplementaryLemmas

/-- The point `ℝ⁰` has the orientation of its empty basis, the positive sign. -/
abbrev pointOrientation :
    _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) :=
  (Manifold.Orientation.euclidean 0).toFun 0

/-- The two ends of a segment, as a manifold of dimension zero: `true` is the right end. -/
def SegmentEnds : Type := Bool

namespace SegmentEnds

instance : TopologicalSpace SegmentEnds := ⊥

instance : DiscreteTopology SegmentEnds := ⟨rfl⟩

instance : Finite SegmentEnds := inferInstanceAs (Finite Bool)

instance : ChartedSpace (EuclideanSpace ℝ (Fin 0)) SegmentEnds := ChartedSpace.ofDiscreteTopology

instance (n : WithTop ℕ∞) : IsManifold (𝓡 0) n SegmentEnds := IsManifold.of_discreteTopology n

/-- The inclusion of the ends in the segment. -/
def toSegment (x : SegmentEnds) : Icc (0 : ℝ) 1 := cond x ⊤ ⊥

/-- The boundary orientation of the ends of the segment: the right end is positive and the left end
is negative. -/
def orientation : Manifold.Orientation (𝓡 0) SegmentEnds where
  toFun x := cond x pointOrientation (-pointOrientation)
  locally_const x₀ := by
    filter_upwards [(isOpen_discrete {x₀}).mem_nhds rfl] with x hx
    obtain rfl : x = x₀ := hx
    exact ⟨LinearEquiv.refl ℝ _, fun v => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _,
      DFunLike.congr_fun (_root_.Orientation.map_refl _) _⟩

/-- A basis of the line is positive exactly when its vector is. -/
theorem orientation_eq_line_iff
    (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)))
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) :
    c.orientation = Manifold.Orientation.line ↔ 0 < c i 0 := by
  have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have : Unique (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) := (finCongr h1).unique
  rw [Manifold.Orientation.line, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply,
    Matrix.det_unique, Basis.toMatrix_apply, Subsingleton.elim default i]
  simp [Subsingleton.elim (Fin.cast _ i) (0 : Fin 1)]

/-- **The boundary of the segment** is its right end minus its left end. -/
theorem isBoundary : orientation.IsBoundary toSegment (Manifold.Orientation.icc 0 1) := by
  have hi : Function.Injective toSegment := by
    have h : (⊥ : Icc (0 : ℝ) 1) ≠ ⊤ := bot_ne_top
    rintro (_ | _) (_ | _) e
    exacts [rfl, (h e).elim, (h e.symm).elim, rfl]
  have h01 : finrank ℝ (EuclideanSpace ℝ (Fin 0)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
    simp
  refine ⟨contMDiff_of_discreteTopology,
    (continuous_of_discreteTopology.isClosedEmbedding hi).isEmbedding, ?_, fun x v w _ =>
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v w, h01, fun x b c hc _ => ?_⟩
  · rw [boundary_Icc]
    ext y
    constructor
    · rintro ⟨_ | _, rfl⟩
      exacts [.inl rfl, .inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  have h0 : finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 := finrank_euclideanSpace_fin
  have : IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := (finCongr h0).isEmpty
  have hb : b.orientation = pointOrientation := by
    refine congrArg Basis.orientation (DFunLike.ext b _ fun i => isEmptyElim i) |>.trans
      (Basis.orientation_reindex _ _)
  have hc' := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hc).2
  have hc1 : c.orientation ≠ Manifold.Orientation.line := fun h =>
    lt_asymm hc' ((orientation_eq_line_iff c _).1 h)
  rcases x with _ | _
  · refine iff_of_false ?_ ?_
    · rw [hb]
      exact Module.Ray.ne_neg_self _
    · exact fun h => hc1 (h.trans (Manifold.Orientation.icc_toFun_of_lt one_pos))
  · refine iff_of_true hb ?_
    have h := (c.orientation_eq_or_eq_neg Manifold.Orientation.line).resolve_left hc1.symm
    exact (neg_neg c.orientation).symm.trans ((congrArg Neg.neg h.symm).trans
      (Manifold.Orientation.icc_toFun_of_le le_rfl).symm)

end SegmentEnds

end ComplementaryLemmas
