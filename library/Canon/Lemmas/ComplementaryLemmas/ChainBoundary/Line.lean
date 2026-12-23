/-
Segments of the line as chains, and their intersection with points.
-/
import Canon.Lemmas.ComplementaryLemmas.ChainBoundary

/-!
# Segments of the line

The segment from `a` to `b` as a piece of a chain of the line. It meets a point strictly between `a`
and `b` once, transversally, and for `a < b` with the sign `1`.
-/

noncomputable section

namespace ComplementaryLemmas.ChainBoundary

open Set Function Filter Manifold Bordism.Corners
open scoped ContDiff Topology

attribute [local instance] Bordism.Corners.iccCharted Bordism.Corners.isManifold_Icc uniqueQuadrant

variable (a b : ℝ)

/-- The path from `a` to `b` in the line, read in the charts, is affine near every point. -/
theorem writtenInExtChartAt_line (z : Icc (0 : ℝ) 1) :
    writtenInExtChartAt (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, ℝ) z
        (fun t : Icc (0 : ℝ) 1 ↦ a + t * (b - a)) =ᶠ[
          𝓝[range (modelWithCornersEuclideanQuadrant 1)]
            (extChartAt (modelWithCornersEuclideanQuadrant 1) z z)]
      fun u ↦ ((iccSign z * (b - a)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) u +
        (a + iccCoord z 0 * (b - a)) := by
  filter_upwards [iccCoord_extChartAt_symm z] with u hu
  simp only [writtenInExtChartAt, comp_apply, hu, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq]
  simp only [iccCoord, iccSign]
  split_ifs <;> simp <;> ring

/-- The path from `a` to `b` in the line is continuous. -/
theorem continuous_line : Continuous fun t : Icc (0 : ℝ) 1 ↦ a + t * (b - a) := by fun_prop

/-- The path from `a` to `b` in the line is smooth. -/
theorem contMDiff_line : ContMDiff (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, ℝ) ∞
    fun t : Icc (0 : ℝ) 1 ↦ a + t * (b - a) := fun z ↦
  contMDiffAt_of_affine (continuous_line a b).continuousAt _ _ (writtenInExtChartAt_line a b z)

/-- The segment from `a` to `b` in the line, as a piece of a chain. -/
def lineSegment : OrientedCornerMap 𝓘(ℝ, ℝ) ℝ 1 := arc _ (contMDiff_line a b)

/-- The differential of the path from `a` to `b` in the line. -/
theorem mfderiv_line (z : Icc (0 : ℝ) 1) :
    mfderiv (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, ℝ)
      (fun t : Icc (0 : ℝ) 1 ↦ a + t * (b - a)) z =
        (iccSign z * (b - a)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
  (hasMFDerivAt_of_affine (continuous_line a b).continuousAt _ _
    (writtenInExtChartAt_line a b z)).mfderiv

/-- The boundary of the segment from `a` to `b` is `b` minus `a`. -/
theorem isChainBoundary_lineSegment :
    IsChainBoundary (.single (point 𝓘(ℝ, ℝ) b) 1 - .single (point 𝓘(ℝ, ℝ) a) 1)
      (.single (lineSegment a b) 1) := by
  refine (isChainBoundary_single_iff one_ne_zero).2 ⟨_, isPieceBoundary_arc _ _, ?_⟩
  simp

variable {a b}

/-- The points of the segment strictly between its ends are the interior points. -/
theorem zero_lt_coord {z : Icc (0 : ℝ) 1} (ha : a + z * (b - a) ≠ a) : 0 < (z : ℝ) :=
  lt_of_le_of_ne z.2.1 fun h ↦ ha (by rw [← h]; ring)

/-- At a point that is not the end of the segment the coordinate is smaller than `1`. -/
theorem coord_lt_one {z : Icc (0 : ℝ) 1} (hb : a + z * (b - a) ≠ b) : (z : ℝ) < 1 :=
  lt_of_le_of_ne z.2.2 fun h ↦ hb (by rw [h]; ring)

/-- At an interior point of a segment no covector vanishes on the image of the tangent space. -/
theorem dualAnnihilator_lineSegment (hab : a ≠ b) (z : Icc (0 : ℝ) 1) (h0 : 0 < (z : ℝ))
    (h1 : (z : ℝ) < 1) :
    (Submodule.map (ContinuousLinearMap.toLinearMap (@id (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
      (mfderiv (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, ℝ)
        (fun t : Icc (0 : ℝ) 1 ↦ a + t * (b - a)) z)))
      (cornerTangent (chartAt (EuclideanQuadrant 1) z z))).dualAnnihilator = ⊥ := by
  refine (congrArg _ (eq_top_iff.2 fun r _ ↦ ?_)).trans Submodule.dualAnnihilator_top
  refine ⟨EuclideanSpace.single 0 (r / (b - a)), ?_, ?_⟩
  · refine (Submodule.mem_iInf _).2 fun i ↦ (Submodule.mem_iInf _).2 fun hi ↦ absurd hi ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [show (chartAt (EuclideanQuadrant 1) z z).1 0 = _ from extChartAt_Icc_apply _ _, iccCoord,
      if_pos h1]
    exact h0.ne'
  · refine (congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦ L _) (mfderiv_line a b z)).trans ?_
    have : b - a ≠ 0 := sub_ne_zero.2 hab.symm
    simp [iccSign, h1]
    field_simp

/-- A segment is transverse to a chain of points that does not contain its ends. -/
theorem isStrataTransverse_lineSegment (hab : a ≠ b) {c : GeometricChain 𝓘(ℝ, ℝ) ℝ 0}
    (hc : ∀ τ ∈ c.support, ∀ q, τ.toFun q ≠ a ∧ τ.toFun q ≠ b) :
    GeometricChain.IsStrataTransverse (m := fun b : Bool ↦ cond b (0 + 1) 0)
      fun i ↦ Bool.rec (motive := fun b ↦ GeometricChain 𝓘(ℝ, ℝ) ℝ (cond b (0 + 1) 0)) c
        (.single (lineSegment a b) 1) i := by
  intro σ hσ p x hx
  have ht : σ true = lineSegment a b :=
    Finset.mem_singleton.1 (Finsupp.support_single_subset (hσ true))
  refine ⟨fun i ↦ (σ i).contMDiff_toFun.mdifferentiableAt (by simp), ?_⟩
  refine (iSupIndep_pair Bool.false_ne_true fun k ↦ by cases k <;> simp).2 ?_
  refine Disjoint.mono_right (le_of_eq (b := ⊥) ?_) disjoint_bot_right
  obtain ⟨hxa, hxb⟩ := hc _ (hσ false) (p false)
  rw [hx false, ← hx true] at hxa hxb
  generalize p true = z at hxa hxb
  clear hx hσ
  revert z
  rw [ht]
  exact fun z hxa hxb ↦ dualAnnihilator_lineSegment hab z (zero_lt_coord hxa) (coord_lt_one hxb)

/-- `Fin (0 + 1 + 0)` has one element. -/
local instance uniqueFin : Unique (Fin (0 + 1 + 0)) := inferInstanceAs (Unique (Fin 1))

/-- The orientation of the line in the direction of increasing numbers. -/
def increasing (_ : ℝ) : Orientation ℝ ℝ (Fin (0 + 1 + 0)) :=
  (Module.Basis.singleton (Fin (0 + 1 + 0)) ℝ).orientation

/-- A positive number is a positive frame of the line. -/
theorem increasing_pos (x : ℝ) (v : Fin (0 + 1 + 0) → ℝ) (hv : 0 < v 0) :
    0 < Module.Ray.someVector (increasing x) v := by
  set e := Module.Basis.singleton (Fin (0 + 1 + 0)) ℝ
  have hs : SameRay ℝ e.det (increasing x).someVector :=
    (ray_eq_iff e.det_ne_zero (increasing x).someVector_ne_zero).1
      (Module.Ray.someVector_ray (increasing x)).symm
  obtain ⟨r, hr, h⟩ := hs.exists_pos_left e.det_ne_zero (increasing x).someVector_ne_zero
  rw [← h, AlternatingMap.smul_apply, Module.Basis.det_apply, Matrix.det_unique,
    Module.Basis.toMatrix_apply, Module.Basis.singleton_repr]
  exact mul_pos hr hv

/-- A segment from left to right meets a point strictly between its ends with the number `1`. -/
theorem intersectionNumber_lineSegment_of_mem {x : ℝ} (ha : a < x) (hb : x < b) :
    OrientedCornerMap.intersectionNumber increasing
      (lineSegment a b : OrientedCornerMap 𝓘(ℝ, ℝ) ℝ (0 + 1)) (point 𝓘(ℝ, ℝ) x) = 1 := by
  classical
  have hab : 0 < b - a := by linarith
  let z : Icc (0 : ℝ) 1 := ⟨(x - a) / (b - a), div_nonneg (by linarith) hab.le,
    (div_le_one hab).2 (by linarith)⟩
  have hz : a + z * (b - a) = x := by
    show a + (x - a) / (b - a) * (b - a) = x
    field_simp
    ring
  have h1 : (z : ℝ) < 1 := coord_lt_one (a := a) (b := b) (by rw [hz]; exact hb.ne)
  rw [OrientedCornerMap.intersectionNumber,
    finsum_eq_single _ ((z, (0 : EuclideanQuadrant 0)) :
      (lineSegment a b).carrier × (point 𝓘(ℝ, ℝ) x).carrier)]
  · rw [finsum_eq_if, if_pos (by exact hz)]
    have ho : (lineSegment a b).orientation z =
        (EuclideanSpace.basisFun (Fin (0 + 1)) ℝ).toBasis.orientation := if_pos h1
    have hv : ((mfderiv (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, ℝ)
        (fun t : Icc (0 : ℝ) 1 ↦ a + t * (b - a)) z :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 1) ℝ 0)) = b - a := by
      refine (congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦ L _)
        (mfderiv_line a b z)).trans ?_
      simp [iccSign, h1]
    rw [OrientedCornerMap.intersectionSign, if_pos ho, if_pos (by
      simp [point, Module.Basis.orientation_isEmpty]), sign_pos (increasing_pos _ _ ?_)]
    · rfl
    · exact lt_of_lt_of_eq hab hv.symm
  · rintro ⟨w, q⟩ hne
    rw [finsum_eq_if, if_neg]
    intro h
    refine hne (Prod.ext (Subtype.ext ?_) (Subsingleton.elim (α := EuclideanQuadrant 0) _ _))
    have : (show Icc (0 : ℝ) 1 from w).1 * (b - a) = z * (b - a) :=
      add_left_cancel (a := a) (h.trans hz.symm)
    exact mul_right_cancel₀ hab.ne' this

/-- A segment does not meet a point outside of it. -/
theorem intersectionNumber_lineSegment_of_notMem {x : ℝ} (h : x ∉ uIcc a b) :
    OrientedCornerMap.intersectionNumber increasing
      (lineSegment a b : OrientedCornerMap 𝓘(ℝ, ℝ) ℝ (0 + 1)) (point 𝓘(ℝ, ℝ) x) = 0 := by
  classical
  refine finsum_eq_zero_of_forall_eq_zero fun q ↦ ?_
  rw [finsum_eq_if, if_neg fun hq ↦ h ?_]
  have ht := (show Icc (0 : ℝ) 1 from q.1).2
  rw [← show a + (show Icc (0 : ℝ) 1 from q.1).1 * (b - a) = x from hq, ← segment_eq_uIcc]
  exact ⟨_, _, sub_nonneg.2 ht.2, ht.1, sub_add_cancel _ _, by simp only [smul_eq_mul]; ring⟩

end ComplementaryLemmas.ChainBoundary

end
