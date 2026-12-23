/-
The framed link without components presents the closed 4-ball.
-/
import Canon.Lemmas.Kirby.DottedEmpty
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold.Models.ClosedBallOrientation
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# The closed 4-ball

The handlebody of the framed link without components is the 0-handle alone: the closed 4-ball.

* `Manifold.ClosedBall.ofEuclidean`: the map of `ℝⁿ` to the closed unit ball that is the identity
  on the ball.
* `Manifold.ClosedBall.contMDiffAt_ofEuclidean`, `Manifold.ClosedBall.preservesAt_ofEuclidean`:
  it is smooth and preserves the standard orientations in the open ball.
* `Kirby.isDottedPresentation_closedBall`: the framed link without components presents the
  closed 4-ball with its standard orientation, as its handlebody.
-/

open scoped Manifold ContDiff
open Metric Set Topology Module

namespace Manifold.ClosedBall

variable {n : ℕ}

/-- The map of `ℝⁿ` to the closed unit ball that is the identity on the ball and sends the
other points to the centre. -/
noncomputable def ofEuclidean (p : EuclideanSpace ℝ (Fin n)) : ClosedBall n :=
  if h : ‖p‖ ≤ 1 then mk p h else mk 0 (by simp)

/-- On the closed unit ball the map `ofEuclidean` is the identity. -/
theorem val_ofEuclidean {p : EuclideanSpace ℝ (Fin n)} (h : ‖p‖ ≤ 1) :
    (ofEuclidean p).val = p := by
  rw [ofEuclidean, dif_pos h, val_mk]

variable [NeZero n]

/-- The map `ofEuclidean` is smooth at the points of the open unit ball. -/
theorem contMDiffAt_ofEuclidean {p : EuclideanSpace ℝ (Fin n)} (hp : ‖p‖ < 1) :
    ContMDiffAt (𝓡 n) (𝓡∂ n) ∞ (ofEuclidean (n := n)) p := by
  have hr : 0 < (1 + ‖p‖) / 2 := by linarith [norm_nonneg p]
  have hr1 : (1 + ‖p‖) / 2 < 1 := by linarith
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨(1 + ‖p‖) / 2, 1, hr, hr1⟩
  have hF : ∀ q : EuclideanSpace ℝ (Fin n), ‖χ q • q‖ ≤ 1 := by
    intro q
    rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
    by_cases hq : ‖q‖ < 1
    · exact (mul_le_mul χ.le_one le_rfl (norm_nonneg q) zero_le_one).trans (by linarith)
    · have h0 : χ q = 0 := χ.zero_of_le_dist (by simpa using not_lt.1 hq)
      rw [h0, zero_mul]
      exact zero_le_one
  have hsm : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun q : EuclideanSpace ℝ (Fin n) => χ q • q :=
    (χ.contDiff.smul contDiff_id).contMDiff
  refine (contMDiff_mk hsm hF p).congr_of_eventuallyEq ?_
  have hmem : ball (0 : EuclideanSpace ℝ (Fin n)) ((1 + ‖p‖) / 2) ∈ 𝓝 p :=
    isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith)
  filter_upwards [hmem] with q hq
  have hq1 : ‖q‖ < (1 + ‖p‖) / 2 := mem_ball_zero_iff.1 hq
  have hχ : χ q = 1 := χ.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff]
    exact hq1.le)
  apply ClosedBall.ext
  rw [val_ofEuclidean (by linarith), val_mk, hχ, one_smul]

/-- The map `ofEuclidean` carries the standard orientation of `ℝⁿ` to the standard orientation
of the closed ball at the points of the open unit ball. -/
theorem preservesAt_ofEuclidean {p : EuclideanSpace ℝ (Fin n)} (hp : ‖p‖ < 1) :
    (Orientation.euclidean n).PreservesAt (orientation n) (ofEuclidean (n := n)) p := by
  have hd : MDifferentiableAt (𝓡 n) (𝓡∂ n) (ofEuclidean (n := n)) p :=
    (contMDiffAt_ofEuclidean hp).mdifferentiableAt (by simp)
  refine Orientation.PreservesAt.of_comp_left (g := (val : ClosedBall n → EuclideanSpace ℝ (Fin n)))
    (preserves_val _) ?_ (contMDiff_val.mdifferentiableAt (by simp)) hd
  refine (Orientation.preservesAt_id _ p).congr_of_eventuallyEq ?_
  have hmem : ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∈ 𝓝 p :=
    isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp)
  filter_upwards [hmem] with q hq
  exact (val_ofEuclidean (mem_ball_zero_iff.1 hq).le).symm

/-- The map `ofEuclidean` is smooth on the closed unit ball, up to its boundary. -/
theorem contMDiffWithinAt_ofEuclidean {p : EuclideanSpace ℝ (Fin n)} (hp : ‖p‖ ≤ 1) :
    ContMDiffWithinAt (𝓡 n) (𝓡∂ n) ∞ (ofEuclidean (n := n))
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) p := by
  have hval : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      (ofEuclidean q).val = q := fun q hq => val_ofEuclidean (mem_closedBall_zero_iff.1 hq)
  obtain ⟨U, hU⟩ : ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      U p ≠ pole n := by
    by_cases h : p = pole n
    · exact ⟨LinearIsometryEquiv.neg ℝ, by simpa [h] using neg_pole_ne_pole⟩
    · exact ⟨LinearIsometryEquiv.refl ℝ _, by simpa using h⟩
  have hsrc : ofEuclidean p ∈ (chart U).source := by
    rw [chart_source, mem_ofPred_eq, val_ofEuclidean hp]
    exact hU
  rw [contMDiffWithinAt_iff_target_of_mem_maximalAtlas (chart_mem_maximalAtlas U) hsrc]
  refine ⟨isEmbedding_val.isInducing.continuousWithinAt_iff.2
    (continuousWithinAt_id.congr hval (val_ofEuclidean hp)), ?_⟩
  have hsm : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin n) => EuclideanGeometry.inversion (pole n) (Real.sqrt 2) (U q))
      p :=
    ContDiffAt.inversion contDiffAt_const contDiffAt_const U.contDiff.contDiffAt hU
  refine hsm.contMDiffAt.contMDiffWithinAt.congr_of_eventuallyEq_of_mem ?_
    (mem_closedBall_zero_iff.2 hp)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((isOpen_ne_fun U.continuous continuous_const).mem_nhds hU)] with q hq hq'
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
    modelWithCornersEuclideanHalfSpace_toFun]
  rw [val_chart_apply U (x := ofEuclidean q) (by rwa [chart_source, mem_ofPred_eq, hval q hq]),
    hval q hq]

/-- The map `ofEuclidean` is a local diffeomorphism up to the boundary of the closed unit ball. -/
theorem isLocalDiffeomorphWithinAt_ofEuclidean {p : EuclideanSpace ℝ (Fin n)} (hp : ‖p‖ ≤ 1) :
    Kirby.IsLocalDiffeomorphWithinAt (𝓡∂ n) (ofEuclidean (n := n))
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) p := by
  have hA := ((contMDiffWithinAt_ofEuclidean hp).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  refine ⟨contMDiffWithinAt_ofEuclidean hp, _, hA, ?_⟩
  have hV := bijective_mfderiv_val (ofEuclidean (n := n) p)
  have hid := (((contMDiff_val (ofEuclidean (n := n) p)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt p hA).congr_of_eventuallyEq
      (f₁ := id) ?_ (val_ofEuclidean hp).symm
  · have he := UniqueMDiffWithinAt.eq ?_ hid (hasMFDerivWithinAt_id _ p)
    · refine (Function.Bijective.of_comp_iff' hV _).1 ?_
      have he' := congrArg DFunLike.coe he
      have hb : Function.Bijective
          (⇑(ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) p))) := Function.bijective_id
      rw [← he'] at hb
      exact hb
    · exact ((uniqueDiffOn_convex (convex_closedBall _ _)
        (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos)) p
          (mem_closedBall_zero_iff.2 hp)).uniqueMDiffWithinAt
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact (val_ofEuclidean (mem_closedBall_zero_iff.1 hq)).symm

end Manifold.ClosedBall

namespace Kirby

/-- **The empty link presents the 4-ball.**  The framed link without components presents the
closed 4-ball with its standard orientation: there are no handles, and the trace is the closed
4-ball itself, whose boundary is the 3-sphere. -/
theorem isDottedPresentation_closedBall
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (d : Set (Fin 0)) :
    IsDottedPresentation L d (Manifold.ClosedBall 4) (Manifold.ClosedBall.orientation 4) := by
  have T : Knot.Tube L.toLink := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hd : d = ∅ := Set.eq_empty_of_isEmpty d
  have hdot : IsDotConfiguration (∅ : Set ℂ) 1 :=
    ⟨finite_empty, one_pos, fun _ ha => (notMem_empty _ ha).elim,
      fun _ ha => (notMem_empty _ ha).elim⟩
  have hint : interior (hollowBall ∅ 1) = ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [DottedSphere.hollowBall_empty, interior_closedBall _ one_ne_zero]
  subst hd
  refine ⟨inferInstance, T, fun i => i.elim0, 1, 0, Function.Embedding.refl _, ?_,
    Subsingleton.elim _ _,
    fun i => i.elim0, fun i => i.elim0, ?_⟩
  · rw [image_empty]
    exact hdot
  rw [image_empty]
  set t : Fin 0 → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun j => attachingMap T ((Function.Embedding.refl (Fin 0)) j) with ht
  have hcX : CompactSpace ↥(Trace.hollow t ∅ 1) :=
    isCompact_iff_compactSpace.1 (Trace.isCompact_hollow t ∅ 1 fun i => i.elim0)
  have hxb : ∀ x : Trace t, Trace.ball t (Trace.emptyHomeomorph t x) = x := fun x =>
    (Trace.emptyHomeomorph t).injective (Trace.emptyHomeomorph_ball t _)
  have hmem : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Trace.ball t p ∈ Trace.hollow t ∅ 1 := fun p =>
    (Trace.ball_mem_hollow_iff t ∅ 1 p).2 (by
      rw [DottedSphere.hollowBall_empty]
      exact p.2)
  let φ : Trace.hollow t ∅ 1 → Manifold.ClosedBall 4 := fun x => Trace.emptyHomeomorph t x.1
  have hφc : Continuous φ :=
    (Trace.emptyHomeomorph t).continuous.comp continuous_subtype_val
  have hφi : Function.Injective φ := fun x y hxy =>
    Subtype.ext ((Trace.emptyHomeomorph t).injective hxy)
  have hφb : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, φ ⟨Trace.ball t p, hmem p⟩ = p :=
    fun p => Trace.emptyHomeomorph_ball t p
  have hlt : ∀ p ∈ hollowBall ∅ 1, p ∈ interior (hollowBall ∅ 1) ∨
      (𝓡∂ 4).IsInteriorPoint (Manifold.ClosedBall.ofEuclidean p) → ‖p‖ < 1 := by
    intro p hp h'
    rw [hint, mem_ball_zero_iff] at h'
    refine h'.elim id fun h' => lt_of_le_of_ne hp.1 fun hne => ?_
    refine ((𝓡∂ 4).disjoint_interior_boundary (M := Manifold.ClosedBall 4)).notMem_of_mem_left h' ?_
    rw [Manifold.ClosedBall.boundary_eq]
    exact (congrArg norm (Manifold.ClosedBall.val_ofEuclidean hp.1)).trans hne
  refine ⟨φ, Manifold.ClosedBall.ofEuclidean, fun j => j.elim0, hφc.isClosedEmbedding hφi, ?_,
    ?_, ?_, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    Or.inl ⟨?_, ?_, fun p hp _ => ?_, fun j => j.elim0⟩⟩
  · intro p x hx
    have h : x = ⟨Trace.ball t p, hmem p⟩ := Subtype.ext hx
    rw [h, hφb p]
    exact Manifold.ClosedBall.ext
      (Manifold.ClosedBall.val_ofEuclidean (mem_closedBall_zero_iff.1 p.2))
  · exact fun p hp h' => Manifold.ClosedBall.contMDiffAt_ofEuclidean (hlt p hp h')
  · exact fun p hp h' => Manifold.ClosedBall.preservesAt_ofEuclidean (hlt p hp h')
  · exact eq_univ_of_forall fun y => ⟨⟨Trace.ball t y, hmem y⟩, hφb y⟩
  · rw [Manifold.ClosedBall.boundary_eq]
    ext y
    constructor
    · intro hy
      refine ⟨⟨Trace.ball t y, hmem y⟩, ?_, hφb y⟩
      refine (Trace.ball_mem_hollowBoundary_iff t ∅ 1 y).2 ?_
      rw [DottedSphere.hollowSphere_empty]
      exact mem_sphere_zero_iff_norm.2 hy
    · rintro ⟨x, hx, rfl⟩
      rw [mem_ofPred_eq, ← hxb x.1] at hx
      have h := (Trace.ball_mem_hollowBoundary_iff t ∅ 1 _).1 hx
      rw [DottedSphere.hollowSphere_empty] at h
      exact mem_sphere_zero_iff_norm.1 h
  · rw [DottedSphere.hollowBall_empty] at hp ⊢
    exact Manifold.ClosedBall.isLocalDiffeomorphWithinAt_ofEuclidean
      (mem_closedBall_zero_iff.1 hp)

end Kirby
