/-
Tests of spin null-bordism.
-/
import Canon.Export.Surgery.SpinNullBordant
import Canon.Manifold3.Rokhlin.Sanity
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Lemmas.Manifold.ImmersionSpin
import Canon.Manifold.Models.CircleDiscSpin
import Canon.Lemmas.Manifold.SpinHalfPlane
import Canon.Lemmas.Manifold.OneManifold.Boundary
import Canon.Lemmas.Surface.FrameParity.SpinBoundary

/-!
# Tests for `Export.IsSpinNullBordant`

* the 3-sphere, with the spin structure induced from the 4-ball, is null-bordant, and so is the
  circle with the one induced from the disc;
* the circle with its other spin structure, the one of its invariant framing, is not null-bordant,
  though it is the oriented boundary of surfaces that have spin structures;
* a null-bordant manifold is compact, so Euclidean space and the line are none;
* a point is compact and no boundary of a compact connected 1-manifold, so it is none either;
* in dimension three a spin structure with a Rokhlin invariant is null-bordant.
-/

open scoped Manifold ContDiff
open Manifold

namespace Export.SpinNullBordantTests

attribute [local instance] connectedSpace_sphere

/-- The 3-sphere with the spin structure from the 4-ball bounds the ball. -/
theorem exists_isSpinNullBordant_sphere
    (p₀ : OrientedFrameBundle (sphereOrientation 3)) :
    ∃ σ : SpinStructureB (sphereOrientation 3) p₀, IsSpinNullBordant σ := by
  obtain ⟨τ⟩ := ClosedBall.nonempty_spinStructure_four (ClosedBall.boundaryFrame 3 p₀)
  exact ⟨_, ClosedBall 4, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ClosedBall.orientation 4, ClosedBall.sphereInclusion 3,
    ClosedBall.boundaryFrame 3, τ, ClosedBall.contMDiff_sphereInclusion 3,
    (ClosedBall.isBoundaryOf_boundarySpin τ).isBoundary, ClosedBall.isBoundaryOf_boundarySpin τ⟩

/-- The circle with the spin structure from the disc bounds the disc. -/
theorem exists_isSpinNullBordant_circle
    (p₀ : OrientedFrameBundle (sphereOrientation 1)) :
    ∃ σ : SpinStructureB (sphereOrientation 1) p₀, IsSpinNullBordant σ := by
  let τ : SpinStructureB (ClosedBall.orientation 2) (ClosedBall.boundaryFrame 1 p₀) :=
    OrientedFrameBundle.immersionSpin (ClosedBall.orientation 2) ClosedBall.val
      (ClosedBall.contMDiff_val.of_le (by simp))
      (fun x => (ClosedBall.bijective_mvfderiv_val x).1) _
  exact ⟨_, ClosedBall 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ClosedBall.orientation 2, ClosedBall.sphereInclusion 1,
    ClosedBall.boundaryFrame 1, τ, ClosedBall.contMDiff_sphereInclusion 1,
    (ClosedBall.isBoundaryOf_boundarySpin τ).isBoundary, ClosedBall.isBoundaryOf_boundarySpin τ⟩

/-- Value. The spin structure of the circle that is non-trivial on the loop of unit tangent
vectors, the one that extends over the disc, is null-bordant. -/
theorem exists_isSpinNullBordant_circle_apply_eq_neg_one :
    ∃ σ : SpinStructureB (sphereOrientation 1) (circleTangentLoop 1),
      σ.1 (FundamentalGroup.circleClass circleTangentLoop) = -1 ∧ IsSpinNullBordant σ := by
  let τ : SpinStructureB (ClosedBall.orientation 2)
      (ClosedBall.boundaryFrame 1 (circleTangentLoop 1)) :=
    OrientedFrameBundle.immersionSpin (ClosedBall.orientation 2) ClosedBall.val
      (ClosedBall.contMDiff_val.of_le (by simp))
      (fun x => (ClosedBall.bijective_mvfderiv_val x).1) _
  have hb := ClosedBall.isBoundaryOf_boundarySpin τ
  exact ⟨_, hb.apply_circleTangentLoop (FundamentalGroup.representsLoop_circleClass _),
    ClosedBall 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ClosedBall.orientation 2, ClosedBall.sphereInclusion 1,
    ClosedBall.boundaryFrame 1, τ, ClosedBall.contMDiff_sphereInclusion 1, hb.isBoundary, hb⟩

/-- Values. Of the two spin structures of the circle exactly one is null-bordant: the one that is
non-trivial on the loop of unit tangent vectors. -/
theorem isSpinNullBordant_circle_iff
    (σ : SpinStructureB (sphereOrientation 1) (circleTangentLoop 1)) :
    IsSpinNullBordant σ ↔ σ.1 (FundamentalGroup.circleClass circleTangentLoop) = -1 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨W, _, _, _, _, _, _, oW, j, F, τ, -, -, h⟩
    exact h.apply_circleTangentLoop_of_surface (FundamentalGroup.representsLoop_circleClass _)
  · obtain ⟨σ', h', hσ'⟩ := exists_isSpinNullBordant_circle_apply_eq_neg_one
    rwa [SpinStructureB.eq_of_apply_circleClass_eq (h.trans h'.symm)]

/-- The circle with the spin structure of its invariant framing, trivial on the loop of unit
tangent vectors, bounds no compact connected spin surface. -/
theorem exists_not_isSpinNullBordant_circle :
    ∃ σ : SpinStructureB (sphereOrientation 1) (circleTangentLoop 1), ¬ IsSpinNullBordant σ := by
  refine ⟨(SpinStructureB.circleEquiv _).symm 1, fun h => ?_⟩
  have h1 := (isSpinNullBordant_circle_iff _).1 h
  rw [← SpinStructureB.circleEquiv_apply, Equiv.apply_symm_apply] at h1
  exact absurd h1 (by decide)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [ConnectedSpace M] {oM : Manifold.Orientation (𝓡 n) M}
  {p₀ : OrientedFrameBundle oM} {σ : SpinStructureB oM p₀}

/-- A null-bordant manifold is compact, as a closed piece of a compact one. -/
theorem compactSpace_of_isSpinNullBordant (h : IsSpinNullBordant σ) : CompactSpace M := by
  obtain ⟨W, _, _, _, _, _, _, oW, j, F, τ, -, ⟨-, hj, hr, -, -⟩, -⟩ := h
  have hcl : IsClosed (Set.range j) := by
    rw [hr]
    exact (𝓡∂ (n + 1)).isClosed_boundary (n := ∞) (by simp)
  exact (Topology.IsClosedEmbedding.mk hj hcl).compactSpace

/-- Euclidean 3-space, with any orientation and spin structure, is not null-bordant. -/
theorem not_isSpinNullBordant_euclidean
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (q₀ : OrientedFrameBundle o) (σ : SpinStructureB o q₀) : ¬ IsSpinNullBordant σ := fun h =>
  not_compactSpace_iff.2 inferInstance (compactSpace_of_isSpinNullBordant h)

/-- The line, the edge of the half-plane, is not null-bordant: the half-plane is not compact. -/
theorem not_isSpinNullBordant_line
    (q₀ : OrientedFrameBundle (Manifold.Orientation.euclidean 1))
    (σ : SpinStructureB (Manifold.Orientation.euclidean 1) q₀) : ¬ IsSpinNullBordant σ := fun h =>
  not_compactSpace_iff.2 inferInstance (compactSpace_of_isSpinNullBordant h)

/-- A point, with either orientation and any spin structure, is not null-bordant: a compact
connected oriented 1-manifold with a boundary point is an interval, and has two of them. -/
theorem not_isSpinNullBordant_point
    (o : Manifold.Orientation (𝓡 0) (EuclideanSpace ℝ (Fin 0)))
    (q₀ : OrientedFrameBundle o) (σ : SpinStructureB o q₀) : ¬ IsSpinNullBordant σ := by
  rintro ⟨W, _, _, _, _, _, _, oW, j, F, τ, -, hb, -⟩
  obtain ⟨-, -, hr, -, -⟩ := hb
  have hj : j 0 ∈ (𝓡∂ 1).boundary W := hr ▸ Set.mem_range_self 0
  obtain ⟨e, -⟩ := exists_diffeomorph_icc_preserves oW (p := j 0) hj
  have hmem : ∀ t ∈ (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1), e t = j 0 := fun t ht => by
    have h : e t ∈ Set.range j := hr.symm ▸
      (Set.ext_iff.1 (e.preimage_boundary (by simp)) t).2 ht
    obtain ⟨x, hx⟩ := h
    rw [← hx, Subsingleton.elim x 0]
  rw [boundary_Icc] at hmem
  have h := e.injective ((hmem ⊥ (by simp)).trans (hmem ⊤ (by simp)).symm)
  exact absurd (congrArg Subtype.val h) (by simp)

/-- A spin structure with a Rokhlin invariant bounds. -/
theorem isSpinNullBordant_of_isRokhlinInvariant {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) 1 X] [ConnectedSpace X]
    {o : Manifold.Orientation (𝓡 3) X} {q₀ : OrientedFrameBundle o} {s : SpinStructureB o q₀}
    {m : ZMod 16} (h : Manifold3.IsRokhlinInvariant s m) : IsSpinNullBordant s := by
  obtain ⟨W, _, _, _, _, oW, j, F, τ, k, _, _, hj, hb, -, -⟩ := h
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oW, j, F, τ, hj, hb.isBoundary, hb⟩

end Export.SpinNullBordantTests
