import Canon.Geometry.Manifold.Bordism.Cobordism
import Canon.AlgebraicTopology.HQFT.XManifold
import Canon.Geometry.Manifold.Bordism.HQFTBridge.Orientation
import Canon.Geometry.Manifold.Bordism.HQFTBridge.Rechart

open Set Topology Module Manifold
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Bordism.HQFTBridge

variable {n : ℕ}

/-- The closed oriented manifold under a pointed closed manifold of HQFT: the same space, with
the same topology, charts (both over `𝓡 n`), smooth structure, compactness and Hausdorffness, the
base points forgotten, and the chart-sign orientation read as a frame orientation against the
standard basis of `ℝⁿ` (`toTangentOrientation`). Every field of the target is
supplied; nothing is assumed. The map on objects.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def forgetBasepoints (P : HQFT.PointedClosedManifold.{u} n) : ClosedOrientedManifold.{u} n where
  carrier := P.M
  orientation := toTangentOrientation (EuclideanSpace.basisFun (Fin n) ℝ).toBasis P.orientation

/-- The way back: a closed oriented manifold with a chosen set `B` of base points, exactly one in
every connected component, is a pointed closed manifold of HQFT; the frame orientation is read as
chart signs against the standard basis of `ℝⁿ` (`toManifoldOrientation`). The only
datum that the target asks beyond the source is `B` with its property, taken as arguments.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def withBasepoints (Y : ClosedOrientedManifold.{u} n) (B : Set Y)
    (hB : ∀ m : Y, ∃! p, p ∈ B ∧ p ∈ connectedComponent m) :
    HQFT.PointedClosedManifold.{u} n where
  M := Y
  orientation := toManifoldOrientation (EuclideanSpace.basisFun (Fin n) ℝ).toBasis Y.orientation
  basepoints := B
  existsUnique_basepoint := hB

/-- Every closed oriented manifold admits a set of base points with exactly one in every
connected component (a chosen representative of each component), so the way back
`withBasepoints` is defined on every object once such a choice is made.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem exists_basepoints (Y : ClosedOrientedManifold.{u} n) :
    ∃ B : Set Y, ∀ m : Y, ∃! p, p ∈ B ∧ p ∈ connectedComponent m := by
  refine ⟨range fun c : ConnectedComponents Y => Quotient.out c, fun m =>
    ⟨Quotient.out (ConnectedComponents.mk m), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩⟩
  · have h : ConnectedComponents.mk (Quotient.out (ConnectedComponents.mk m)) =
        ConnectedComponents.mk m := Quotient.out_eq _
    rw [ConnectedComponents.coe_eq_coe] at h
    rw [← h]
    exact mem_connectedComponent
  · rintro p ⟨⟨c, rfl⟩, hp⟩
    have h2 : ConnectedComponents.mk (Quotient.out c) = ConnectedComponents.mk m :=
      ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hp).symm
    have h3 : c = ConnectedComponents.mk m := (Quotient.out_eq c).symm.trans h2
    rw [h3]

/-- Forgetting the base points after choosing them gives back the closed oriented manifold, to
the letter.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem forgetBasepoints_withBasepoints (Y : ClosedOrientedManifold.{u} n) (B : Set Y)
    (hB : ∀ m : Y, ∃! p, p ∈ B ∧ p ∈ connectedComponent m) :
    forgetBasepoints (withBasepoints Y B hB) = Y := by
  have h := toTangentOrientation_toManifoldOrientation
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis Y.orientation
  simp only [forgetBasepoints, withBasepoints]
  erw [h]

/-- Choosing the forgotten base points again gives back the pointed closed manifold, to the letter.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem withBasepoints_forgetBasepoints (P : HQFT.PointedClosedManifold.{u} n) :
    withBasepoints (forgetBasepoints P) P.basepoints P.existsUnique_basepoint = P := by
  have h := toManifoldOrientation_toTangentOrientation
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis P.orientation
  simp only [forgetBasepoints, withBasepoints]
  erw [h]

/-- A linear map `A : ℝⁿ → ℝⁿ⁺¹` whose HQFT boundary determinant (the outward normal `-e₀`
followed by the columns of `A`) is nonzero is injective: a kernel vector `v` would give the
kernel vector `(0, v)` of that nonsingular matrix.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem injective_of_boundaryOrientationDet_ne_zero
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (h : HQFT.boundaryOrientationDet A ≠ 0) : Function.Injective A := by
  refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
  have hsum : ∀ i, ∑ k, A (EuclideanSpace.single k 1) i * v k = A v i := by
    intro i
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
    simp [map_sum, map_smul, mul_comm]
  have hw := Matrix.eq_zero_of_mulVec_eq_zero h (v := Fin.cons 0 fun k => v k) (by
    ext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hsum, hv])
  ext k
  simpa using congrFun hw k.succ

/-- The HQFT boundary determinant of the incoming end's derivative is nonzero at every point:
`orientation₀` says that its product with a sign is negative.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem boundaryOrientationDet_incl₀_ne_zero (W : HQFT.Cobordism.{u} n) (m : W.base₀.M) :
    HQFT.boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) W.incl₀ m) ≠ 0 := fun h => by
  have := W.orientation₀ m
  rw [h, mul_zero] at this
  exact lt_irrefl 0 this

/-- The HQFT boundary determinant of the outgoing end's derivative is nonzero at every point:
`orientation₁` says that its product with a sign is positive.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem boundaryOrientationDet_incl₁_ne_zero (W : HQFT.Cobordism.{u} n) (m : W.base₁.M) :
    HQFT.boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) W.incl₁ m) ≠ 0 := fun h => by
  have := W.orientation₁ m
  rw [h, mul_zero] at this
  exact lt_irrefl 0 this

/-- The incoming end of an HQFT cobordism has injective derivative at every point (over HQFT's
models `𝓡 n` and `𝓡∂ (n + 1)`), derived from the nonzero determinant; no hypothesis.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem injective_mfderiv_incl₀ (W : HQFT.Cobordism.{u} n) (m : W.base₀.M) :
    Function.Injective (mfderiv (𝓡 n) (𝓡∂ (n + 1)) W.incl₀ m) :=
  injective_of_boundaryOrientationDet_ne_zero _ (boundaryOrientationDet_incl₀_ne_zero W m)

/-- The outgoing end of an HQFT cobordism has injective derivative at every point (over HQFT's
models), derived from the nonzero determinant; no hypothesis.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem injective_mfderiv_incl₁ (W : HQFT.Cobordism.{u} n) (m : W.base₁.M) :
    Function.Injective (mfderiv (𝓡 n) (𝓡∂ (n + 1)) W.incl₁ m) :=
  injective_of_boundaryOrientationDet_ne_zero _ (boundaryOrientationDet_incl₁_ne_zero W m)

/-- The domain predicate on an HQFT cobordism: both ends are Mathlib `C^∞` immersions over HQFT's
models (`IsImmersion`, the chart normal form `u ↦ (u, 0)`). It is what the ends lack to be
Mathlib smooth embeddings.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def EndsAreImmersions (W : HQFT.Cobordism.{u} n) : Prop :=
  IsImmersion (𝓡 n) (𝓡∂ (n + 1)) ∞ W.incl₀ ∧ IsImmersion (𝓡 n) (𝓡∂ (n + 1)) ∞ W.incl₁

/-- The incoming end is a Mathlib smooth embedding over HQFT's models iff it is a Mathlib
immersion: the topological embedding comes from `isClosedEmbedding₀`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem isSmoothEmbedding_incl₀_iff (W : HQFT.Cobordism.{u} n) :
    IsSmoothEmbedding (𝓡 n) (𝓡∂ (n + 1)) ∞ W.incl₀ ↔
      IsImmersion (𝓡 n) (𝓡∂ (n + 1)) ∞ W.incl₀ :=
  ⟨fun h => h.isImmersion, fun h => ⟨h, W.isClosedEmbedding₀.isEmbedding⟩⟩

/-- The outgoing end is a Mathlib smooth embedding over HQFT's models iff it is a Mathlib
immersion: the topological embedding comes from `isClosedEmbedding₁`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem isSmoothEmbedding_incl₁_iff (W : HQFT.Cobordism.{u} n) :
    IsSmoothEmbedding (𝓡 n) (𝓡∂ (n + 1)) ∞ W.incl₁ ↔
      IsImmersion (𝓡 n) (𝓡∂ (n + 1)) ∞ W.incl₁ :=
  ⟨fun h => h.isImmersion, fun h => ⟨h, W.isClosedEmbedding₁.isEmbedding⟩⟩

/-- Both ends of an HQFT cobordism are Mathlib smooth embeddings over HQFT's models exactly on
the domain `EndsAreImmersions`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem isSmoothEmbedding_ends_iff (W : HQFT.Cobordism.{u} n) :
    (IsSmoothEmbedding (𝓡 n) (𝓡∂ (n + 1)) ∞ W.incl₀ ∧
      IsSmoothEmbedding (𝓡 n) (𝓡∂ (n + 1)) ∞ W.incl₁) ↔ EndsAreImmersions W :=
  and_congr (isSmoothEmbedding_incl₀_iff W) (isSmoothEmbedding_incl₁_iff W)

/-- The incoming end of an HQFT cobordism stays `C^∞` when the total space is re-charted to the
Cobordism carrier's model `(𝓡 n).prod (𝓡∂ 1)` (via `rechartChartedSpace`): in the new
charts it reads as `rechartCLE n` after the old ones. No hypothesis.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem contMDiff_incl₀_rechart (W : HQFT.Cobordism.{u} n) :
    (letI := rechartChartedSpace n W.W
    ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ W.incl₀) := by
  intro x
  have h0 := W.contMDiff₀ x
  rw [contMDiffAt_iff_target] at h0
  let _ := rechartChartedSpace n W.W
  rw [contMDiffAt_iff_target]
  exact ⟨h0.1, (rechartCLE n).contDiff.contMDiff.contMDiffAt.comp x h0.2⟩

/-- The outgoing end of an HQFT cobordism stays `C^∞` when the total space is re-charted to the
Cobordism carrier's model (`rechartChartedSpace`). No hypothesis.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem contMDiff_incl₁_rechart (W : HQFT.Cobordism.{u} n) :
    (letI := rechartChartedSpace n W.W
    ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ W.incl₁) := by
  intro x
  have h0 := W.contMDiff₁ x
  rw [contMDiffAt_iff_target] at h0
  let _ := rechartChartedSpace n W.W
  rw [contMDiffAt_iff_target]
  exact ⟨h0.1, (rechartCLE n).contDiff.contMDiff.contMDiffAt.comp x h0.2⟩

/-- A Mathlib `C^∞` immersion into a manifold over HQFT's model `𝓡∂ (n + 1)` stays one when the
target is re-charted to the Cobordism carrier's model `(𝓡 n).prod (𝓡∂ 1)` (`rechartChartedSpace`): the chart `ψ` of the normal form becomes `ψ` followed by
`rechartHomeomorph n` (a chart of the new maximal atlas), and the linear equivalence `equiv` of the
normal form becomes `equiv` followed by `rechartCLE n`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem isImmersion_rechart {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) N] [IsManifold (𝓡∂ (n + 1)) ∞ N] {f : M → N}
    (hf : IsImmersion (𝓡 n) (𝓡∂ (n + 1)) ∞ f) :
    (letI := rechartChartedSpace n N
    IsImmersion (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ f) := by
  obtain ⟨F, _, _, hF⟩ := hf
  let _ := rechartChartedSpace n N
  have key : ∀ a b : OpenPartialHomeomorph N (EuclideanHalfSpace (n + 1)),
      a ∈ IsManifold.maximalAtlas (𝓡∂ (n + 1)) ∞ N →
      b ∈ IsManifold.maximalAtlas (𝓡∂ (n + 1)) ∞ N →
      ContDiffOn ℝ ∞ (((𝓡 n).prod (𝓡∂ 1)) ∘
        ((a.trans (rechartHomeomorph n).toOpenPartialHomeomorph).symm ≫ₕ
          (b.trans (rechartHomeomorph n).toOpenPartialHomeomorph)) ∘ ((𝓡 n).prod (𝓡∂ 1)).symm)
        (((𝓡 n).prod (𝓡∂ 1)).symm ⁻¹'
          ((a.trans (rechartHomeomorph n).toOpenPartialHomeomorph).symm ≫ₕ
            (b.trans (rechartHomeomorph n).toOpenPartialHomeomorph)).source ∩
          range ((𝓡 n).prod (𝓡∂ 1))) := by
    intro a b ha hb
    have hT : a.symm ≫ₕ b ∈ contDiffGroupoid ∞ (𝓡∂ (n + 1)) :=
      StructureGroupoid.compatible_of_mem_maximalAtlas ha hb
    have hT' : ContDiffOn ℝ ∞ ((𝓡∂ (n + 1)) ∘ (a.symm ≫ₕ b) ∘ (𝓡∂ (n + 1)).symm)
        ((𝓡∂ (n + 1)).symm ⁻¹' (a.symm ≫ₕ b).source ∩ range (𝓡∂ (n + 1))) :=
      (mem_groupoid_of_pregroupoid.1 hT).1
    have hL := (rechartCLE n).contDiff.comp_contDiffOn (hT'.comp
      (rechartCLE n).symm.contDiff.contDiffOn (mapsTo_preimage _ _))
    refine (hL.mono ?_).congr ?_
    · rintro y ⟨hy, c, rfl⟩
      rw [mem_preimage, ModelWithCorners.left_inv] at hy
      show (rechartCLE n).symm (((𝓡 n).prod (𝓡∂ 1)) c) ∈
        (𝓡∂ (n + 1)).symm ⁻¹' (a.symm ≫ₕ b).source ∩ range (𝓡∂ (n + 1))
      rw [← intertwine_symm (model_rechartHomeomorph n) c]
      refine ⟨?_, mem_range_self _⟩
      rw [mem_preimage, ModelWithCorners.left_inv]
      simpa only [mfld_simps] using hy
    · rintro y ⟨-, c, rfl⟩
      simp only [Function.comp_apply, ← intertwine_symm (model_rechartHomeomorph n),
        ModelWithCorners.left_inv]
      simp only [mfld_simps]
      exact model_rechartHomeomorph n _
  refine ⟨F, inferInstance, inferInstance, fun x => ?_⟩
  obtain ⟨h⟩ := hF x
  obtain ⟨equiv, heq⟩ := h.property
  refine IsImmersionAtOfComplement.mk_of_charts (equiv.trans (rechartCLE n)) h.domChart
    (h.codChart.trans (rechartHomeomorph n).toOpenPartialHomeomorph) h.mem_domChart_source
    ?_ h.domChart_mem_maximalAtlas ?_ ?_ ?_
  · simpa only [mfld_simps] using h.mem_codChart_source
  · rintro _ ⟨e, he, g, hg, rfl⟩
    obtain rfl : g = (rechartHomeomorph n).toOpenPartialHomeomorph := hg
    have he' : e ∈ IsManifold.maximalAtlas (𝓡∂ (n + 1)) ∞ N :=
      (contDiffGroupoid ∞ (𝓡∂ (n + 1))).subset_maximalAtlas he
    exact ⟨mem_groupoid_of_pregroupoid.2 ⟨key _ _ h.codChart_mem_maximalAtlas he',
        key _ _ he' h.codChart_mem_maximalAtlas⟩,
      mem_groupoid_of_pregroupoid.2 ⟨key _ _ he' h.codChart_mem_maximalAtlas,
        key _ _ h.codChart_mem_maximalAtlas he'⟩⟩
  · intro y hy
    simpa only [mfld_simps] using h.source_subset_preimage_source hy
  · intro u hu
    have h1 := heq hu
    simp only [Function.comp_apply] at h1
    change ((𝓡 n).prod (𝓡∂ 1)) (rechartHomeomorph n
      (h.codChart (f ((h.domChart.extend (𝓡 n)).symm u)))) = rechartCLE n (equiv (u, 0))
    rw [model_rechartHomeomorph, ← h1]
    rfl

/-- On the domain `EndsAreImmersions`, the incoming end of an HQFT cobordism is a Mathlib smooth
embedding into the total space re-charted to the Cobordism carrier's model `(𝓡 n).prod (𝓡∂ 1)`,
the model of the field `isSmoothEmbedding_inclIn`. Hypothesis: `EndsAreImmersions W`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem isSmoothEmbedding_incl₀_rechart (W : HQFT.Cobordism.{u} n) (hW : EndsAreImmersions W) :
    (letI := rechartChartedSpace n W.W
    IsSmoothEmbedding (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ W.incl₀) := by
  let _ := rechartChartedSpace n W.W
  exact ⟨isImmersion_rechart hW.1, W.isClosedEmbedding₀.isEmbedding⟩

/-- On the domain `EndsAreImmersions`, the outgoing end of an HQFT cobordism is a Mathlib smooth
embedding into the total space re-charted to the Cobordism carrier's model (the model of the
field `isSmoothEmbedding_inclOut`). Hypothesis: `EndsAreImmersions W`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem isSmoothEmbedding_incl₁_rechart (W : HQFT.Cobordism.{u} n) (hW : EndsAreImmersions W) :
    (letI := rechartChartedSpace n W.W
    IsSmoothEmbedding (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ W.incl₁) := by
  let _ := rechartChartedSpace n W.W
  exact ⟨isImmersion_rechart hW.2, W.isClosedEmbedding₁.isEmbedding⟩

end Bordism.HQFTBridge
