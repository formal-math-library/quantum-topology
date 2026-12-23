/-
Boundary edges as oriented embeddings of the interval in the boundary of the surface.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.HalfLineProdReal
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.OrientedBoundaryEdge
import Canon.Lemmas.Manifold.OrientedBoundaryReverse
import Canon.Lemmas.Manifold.OrientedBoundaryTransfer
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Lemmas.StatementNotions.Manifold.ArcCoordinates
import Canon.Lemmas.FieldTheoryResults.RTDefect.LineSqueeze
import Canon.Manifold.Orientation.Interval
import Canon.Skein.BoundaryEdgeSurface

/-!
# Boundary edges are oriented embeddings of the interval

A marked surface of Karuo and Korinman is a compact oriented surface with finitely many disjoint
intervals embedded in its boundary, each parametrised by an oriented embedding of `[0, 1]` in the
boundary, which carries the orientation induced by that of the surface.  In
`Skein.BoundaryEdgeSurface` such an embedding is the restriction of an orientation-preserving
chart at the boundary to a segment of the boundary line.  This file proves that the two
definitions agree.

An oriented embedding `φ` in the boundary extends to an injective local diffeomorphism `g` of the
real line: it is an integral curve of a vector field which extends its velocity.  With a collar `c`
of the boundary the chart is `(x₀, x₁) ↦ c (x₀, g (-x₁))`.

## Main results

* `Checks.BoundaryEdges.exists_isLocalDiffeomorph_extension`: an embedded arc of a closed curve
  extends to the line.
* `Checks.BoundaryEdges.exists_isOrientedHalfDisc_iff`: the restrictions of charts at the boundary
  are the oriented embeddings in the boundary.
* `Checks.BoundaryEdges.exists_boundaryEdgeSurface_iff`: the definition of a marked surface, in
  full.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Skein

noncomputable section

namespace Checks.BoundaryEdges

section Curve

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]

/-- The velocity of an immersed arc, read over the interval `[-1, 1]`, does not vanish. -/
theorem mfderivWithin_comp_projIcc_ne_zero {φ : unitInterval → M}
    (hφ : ContMDiff (𝓡∂ 1) (𝓡 1) ∞ φ) (hd : ∀ t, Injective (mfderiv (𝓡∂ 1) (𝓡 1) φ t)) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 1)
      (fun s : ℝ => φ (projIcc 0 1 zero_le_one ((s + 1) / 2))) (Icc (-1) 1) s ≠ 0 := by
  have hm : MapsTo (fun s : ℝ => (s + 1) / 2) (Icc (-1) 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) s :=
    (uniqueDiffOn_Icc (by norm_num) s hs).uniqueMDiffWithinAt
  have haff : HasDerivAt (fun s : ℝ => (s + 1) / 2) (1 / 2) s :=
    ((hasDerivAt_id s).add_const 1).div_const 2
  set w : unitInterval := ⟨(s + 1) / 2, hm hs⟩ with hw
  have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 1) (φ ∘ projIcc 0 1 zero_le_one) (Icc 0 1)
      ((s + 1) / 2) :=
    (contMDiffOn_comp_projIcc_iff.2 hφ _ (hm hs)).mdifferentiableWithinAt (by simp)
  have hcomp := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 1)
    (g := φ ∘ projIcc 0 1 zero_le_one) (f := fun s : ℝ => (s + 1) / 2) s h1
    haff.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt hm hu
  have hval := mfderivWithin_comp_projIcc_one (I := 𝓡 1) (f := φ) (w := w)
  intro h0
  have hone : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s + 1) / 2) (Icc (-1) 1) s (1 : ℝ) =
      (1 / 2 : ℝ) := by
    rw [mfderivWithin_eq_fderivWithin, haff.hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Icc (by norm_num) s hs)]
    exact one_smul ℝ (1 / 2 : ℝ)
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 1) (φ ∘ projIcc 0 1 zero_le_one) (Icc 0 1) ((s + 1) / 2)
  have h2 : D (1 / 2) = 0 := by
    have h3 := DFunLike.congr_fun (hcomp.symm.trans h0) (1 : ℝ)
    exact (congrArg D hone).symm.trans h3
  have h4 : D 1 = 0 := by
    have h5 : D (1 / 2) = (1 / 2 : ℝ) • D 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    exact (smul_eq_zero.1 (h5.symm.trans h2)).resolve_left (by norm_num)
  have h6 : mfderiv (𝓡∂ 1) (𝓡 1) φ w 1 = 0 := hval.symm.trans h4
  have h7 : (1 : TangentSpace (𝓡∂ 1) w) = 0 := hd w (h6.trans (map_zero _).symm)
  have h8 := mfderiv_subtypeVal_Icc_one w
  rw [h7, map_zero] at h8
  exact zero_ne_one (α := ℝ) h8

/-- **An embedded arc of a closed curve extends to the line**: it is the restriction to `[0, 1]` of
an injective local diffeomorphism from the real line. -/
theorem exists_isLocalDiffeomorph_extension [T2Space M] [CompactSpace M] [IsManifold (𝓡 1) ∞ M]
    {φ : unitInterval → M} (hφ : ContMDiff (𝓡∂ 1) (𝓡 1) ∞ φ) (hinj : Injective φ)
    (hd : ∀ t, Injective (mfderiv (𝓡∂ 1) (𝓡 1) φ t)) :
    ∃ g : ℝ → M, IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ g ∧ Injective g ∧
      ∀ t : unitInterval, g t = φ t := by
  set γ : ℝ → M := fun s => φ (projIcc 0 1 zero_le_one ((s + 1) / 2)) with hγdef
  have hm : MapsTo (fun s : ℝ => (s + 1) / 2) (Icc (-1) 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have haff : ContDiff ℝ ∞ fun s : ℝ => (s + 1) / 2 := by fun_prop
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ (Icc (-1) 1) :=
    (contMDiffOn_comp_projIcc_iff.2 hφ).comp haff.contMDiff.contMDiffOn hm
  have hγi : InjOn γ (Icc (-1) 1) := fun s hs s' hs' h => by
    have h1 := hinj h
    rw [projIcc_of_mem _ (hm hs), projIcc_of_mem _ (hm hs')] at h1
    have h2 : (s + 1) / 2 = (s' + 1) / 2 := congrArg Subtype.val h1
    linarith
  have hγd : ∀ s ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 1) γ (Icc (-1) 1) s ≠ 0 :=
    fun s hs => mfderivWithin_comp_projIcc_ne_zero hφ hd hs
  -- a vector field which is the velocity along the arc, and its integral curve
  obtain ⟨V, hV, hVγ, -⟩ := StatementNotions.exists_arc_velocityField (ι := Unit)
    (γ := fun _ => γ) (fun _ => hγ) (fun _ => hγd)
    (fun _ _ t ht s hs h => ⟨rfl, hγi ht hs h⟩) ()
  have hV1 : ContMDiff (𝓡 1) (𝓡 1).tangent 1 (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 1) M)) :=
    hV.of_le (by simp)
  obtain ⟨Γ, hΓ0, hΓ⟩ := Manifold.exists_isMIntegralCurve_of_compactSpace hV1 (γ 0)
  have hΓs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ Γ :=
    Manifold.contMDiff_of_isMIntegralCurve (n := ⊤) hΓ hV
  have hγint : IsMIntegralCurveOn γ V (Ioo (-1) 1) := fun t ht => by
    have h1 := ((hγ t (Ioo_subset_Icc_self ht)).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt
    have h2 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 1) γ (Icc (-1) 1) t =
        (1 : ℝ →L[ℝ] ℝ).smulRight (V (γ t)) := by
      refine ContinuousLinearMap.ext_ring ?_
      rw [hVγ t (Ioo_subset_Icc_self ht)]
      exact (one_smul ℝ _).symm
    exact (h2 ▸ h1).mono Ioo_subset_Icc_self
  have hΓγ : EqOn Γ γ (Icc (-1) 1) :=
    (isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) (by norm_num) hV1
      (hΓ.isMIntegralCurveOn _) hγint hΓ0).of_subset_closure hΓs.continuous.continuousOn
      hγ.continuousOn Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num)])
  -- the integral curve is a local diffeomorphism along the arc, hence near it
  set O : Set ℝ := {t | IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ Γ t} with hOdef
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun t ⟨Φ, ht, he⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds ht) fun t' ht' => ⟨Φ, ht', he⟩
  have hIO : Icc (-1 : ℝ) 1 ⊆ O := fun t ht => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall hΓs) ?_
    refine Manifold.bijective_of_apply_one_ne_zero finrank_euclideanSpace_fin
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Γ t) fun h0 => hγd t ht (ContinuousLinearMap.ext_ring ?_)
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Γ t (1 : ℝ) = V (Γ t) :=
      Manifold.mfderiv_apply_one_of_isMIntegralCurve hΓ t
    have h2 : @Eq (EuclideanSpace ℝ (Fin 1)) (V (γ t)) (V (Γ t)) := by rw [hΓγ ht]
    exact (hVγ t ht).symm.trans (h2.trans (h1.symm.trans h0))
  obtain ⟨T, hT, hTi⟩ := (hγi.congr hΓγ.symm).exists_mem_nhdsSet isCompact_Icc
    (fun t _ => hΓs.continuous.continuousAt) fun t ht => by
      obtain ⟨Φ, h1, h2⟩ := hIO ht
      exact ⟨Φ.source, Φ.open_source.mem_nhds h1, Φ.toPartialEquiv.injOn.congr h2.symm⟩
  obtain ⟨δ, hδ, hδT⟩ := isCompact_Icc.exists_thickening_subset_open (isOpen_interior.inter hO)
    (subset_inter (subset_interior_iff_mem_nhdsSet.2 hT) hIO)
  have hnear : ∀ t ∈ Ioo (-1 - δ) (1 + δ), t ∈ interior T ∩ O := fun t ht => by
    refine hδT (Metric.mem_thickening_iff.2 ⟨max (-1) (min 1 t),
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩)
    rw [Real.dist_eq, abs_lt]
    obtain ⟨h1, h2⟩ := ht
    rcases max_cases (-1) (min 1 t) with h | h <;> rcases min_cases 1 t with h' | h' <;>
      constructor <;> linarith [h.1, h.2, h'.1, h'.2]
  -- the line is squeezed into the interval where the integral curve is injective
  obtain ⟨κ, hκ, hκd, hκm, hκe⟩ := FieldTheoryResults.RTDefect.exists_squeeze (zero_lt_one (α := ℝ))
    (half_pos hδ)
  have hh : ContDiff ℝ ∞ fun t => 2 * κ t - 1 := (contDiff_const.mul hκ).sub contDiff_const
  have hhm : ∀ t, 2 * κ t - 1 ∈ interior T ∩ O := fun t => hnear _ ⟨by linarith [(hκm t).1],
    by linarith [(hκm t).2]⟩
  refine ⟨fun t => Γ (2 * κ t - 1), fun t => ?_, fun s t h => ?_, fun t => ?_⟩
  · refine IsLocalDiffeomorphAt.comp (𝓡 1) M (f := fun t => 2 * κ t - 1) ?_ (hhm t).2
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall hh.contMDiff) ?_
    have h1 : HasDerivAt (fun t => 2 * κ t - 1) (2 * deriv κ t) t :=
      ((hκ.differentiable (by simp) t).hasDerivAt.const_mul 2).sub_const 1
    rw [mfderiv_eq_fderiv, h1.hasFDerivAt.fderiv]
    refine Manifold.bijective_of_apply_one_ne_zero (Module.finrank_self ℝ) _ ?_
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    exact mul_ne_zero two_ne_zero (hκd t).ne'
  · have h1 := hTi (interior_subset (hhm s).1) (interior_subset (hhm t).1) h
    exact (strictMono_of_deriv_pos hκd).injective (by linarith)
  · have h1 : 2 * κ t - 1 ∈ Icc (-1 : ℝ) 1 := by
      rw [hκe t t.2]
      exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    refine (hΓγ h1).trans (congrArg φ ?_)
    rw [hκe t t.2, sub_zero, sub_zero, div_one, sub_add_cancel, mul_div_cancel_left₀ _ two_ne_zero,
      projIcc_val]

end Curve

/-- The point of the line with a given coordinate, as a linear map. -/
def toLine : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1)

/-- The coordinate of `toLine t` is `t`. -/
@[simp]
theorem toLine_apply (t : ℝ) : toLine t 0 = t := by
  simp [toLine]

/-- The inclusion of the unit interval in the oriented line preserves orientation, also at the two
end points. -/
theorem icc_preserves_toLine :
    (Manifold.Orientation.icc 0 1).Preserves (Manifold.Orientation.euclidean 1)
      fun t : unitInterval => toLine t := by
  intro t
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hc : ∀ {D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ},
      HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) t D →
      mfderiv (𝓡∂ 1) (𝓡 1) (fun t : unitInterval => toLine t) t = toLine.comp D := fun h =>
    (toLine.hasMFDerivAt.comp t h).mfderiv
  have hdet : ∀ c : ℝ, (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.det (fun i =>
      toLine (c * (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i 0)) = c := fun c => by
    simp [Module.Basis.det_apply, Matrix.det_unique, Module.Basis.toMatrix_apply]
  by_cases ht : (t : ℝ) < 1
  · refine Manifold.Orientation.preservesAt_of_basis_det_pos hn hn
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
      (if_pos ht) (Manifold.orientation_basisFun_reindex 1 _).symm ?_
    rw [hc (Manifold.hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 ht)]
    have h := hdet 1
    simp only [one_mul] at h
    exact h.symm ▸ one_pos
  · refine Manifold.Orientation.preservesAt_neg_neg_iff.1 ?_
    refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg hn hn
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis ?_
      (Manifold.orientation_basisFun_reindex 1 _).symm ?_
    · exact (congrArg Neg.neg (if_neg ht)).trans (neg_neg Manifold.Orientation.line)
    · rw [hc (Manifold.hasMFDerivAt_subtypeVal_Icc_of_le 0 1 (not_lt.1 ht))]
      have h := hdet (-1)
      simp only [neg_one_mul] at h
      exact h.symm ▸ neg_one_lt_zero

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  [cs : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S)]
  [IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {oM : Manifold.Orientation (𝓡 1) ((𝓡∂ 2).boundary S)}

/-- A map of the half-plane which preserves orientation and sends the boundary line to the boundary
of the surface restricts to a map of the boundaries which preserves the boundary orientations. -/
theorem preserves_edge (hcs : Manifold.BoundaryStatement.ChartsRestrict (n := 2) cs)
    (hM : oM.IsBoundary Subtype.val o) {ψ : EuclideanHalfSpace 2 → S}
    (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) {g : EuclideanSpace ℝ (Fin 1) → (𝓡∂ 2).boundary S}
    (hg : ∀ x, (g x : S) = ψ (Manifold.HalfPlane.edge (-1) x)) {x : EuclideanSpace ℝ (Fin 1)}
    (h : halfPlaneOrientation.PreservesAt o ψ (Manifold.HalfPlane.edge (-1) x)) :
    (Manifold.Orientation.euclidean 1).PreservesAt oM g x := by
  have hgs : ContMDiff (𝓡 1) (𝓡 1) ∞ g := fun x =>
    (Manifold.contMDiffWithinAt_boundary_iff hcs).2
      ((hψ.comp (Manifold.HalfPlane.contMDiff_edge (-1))).congr hg x)
  exact Manifold.Orientation.IsBoundary.preservesAt_of_comp_eventuallyEq
    (Manifold.Orientation.isBoundary_edge_of_neg (s := -1) (by norm_num)) hM
    ((hψ _).mdifferentiableAt (by simp)) h ((hgs x).mdifferentiableAt (by simp))
    (Eventually.of_forall fun x => (hg x).symm)

/-- The points of the boundary line of the half-plane in the two notations. -/
theorem edge_toLine (t : ℝ) : Manifold.HalfPlane.edge (-1) (toLine t) = ⟨!₂[0, -t], by simp⟩ := by
  refine Subtype.ext ?_
  ext i
  fin_cases i <;> simp [Manifold.HalfPlane.coe_edge, Manifold.HalfPlane.edgeLinear_apply_zero,
    Manifold.HalfPlane.edgeLinear_apply_one]

/-- The restriction of an orientation-preserving chart at the boundary to a segment of the boundary
line is an oriented embedding in the boundary. -/
theorem exists_embedding_of_isOrientedHalfDisc
    (hcs : Manifold.BoundaryStatement.ChartsRestrict (n := 2) cs)
    (hM : oM.IsBoundary Subtype.val o) {a : unitInterval → S} {ψ : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedHalfDisc o ψ) (ha : ∀ t : unitInterval, a t = ψ ⟨!₂[0, -(t : ℝ)], by simp⟩) :
    ∃ φ : unitInterval → (𝓡∂ 2).boundary S, ContMDiff (𝓡∂ 1) (𝓡 1) ∞ φ ∧ Injective φ ∧
      (Manifold.Orientation.icc 0 1).Preserves oM φ ∧ ∀ t, (φ t : S) = a t := by
  obtain ⟨hψs, hψo, hψi, hψb⟩ := hψ
  let g : EuclideanSpace ℝ (Fin 1) → (𝓡∂ 2).boundary S := fun x =>
    ⟨ψ (Manifold.HalfPlane.edge (-1) x), (hψb _).2 (Manifold.HalfPlane.edgeLinear_apply_zero _ _)⟩
  have hg : ContMDiff (𝓡 1) (𝓡 1) ∞ g := fun x =>
    (Manifold.contMDiffWithinAt_boundary_iff hcs).2
      ((hψs.comp (Manifold.HalfPlane.contMDiff_edge (-1))) x)
  have hι : ContMDiff (𝓡∂ 1) (𝓡 1) ∞ fun t : unitInterval => toLine t :=
    toLine.contDiff.contMDiff.comp contMDiff_subtypeVal_Icc
  have hga : ∀ t : unitInterval, (g (toLine t) : S) = a t := fun t => by
    rw [ha t, ← edge_toLine]
  refine ⟨fun t => g (toLine t), hg.comp hι, fun s t h => ?_, fun t => ?_, hga⟩
  · have h1 : ∀ t : unitInterval, Manifold.HalfPlane.edge (-1) (toLine t) ∈ standardHalfDisc :=
      fun t k => by
        have h2 : |(t : ℝ)| ≤ 3 := by rw [abs_of_nonneg t.2.1]; linarith [t.2.2]
        rw [edge_toLine]
        fin_cases k
        · simp
        · simpa using h2
    have h3 := hψi (h1 s) (h1 t) (congrArg Subtype.val h)
    rw [edge_toLine, edge_toLine] at h3
    have h4 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) h3
    exact Subtype.ext (neg_injective (by simpa using h4))
  · exact (preserves_edge hcs hM hψs (fun x => rfl) (hψo _)).comp (icc_preserves_toLine t)
      (hg.mdifferentiable (by simp) _) (hι.mdifferentiable (by simp) _)

/-- The half-plane as the product of the half-line and the line. -/
def halfPlaneProd :
    EuclideanHalfSpace 2 ≃ₘ^∞⟮𝓡∂ 2, (𝓡∂ 1).prod 𝓘(ℝ, ℝ)⟯ (EuclideanHalfSpace 1 × ℝ) where
  toEquiv := Manifold.halfLineProdReal.symm.toEquiv
  contMDiff_toFun := by
    have h := contMDiffOn_univ.1 (Manifold.contMDiffOn_halfLineProdReal_symm ∞ univ)
    convert! h
    exact chartedSpaceSelf_prod
  contMDiff_invFun := by
    have h := contMDiffOn_univ.1 (Manifold.contMDiffOn_halfLineProdReal ∞ univ)
    convert! h
    exact chartedSpaceSelf_prod

omit [cs : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S)]
  [IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S)] in
/-- An oriented embedding of the interval in the boundary is the restriction of an
orientation-preserving chart at the boundary to a segment of the boundary line. -/
theorem exists_isOrientedHalfDisc_of_embedding [T2Space S] [CompactSpace S] :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
      Manifold.BoundaryChart.boundaryChartedSpace 2 S
    haveI : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) := Manifold.BoundaryChart.isManifold_boundary 2 S
    ∀ {oM : Manifold.Orientation (𝓡 1) ((𝓡∂ 2).boundary S)}, oM.IsBoundary Subtype.val o →
    ∀ {φ : unitInterval → (𝓡∂ 2).boundary S}, ContMDiff (𝓡∂ 1) (𝓡 1) ∞ φ → Injective φ →
      (Manifold.Orientation.icc 0 1).Preserves oM φ →
      ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ ∧
        ∀ t : unitInterval, (φ t : S) = ψ ⟨!₂[0, -(t : ℝ)], by simp⟩ := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) := Manifold.BoundaryChart.isManifold_boundary 2 S
  have : CompactSpace ((𝓡∂ 2).boundary S) := Manifold.compactSpace_boundary
  intro oM hM φ hφ hφi hφo
  obtain ⟨c, hc, hci, hc0, hcint, -⟩ := Manifold.exists_collar_boundary (F := S)
  obtain ⟨g, hg, hgi, hgφ⟩ := exists_isLocalDiffeomorph_extension hφ hφi fun t => by
    obtain ⟨A, hA, -⟩ := hφo t
    exact fun v w h => A.injective (by rw [hA, hA, h])
  have hneg : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => -t :=
    (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph.isLocalDiffeomorph
  let ψ : EuclideanHalfSpace 2 → S := fun x => c (Prod.map id (fun s => g (-s)) (halfPlaneProd x))
  have hψ : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ ψ := fun x => by
    have h1 : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun s => g (-s) := fun s =>
      IsLocalDiffeomorphAt.comp (𝓡 1) ((𝓡∂ 2).boundary S) (hneg s) (hg (-s))
    have h2 := (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph.prodMap h1
    exact IsLocalDiffeomorphAt.comp (𝓡∂ 2) S (IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡 1))
      (EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S) (halfPlaneProd.isLocalDiffeomorph x) (h2 _)) (hc _)
  have hψi : Injective ψ := hci.comp ((injective_id.prodMap (hgi.comp neg_injective)).comp
    halfPlaneProd.injective)
  have hψ0 : ∀ x : EuclideanHalfSpace 2, x.1 0 = 0 → ψ x = g (-x.1 1) := fun x hx => by
    have h1 : Prod.map id (fun s => g (-s)) (halfPlaneProd x) =
        (Manifold.halfLineMk 0, g (-x.1 1)) :=
      Prod.ext (Manifold.halfLine_ext (hx.trans (by simp))) rfl
    exact (congrArg c h1).trans (hc0 _)
  have hψb : ∀ x, ψ x ∈ (𝓡∂ 2).boundary S ↔ x.1 0 = 0 := fun x => by
    refine ⟨fun h => ?_, fun h => hψ0 x h ▸ (g _).2⟩
    by_contra h0
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint (ψ x)).1
      (hcint _ _ (lt_of_le_of_ne x.2 (Ne.symm h0))) h
  have hψφ : ∀ t : unitInterval, (φ t : S) = ψ ⟨!₂[0, -(t : ℝ)], by simp⟩ := fun t => by
    rw [hψ0 _ (by simp), ← hgφ t]
    simp
  have : PreconnectedSpace (EuclideanHalfSpace 2) := inferInstance
  refine ⟨ψ, ⟨hψ.contMDiff, fun x => ?_, hψi.injOn, hψb⟩, hψφ⟩
  -- at one point of the boundary the map does not reverse orientation, since the arc does not
  let t : unitInterval := 0
  set y := Manifold.HalfPlane.edge (-1) (toLine t) with hy
  have hpres : halfPlaneOrientation.PreservesAt o ψ y := by
    refine (Manifold.Orientation.preservesAt_or_neg halfPlaneOrientation o
      ((hψ y).mfderivToContinuousLinearEquiv (by simp)).bijective).resolve_right fun h => ?_
    let g' : EuclideanSpace ℝ (Fin 1) → (𝓡∂ 2).boundary S := fun x => g (x 0)
    have hg' : ∀ x, (g' x : S) = ψ (Manifold.HalfPlane.edge (-1) x) := fun x => by
      rw [hψ0 _ (Manifold.HalfPlane.edgeLinear_apply_zero _ _), Manifold.HalfPlane.coe_edge,
        Manifold.HalfPlane.edgeLinear_apply_one, neg_one_mul, neg_neg]
    have hg's : ContMDiff (𝓡 1) (𝓡 1) ∞ g' := hg.contMDiff.comp
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.contMDiff
    have hι : ContMDiff (𝓡∂ 1) (𝓡 1) ∞ fun t : unitInterval => toLine t :=
      toLine.contDiff.contMDiff.comp contMDiff_subtypeVal_Icc
    have h1 := Manifold.Orientation.PreservesAt.comp (f := fun t : unitInterval => toLine t)
      (preserves_edge (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 2 S)
        hM.reverse hψ.contMDiff hg' h) (icc_preserves_toLine t)
      (hg's.mdifferentiable (by simp) _) (hι.mdifferentiable (by simp) _)
    refine (hφo t).not_neg ?_
    have h2 : (g' ∘ fun t : unitInterval => toLine t) = φ := funext fun t => by
      simp [g', hgφ]
    rwa [h2] at h1
  exact hpres.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
    (fun x _ => hψ x) (mem_univ y) (mem_univ x)

section Boundary

open Manifold

attribute [local instance] boundaryCurve isManifold_boundaryCurve

variable (S : Type*) [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] (o : Orientation (𝓡∂ 2) S)
  (oM : Orientation (𝓡 1) ((𝓡∂ 2).boundary S))

/-- **Parametrisations of boundary edges.**  The restrictions of the orientation-preserving charts
at the boundary to the segment `t ↦ (0, -t)` of the boundary line are the smooth embeddings of the
unit interval in the boundary of the surface which preserve orientation.  The boundary is the
manifold with the restricted charts, and carries the boundary orientation, outward normal first. -/
theorem exists_isOrientedHalfDisc_iff (hM : oM.IsBoundary Subtype.val o) (a : unitInterval → S) :
    (∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ ∧
      ∀ t : unitInterval, a t = ψ ⟨!₂[0, -(t : ℝ)], by simp⟩) ↔
    ∃ φ : unitInterval → (𝓡∂ 2).boundary S, ContMDiff (𝓡∂ 1) (𝓡 1) ∞ φ ∧
      Topology.IsEmbedding φ ∧ (Orientation.icc 0 1).Preserves oM φ ∧ ∀ t, (φ t : S) = a t := by
  constructor
  · rintro ⟨ψ, hψ, ha⟩
    obtain ⟨φ, h1, h2, h3, h4⟩ := exists_embedding_of_isOrientedHalfDisc
      (BoundaryChart.chartsRestrict_boundaryChartedSpace 2 S) hM hψ ha
    exact ⟨φ, h1, (h1.continuous.isClosedEmbedding h2).isEmbedding, h3, h4⟩
  · rintro ⟨φ, h1, h2, h3, h4⟩
    obtain ⟨ψ, hψ, h⟩ := exists_isOrientedHalfDisc_of_embedding hM h1 h2.injective h3
    exact ⟨ψ, hψ, fun t => (h4 t).symm.trans (h t)⟩

/-- **Marked surfaces with boundary edges, in full.**  On a compact oriented surface `S` a marked
surface with the set `A` of boundary edges and the parametrisations `p` is the same as a finite
set `A` of pairwise disjoint subsets, each of which is the image of the unit interval under an
oriented embedding `p a` in the boundary of `S` with its induced orientation. -/
theorem exists_boundaryEdgeSurface_iff (hM : oM.IsBoundary Subtype.val o) (A : Set (Set S))
    (p : A → unitInterval → S) :
    (∃ M : BoundaryEdgeSurface S A, M.orientation = o ∧ M.param = p) ↔
    A.Finite ∧ A.PairwiseDisjoint id ∧ ∀ a : A, range (p a) = a ∧
      ∃ φ : unitInterval → (𝓡∂ 2).boundary S, ContMDiff (𝓡∂ 1) (𝓡 1) ∞ φ ∧
        Topology.IsEmbedding φ ∧ (Orientation.icc 0 1).Preserves oM φ ∧
        ∀ t, (φ t : S) = p a t := by
  constructor
  · rintro ⟨M, rfl, rfl⟩
    exact ⟨M.finite, M.pairwiseDisjoint, fun a => ⟨M.range_param a,
      (exists_isOrientedHalfDisc_iff S _ oM hM _).1 (M.isOrientedEmbedding_param a)⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨o, h1, p, fun a => (h3 a).1,
      fun a => (exists_isOrientedHalfDisc_iff S o oM hM _).2 (h3 a).2, h2⟩, rfl, rfl⟩

end Boundary

end Checks.BoundaryEdges
