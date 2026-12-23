/-
The order of the ends along the boundary of a marked surface in the two parts of the library.
-/
import Canon.Bridge.Proofs.Export.Skein.VerticalLift
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Skein.BoundaryDirection
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Precedes
import Canon.Skein.MullerBasis

/-!
# Positive order of the ends in the two parts of the library

On a marked surface of the other part of the library, a boundary point which comes before another in the
sense of oriented half-discs comes before it along a positive boundary path.  So the vertical
lift of a positively ordered tangle is positively ordered.

## Main results

* `Export.boundaryPrecedes_of_isOrientedHalfDisc`: the comparison of the two orders.
* `Export.isPositivelyOrdered_of_isDiagramLift`: positive order passes to vertical lifts.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Export

variable {S : Canon.MarkedSurface}

/-- The model plane of a surface. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- An alternating form of two variables on the plane is a multiple of the determinant. -/
theorem alternatingMap_fin_two_apply (g : E2 [⋀^Fin 2]→ₗ[ℝ] ℝ) (p q : E2) :
    g ![p, q] =
      g ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] * (p 0 * q 1 - p 1 * q 0) := by
  set b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb : (b : Fin 2 → E2) = ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] := by
    funext i
    fin_cases i <;> simp [b]
  conv_lhs => rw [g.eq_smul_basis_det b]
  rw [AlternatingMap.smul_apply, smul_eq_mul, Module.Basis.det_apply, Matrix.det_fin_two, ← hb]
  congr 1
  simp [Module.Basis.toMatrix_apply, b]
  ring

/-- The velocity of the boundary curve of an oriented half-disc, run towards decreasing
coordinate, points along the induced orientation of the boundary. -/
theorem isPositiveBoundaryVector_of_isOrientedHalfDisc {ψ : EuclideanHalfSpace 2 → S.carrier}
    (hψ : Skein.IsOrientedHalfDisc (Manifold.Orientation.ofOther S.orientation) ψ) {u c : ℝ}
    (hc : c < 0) {D : E2 →L[ℝ] E2}
    (hD : mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ (Skein.HalfPlaneBoundary.bpt u) = D)
    (hD1 : D (EuclideanSpace.single 1 1) 0 = 0) (hD0 : 0 ≤ D (EuclideanSpace.single 0 1) 0) :
    Canon.MarkedSurface.IsPositiveBoundaryVector (ψ (Skein.HalfPlaneBoundary.bpt u))
      (c • D (EuclideanSpace.single 1 1)) := by
  obtain ⟨A, hA, hAo⟩ := hψ.2.1 (Skein.HalfPlaneBoundary.bpt u)
  let B : E2 ≃ₗ[ℝ] E2 := A
  have hBD : ∀ v : E2, B v = D v := fun v =>
    (hA v).trans (congrArg (fun L : E2 →L[ℝ] E2 => L v) hD)
  let σ : _root_.Orientation ℝ E2 (Fin (Module.finrank ℝ E2)) :=
    Skein.halfPlaneOrientation.toFun (Skein.HalfPlaneBoundary.bpt u)
  let o' : _root_.Orientation ℝ E2 (Fin (Module.finrank ℝ E2)) :=
    S.orientation.orient (ψ (Skein.HalfPlaneBoundary.bpt u))
  have hBo : _root_.Orientation.reindex ℝ E2 (finCongr B.finrank_eq)
      (_root_.Orientation.map (Fin (Module.finrank ℝ E2)) B σ) = o' := hAo
  simp only [finCongr_refl, _root_.Orientation.reindex_refl] at hBo
  obtain ⟨h, hfr⟩ := (Canon.preservesOrientation_self_iff_exists_linearEquiv B.toLinearMap σ o').2
    ⟨B, fun _ => rfl, hBo⟩
  let w : Fin (Module.finrank ℝ E2) → E2 := fun i =>
    ![c • EuclideanSpace.single 1 1, EuclideanSpace.single 0 1]
      (Fin.cast finrank_euclideanSpace_fin i)
  have hw : Canon.IsPositiveFrame σ w := by
    show Canon.IsPositiveFrame (_root_.Orientation.reindex ℝ E2 (finCongr _)
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation) w
    rw [← Module.Basis.orientation_reindex, Canon.Basis.isPositiveFrame_orientation,
      Module.Basis.det_reindex]
    rw [show w ∘ finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm =
      ![c • EuclideanSpace.single 1 1, EuclideanSpace.single 0 1] from rfl]
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply, hc]
  obtain ⟨f, hf, hfo, hfv⟩ := (hfr w).1 hw
  refine ⟨(hψ.2.2.2 _).2 (Skein.HalfPlaneBoundary.bpt_val_zero u), ?_, f, hf, hfo, ?_⟩
  · show (c • D (EuclideanSpace.single 1 1)) 0 = 0
    simp [hD1]
  · set g := f.domDomCongr (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
    have e : Canon.frameMap B.toLinearMap h w = fun i =>
        ![B (c • EuclideanSpace.single 1 1), B (EuclideanSpace.single 0 1)]
          (Fin.cast finrank_euclideanSpace_fin i) := by
      funext i
      show B (w (Fin.cast h i)) = _
      rw [show Fin.cast h i = i from rfl]
      show B (![_, _] (Fin.cast _ i)) = _
      generalize Fin.cast finrank_euclideanSpace_fin i = j
      fin_cases j <;> rfl
    rw [e] at hfv
    replace hfv : 0 < g ![B (c • EuclideanSpace.single 1 1), B (EuclideanSpace.single 0 1)] := hfv
    show 0 < g ![c • D (EuclideanSpace.single 1 1), EuclideanSpace.single 0 1]
    rw [map_smul, hBD, hBD, alternatingMap_fin_two_apply] at hfv
    rw [alternatingMap_fin_two_apply]
    simp [hD1] at hfv ⊢
    nlinarith [hfv, hD0]

/-- A point of a marked surface that comes before another along an oriented half-disc avoiding
the marked points comes before it along a positive boundary path. -/
theorem boundaryPrecedes_of_isOrientedHalfDisc {ψ : EuclideanHalfSpace 2 → S.carrier}
    (hψ : Skein.IsOrientedHalfDisc (Manifold.Orientation.ofOther S.orientation) ψ)
    (hm : ∀ u, ψ (Skein.HalfPlaneBoundary.bpt u) ∉ S.marked) {a b : ℝ} (hab : b < a) :
    S.BoundaryPrecedes (ψ (Skein.HalfPlaneBoundary.bpt a)) (ψ (Skein.HalfPlaneBoundary.bpt b)) := by
  let c : ℝ → ℝ := fun u => a + (b - a) * (2 * u - 1 / 2)
  have hbpt : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ Skein.HalfPlaneBoundary.bpt := by
    refine ((ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2)).comp_contMDiff
      (f := fun v : ℝ => v • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (contDiff_id.smul contDiff_const).contMDiff fun v => ?_).congr fun v => ?_
    · rw [← Skein.HalfPlaneBoundary.model_bpt]
      exact mem_range_self _
    · rw [Function.comp_apply, ← Skein.HalfPlaneBoundary.model_bpt, (𝓡∂ 2).left_inv]
  have hcs : ContDiff ℝ ∞ c := by fun_prop
  refine ⟨fun u => ψ (Skein.HalfPlaneBoundary.bpt (c u)), 1 / 4, 3 / 4,
    (hψ.1.comp (hbpt.comp hcs.contMDiff)).contMDiffOn, by norm_num, by norm_num, by norm_num,
    by simp only [c]; norm_num, by simp only [c]; norm_num,
    fun u _ => ⟨hm _, ?_⟩⟩
  obtain ⟨D, hD, hderiv, hD1, hD0⟩ :=
    Skein.BoundaryDirection.exists_mfderiv_boundary hψ (c u)
  have hγ : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun u => ψ (Skein.HalfPlaneBoundary.bpt (c u))) u :=
    ((hψ.1.comp (hbpt.comp hcs.contMDiff)).mdifferentiable (by simp)) u
  have h := hγ.hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, Function.comp_id, modelWithCornersSelf_coe, range_id, id_eq] at h
  have hc : HasDerivAt c ((b - a) * 2) u := by
    have h' := ((((hasDerivAt_id u).const_mul (2 : ℝ)).sub_const (1 / 2 : ℝ)).const_mul
      (b - a)).const_add a
    simp only [id_eq, mul_one] at h'
    exact h'
  obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] E2,
      mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun u => ψ (Skein.HalfPlaneBoundary.bpt (c u))) u = L := ⟨_, rfl⟩
  rw [hL] at h
  have h2 : HasFDerivAt (fun v => extChartAt (𝓡∂ 2) (ψ (Skein.HalfPlaneBoundary.bpt (c u)))
      (ψ (Skein.HalfPlaneBoundary.bpt (c v)))) L u :=
    hasFDerivWithinAt_univ.1 h
  have hv : (mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun u => ψ (Skein.HalfPlaneBoundary.bpt (c u))) u (1 : ℝ) :
      E2) = ((b - a) * 2) • D (EuclideanSpace.single 1 1) :=
    (congrArg (fun L : ℝ →L[ℝ] E2 => L 1) hL).trans
      (h2.hasDerivAt.unique (hderiv.scomp u hc))
  rw [hv]
  exact isPositiveBoundaryVector_of_isOrientedHalfDisc hψ (by linarith) hD hD1 hD0

/-- Positive order of the ends passes to vertical lifts, when every boundary circle carries a
marked point. -/
theorem isPositivelyOrdered_of_isDiagramLift
    (hM : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    (o : Manifold.Orientation (𝓡∂ 2) S.punctured)
    (ho : o.Preserves (Manifold.Orientation.ofOther S.orientation) Subtype.val)
    {α : Canon.Skein.StatedTangle S.punctured} (hα : α.IsPositivelyOrdered)
    {T : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured} (hT : IsDiagramLift α T) :
    Skein.StatedTangle.IsPositivelyOrdered o T := by
  obtain ⟨ρ, hρ, h, rfl⟩ := hT
  -- the points over the boundary are on ends
  have hend : ∀ p ∈ (Skein.StatedTangle.ofParam h fun j b => α.state (j, b)).1.1,
      p.1 ∈ (𝓡∂ 2).boundary S.punctured → ∃ e : α.End, ∃ s ∈ Icc (-1 : ℝ) 1,
        p.1 = (α.endPoint e).proj.1 ∧ p.2 = (α.endPoint e).height + ρ * s := by
    rintro p (⟨i, s, t, -, rfl⟩ | hp) hb
    · exact absurd hb
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (α.isTangleBand.loop_interior i s))
    · obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨e, he⟩ := α.toTangle.mem_endTimes_of_boundary j hu.1 hb
      refine ⟨(j, e), u.2, hu.2, ?_, ?_⟩
      · simp only [Skein.verticalBand, arcShadow, ← he]
        rfl
      · simp only [Skein.verticalBand, ← he]
        rfl
  have harcs : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured)
      (fun i : Fin 0 => i.elim0)
      (fun j => Skein.verticalBand (arcShadow α.toTangle j)
        (fun t => (α.arc j t).height) ρ) := by
    have h0 := h.reindex (e := (Fin.elim0 : Fin 0 → Fin α.numLoops)) (fun i => i.elim0)
      (e' := id) Function.injective_id
    rwa [show (fun l : Fin 0 => Skein.verticalBand (loopShadow α.toTangle l.elim0)
        (fun t => (α.loop l.elim0 t).height) ρ) = fun i : Fin 0 => i.elim0 from
      funext fun i => i.elim0] at h0
  intro p hp q hq hpq
  obtain ⟨ψ, hψ, x, -, y, -, hx, hy, hlt, hxp, hyq⟩ := hpq
  obtain ⟨e, s, hs, hep, hsp⟩ := hend p hp (hxp ▸ (hψ.2.2.2 x).2 hx)
  obtain ⟨e', s', hs', heq, hsq⟩ := hend q hq (hyq ▸ (hψ.2.2.2 y).2 hy)
  have hψ' : Skein.IsOrientedHalfDisc (Manifold.Orientation.ofOther S.orientation)
      (fun z => (ψ z : S.carrier)) :=
    ⟨contMDiff_subtype_val.comp hψ.1, Manifold.Orientation.Preserves.comp ho hψ.2.1
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
      (hψ.1.mdifferentiable (n := ∞) (by simp)),
      Subtype.val_injective.comp_injOn hψ.2.2.1, fun z =>
        (((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val (x := ψ z)).symm).trans (hψ.2.2.2 z)⟩
  have hlt' := boundaryPrecedes_of_isOrientedHalfDisc hψ' (fun u => (ψ _).2) hlt
  rw [← Skein.HalfPlaneBoundary.eq_bpt hx, ← Skein.HalfPlaneBoundary.eq_bpt hy, hxp, hyq, hep,
    heq] at hlt'
  have hne : e ≠ e' := fun he => Canon.MarkedSurface.not_boundaryPrecedes_self
    (hM _ ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (α.isTangleBand.end_boundary _ _)))
    (he ▸ hlt')
  have hcc : connectedComponentIn ((𝓡∂ 2).boundary S.punctured) (α.endPoint e).proj.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S.punctured) (α.endPoint e').proj.1 := by
    rw [← hep, ← heq, ← hxp, ← hyq, Skein.HalfPlaneBoundary.eq_bpt hx,
      Skein.HalfPlaneBoundary.eq_bpt hy]
    exact connectedComponentIn_eq ((isPreconnected_range (hψ.1.continuous.comp
      Skein.HalfPlaneBoundary.continuous_bpt)).subset_connectedComponentIn ⟨_, rfl⟩
      (by rintro _ ⟨u, rfl⟩; exact (hψ.2.2.2 _).2 (Skein.HalfPlaneBoundary.bpt_val_zero u))
      ⟨_, rfl⟩)
  have hgap : 2 * ρ < |(α.endPoint e).height - (α.endPoint e').height| :=
    harcs.two_mul_lt_abs_sub_of_verticalBand hρ hne hcc
  have hh : (α.endPoint e).height < (α.endPoint e').height := hα e e' hlt'
  rw [abs_of_neg (by linarith)] at hgap
  rw [hsp, hsq]
  nlinarith [hs.1, hs.2, hs'.1, hs'.2]

end Export

end
