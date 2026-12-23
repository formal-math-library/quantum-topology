import Canon.LatticeConjectures.WalkerWang.CraneYetter.Proofs.Triangulation.Step
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Existence of complexes of class `C¹`

In a manifold of class `C¹` without boundary each compact set lies in the interior of the image of a
complex of class `C¹`.

This generalises `Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Existence`,
which is smooth and over three-space, to one derivative and any model with corners: the arguments
are the same.

## Main results

* `LatticeConjectures.exists_isC1ComplexIn_covering`
-/

open Set Geometry Metric
open scoped Manifold ContDiff Topology

namespace LatticeConjectures

open Canon

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E' H)
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]

omit [T2Space M] in
/-- At each interior point there is a `C¹` chart centred at it whose target contains the cube of
radius 3. -/
theorem exists_interiorCubicalChart (p : M) (hp : I.IsInteriorPoint p) :
    ∃ φ : OpenPartialHomeomorph M (Fin (Module.finrank ℝ E') → ℝ),
      ContMDiffOn I 𝓘(ℝ, Fin (Module.finrank ℝ E') → ℝ) 1 φ φ.source ∧
        ContMDiffOn 𝓘(ℝ, Fin (Module.finrank ℝ E') → ℝ) I 1 φ.symm φ.target ∧
        closedBall 0 3 ⊆ φ.target ∧ p ∈ φ.source ∧ φ p = 0 := by
  let e : E' ≃L[ℝ] (Fin (Module.finrank ℝ E') → ℝ) := (Module.finBasis ℝ E').equivFunL
  set ψ := extChartAt I p
  let c : OpenPartialHomeomorph M E' :=
    { toPartialEquiv :=
        { toFun := ψ
          invFun := ψ.symm
          source := ψ.source ∩ ψ ⁻¹' interior ψ.target
          target := interior ψ.target
          map_source' := fun q hq ↦ hq.2
          map_target' := fun y hy ↦ ⟨ψ.map_target (interior_subset hy), by
            rwa [mem_preimage, ψ.right_inv (interior_subset hy)]⟩
          left_inv' := fun q hq ↦ ψ.left_inv hq.1
          right_inv' := fun y hy ↦ ψ.right_inv (interior_subset hy) }
      open_source := (continuousOn_extChartAt p).isOpen_inter_preimage
        (isOpen_extChartAt_source p) isOpen_interior
      open_target := isOpen_interior
      continuousOn_toFun := (continuousOn_extChartAt p).mono inter_subset_left
      continuousOn_invFun := (continuousOn_extChartAt_symm p).mono interior_subset }
  have hc : p ∈ c.source := ⟨mem_extChartAt_source p, mem_interior_iff_mem_nhds.2
    (mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hp))⟩
  set c' := c.transHomeomorph e.toHomeomorph
  have hc' : p ∈ c'.source := hc
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
    (c'.open_target.mem_nhds (c'.map_source hc'))
  let T : (Fin (Module.finrank ℝ E') → ℝ) ≃ₜ (Fin (Module.finrank ℝ E') → ℝ) :=
    (Homeomorph.addRight (-c' p)).trans
      (Homeomorph.smulOfNeZero (3 / r) (div_ne_zero three_ne_zero hr.ne'))
  refine ⟨c'.transHomeomorph T, ?_, ?_, fun q hq ↦ ?_, hc', by simp [T]⟩
  · have hT : ContDiff ℝ 1 fun v ↦ T (e v) :=
      show ContDiff ℝ 1 fun v ↦ (3 / r) • (e v + -c' p) from
        (e.contDiff.add contDiff_const).const_smul _
    exact hT.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt (n := 1)).mono fun q hq ↦ by
        have hq' : q ∈ ψ.source := hq.1
        simpa [ψ] using hq')
  · have hT : ContDiff ℝ 1 fun v ↦ e.symm (T.symm v) :=
      show ContDiff ℝ 1 fun v ↦ e.symm ((3 / r)⁻¹ • v + - -c' p) from
        e.symm.contDiff.comp ((contDiff_id.const_smul _).add contDiff_const)
    exact (contMDiffOn_extChartAt_symm p).comp hT.contMDiff.contMDiffOn
      fun q hq ↦ interior_subset (s := ψ.target) hq
  · refine hsub ?_
    have hq' : ‖q‖ ≤ 3 := mem_closedBall_zero_iff.1 hq
    change (3 / r)⁻¹ • q + - -c' p ∈ closedBall (c' p) r
    rw [mem_closedBall, dist_eq_norm, neg_neg, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (by positivity), inv_div, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left hq' hr.le

/-- A compact set of a manifold of class `C¹` without boundary lies in the interior of the image
of a complex of class `C¹`. -/
theorem exists_isC1ComplexIn_covering [BoundarylessManifold I M] [Nonempty M] {C : Set M}
    (hC : IsCompact C) :
    ∃ (m : ℕ) (K : SimplicialComplex ℝ (Fin m → ℝ)) (h : (Fin m → ℝ) → M),
      IsC1ComplexIn I K h ∧ C ⊆ interior (h '' K.space) := by
  classical
  choose φ hφ hφ' hball hmem hzero using
    fun p : M ↦ exists_interiorCubicalChart I p BoundarylessManifold.isInteriorPoint
  have hopen : ∀ p, (φ p).symm '' ball 0 (1 / 2) ∈ 𝓝 p := fun p ↦ by
    have hsub : ball 0 (1 / 2) ⊆ (φ p).target :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans (hball p)
    exact ((φ p).symm.isOpen_image_of_subset_source isOpen_ball hsub).mem_nhds
      ⟨0, mem_ball_self (by norm_num), by rw [← hzero p, (φ p).left_inv (hmem p)]⟩
  obtain ⟨t, -, ht⟩ := hC.elim_nhds_subcover _ fun p _ ↦ hopen p
  suffices H : ∀ s : Finset M, ∃ (m : ℕ) (K : SimplicialComplex ℝ (Fin m → ℝ))
      (h : (Fin m → ℝ) → M), IsC1ComplexIn I K h ∧
        (⋃ p ∈ s, (φ p).symm '' closedBall 0 (1 / 2)) ⊆ interior (h '' K.space) by
    obtain ⟨m, K, h, hh, hcov⟩ := H t
    exact ⟨m, K, h, hh, (ht.trans (iUnion₂_mono fun p _ ↦
      image_mono ball_subset_closedBall)).trans hcov⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨0, ⊥, fun _ ↦ Classical.arbitrary M, ⟨by simp [SimplicialComplex.faces_bot],
      by simp [SimplicialComplex.space_bot],
      fun s hs ↦ by simp [SimplicialComplex.faces_bot] at hs⟩,
      by simp⟩
  | insert p s _ ih =>
    obtain ⟨m, K, h, hh, hcov⟩ := ih
    have hc : IsCompact (⋃ q ∈ s, (φ q).symm '' closedBall 0 (1 / 2)) :=
      s.isCompact_biUnion fun q _ ↦ (isCompact_closedBall _ _).image_of_continuousOn
        ((φ q).continuousOn_symm.mono ((closedBall_subset_closedBall (by norm_num)).trans
          (hball q)))
    obtain ⟨m', K', h', hh', hcov'⟩ :=
      hh.exists_extend hc hcov (hφ p) (hφ' p) (hball p)
    refine ⟨m', K', h', hh', ?_⟩
    rw [Finset.set_biUnion_insert, union_comm]
    exact hcov'

end LatticeConjectures
