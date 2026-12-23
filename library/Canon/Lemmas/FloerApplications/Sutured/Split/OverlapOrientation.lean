/-
The overlap of two balanced diagrams preserves orientation.
-/
import Canon.Lemmas.Sutured.Diffeomorphism.SurfaceMap
import Canon.Lemmas.Sutured.Moves.StabilisationAdmissible

/-!
# Orientation on the overlap

Let the surfaces of two balanced diagrams have the same points outside a closed set of the
interior that meets the first in a disc.  On the closure of that part the height of the second is
stationary along the first surface.  As every component of the part reaches a suture, the height
of the second increases there along the field of the first, so the two surfaces are oriented
alike.

## Main results

* `FarFloer.Sutured.inclusion_mem_range_and_mfderiv_eq_zero`: the closure of the common part.
* `FarFloer.Sutured.mfderiv_height_field_pos_of_overlap`: the field crosses in the same direction.
* `FarFloer.Sutured.det_pos_of_common_tangent`: the orientations agree there.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Sutured Sutured.BalancedDiagram

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ} {B : Set M}

/-- A frame whose last two vectors are the images of the standard ones of the plane is multiplied
by the determinant of a linear change of the plane. -/
theorem spaceDet_comp_plane (f : EuclideanSpace ℝ (Fin 3)) (κ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (L : ℂ →L[ℝ] ℂ) :
    spaceDet ![f, κ (L 1), κ (L Complex.I)] = L.det * spaceDet ![f, κ 1, κ Complex.I] := by
  have hsplit : ∀ c : ℂ, κ c = c.re • κ 1 + c.im • κ Complex.I := fun c => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have hdet : L.det = (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re := by
    show LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) = _
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]
    ring
  rw [hsplit (L 1), hsplit (L Complex.I), spaceDet_combine, hdet]

/-- A point of the closure of the common part lies on the second surface, and there the height of
the second is stationary along the first. -/
theorem inclusion_mem_range_and_mfderiv_eq_zero (hB : IsClosed B)
    (hr : range D.inclusion ∩ Bᶜ = range D'.inclusion ∩ Bᶜ) {x : D.Surface}
    (hx : x ∈ closure (D.inclusion ⁻¹' Bᶜ)) :
    D.inclusion x ∈ range D'.inclusion ∧ ∀ v : ℂ,
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D'.height (D.inclusion x)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion x v)) = 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  set O := D.inclusion ⁻¹' Bᶜ
  have hOo : IsOpen O := hB.isOpen_compl.preimage D.isEmbedding.continuous
  set F : D.Surface → ℝ := D'.height ∘ D.inclusion
  have hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F := D'.isGradientLike.2.1.comp D.contMDiff
  have hFO : ∀ y ∈ O, F y = 0 := fun y hy =>
    (D'.range_inclusion.subset (hr.subset ⟨mem_range_self y, hy⟩).1).2
  have hF0 : F x = 0 := closure_minimal (t := {y | F y = 0}) hFO
    (isClosed_eq hF.continuous continuous_const) hx
  refine ⟨D'.range_inclusion.symm.subset ⟨(D.range_inclusion.subset (mem_range_self x)).1, hF0⟩,
    fun v => ?_⟩
  -- the reading in a chart
  set φ := chartAt ℂ x
  have hφx : x ∈ φ.source := mem_chart_source ℂ x
  set g : ℂ → ℝ := F ∘ φ.symm
  have hg : ContDiffOn ℝ ∞ g φ.target :=
    contMDiffOn_iff_contDiffOn.1 (hF.comp_contMDiffOn contMDiffOn_chart_symm)
  have hcont := hg.continuousOn_fderiv_of_isOpen φ.open_target (by simp)
  set V := φ.target ∩ φ.symm ⁻¹' O
  have hVo : IsOpen V := φ.isOpen_inter_preimage_symm hOo
  have hV0 : ∀ z ∈ V, fderiv ℝ g z = 0 := fun z hz => by
    have he : g =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      eventually_of_mem (hVo.mem_nhds hz) fun w hw => hFO _ hw.2
    rw [he.fderiv_eq, fderiv_fun_const]
    rfl
  have hz : φ x ∈ φ.target := φ.map_source hφx
  have hzV : φ x ∈ closure V := by
    refine mem_closure_iff.2 fun U hU hzU => ?_
    obtain ⟨y, ⟨hys, hyU⟩, hyO⟩ := mem_closure_iff.1 hx _
      (φ.isOpen_inter_preimage hU) ⟨hφx, hzU⟩
    exact ⟨φ y, hyU, φ.map_source hys, by rwa [mem_preimage, φ.left_inv hys]⟩
  have hg0 : fderiv ℝ g (φ x) = 0 := by
    by_contra hne
    obtain ⟨z, ⟨hzt, hz0⟩, hzV'⟩ := mem_closure_iff.1 hzV _
      (hcont.isOpen_inter_preimage φ.open_target isClosed_singleton.isOpen_compl)
      ⟨hz, show fderiv ℝ g (φ x) ∈ ({0}ᶜ : Set (ℂ →L[ℝ] ℝ)) from hne⟩
    exact hz0 (hV0 z hzV')
  have he : F =ᶠ[𝓝 x] g ∘ φ :=
    eventually_of_mem (φ.open_source.mem_nhds hφx) fun y hy => (congrArg F (φ.left_inv hy)).symm
  have h := mfderiv_comp_apply x ((D'.isGradientLike.2.1 _).mdifferentiableAt (by simp))
    ((D.contMDiff x).mdifferentiableAt (by simp)) v
  rw [he.mfderiv_eq, mfderiv_comp x
    ((hg.contDiffAt (φ.open_target.mem_nhds hz)).differentiableAt (by simp)).mdifferentiableAt
    (mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hφx), mfderiv_eq_fderiv, hg0] at h
  exact h.symm

/-- **The field crosses in the same direction.**  At the points of the common part the height of
the second diagram increases along the field of the first. -/
theorem mfderiv_height_field_pos_of_overlap (hB : IsClosed B) (hBi : B ⊆ (𝓡∂ 3).interior M)
    (hdisc : Nonempty (↥(range D.inclusion ∩ B) ≃ₜ Metric.closedBall (0 : ℂ) 1))
    (hr : range D.inclusion ∩ Bᶜ = range D'.inclusion ∩ Bᶜ) {x : D.Surface}
    (hx : D.inclusion x ∉ B) :
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D'.height (D.inclusion x)
      (D.field (D.inclusion x))) := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨-, -, hPp, hPsep⟩ := D.exists_disc_of_replacement hdisc
  set P := D.inclusion ⁻¹' B
  set g : M → ℝ := fun q => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D'.height q (D.field q)
  have hg : Continuous g :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp
      ((D'.isGradientLike.2.1.continuous_tangentMap (by simp)).comp
        D.isGradientLike.1.continuous))
  set W := connectedComponent x
  have hC : IsPreconnected (W \ P) := by
    by_cases hmeet : (P ∩ W).Nonempty
    · obtain ⟨y, hyP, hyW⟩ := hmeet
      refine hPsep W isOpen_connectedComponent isPreconnected_connectedComponent ?_
      exact (hPp.subset_connectedComponent hyP).trans (connectedComponent_eq hyW).ge
    · rw [show W \ P = W from Disjoint.sdiff_eq_left
        (disjoint_left.2 fun y hyW hyP => hmeet ⟨y, hyP, hyW⟩)]
      exact isPreconnected_connectedComponent
  obtain ⟨p, hp₁, hp₂⟩ : (W ∩ (⋃ i, range (D.lower i))ᶜ).Nonempty :=
    (FloerAnalysis.dense_compl_iUnion_range D.isCurveFamily_lower).inter_open_nonempty _
      isOpen_connectedComponent ⟨x, mem_connectedComponent⟩
  obtain ⟨q, hqcl, hqb⟩ := D.lower_reaches p hp₂
  set K := closure (D.inclusion '' (W \ P))
  have hqK : q ∈ K := by
    refine mem_closure_iff.2 fun U hU hqU => ?_
    obtain ⟨_, ⟨hrU, hrB⟩, y, hy, rfl⟩ := mem_closure_iff.1 hqcl _
      (hU.inter hB.isOpen_compl) ⟨hqU, fun hqB =>
        ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1 (hBi hqB) hqb⟩
    exact ⟨D.inclusion y, hrU, y, ⟨(connectedComponent_eq hp₁).ge
      (isPreconnected_connectedComponentIn.subset_connectedComponent
        (mem_connectedComponentIn hp₂) hy), hrB⟩, rfl⟩
  have hK0 : ∀ r ∈ K, D.height r = 0 ∧ D'.height r = 0 := fun r hr' =>
    closure_minimal (t := {r | D.height r = 0 ∧ D'.height r = 0})
      (by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨(D.range_inclusion.subset (mem_range_self y)).2,
          (D'.range_inclusion.subset (hr.subset ⟨mem_range_self y, hy.2⟩).1).2⟩)
      ((isClosed_eq D.isGradientLike.2.1.continuous continuous_const).inter
        (isClosed_eq D'.isGradientLike.2.1.continuous continuous_const)) hr'
  have hrefl : ∀ A : Set M, (Diffeomorph.refl (𝓡∂ 3) M ∞ : M → M) '' A = A := fun A => image_id A
  have hbd : ∀ r ∈ K, r ∈ (𝓡∂ 3).boundary M → 0 < g r := fun r hrK hrb =>
    mfderiv_height_map_field_pos_of_mem_boundary (D := D) (D' := D')
      (Diffeomorph.refl (𝓡∂ 3) M ∞) (hrefl _) (fun i => hrefl _) hrb (hK0 r hrK).1
  have hne : ∀ r ∈ K, g r ≠ 0 := fun r hrK h0 => by
    by_cases hint : r ∈ (𝓡∂ 3).interior M
    · obtain ⟨y, rfl⟩ := D.range_inclusion.superset ⟨hint, (hK0 r hrK).1⟩
      have hy : y ∈ closure (D.inclusion ⁻¹' Bᶜ) := closure_mono (fun z hz => hz.2)
        ((D.isEmbedding.isInducing.closure_eq_preimage_closure_image (W \ P)).symm.subset hrK)
      obtain ⟨⟨y', hy'⟩, htan⟩ := inclusion_mem_range_and_mfderiv_eq_zero hB hr hy
      set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D'.height (D.inclusion y)
      obtain ⟨b, hb, -⟩ := D.positive y
      have hall : ∀ k, L (show EuclideanSpace ℝ (Fin 3) from b k) = 0 := fun k => by
        rw [hb k]
        obtain ⟨k', rfl⟩ : ∃ k', k = Fin.cast finrank_euclideanSpace_fin.symm k' :=
          ⟨Fin.cast finrank_euclideanSpace_fin k, by simp⟩
        fin_cases k'
        · exact h0
        · exact htan 1
        · exact htan Complex.I
      have hL0 : L = 0 := ContinuousLinearMap.coe_injective (b.ext hall)
      have hpos := D'.mfderiv_height_field_pos y'
      rw [hy'] at hpos
      exact hpos.ne' (DFunLike.congr_fun hL0 _)
    · rw [← mem_compl_iff, ModelWithCorners.compl_interior] at hint
      exact (hbd r hrK hint).ne' h0
  have hxK : D.inclusion x ∈ K := subset_closure ⟨x, ⟨mem_connectedComponent, hx⟩, rfl⟩
  by_contra hcon
  obtain ⟨r, hrK, hr0⟩ := (hC.image _
    D.isEmbedding.continuous.continuousOn).closure.intermediate_value
    hxK hqK hg.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hcon, (hbd q hqK hqb).le⟩)
  exact hne r hrK hr0

/-- **Orientations agree.**  Where the surfaces have the same tangent plane and the field of the
first crosses upwards for the second, the linear change between their parametrisations is
positive. -/
theorem det_pos_of_common_tangent {x : D.Surface} {x' : D'.Surface}
    (hx : D'.inclusion x' = D.inclusion x) {L : ℂ →L[ℝ] ℂ}
    (hL : ∀ v : ℂ, (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion x v) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D'.inclusion x' (L v))
    (hpos : 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D'.height (D.inclusion x)
      (D.field (D.inclusion x)))) :
    0 < L.det := by
  set ι : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion x
  set κ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D'.inclusion x'
  set f : EuclideanSpace ℝ (Fin 3) := D.field (D.inclusion x)
  set f' : EuclideanSpace ℝ (Fin 3) := D'.field (D'.inclusion x')
  set l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D'.height (D'.inclusion x')
  have hlf' : 0 < l f' := D'.mfderiv_height_field_pos x'
  have hlκ : ∀ v, l (κ v) = 0 := D'.mfderiv_height_mfderiv_inclusion x'
  have hlf : 0 < l f := by
    show (0 : ℝ) < (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D'.height (D'.inclusion x')) f
    rw [hx]
    exact hpos
  have h1 := (isPositiveFrame_iff_det _ _).1 (D.positive x)
  have key : ∀ p, D'.inclusion x' = p → IsPositiveFrame o p ![f', κ 1, κ Complex.I] := by
    rintro _ rfl
    exact D'.positive x'
  have h2 := (isPositiveFrame_iff_det _ _).1 (key _ hx)
  replace h1 : 0 < o.sign spaceBasis.orientation (D.inclusion x) *
      spaceDet ![f, ι 1, ι Complex.I] := h1
  replace h2 : 0 < o.sign spaceBasis.orientation (D.inclusion x) *
      spaceDet ![f', κ 1, κ Complex.I] := h2
  -- the field of the first in the frame of the second
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  obtain ⟨hli, hsp⟩ := b.is_basis_iff_det.2
    (isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h2.ne') : IsUnit (b.det ![f', κ 1, κ Complex.I]))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (hsp.ge (Submodule.mem_top (x := f)))
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hc
  have hc0 : 0 < c 0 := by
    have h := congrArg l hc
    simp only [map_add, map_smul, hlκ, smul_eq_mul, mul_zero, add_zero] at h
    exact pos_of_mul_pos_left (h ▸ hlf) hlf'.le
  have hframe : spaceDet ![f, ι 1, ι Complex.I] =
      L.det * (c 0 * spaceDet ![f', κ 1, κ Complex.I]) := by
    rw [show ι 1 = κ (L 1) from hL 1, show ι Complex.I = κ (L Complex.I) from hL Complex.I,
      spaceDet_comp_plane, ← hc]
    congr 1
    simp [spaceDet, Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply]
    ring
  rw [hframe, show ∀ s t u : ℝ, s * (t * (c 0 * u)) = t * (c 0 * (s * u)) from fun _ _ _ => by
    ring] at h1
  exact pos_of_mul_pos_left h1 (mul_pos hc0 h2).le

end FarFloer.Sutured

end
