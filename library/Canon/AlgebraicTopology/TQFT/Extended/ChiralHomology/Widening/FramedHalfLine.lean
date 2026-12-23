import Canon.AlgebraicTopology.TQFT.Extended.ChiralHomology
import Mathlib.Geometry.Manifold.Instances.Real

open scoped Manifold ContDiff
open Bundle Topology

namespace FramedHalfLineWidening

/-- The line `ℝ¹`, the model vector space. -/
abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

/-- The closed half-line `{x ∈ ℝ¹ | 0 ≤ x₀}`, the model space and the manifold. -/
abbrev HL : Type := EuclideanHalfSpace 1

/-- The complementary (zero-dimensional) Euclidean space `ℝ^(1 - dim ℝ¹)`. -/
abbrev Rk : Type := EuclideanSpace ℝ (Fin (1 - Module.finrank ℝ E1))

/-- The fibrewise linear equivalence `T_m HL × ℝ⁰ ≃ ℝ¹`, the first projection. -/
noncomputable def fiberEquiv (m : HL) :
    (TangentSpace (𝓡∂ 1) m × Rk) ≃ₗ[ℝ] Bundle.Trivial Unit E1 () where
  toFun p := p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := (v, 0)
  left_inv _ := Prod.ext rfl (by
    have h : Module.finrank ℝ E1 = 1 := finrank_euclideanSpace_fin
    have hs : Subsingleton Rk := by
      unfold Rk
      rw [h]
      show Subsingleton (EuclideanSpace ℝ (Fin 0))
      infer_instance
    exact hs.elim _ _)
  right_inv _ := rfl

/-- Fact (1): the standard framing of the closed half-line, a point of
`Manifold.Framing 1 (𝓡∂ 1) HL`. -/
noncomputable def framing : Manifold.Framing 1 (𝓡∂ 1) HL where
  toFun := ContinuousMap.const _ ()
  fiberEquiv m := fiberEquiv m
  continuous_toFun_total := by
    have hsnd : Continuous (fun v : TangentBundle (𝓡∂ 1) HL => (v.2 : E1)) :=
      continuous_snd.comp (tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).continuous
    refine (inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.2 ?_
    refine Continuous.prodMk ?_ ?_
    · exact (FiberBundle.continuous_proj E1 (TangentSpace (𝓡∂ 1))).comp
        (continuous_fst.comp (FiberBundle.Prod.isInducing_diag _ _ _ _).continuous)
    · refine (Bundle.Trivial.isInducing_toProd Unit E1).continuous_iff.2 ?_
      refine Continuous.prodMk continuous_const ?_
      exact hsnd.comp
        (continuous_fst.comp (FiberBundle.Prod.isInducing_diag _ _ _ _).continuous)
  continuous_invFun_total := by
    refine (FiberBundle.Prod.isInducing_diag _ _ _ _).continuous_iff.2 ?_
    refine Continuous.prodMk ?_ ?_
    · refine (tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).isInducing.continuous_iff.2 ?_
      refine Continuous.prodMk ?_ ?_
      · exact Pullback.continuous_proj _ _ _
      · exact (continuous_snd.comp (Bundle.Trivial.isInducing_toProd Unit E1).continuous).comp
          (Pullback.continuous_lift _ _ _)
    · refine (Bundle.Trivial.isInducing_toProd HL Rk).continuous_iff.2 ?_
      refine Continuous.prodMk ?_ continuous_const
      exact Pullback.continuous_proj _ _ _

/-- The shift `D¹ → HL`, `x ↦ x + 2 e₀`, onto the open interval `(1, 3)` of the half-line. -/
noncomputable def shift (x : Manifold.unitDiskOpens 1) : HL :=
  ⟨(x : E1) + EuclideanSpace.single 0 2, by
    have hx1 : ‖(x : E1)‖ < 1 := mem_ball_zero_iff.1 x.2
    have hx := (PiLp.norm_apply_le (x : E1) 0).trans_lt hx1
    rw [Real.norm_eq_abs, abs_lt] at hx
    show (0 : ℝ) ≤ ((x : E1) + EuclideanSpace.single 0 2 : E1) 0
    simp only [PiLp.add_apply, PiLp.single_eq_same]
    linarith [hx.1]⟩

/-- Fact (1), not degenerate: the shift `D¹ → (1, 3) ⊂ HL` as a framed embedding of one disk.
Its derivative is the identity, so the framing pulls back to the canonical one and the homotopy
of framings is constant. -/
noncomputable def shiftEmbedding : Manifold.FramedDiskEmbedding framing 1 :=
  have hcont : Continuous shift :=
    (continuous_subtype_val.add continuous_const).subtype_mk _
  have hcomp : IsOpenEmbedding
      (fun x : Manifold.unitDiskOpens 1 => (x : E1) + EuclideanSpace.single 0 2) :=
    (Homeomorph.addRight (EuclideanSpace.single 0 (2 : ℝ) : E1)).isOpenEmbedding.comp
      (Manifold.unitDiskOpens 1).isOpenEmbedding'
  have hemb : IsOpenEmbedding shift := by
    have hr : Set.range shift = Subtype.val ⁻¹' Set.range
        (fun x : Manifold.unitDiskOpens 1 => (x : E1) + EuclideanSpace.single 0 2) := by
      ext h
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, rfl⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, Subtype.ext hx⟩
    refine ⟨⟨IsInducing.of_comp hcont continuous_subtype_val hcomp.isInducing, ?_⟩, ?_⟩
    · intro a b h
      exact hcomp.injective (congrArg Subtype.val h)
    · rw [hr]
      exact hcomp.isOpen_range.preimage continuous_subtype_val
  have hsmooth : ContMDiff 𝓘(ℝ, E1) (𝓡∂ 1) ∞ shift := by
    rw [contMDiff_iff_target]
    refine ⟨hcont, fun y => ?_⟩
    have he : (extChartAt (𝓡∂ 1) y ∘ shift) =
        fun x : Manifold.unitDiskOpens 1 => (x : E1) + EuclideanSpace.single 0 2 := by
      funext x
      rfl
    rw [he]
    exact ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_subtype_val).contMDiffOn
  have hderiv : ∀ q : Manifold.unitDiskOpens 1,
      mfderiv 𝓘(ℝ, E1) (𝓡∂ 1) shift q = ContinuousLinearMap.id ℝ E1 := by
    intro q
    have hw : writtenInExtChartAt 𝓘(ℝ, E1) (𝓡∂ 1) q shift =ᶠ[𝓝 (q : E1)]
        fun y => y + EuclideanSpace.single 0 2 := by
      filter_upwards [(Manifold.unitDiskOpens 1).isOpen.mem_nhds q.2] with y hy
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
        TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def,
        chartAt_self_eq, mfld_simps]
      show (((Manifold.unitDiskOpens 1).openPartialHomeomorphSubtypeCoe ⟨q⟩).symm y : E1) +
        EuclideanSpace.single 0 2 = y + EuclideanSpace.single 0 2
      exact congrArg (· + EuclideanSpace.single 0 2)
        (((Manifold.unitDiskOpens 1).openPartialHomeomorphSubtypeCoe ⟨q⟩).right_inv
          (by simpa using hy))
    have hx : extChartAt 𝓘(ℝ, E1) q q = (q : E1) := by
      simp only [extChartAt, OpenPartialHomeomorph.extend, TopologicalSpace.Opens.chartAt_eq,
        OpenPartialHomeomorph.subtypeRestr_def, chartAt_self_eq, mfld_simps]
    have hmd : MDifferentiableAt 𝓘(ℝ, E1) (𝓡∂ 1) shift q := by
      rw [mdifferentiableAt_iff]
      refine ⟨hcont.continuousAt, ?_⟩
      rw [hx, ModelWithCorners.range_eq_univ, differentiableWithinAt_univ]
      exact (by fun_prop : DifferentiableAt ℝ (fun y : E1 => y + EuclideanSpace.single 0 2)
        (q : E1)).congr_of_eventuallyEq hw
    have hfd : fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, E1) (𝓡∂ 1) q shift)
        (Set.range (𝓘(ℝ, E1) : E1 → E1)) (extChartAt 𝓘(ℝ, E1) q q) =
          ContinuousLinearMap.id ℝ E1 := by
      rw [hx, ModelWithCorners.range_eq_univ, fderivWithin_univ, hw.fderiv_eq]
      exact ((hasFDerivAt_id (q : E1)).add_const _).fderiv
    exact (if_pos hmd).trans hfd
  { toFun := fun _ => shift
    contMDiff := fun _ => hsmooth
    isOpenEmbedding := hemb.comp (Homeomorph.uniqueProd (Fin 1) _).isOpenEmbedding
    homotopy := ContinuousMap.const _ 1
    homotopy_zero := fun _ => rfl
    homotopy_one := fun p => by
      refine LinearMap.ext fun v => ?_
      have h : mfderiv 𝓘(ℝ, E1) (𝓡∂ 1) shift p.2 v = v := by
        rw [hderiv]
        rfl
      exact h.symm }

/-- Fact (1), not degenerate: an object of `A_M` for the framed half-line, one disk with the
framed embedding `shiftEmbedding`. -/
noncomputable def oneDiskObject : Manifold.FramedDisks framing := ⟨1, shiftEmbedding⟩

/-- Its image under the forgetful map `A_M → A` is the one-disk object `1` of `A`. -/
theorem forget_oneDiskObject : Manifold.FramedDisks.forget oneDiskObject = (1 : ℕ) := rfl

/-- `0` is a boundary point of the closed half-line. -/
theorem isBoundaryPoint_zero : (𝓡∂ 1).IsBoundaryPoint (0 : HL) := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  show (0 : ℝ) = (extChartAt (𝓡∂ 1) (0 : HL) 0) 0
  simp [extChartAt, chartAt_self_eq, modelWithCornersEuclideanHalfSpace_zero]

/-- Fact (2): the closed half-line is not a manifold without boundary, which the source's
⸤manifold⸥ assumes. -/
theorem not_boundarylessManifold : ¬ BoundarylessManifold (𝓡∂ 1) HL := by
  intro h
  have hb : (0 : HL) ∈ (𝓡∂ 1).boundary HL := isBoundaryPoint_zero
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
  exact hb

/-- The witness: a framed smooth manifold, modelled on `ℝ¹` through a model with
corners, that has boundary, with an object of `A_M` over it. -/
theorem exists_framedDisks_not_boundaryless :
    ∃ φ : Manifold.Framing 1 (𝓡∂ 1) HL,
      Nonempty (Manifold.FramedDisks φ) ∧ ¬ BoundarylessManifold (𝓡∂ 1) HL :=
  ⟨framing, ⟨oneDiskObject⟩, not_boundarylessManifold⟩

end FramedHalfLineWidening
