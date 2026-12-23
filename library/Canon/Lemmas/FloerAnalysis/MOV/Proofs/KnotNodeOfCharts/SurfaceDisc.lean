/-
The disc theorem on a connected surface, up to isotopy and up to a reflection.
-/
import Canon.Bridge.Proofs.Manifold.DiscTheorem

/-!
# Discs of a connected surface are isotopic up to a reflection

Two embeddings of the plane in a connected surface agree on the closed ball of radius two about
the origin up to an isotopy of the surface and, possibly, the reflection in the first axis.  No
orientation is used.

## Main results

* `FloerAnalysis.MOV.exists_isotopy_disc`: the disc theorem.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

/-- The plane of Euclidean coordinates. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The reflection of the plane in the first axis. -/
def flipAxis : E2 ≃L[ℝ] E2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => !₂[y 0, -y 1]
      invFun := fun y => !₂[y 0, -y 1]
      map_add' := fun y z => by
        ext l; fin_cases l <;> simp
        ring
      map_smul' := fun s y => by ext l; fin_cases l <;> simp
      left_inv := fun y => by ext l; fin_cases l <;> simp
      right_inv := fun y => by ext l; fin_cases l <;> simp }

/-- The coordinates of a reflected point. -/
@[simp]
theorem flipAxis_apply (y : E2) : flipAxis y = !₂[y 0, -y 1] := rfl

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]

/-- The end of a supported diffeotopy of the plane, implanted along an embedding of the plane, is
isotopic to the identity. -/
theorem exists_isotopy_implant [Nonempty S] {i : E2 → S} (hi : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ i)
    (hinj : Injective i) {G : E2 → E2} (hG : Canon.IsSupportedDiffeotopic G) :
    ∃ φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S, Manifold.IsSmoothlyIsotopicRefl φ ∧ ∀ v, φ (i v) = i (G v) := by
  obtain ⟨g, C, hC, hg, hgC, hg0, rfl, hgi, hgd⟩ := hG
  have hgs : ∀ s, ContDiff ℝ ∞ (g s) := fun s => hg.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨Φ, hΦ, hΦv, hΦid, -⟩ := Canon.exists_diffeomorph_extend (P := ℝ)
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hi.contMDiff.continuous hinj hi.isOpenMap)
    hi.contMDiff (fun v => ((hi v).mfderivToContinuousLinearEquiv (by simp)).bijective)
    (g := g) (by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hg.contMDiff)
    (fun s => ⟨hgi s, Canon.surjective_of_eq_id_outside (hgs s) (hgd s) hC (hgC s)⟩)
    (fun s v => by
      rw [mfderiv_eq_fderiv]
      exact ⟨hgd s v, LinearMap.surjective_of_injective (f := (fderiv ℝ (g s) v).toLinearMap)
        (hgd s v)⟩) hC hgC
  exact ⟨Φ 1, .of_family hΦ (hΦid 0 (funext hg0)) fun _ => rfl, hΦv 1⟩

/-- **The disc theorem.**  Two embeddings of the plane in a connected surface agree on the closed
ball of radius two up to an isotopy of the surface and a linear isometry of the plane fixing the
first axis. -/
theorem exists_isotopy_disc [PreconnectedSpace S] {i j : E2 → S}
    (hi : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ i) (hiinj : Injective i)
    (hj : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ j) (hjinj : Injective j) :
    ∃ (φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) (L : E2 ≃L[ℝ] E2), Manifold.IsSmoothlyIsotopicRefl φ ∧
      (L = ContinuousLinearEquiv.refl ℝ E2 ∨ L = flipAxis) ∧
      ∀ v ∈ closedBall (0 : E2) 2, φ (i v) = j (L v) := by
  have : Nonempty S := ⟨i 0⟩
  obtain ⟨φ₀, hφ₀, -, -, hφ₀i⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 2) isOpen_univ isPreconnected_univ
    (W := univ) (fun x _ => BoundarylessManifold.isInteriorPoint' x) (mem_univ (i 0)) (mem_univ (j 0))
  let hloc := hj 0
  set F : E2 → E2 := hloc.localInverse ∘ φ₀ ∘ i
  set U : Set E2 := (φ₀ ∘ i) ⁻¹' hloc.localInverse.source
  have hU : IsOpen U :=
    hloc.localInverse.open_source.preimage (φ₀.continuous.comp hi.contMDiff.continuous)
  have h0U : (0 : E2) ∈ U := by
    show φ₀ (i 0) ∈ hloc.localInverse.source
    rw [hφ₀]
    exact hloc.localInverse_mem_source
  have hF0 : F 0 = 0 := by
    show hloc.localInverse (φ₀ (i 0)) = 0
    rw [hφ₀]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hFs : ContDiffOn ℝ ∞ F U := contMDiffOn_iff_contDiffOn.1
    (hloc.contmdiffOn_localInverse.comp (φ₀.contMDiff.comp hi.contMDiff).contMDiffOn
      fun v hv => hv)
  have hFd : LinearMap.det (fderiv ℝ F 0).toLinearMap ≠ 0 := by
    have h : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ F 0 := by
      refine ((hi 0).comp (K := 𝓡 2) (P := S) (φ₀.isLocalDiffeomorph (i 0))).comp
        (K := 𝓡 2) (P := E2) ?_
      show IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ hloc.localInverse (φ₀ (i 0))
      rw [hφ₀]
      exact hloc.localInverse_isLocalDiffeomorphAt
    have hb : Bijective (mfderiv (𝓡 2) (𝓡 2) F 0) :=
      (h.mfderivToContinuousLinearEquiv (by simp)).bijective
    rw [mfderiv_eq_fderiv] at hb
    have hb' : Bijective (fderiv ℝ F 0).toLinearMap := hb
    exact (LinearMap.isUnit_iff_isUnit_det _).1
      ((Module.End.isUnit_iff _).2 hb') |>.ne_zero
  obtain ⟨L, hL, hdet⟩ : ∃ L : E2 ≃L[ℝ] E2, (L = ContinuousLinearEquiv.refl ℝ E2 ∨ L = flipAxis) ∧
      0 < LinearMap.det (fderiv ℝ (L.symm ∘ F) 0).toLinearMap := by
    have hcomp : ∀ L : E2 ≃L[ℝ] E2, LinearMap.det (fderiv ℝ (L.symm ∘ F) 0).toLinearMap =
        LinearMap.det (L.symm : E2 →L[ℝ] E2).toLinearMap *
          LinearMap.det (fderiv ℝ F 0).toLinearMap := fun L => by
      rw [L.symm.comp_fderiv]
      exact LinearMap.det_comp _ _
    rcases hFd.lt_or_gt with h | h
    · refine ⟨flipAxis, .inr rfl, ?_⟩
      rw [hcomp]
      refine mul_pos_of_neg_of_neg ?_ h
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, flipAxis]
    · refine ⟨ContinuousLinearEquiv.refl ℝ E2, .inl rfl, ?_⟩
      rw [hcomp]
      simpa using h
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v ∈ closedBall (0 : E2) 2, δ • v ∈ U := by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU 0 h0U
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hε))]
      with δ (h1 : 0 < δ) (h2 : δ < ε / 2) v hv
    rw [mem_closedBall_zero_iff] at hv
    refine hεU (mem_ball_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_of_nonneg h1.le]
    nlinarith [norm_nonneg v]
  -- shrink, compare the germs, and undo the shrinking
  obtain ⟨δ, ⟨⟨G, hG, hGv⟩, G', hG', hG'v⟩, hball⟩ :=
    (((Canon.LocalDiffeotopy.exists_isSupportedDiffeotopic_germ hU h0U
      (L.symm.contDiff.comp_contDiffOn hFs) (by simp [hF0]) hdet (R := 2) two_pos).and
      (Canon.LocalDiffeotopy.exists_isSupportedDiffeotopic_germ (n := 2) (f := id) isOpen_univ
        (mem_univ _) contDiffOn_id rfl (by rw [fderiv_id]; simp) (R := 2) two_pos)).and
      hsmall).exists
  obtain ⟨a, ha, hai⟩ := exists_isotopy_implant hi hiinj hG'
  have hjL : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (j ∘ L) := fun v =>
    (L.toDiffeomorph.isLocalDiffeomorph v).comp (K := 𝓡 2) (P := S) (hj (L v))
  obtain ⟨b, hb, hbj⟩ := exists_isotopy_implant hjL (hjinj.comp L.injective) hG
  refine ⟨(a.trans φ₀).trans b.symm, L, (ha.trans hφ₀i).trans hb.symm, hL, fun v hv => ?_⟩
  show b.symm (φ₀ (a (i v))) = j (L v)
  have h1 : φ₀ (i (δ • v)) = j (L (G v)) := by
    rw [hGv v hv, comp_apply, L.apply_symm_apply]
    exact (hloc.localInverse_right_inv (hball v hv)).symm
  rw [hai, hG'v v hv, id, h1]
  exact (congrArg b.symm (hbj v).symm).trans (b.symm_apply_apply _)

end FloerAnalysis.MOV

end
