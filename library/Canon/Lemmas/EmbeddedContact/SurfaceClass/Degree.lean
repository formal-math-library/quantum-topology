/-
The class of a map of a Riemann surface to the sphere from the zeros of a function.
-/
import Canon.Lemmas.EmbeddedContact.Index.Difference
import Canon.Lemmas.Lasagna.HandleClass.Degree
import Canon.Lemmas.Manifold.SignedZeros.Segment
import Canon.Lemmas.FurtherNotions.TransverseCount.DiskCollapse

/-!
# Zeros of a function and the class of a map to the sphere

A complex function on a part of a Riemann surface is followed by the collapse of the plane, outside
a disc, onto the sphere.  The class of the surface in the second homology of the sphere relative to
the complement of a point is the number of zeros of the function, counted with signs.

## Main result

* `EmbeddedContact.homologousRel_push_count`
-/

open AlgebraicTopology Module Set SignedZeros Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ω D] {F : D → ℂ}
  {x : D} {o : Manifold.Orientation 𝓘(ℝ, ℂ) D}

/-- A function that is smooth in the chart is smooth. -/
theorem contMDiffAt_of_smoothAt (hF : SmoothAt (fun x : D => chartAt ℂ x) F x) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F x := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D := inferInstance
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (F ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    ContDiffAt.contMDiffAt hF
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ x) x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ x)
  refine (h1.comp x h2).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
  simp [(chartAt ℂ x).left_inv hy]

/-- The determinant of a real linear map of the plane, in real coordinates. -/
theorem det_repr (L : ℂ →L[ℝ] ℂ) : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
    (fun i => Complex.orthonormalBasisOneI.repr (L (Complex.basisOneI i))) = L.det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Basis.det_apply]
  congr 1
  ext i j
  fin_cases i <;> simp [Basis.toMatrix_apply, LinearMap.toMatrix_apply]

/-- The function, in real coordinates, preserves or reverses the orientation at a point according to
the sign there. -/
theorem preservesAt_repr
    (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hF : SmoothAt (fun x : D => chartAt ℂ x) F x)
    (h0 : jacobianSign (fun x : D => chartAt ℂ x) F x ≠ 0) :
    jacobianSign (fun x : D => chartAt ℂ x) F x = 1 ∧
        o.PreservesAt (Manifold.Orientation.euclidean 2)
          (fun y => Complex.orthonormalBasisOneI.repr (F y)) x ∨
      jacobianSign (fun x : D => chartAt ℂ x) F x = -1 ∧
        o.PreservesAt (-Manifold.Orientation.euclidean 2)
          (fun y => Complex.orthonormalBasisOneI.repr (F y)) x := by
  let L : ℂ →L[ℝ] ℂ := fderiv ℝ (F ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)
  have hFx := contMDiffAt_of_smoothAt hF
  have hL : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x) = L := by
    have h1 := mfderiv_comp_chartAt_symm (hFx.mdifferentiableAt (by simp))
      (hF.differentiableAt (by simp)).mdifferentiableAt
    rw [mfderiv_eq_fderiv] at h1
    exact h1.symm
  have hd : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 2) (fun y => Complex.orthonormalBasisOneI.repr (F y)) x
      ((Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv :
        ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp L) := by
    have h1 := (hFx.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x L := hL ▸ h1
    exact (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv :
      ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasMFDerivAt.comp x h2
  have hdet : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℂ) (𝓡 2)
        (fun y => Complex.orthonormalBasisOneI.repr (F y)) x (Complex.basisOneI i))) = L.det := by
    rw [hd.mfderiv]
    exact det_repr L
  have hs : jacobianSign (fun x : D => chartAt ℂ x) F x = SignType.sign L.det := rfl
  rw [hs] at h0 ⊢
  rcases lt_trichotomy L.det 0 with h | h | h
  · refine Or.inr ⟨by rw [sign_neg h]; rfl, ?_⟩
    exact Manifold.Orientation.preservesAt_neg_of_basis_det_neg Complex.finrank_real_complex
      finrank_euclideanSpace_fin Complex.basisOneI (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (ho x) (Basis.orientation_reindex _ _).symm (hdet.trans_lt h)
  · rw [h, sign_zero] at h0
    exact absurd rfl h0
  · refine Or.inl ⟨by rw [sign_pos h]; rfl, ?_⟩
    exact Manifold.Orientation.preservesAt_of_basis_det_pos Complex.finrank_real_complex
      finrank_euclideanSpace_fin Complex.basisOneI (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (ho x) (Basis.orientation_reindex _ _).symm (h.trans_eq hdet.symm)

open TransverseCount in
/-- **The class of a map to the sphere** from the zeros of a function that it collapses. -/
theorem homologousRel_push_count [T2Space D]
    (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {V : Set D} (hV : IsOpen V) (hF : ∀ x ∈ V, SmoothAt (fun x : D => chartAt ℂ x) F x)
    (hc : IsCompact (V ∩ F ⁻¹' {0}))
    (hreg : ∀ x ∈ V, F x = 0 → jacobianSign (fun x : D => chartAt ℂ x) F x ≠ 0)
    {f : C(D, Lasagna.S2)}
    (hf : ∀ x ∈ V, f x = diskCollapse (Complex.orthonormalBasisOneI.repr (F x)))
    (hfV : ∀ x, f x = diskCollapse 0 → x ∈ V) {a : singularChain D 2}
    (ha : singularChainBoundary D 2 a ∈ singularChainsIn D (V ∩ F ⁻¹' {0})ᶜ 1)
    (hl : ∀ x ∈ V, F x = 0 → Manifold.IsLocalCycleAt o a x)
    {oS : Manifold.Orientation (𝓡 2) Lasagna.S2}
    (hoS : (Manifold.Orientation.euclidean 2).PreservesAt oS diskCollapse 0)
    {μ : singularChain Lasagna.S2 2} (hμ : Manifold.IsLocalCycleAt oS μ (diskCollapse 0)) :
    HomologousRel {diskCollapse 0}ᶜ (singularChainPush 2 f a)
      (count (fun x : D => chartAt ℂ x) F V • μ) := by
  have hκ := isOrientedAtlas_chartAt (D := D)
  have hfin : (V ∩ F ⁻¹' {0}).Finite := by
    have h1 := hκ.finite_zeros hc (fun x hx => hF x hx.1) fun x hx => hreg x hx.1
    rwa [inter_eq_left.2 inter_subset_right] at h1
  have := hfin.fintype
  have h0 (x : D) (hx : x ∈ V) : f x = diskCollapse 0 ↔ F x = 0 := by
    rw [hf x hx]
    refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
    exact (map_eq_zero_iff _ Complex.orthonormalBasisOneI.repr.injective).1
      (eq_zero_of_diskCollapse_eq h)
  have hsum : count (fun x : D => chartAt ℂ x) F V =
      ∑ x : ↥(V ∩ F ⁻¹' {0}), jacobianSign (fun x : D => chartAt ℂ x) F x := by
    rw [count, ← finsum_eq_sum_of_fintype, finsum_set_coe_eq_finsum_mem (V ∩ F ⁻¹' {0})]
  rw [hsum]
  have hd (x : ↥(V ∩ F ⁻¹' {0})) : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2)
      (fun y => Complex.orthonormalBasisOneI.repr (F y)) (x : D) :=
    (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv :
      ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).mdifferentiableAt.comp (x : D)
        ((contMDiffAt_of_smoothAt (hF x x.2.1)).mdifferentiableAt (by simp))
  have hx0 (x : ↥(V ∩ F ⁻¹' {0})) : Complex.orthonormalBasisOneI.repr (F x) = 0 := by
    rw [show F x = 0 from x.2.2, map_zero]
  have hD (x : ↥(V ∩ F ⁻¹' {0})) : MDifferentiableAt (𝓡 2) (𝓡 2) diskCollapse
      (Complex.orthonormalBasisOneI.repr (F x)) := (hx0 x).symm ▸ mdifferentiableAt_diskCollapse
  have hev (x : ↥(V ∩ F ⁻¹' {0})) : (diskCollapse ∘ fun y =>
      Complex.orthonormalBasisOneI.repr (F y)) =ᶠ[𝓝 (x : D)] f := by
    filter_upwards [hV.mem_nhds x.2.1] with y hy using (hf y hy).symm
  refine Manifold.homologousRel_push_sum_signs (o := o) (o' := oS) Complex.finrank_real_complex
    finrank_euclideanSpace_fin (x := fun x : ↥(V ∩ F ⁻¹' {0}) => (x : D)) Subtype.val_injective
    (fun x => BoundarylessManifold.isInteriorPoint) (by rwa [Subtype.range_coe])
    (fun x => hl x x.2.1 x.2.2) f BoundarylessManifold.isInteriorPoint
    (fun x => (h0 x x.2.1).2 x.2.2)
    (fun y hy => ⟨⟨y, hfV y hy, (h0 y (hfV y hy)).1 hy⟩, rfl⟩)
    (fun x => ((hD x).comp (x : D) (hd x)).congr_of_eventuallyEq (hev x).symm) (fun x => ?_) hμ
  have hP : (Manifold.Orientation.euclidean 2).PreservesAt oS diskCollapse
      (Complex.orthonormalBasisOneI.repr (F x)) := (hx0 x).symm ▸ hoS
  refine (preservesAt_repr ho (hF x x.2.1) (hreg x x.2.1 x.2.2)).imp (fun h => ⟨h.1, ?_⟩)
    fun h => ⟨h.1, ?_⟩
  · exact (hP.comp (f := fun y => Complex.orthonormalBasisOneI.repr (F y)) h.2 (hD x)
      (hd x)).congr_of_eventuallyEq (hev x)
  · exact (hP.neg.comp (f := fun y => Complex.orthonormalBasisOneI.repr (F y)) h.2 (hD x)
      (hd x)).congr_of_eventuallyEq (hev x)

end EmbeddedContact
