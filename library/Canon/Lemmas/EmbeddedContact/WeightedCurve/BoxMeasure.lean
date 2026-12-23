/-
Volumes in coordinates of the product of the line with a framed three-manifold.
-/
import Canon.Lemmas.Manifold.FrameVolumeImage
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GlobalFrame
import Canon.Lemmas.SeibergWitten.LargeField.BoxComponents

/-!
# Volumes in coordinates

The volume of the product of the line with a framed three-manifold has, in coordinates `Φ`, the
absolute determinant of the differential of `Φ` as its density.

## Main definitions

* `EmbeddedContact.boxMatrix he Φ p`: the matrix of the differential in the frame.
* `EmbeddedContact.boxFrame he Φ p i`: the vectors with the fields of the frame as images.

## Main results

* `EmbeddedContact.map_withDensity_boxMatrix`: the volume in coordinates.
* `EmbeddedContact.setIntegral_image_eq`: integrals in coordinates.
-/

open Manifold MeasureTheory Module Set Topology FarFloer.Taubes SeibergWitten.LargeField
open FurtherProofs.InstantonKnot (cylinderFrame MetricFrame)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- The coordinate vectors of `ℂ × ℂ`. -/
def boxBasis : Basis (Fin 4) ℝ (ℂ × ℂ) :=
  (Complex.orthonormalBasisOneI.toBasis.prod Complex.orthonormalBasisOneI.toBasis).reindex
    finSumFinEquiv

theorem volume_parallelepiped_boxBasis :
    (MeasureTheory.volume : Measure (ℂ × ℂ)) (parallelepiped boxBasis) = 1 := by
  have h1 : (MeasureTheory.volume : Measure (ℂ × ℂ)) = boxBasis.addHaar := by
    rw [boxBasis, Basis.addHaar_reindex, Basis.prod_addHaar,
      OrthonormalBasis.addHaar_eq_volume]
    rfl
  rw [h1, Basis.addHaar_self]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- The components of the differential of a map to `ℝ × M` along the line and the frame. -/
def boxForms (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) (Φ : ℂ × ℂ → ℝ × M) (p : ℂ × ℂ) :
    Fin 4 → ℂ × ℂ →L[ℝ] ℝ :=
  Fin.cons (boxComponent he Φ p none) fun k => boxComponent he Φ p (some k)

/-- The matrix of the differential of a map to `ℝ × M` in the frame. -/
def boxMatrix (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) (Φ : ℂ × ℂ → ℝ × M) (p : ℂ × ℂ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => boxForms he Φ p i (boxBasis j)

variable (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) {Φ : ℂ × ℂ → ℝ × M} {p : ℂ × ℂ}

theorem boxDeriv_eq_sum (u : ℂ × ℂ) : boxDeriv Φ p u =
    (∑ i, boxForms he Φ p i u • cylinderFrame e i (Φ p) :) := by
  have h1 : (boxDeriv Φ p u).2 = ∑ k, boxComponent he Φ p (some k) u • e k (Φ p).2 := by
    have h2 := (he.toBasisAt (mem_univ (Φ p).2)).sum_equivFun (boxDeriv Φ p u).2
    simp only [IsLocalFrameOn.toBasisAt_coe] at h2
    exact h2.symm
  refine Eq.trans ?_ (FurtherProofs.InstantonKnot.sum_smul_cylinderFrame (e := e)
    (fun i => boxForms he Φ p i u) (Φ p)).symm
  exact Prod.ext rfl h1

/-- The matrix is invertible where the differential is injective. -/
theorem isUnit_det_boxMatrix (h : Function.Injective (boxDeriv Φ p)) :
    IsUnit (boxMatrix he Φ p).det := by
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  obtain ⟨c, hc, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 (i : Fin 4) : boxForms he Φ p i (∑ j, c j • boxBasis j) = 0 := by
    have h2 : ∑ j, boxForms he Φ p i (boxBasis j) * c j = 0 := congrFun hc0 i
    rw [map_sum, ← h2]
    exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans (mul_comm _ _)
  have h2 : boxDeriv Φ p (∑ j, c j • boxBasis j) = boxDeriv Φ p 0 := by
    rw [map_zero, boxDeriv_eq_sum he]
    exact Finset.sum_eq_zero fun i _ => (congrArg (· • cylinderFrame e i (Φ p)) (h1 i)).trans
      (zero_smul ℝ _)
  exact hc (funext (Fintype.linearIndependent_iff.1 boxBasis.linearIndependent c (h h2)))

/-- The differential is injective where the matrix is invertible. -/
theorem injective_boxDeriv_of_det_ne_zero (h : (boxMatrix he Φ p).det ≠ 0) :
    Function.Injective (boxDeriv Φ p) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  have h1 (i : Fin 4) : boxForms he Φ p i u = 0 := by
    refine Fin.cases (congrArg Prod.fst hu) (fun k => ?_) i
    refine (congrArg (fun v : ℝ × Space => (he.toBasisAt (mem_univ (Φ p).2)).equivFun v.2 k)
      hu).trans ?_
    exact congrFun (map_zero (he.toBasisAt (mem_univ (Φ p).2)).equivFun) k
  refine boxBasis.equivFun.map_eq_zero_iff.1
    (Matrix.eq_zero_of_mulVec_eq_zero h (funext fun i => ?_))
  have h2 := h1 i
  rw [← boxBasis.sum_equivFun u, map_sum] at h2
  exact (Finset.sum_congr rfl fun j _ =>
    ((map_smul (boxForms he Φ p i) _ _).trans (mul_comm _ _)).symm).trans h2

/-- The vectors that the differential takes to the fields of the frame. -/
def boxFrame (Φ : ℂ × ℂ → ℝ × M) (p : ℂ × ℂ) (i : Fin 4) : ℂ × ℂ :=
  Matrix.toLin boxBasis boxBasis (boxMatrix he Φ p)⁻¹ (boxBasis i)

theorem boxDeriv_boxFrame (h : Function.Injective (boxDeriv Φ p)) (i : Fin 4) :
    boxDeriv Φ p (boxFrame he Φ p i) = cylinderFrame e i (Φ p) := by
  have h1 (k : Fin 4) : boxForms he Φ p k (boxFrame he Φ p i) = if k = i then 1 else 0 := by
    rw [boxFrame, Matrix.toLin_self, map_sum, ← Matrix.one_apply,
      ← Matrix.mul_nonsing_inv _ (isUnit_det_boxMatrix he h), Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans (mul_comm _ _)
  rw [boxDeriv_eq_sum he]
  refine (Finset.sum_eq_single i (fun k _ hk => ?_) fun h => (h (Finset.mem_univ i)).elim).trans ?_
  · rw [h1, if_neg hk, zero_smul]
    rfl
  · rw [h1, if_pos rfl, one_smul]

section

variable {W : Set (ℂ × ℂ)} (hW : IsOpen W)
  (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W)
include hW hΦ

theorem continuousOn_boxMatrix : ContinuousOn (boxMatrix he Φ) W := by
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  have h (i : Option (Fin 3)) : ContinuousOn (fun p => boxComponent he Φ p i (boxBasis j)) W :=
    (contDiffOn_boxComponent he hW hΦ i).continuousOn.clm_apply continuousOn_const
  exact Fin.cases (h none) (fun k => h (some k)) i

theorem continuousOn_det_boxMatrix : ContinuousOn (fun p => (boxMatrix he Φ p).det) W :=
  continuous_id.matrix_det.comp_continuousOn (continuousOn_boxMatrix he hW hΦ)

theorem continuousOn_boxFrame (h : ∀ p ∈ W, Function.Injective (boxDeriv Φ p)) (i : Fin 4) :
    ContinuousOn (fun p => boxFrame he Φ p i) W := by
  have h1 : ContinuousOn (fun p => (boxMatrix he Φ p)⁻¹) W := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact ((continuousOn_det_boxMatrix he hW hΦ).inv₀ fun p hp =>
      (isUnit_det_boxMatrix he (h p hp)).ne_zero).smul
        (continuous_id.matrix_adjugate.comp_continuousOn (continuousOn_boxMatrix he hW hΦ))
  simp only [boxFrame, Matrix.toLin_self]
  exact continuousOn_finsetSum _ fun j _ =>
    (continuousOn_pi.1 (continuousOn_pi.1 h1 j) i).smul continuousOn_const

end

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]

variable {W s : Set (ℂ × ℂ)} (hW : IsOpen W)
  (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W) (hs : MeasurableSet s) (hsW : s ⊆ W)
  (hinj : InjOn Φ s) (himm : ∀ p ∈ s, Function.Injective (boxDeriv Φ p))
include hW hΦ hs hsW hinj himm

/-- The volume of small sets. -/
theorem prod_frameVolume_image_of_subset {x₀ : M}
    (hx₀ : ∀ p ∈ s, (Φ p).2 ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source) :
    (MeasureTheory.volume.prod (frameVolume e)) (Φ '' s) =
      ∫⁻ p in s, ENNReal.ofReal |(boxMatrix he Φ p).det| := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  rw [← show frameVolume (cylinderFrame e) = Measure.prod MeasureTheory.volume (frameVolume e) from
    (MetricFrame.ofFrame he).volume_cylinder]
  obtain ⟨S⟩ : Nonempty ((ℝ × Space) ≃L[ℝ] ℂ × ℂ) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp)
  have hd (p : ℂ × ℂ) (hp : p ∈ s) :
      MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p :=
    (hΦ.contMDiffAt (hW.mem_nhds (hsW hp))).mdifferentiableAt (by simp)
  have hd' (t : ℝ × Space) (ht : t ∈ S ⁻¹' s) :
      MDifferentiableAt 𝓘(ℝ, ℝ × Space) (𝓘(ℝ, ℝ).prod (𝓡 3)) (Φ ∘ S) t :=
    (hd _ ht).comp t S.differentiableAt.mdifferentiableAt
  have hm : MeasurableSet (Φ '' s) :=
    hs.image_of_continuousOn_injOn (hΦ.continuousOn.mono hsW) hinj
  have himg : (Φ ∘ S) '' (S ⁻¹' s) = Φ '' s := by
    rw [image_comp, image_preimage_eq s S.surjective]
  have h1 (t : ℝ × Space) (ht : t ∈ S ⁻¹' s) (x : ℝ × Space) :
      mfderiv 𝓘(ℝ, ℝ × Space) (𝓘(ℝ, ℝ).prod (𝓡 3)) (Φ ∘ S) t x = boxDeriv Φ (S t) (S x) := by
    rw [mfderiv_comp t (hd _ ht) S.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      S.fderiv, boxDeriv, ← mfderiv_eq_fderiv]
    exact DFunLike.congr_fun (mfderiv_prodMk (hd _ ht).fst (hd _ ht).snd) (S x)
  let A (p : ℂ × ℂ) := boxMatrix he Φ p
  let v (i : Fin 4) (t : ℝ × Space) : ℝ × Space := S.symm (boxFrame he Φ (S t) i)
  have hA (p : ℂ × ℂ) (hp : p ∈ s) : IsUnit (A p).det := isUnit_det_boxMatrix he (himm p hp)
  have hv (t : ℝ × Space) (ht : t ∈ S ⁻¹' s) (i : Fin 4) : cylinderFrame e i ((Φ ∘ S) t) =
      mfderiv 𝓘(ℝ, ℝ × Space) (𝓘(ℝ, ℝ).prod (𝓡 3)) (Φ ∘ S) t (v i t) := by
    rw [h1 t ht, S.apply_symm_apply, boxDeriv_boxFrame he (himm _ ht)]
    rfl
  let μ := (finBasis ℝ (ℝ × Space)).addHaar
  let ν : Measure (ℝ × Space) := MeasureTheory.volume.map S.symm
  have hV : (MeasureTheory.volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hν : ν.IsAddHaarMeasure := S.symm.isAddHaarMeasure_map _
  have hS : MeasurableSet (S ⁻¹' s) := S.continuous.measurable hs
  have hsrc (t : ℝ × Space) (ht : t ∈ S ⁻¹' s) :
      (Φ ∘ S) t ∈ (chartAt (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) ((0 : ℝ), x₀)).source := by
    simpa [chartAt_self_eq] using hx₀ _ ht
  rw [← himg, frameVolume_image_eq_lintegral (f := Φ ∘ S) (cylinderFrame e) ((0 : ℝ), x₀)
    hS (himg ▸ hm) (fun t ht t' ht' h => S.injective (hinj ht ht' h))
    (image_subset_iff.2 hsrc) hd']
  calc _ = ∫⁻ t in S ⁻¹' s, (μ (parallelepiped fun i => v i t))⁻¹ ∂μ :=
        setLIntegral_congr_fun hS fun t ht => abs_det_mul_chartDensity_eq (cylinderFrame e)
          (hsrc t ht) (hd' t ht) (fun x y hxy => S.injective (himm _ ht
            ((h1 t ht x).symm.trans (hxy.trans (h1 t ht y))))) (fun i => v i t) (hv t ht)
    _ = ∫⁻ t in S ⁻¹' s, (ν (parallelepiped fun i => v i t))⁻¹ ∂ν := by
      rw [← withDensity_apply _ hS, ← withDensity_apply _ hS,
        withDensity_inv_parallelepiped_eq ν μ v]
    _ = ∫⁻ t in S ⁻¹' s, ENNReal.ofReal |(A (S t)).det| ∂ν := by
      refine setLIntegral_congr_fun hS fun t ht => ?_
      have h2 : (parallelepiped fun i => v i t) =
          S.symm '' (Matrix.toLin boxBasis boxBasis (A (S t))⁻¹ '' parallelepiped boxBasis) := by
        rw [image_parallelepiped]
        exact (image_parallelepiped S.symm.toLinearMap _).symm
      have h3 : ν (parallelepiped fun i => v i t) = ENNReal.ofReal |(A (S t))⁻¹.det| := by
        rw [h2]
        refine (S.symm.toHomeomorph.measurableEmbedding.map_apply _ _).trans ?_
        refine (congrArg MeasureTheory.volume
          (preimage_image_eq _ S.symm.injective)).trans ?_
        rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin, volume_parallelepiped_boxBasis,
          mul_one]
      have h4 := hA _ ht
      rw [h3, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, ENNReal.ofReal_inv_of_pos
        (abs_pos.2 h4.ne_zero), inv_inv]
    _ = _ := by
      have h2 := S.symm.toHomeomorph.measurableEmbedding
      have h3 : S.symm ⁻¹' (S ⁻¹' s) = s := by
        rw [← preimage_comp]
        exact (congrArg (· ⁻¹' s) (funext S.apply_symm_apply)).trans preimage_id
      have h4 : ν.restrict (S ⁻¹' s) = (MeasureTheory.volume.restrict s).map S.symm :=
        (h2.restrict_map MeasureTheory.volume (S ⁻¹' s)).trans
          (congrArg (fun s => (MeasureTheory.volume.restrict s).map S.symm) h3)
      rw [h4]
      refine (h2.lintegral_map _).trans (lintegral_congr fun p => ?_)
      exact congrArg (fun p => ENNReal.ofReal |(A p).det|) (S.apply_symm_apply p)

/-- **The volume in coordinates** has the absolute determinant of the differential as density. -/
theorem map_withDensity_boxMatrix :
    AEMeasurable Φ ((MeasureTheory.volume.restrict s).withDensity
      fun p => ENNReal.ofReal |(boxMatrix he Φ p).det|) ∧
    ((MeasureTheory.volume.restrict s).withDensity
      fun p => ENNReal.ofReal |(boxMatrix he Φ p).det|).map Φ =
        (MeasureTheory.volume.prod (frameVolume e)).restrict (Φ '' s) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hm : AEMeasurable Φ ((MeasureTheory.volume.restrict s).withDensity
      fun p => ENNReal.ofReal |(boxMatrix he Φ p).det|) :=
    ((hΦ.continuousOn.mono hsW).aemeasurable hs).mono_ac (withDensity_absolutelyContinuous _ _)
  refine ⟨hm, ?_⟩
  obtain ⟨K, hK, hKu⟩ := TopologicalSpace.countable_cover_nhds
    fun c : M => chart_source_mem_nhds (EuclideanSpace ℝ (Fin 3)) c
  have h : ⋃ c ∈ K, (univ : Set ℝ) ×ˢ (chartAt (EuclideanSpace ℝ (Fin 3)) c).source = univ := by
    refine eq_univ_of_forall fun p => ?_
    have := hKu ▸ mem_univ p.2
    simpa using this
  refine (Measure.ext_iff_of_biUnion_eq_univ hK h).2 fun c _ => Measure.ext fun t ht => ?_
  have hc : MeasurableSet ((univ : Set ℝ) ×ˢ (chartAt (EuclideanSpace ℝ (Fin 3)) c).source) :=
    MeasurableSet.univ.prod (chartAt _ c).open_source.measurableSet
  have htc := ht.inter hc
  have hu : MeasurableSet (s ∩ Φ ⁻¹'
      (t ∩ univ ×ˢ (chartAt (EuclideanSpace ℝ (Fin 3)) c).source)) := by
    rw [← Subtype.image_preimage_coe]
    exact hs.subtype_image ((continuousOn_iff_continuous_domRestrict.1
      (hΦ.continuousOn.mono hsW)).measurable htc)
  rw [Measure.restrict_apply ht, Measure.restrict_apply ht, Measure.restrict_apply htc,
    Measure.map_apply_of_aemeasurable hm htc, withDensity_apply', Measure.restrict_restrict' hs,
    inter_comm _ s, inter_comm _ (Φ '' s), ← image_inter_preimage]
  exact (prod_frameVolume_image_of_subset he hW hΦ hu (inter_subset_left.trans hsW)
    (hinj.mono inter_subset_left) (fun p hp => himm p hp.1) fun p hp => hp.2.2.2).symm

variable {V : Type*} [NormedAddCommGroup V] {g : ℝ × M → V}
  (hg : AEStronglyMeasurable g ((MeasureTheory.volume.prod (frameVolume e)).restrict (Φ '' s)))
include hg

/-- Integrability in coordinates. -/
theorem integrableOn_image_iff [NormedSpace ℝ V] :
    IntegrableOn g (Φ '' s) (MeasureTheory.volume.prod (frameVolume e)) ↔
      IntegrableOn (fun p => |(boxMatrix he Φ p).det| • g (Φ p)) s := by
  obtain ⟨hm, heq⟩ := map_withDensity_boxMatrix he hW hΦ hs hsW hinj himm
  have hJ : AEMeasurable (fun p => ENNReal.ofReal |(boxMatrix he Φ p).det|)
      (MeasureTheory.volume.restrict s) :=
    (((continuousOn_det_boxMatrix he hW hΦ).mono hsW).abs.aemeasurable hs).ennreal_ofReal
  rw [← heq] at hg
  rw [IntegrableOn, ← heq, integrable_map_measure hg hm,
    integrable_withDensity_iff_integrable_smul₀' hJ (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

/-- **Integrals in coordinates.** -/
theorem setIntegral_image_eq [NormedSpace ℝ V] :
    ∫ q in Φ '' s, g q ∂(MeasureTheory.volume.prod (frameVolume e)) =
      ∫ p in s, |(boxMatrix he Φ p).det| • g (Φ p) := by
  obtain ⟨hm, heq⟩ := map_withDensity_boxMatrix he hW hΦ hs hsW hinj himm
  have hJ : AEMeasurable (fun p => ENNReal.ofReal |(boxMatrix he Φ p).det|)
      (MeasureTheory.volume.restrict s) :=
    (((continuousOn_det_boxMatrix he hW hΦ).mono hsW).abs.aemeasurable hs).ennreal_ofReal
  rw [← heq] at hg ⊢
  rw [integral_map hm hg,
    integral_withDensity_eq_integral_toReal_smul₀ hJ (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _)]

end EmbeddedContact
