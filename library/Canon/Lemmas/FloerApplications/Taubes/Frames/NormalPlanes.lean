/-
The normal planes of an immersed curve in a symplectisation.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.SmoothSections
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# The normal planes of an immersed curve

## Main results

* `FarFloer.Taubes.normalPart_apply`: the normal part is the part orthogonal to the tangent plane.
* `FarFloer.Taubes.isLineField_normalPart`: the normal planes of an immersed curve in a
  symplectisation are a field of complex lines.
-/

universe u

open Complex EmbeddedContact Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {z : v.Domain}

section Point

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hz : v.IsHolomorphicAt α J z)
include hα hJ hz

theorem curveDeriv_eq_complexLine (h : ℂ) :
    curveDeriv v z h = complexLine α J (v.map z).2 (curveDeriv v z 1) h := by
  have h1 := complexStructure_curveDeriv (isStableStructure_of_isContactForm hα hJ) hz 1
  rw [mul_one] at h1
  rw [complexLine_apply, h1, ← map_smul, ← map_smul, ← map_add]
  simp [re_add_im]

/-- The normal part of a tangent vector of the symplectisation is the part that is orthogonal to the
tangent plane of the curve. -/
theorem normalPart_apply {h : ℂ} (hh : h ≠ 0) (w : ℝ × Space) : normalPart α J v z w =
    w - complexLine α J (v.map z).2 (curveDeriv v z h)
      (quotientMap α J (v.map z).2 (curveDeriv v z h) w) := by
  have h1 := complexStructure_curveDeriv (isStableStructure_of_isContactForm hα hJ) hz 1
  rw [curveDeriv_eq_complexLine hα hJ hz h, quotientMap_complexLine_left hα hJ,
    complexLine_complexLine hα hJ, mul_comm, mul_inv_cancel_left₀ hh]
  have h2 : (1 : ℂ) ≠ I := fun h => one_ne_zero ((congrArg re h).trans I_re)
  rw [mul_one] at h1
  rw [normalPart, Finset.sum_pair h2, ← h1, metricForm_complexStructure hα hJ,
    complexLine_apply, quotientMap_apply, complexQuotient]
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    smul_apply, smul_eq_mul, div_eq_inv_mul]

end Point

/-- **The normal planes of an immersed curve are a field of complex lines.** -/
theorem isLineField_normalPart (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hv : v.IsCurve α J) (hi : ∀ z ∈ v.interior, Function.Injective (curveDeriv v z)) :
    IsLineField α J v (normalPart α J v) := by
  obtain ⟨-, -, -, hD, hs, hJv, -⟩ := hv
  have hn {z : v.Domain} (hz : z ∈ v.interior) := normalPart_apply hα hJ (hJv z hz) one_ne_zero
  have h0 {z : v.Domain} (hz : z ∈ v.interior) {h : ℂ} (hh : h ≠ 0) : curveDeriv v z h ≠ 0 :=
    (map_ne_zero_iff _ (hi z hz)).2 hh
  have hq {z : v.Domain} (hz : z ∈ v.interior) (w : ℝ × Space) :
      quotientMap α J (v.map z).2 (curveDeriv v z 1) (normalPart α J v z w) = 0 := by
    rw [hn hz, map_sub, quotientMap_complexLine hα hJ, quotientMap_self hα hJ _ (h0 hz one_ne_zero),
      mul_one, sub_self]
  refine ⟨fun {η U} hU hUv hη => ?_, fun {z} hz w => ?_, fun {z} hz w => ?_, fun {z} hz => ?_⟩
  · have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain :=
      HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
    refine isSmoothAlong_of_forall_exists fun z₀ hz₀ => ?_
    let e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀
    let X (z : v.Domain) : ℂ := e.localFrame basisOneI 0 z
    have hX := e.contMDiffOn_localFrame_baseSet (I := 𝓘(ℝ, ℂ)) ∞ basisOneI 0
    have hX0 (z : v.Domain) (hz : z ∈ e.baseSet) : X z ≠ 0 := by
      have h := (e.basisAt basisOneI hz).ne_zero 0
      rwa [← e.localFrame_apply_of_mem_baseSet] at h
    have hW : IsOpen (U ∩ e.baseSet) := hU.inter e.open_baseSet
    have h1 := isSmoothAlong_curveDeriv (X := X) hW (hs.mono (inter_subset_left.trans hUv))
      (hX.mono inter_subset_right)
    have h2 := hη.mono (W := U ∩ e.baseSet) inter_subset_left
    have h3 := h1.contMDiffOn_quotientMap hα hJ hW
      (fun z hz => h0 (hUv hz.1) (hX0 z hz.2)) h2
    refine ⟨_, hW, ⟨hz₀, FiberBundle.mem_baseSet_trivializationAt' z₀⟩, ?_⟩
    refine (h2.add hW ((h1.complexLine hα hJ hW h3).smul hW
      (contMDiffOn_const (c := (-1 : ℝ))))).congr fun z hz => ?_
    rw [normalPart_apply hα hJ (hJv z (hUv hz.1)) (hX0 z hz.2), neg_one_smul, sub_eq_add_neg]
  · rw [hn hz (normalPart α J v z w), hq hz, map_zero, sub_zero]
  · rw [hn hz, hn hz, quotientMap_complexStructure hα hJ, map_sub,
      complexStructure_complexLine hα hJ]
  · have h1 : (normalPart α J v z).range =
        (quotientMap α J (v.map z).2 (curveDeriv v z 1)).ker := by
      ext w
      refine ⟨?_, fun hw => ⟨w, ?_⟩⟩
      · rintro ⟨w, rfl⟩
        exact hq hz w
      · refine (hn hz w).trans ?_
        rw [show quotientMap α J (v.map z).2 (curveDeriv v z 1) w = 0 from hw, map_zero, sub_zero]
    have h2 : (quotientMap α J (v.map z).2 (curveDeriv v z 1)).range = ⊤ :=
      LinearMap.range_eq_top.2 fun c => ⟨complexLine α J (v.map z).2 (curveDeriv v z 1) c, by
        exact (quotientMap_complexLine hα hJ _ _ _ _).trans (by
          rw [quotientMap_self hα hJ _ (h0 hz one_ne_zero), mul_one])⟩
    have h3 := (quotientMap α J (v.map z).2
      (curveDeriv v z 1)).toLinearMap.finrank_range_add_finrank_ker
    have h4 : Module.finrank ℝ (ℝ × Space) = 4 := by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    rw [h4, h2, finrank_top, finrank_real_complex] at h3
    rw [h1]
    omega

end FarFloer.Taubes
