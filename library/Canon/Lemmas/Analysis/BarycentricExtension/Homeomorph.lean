/-
The barycentric extension is a bijection of the upper half-plane.
-/
import Canon.Lemmas.Analysis.BarycentricExtension.Derivative
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The barycentric extension is a homeomorphism

Being a local diffeomorphism which tends to the boundary at the boundary, the extension is a
covering of the upper half-plane, which is simply connected.

## Main results

* `BarycentricExtension.bijOn_extension`: the extension is a bijection of the upper half-plane.
-/

open Complex Filter Set Topology
open StableMappingClass.Moduli

noncomputable section

namespace BarycentricExtension

variable (φ : ℝ ≃o ℝ) {z : ℂ}

/-- The extension of the upper half-plane to itself. -/
private def extensionMap (z : upper) : upper :=
  ⟨extension φ z, im_extension_pos φ z.2⟩

/-- The extension is a local homeomorphism. -/
private theorem isLocalHomeomorph_extensionMap : IsLocalHomeomorph (extensionMap φ) := by
  have hg : IsLocalHomeomorph ((↑) : upper → ℂ) := isOpen_upper.isOpenEmbedding_subtypeVal
    |>.isLocalHomeomorph
  have hE : IsLocalHomeomorphOn (extension φ) upper := by
    intro z hz
    obtain ⟨D, hD, -⟩ := hasStrictFDerivAt_extension φ hz
    have hd := hD.hasFDerivAt.fderiv
    have hdet := (isDilatationOn_extension φ).normSq_lt z hz
    have hinj : Function.Injective D := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      rw [← hd, fderiv_apply_eq] at hv
      by_contra hv0
      have h1 := congrArg normSq (eq_neg_of_add_eq_zero_left hv)
      rw [normSq_mul, normSq_neg, normSq_mul, normSq_conj] at h1
      exact hdet.ne' (mul_right_cancel₀ (fun h => hv0 (normSq_eq_zero.1 h)) h1)
    set L := (LinearEquiv.ofInjectiveEndo (D : ℂ →ₗ[ℝ] ℂ) hinj).toContinuousLinearEquiv
    have hD' : HasStrictFDerivAt (extension φ) (L : ℂ →L[ℝ] ℂ) z :=
      hD.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
    exact ⟨hD'.toOpenPartialHomeomorph (extension φ),
      hD'.mem_toOpenPartialHomeomorph_source, (hD'.toOpenPartialHomeomorph_coe).symm⟩
  have hcomp : IsLocalHomeomorph ((↑) ∘ extensionMap φ : upper → ℂ) := by
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    exact hE.comp hg.isLocalHomeomorphOn fun z _ => z.2
  exact IsLocalHomeomorph.of_comp hcomp hg
    ((continuousOn_extension φ).domRestrict.subtype_mk _)

/-- The extension is proper. -/
private theorem isProperMap_extensionMap : IsProperMap (extensionMap φ) := by
  have hc : Continuous (extensionMap φ) := (continuousOn_extension φ).domRestrict.subtype_mk _
  refine isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩
  rw [Subtype.isCompact_iff]
  set K' : Set ℂ := (↑) '' K with hK'
  have hK'c : IsCompact K' := hK.image continuous_subtype_val
  have hK'u : K' ⊆ upper := by rintro _ ⟨x, -, rfl⟩; exact x.2
  set C : Set ℂ := (↑) '' (extensionMap φ ⁻¹' K)
  have hC : C = upper ∩ extension φ ⁻¹' K' := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, extensionMap φ x, hx, rfl⟩
    · rintro ⟨hz, y, hy, hyz⟩
      exact ⟨⟨z, hz⟩, show extensionMap φ ⟨z, hz⟩ ∈ K from
        (Subtype.ext hyz : y = extensionMap φ ⟨z, hz⟩) ▸ hy, rfl⟩
  have hev : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 upper, extension φ z ∉ K' :=
    tendsto_extension_cocompact φ hK'c.compl_mem_cocompact
  obtain ⟨T, hT, hTc⟩ := mem_cocompact.1 (eventually_inf_principal.1 hev)
  refine hT.of_isClosed_subset ?_ ?_
  · rw [hC, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p hp
    rcases lt_trichotomy 0 p.im with hi | hi | hi
    · have hp' : extension φ p ∉ K' := fun h => hp ⟨hi, h⟩
      filter_upwards [((continuousOn_extension φ).continuousAt (isOpen_upper.mem_nhds hi))
        (hK'c.isClosed.isOpen_compl.mem_nhds hp')] with y hy hy' using hy hy'.2
    · have hpr : p = ((p.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hi.symm])
      have hout : (φ p.re : ℂ) ∉ K' := fun h => by simpa [upper] using hK'u h
      have h := tendsto_extension_ofReal φ p.re (hK'c.isClosed.isOpen_compl.mem_nhds hout)
      rw [← hpr] at h
      filter_upwards [eventually_nhdsWithin_iff.1 h] with y hy hy' using hy hy'.1 hy'.2
    · filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hi] with y hy hy'
      have h1 : (0 : ℝ) < y.im := hy'.1
      have h2 : y.im < 0 := hy
      linarith
  · rw [hC]
    intro z hz
    by_contra hzT
    exact hTc hzT hz.1 hz.2

/-- **The extension is a bijection of the upper half-plane.** -/
theorem bijOn_extension : BijOn (extension φ) upper upper := by
  have hl := isLocalHomeomorph_extensionMap φ
  have hp := isProperMap_extensionMap φ
  have hcov : IsCoveringMap (extensionMap φ) := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    refine hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ => ?_)
      (by simpa using hl.isLocalHomeomorphOn)
    refine ((isProperMap_iff_isCompact_preimage.1 hp).2 isCompact_singleton).finite ?_
    refine IsDiscrete.of_openPartialHomeomorph (extensionMap φ) subset_rfl fun e _ => ?_
    obtain ⟨f, hf, hfe⟩ := hl e
    exact ⟨f, hf, hfe.symm⟩
  have hconv : Convex ℝ upper := convex_halfSpace_im_gt 0
  have hI : (I : ℂ) ∈ upper := by simp [upper]
  have : ContractibleSpace upper := hconv.contractibleSpace ⟨I, hI⟩
  have : LocallyPathConnectedSpace upper := isOpen_upper.locallyPathConnectedSpace
  set z₀ : upper := ⟨I, hI⟩
  obtain ⟨s, ⟨hs0, hs⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    (ContinuousMap.id upper) (extensionMap φ z₀) z₀ rfl
  have hright : ∀ y, extensionMap φ (s y) = y := fun y => congrFun hs y
  have hleft : s ∘ extensionMap φ = id := by
    refine hcov.eq_of_comp_eq (s.continuous.comp hp.continuous) continuous_id ?_ z₀ hs0
    funext x
    exact hright (extensionMap φ x)
  refine ⟨fun z hz => im_extension_pos φ hz, fun x hx y hy h => ?_, fun y hy => ?_⟩
  · have h1 := congrArg s (show extensionMap φ ⟨x, hx⟩ = extensionMap φ ⟨y, hy⟩ from Subtype.ext h)
    rw [show s (extensionMap φ ⟨x, hx⟩) = ⟨x, hx⟩ from congrFun hleft _,
      show s (extensionMap φ ⟨y, hy⟩) = ⟨y, hy⟩ from congrFun hleft _] at h1
    exact congrArg Subtype.val h1
  · exact ⟨(s ⟨y, hy⟩ : upper), (s ⟨y, hy⟩).2, congrArg Subtype.val (hright ⟨y, hy⟩)⟩

end BarycentricExtension
