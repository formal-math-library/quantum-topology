/-
Vertical bands over curves of a planar region as flat links of the standard handlebody.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.HandlebodyModel.Transfer
import Canon.Lemmas.Skein.StripGraph.SmoothLoops
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalLinks

/-!
# Curves of the planar region as flat links

A flat link of the standard handlebody lies over disjoint smooth simple closed curves of the
planar region.  The vertical band over such curves, read in a surface diffeomorphic to the region,
has as its vector in the state space the flat link over them.

## Main results

* `Canon.BHMVPlanar.exists_planeCurves_of_support`
* `Canon.BHMVPlanar.exists_framedLink_transferVector_eq`
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein.LineKink (Space framed)
open Skein.Encircling (planarLift)
open Skein.Torus (planeManifoldOrientation)
open _root_.Skein.OtherBridge

variable {g : ℕ}

/-- A flat link lies over disjoint smooth simple closed curves of the region. -/
theorem exists_planeCurves_of_support {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    {T : Set (ℝ × ℝ)}
    (h : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift T) :
    T ⊆ (planarRegion g : Set (ℝ × ℝ)) ∧
    ∃ (n : ℕ) (γ : Fin n → ℝ → ℝ × ℝ), (∀ i, ContDiff ℝ ∞ (γ i)) ∧ (∀ i, Periodic (γ i) 1) ∧
      (∀ i t, deriv (γ i) t ≠ 0) ∧
      (∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, t = s + k) ∧ T = ⋃ i, range (γ i) := by
  set K := inSpace L with hK
  have himg : K.image = (fun q : ℝ × ℝ => (!₂[q.1, q.2, 1 / 2] : Space)) '' T := by
    rw [FramedLink.image, h, proj_image_framed_planarLift]
  have hz : ∀ i t, (K.band i t).proj 2 = 1 / 2 := fun i t => by
    obtain ⟨q, -, e⟩ := himg.subset (K.proj_band_mem_image i t)
    simp [← e]
  let P : Space →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
  have hc : ∀ i, ContDiff ℝ ∞ fun t => (K.band i t).proj := fun i =>
    (K.isFramedLinkBand.contMDiff_proj i).contDiff
  let γ : Fin K.numComponents → ℝ → ℝ × ℝ := fun i t => P (K.band i t).proj
  have hback : ∀ i t, (K.band i t).proj = !₂[(γ i t).1, (γ i t).2, 1 / 2] := fun i t => by
    ext j
    fin_cases j <;> simp [γ, P, hz]
  have hT : T = ⋃ i, range (γ i) := by
    ext q
    constructor
    · intro hq
      obtain ⟨i, t, e⟩ := FramedLink.mem_image.1 (himg.symm.subset ⟨q, hq, rfl⟩)
      exact mem_iUnion.2 ⟨i, t, by simp [γ, P, e]⟩
    · intro hq
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      obtain ⟨q, hq, e⟩ := himg.subset (K.proj_band_mem_image i t)
      convert hq
      simp [γ, P, ← e]
  refine ⟨fun q hq => ?_, _, γ, fun i => P.contDiff.comp (hc i), fun i t => ?_, fun i t h0 => ?_,
    fun i j s t e => ?_, hT⟩
  · obtain ⟨i, t, e⟩ := FramedLink.mem_image.1 (himg.symm.subset ⟨q, hq, rfl⟩)
    have := (mem_union_singleton.1 (L.band i t).proj.2).1
    rw [show ((L.band i t).proj : Space) = !₂[q.1, q.2, 1 / 2] from e] at this
    simpa using this
  · exact congrArg (fun z : TangentBundle (𝓡 3) Space => P z.proj) (K.isFramedLinkBand.periodic i t)
  · have hd := ((hc i).differentiable (by simp) t).hasDerivAt
    have h1 : P (deriv (fun u => (K.band i u).proj) t) = 0 :=
      ((P.hasFDerivAt.comp_hasDerivAt t hd).deriv).symm.trans h0
    have h2 : deriv (fun u => (K.band i u).proj) t 2 = 0 := by
      have := ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        hd).deriv
      simp only [Function.comp_def, PiLp.proj_apply] at this
      rw [← this]
      simp [hz]
    have h3 : deriv (fun u => (K.band i u).proj) t = 0 := by
      ext j
      fin_cases j
      exacts [congrArg Prod.fst h1, congrArg Prod.snd h1, h2]
    have hv : curveVelocity (𝓡 3) (fun u => (K.band i u).proj) t = 0 := by
      show mfderiv 𝓘(ℝ) (𝓡 3) (fun u => (K.band i u).proj) t (1 : ℝ) = 0
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv.trans h3
    exact (K.isFramedLinkBand.independent i t).ne_zero 0 hv
  · obtain ⟨rfl, k, hk⟩ := K.isFramedLinkBand.injective i j s t (by rw [hback, hback, e])
    exact ⟨rfl, k, hk⟩

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F)
  (ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion g)
  (hψ : IsOrientationPreserving o.toOther (planeManifoldOrientation.restrict (planarRegion g)) ψ)

/-- The vertical band over curves of the region has the vector of the flat link over them. -/
theorem exists_framedLink_transferVector_eq (A : ℂˣ) {n : ℕ} {γ : Fin n → ℝ → ℝ × ℝ}
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hγp : ∀ i, Periodic (γ i) 1)
    (hγd : ∀ i t, deriv (γ i) t ≠ 0)
    (hγi : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, t = s + k)
    (hmem : ∀ i t, γ i t ∈ planarRegion g) :
    ∃ (L : _root_.Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
      (L₀ : FramedLink (𝓡 3) (standardHandlebodyUnion [g])),
      (L : Set (F × ℝ)) = {x : F | (ψ x : ℝ × ℝ) ∈ ⋃ i, range (γ i)} ×ˢ Icc (-1 : ℝ) 1 ∧
      (inSpace L₀).support = framed (𝓡 3) (slabMap id) '' planarLift (⋃ i, range (γ i)) ∧
      transferVector ψ o hψ A
          (_root_.Skein.SkeinModule.mk (_root_.Skein.thickenedOrientation o) ℂ A L) =
        bhmvStateSpace.vector ℂ A L₀ := by
  let δ : Fin n → ℝ → F := fun i t => ψ.symm ⟨γ i t, hmem i t⟩
  have hψδ : ∀ i t, (ψ (δ i t) : ℝ × ℝ) = γ i t := fun i t => by simp [δ]
  have hδ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (δ i) := fun i =>
    ψ.symm.contMDiff.comp fun t => (ContMDiffWithinAt.subtypeVal_comp_iff _
      (fun u => (⟨γ i u, hmem i u⟩ : planarRegion g)) univ t).1 ((hγ i).contMDiff t)
  have hδd : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (δ i) t ≠ 0 := fun i t h0 => hγd i t (by
    have hval : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ fun x => (ψ x : ℝ × ℝ) :=
      contMDiff_subtype_val.comp ψ.contMDiff
    have hcomp := mfderiv_comp t (hval.mdifferentiableAt (by simp))
      ((hδ i).mdifferentiableAt (by simp))
    rw [show ((fun x => (ψ x : ℝ × ℝ)) ∘ δ i) = γ i from funext (hψδ i), h0,
      mfderiv_eq_fderiv] at hcomp
    rw [← fderiv_apply_one_eq_deriv, hcomp, ContinuousLinearMap.comp_zero]
    rfl)
  have hδi : ∀ i j s t, δ i s = δ j t → i = j ∧ ∃ k : ℤ, t = s + k := fun i j s t e =>
    hγi i j s t (by rw [← hψδ i s, e, hψδ])
  let b : Fin n → ℝ × ℝ → F × ℝ := fun i => _root_.Skein.verticalBand (δ i) (fun _ => 0) 1
  have hb : _root_.Skein.IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) b :=
    _root_.Skein.isBandFamily_verticalBand_const (m := fun _ => 0) (r := fun _ => 1)
      (fun _ => one_pos) hδ (fun i t => by simp only [δ, hγp i t]) hδd
      (fun i t t' e => (hδi i i t t' e).2)
      (fun i j hij ⟨t, t', e⟩ => absurd (hδi i j t t' e).1 hij)
      fun i t => BoundarylessManifold.isInteriorPoint
  let L : _root_.Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
    ⟨_root_.Skein.bandSet b, _, _, hb, rfl⟩
  let B := fun i => transferMap ψ ∘ _root_.Skein.thinBand 8 b i
  have hB : _root_.Skein.IsBandGerm (𝓡 3) B :=
    (isBandGerm_comp_diffeomorph hb.isBandGerm (transferMap ψ)).thinBand (w := 8) (by norm_num)
  have hgerm := isBandGerm_comp_diffeomorph hb.isBandGerm (transferMap ψ)
  refine ⟨L, bandLink hB, ?_, ?_, ?_⟩
  · show _root_.Skein.bandSet b = _
    rw [_root_.Skein.bandSet_verticalBand_const δ (fun _ => 0) fun _ => one_pos, zero_sub,
      zero_add, ← iUnion_prod_const]
    congr 1
    ext x
    simp only [mem_iUnion, mem_range, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨i, t, (hψδ i t).symm⟩
    · rintro ⟨i, t, e⟩
      exact ⟨i, t, ψ.injective (Subtype.ext ((hψδ i t).trans e))⟩
  · have hGi : ∀ i, Subtype.val ∘ B i = fun p : ℝ × ℝ =>
        (!₂[(γ i p.1).1, (γ i p.1).2, Real.sigmoid (8 * p.2)] : Space) := fun i => by
      funext p
      rw [← hψδ i p.1]
      show ((thickenedRegionMap g (ψ (b i (_root_.Skein.widthAffine 0 8 p)).1,
        (toThickening (b i (_root_.Skein.widthAffine 0 8 p))).2)) : Space) = _
      simp [b, _root_.Skein.widthAffine, thickenedRegionMap,
        Skein.PlaneSpin.domainSpaceMap, Skein.PlaneSpin.spaceMap, Skein.PlaneSpin.domainMap,
        toThickening, unitHeight]
    have hband : ∀ i t, tangentMap (𝓡 3) (𝓡 3) Subtype.val ((bandLink hB).band i t) =
        framed (𝓡 3) (slabMap id)
          ((!₂[(γ i t).1, (γ i t).2, 0] : Space), Skein.vertical) := fun i t => by
      show tangentMap (𝓡 3) (𝓡 3) Subtype.val
        (tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (B i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩) = _
      rw [← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        ((hB.1 i).mdifferentiableAt (by simp)), hGi i]
      refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
      · show (!₂[(γ i t).1, (γ i t).2, Real.sigmoid (8 * 0)] : Space) = slabMap id _
        ext j
        fin_cases j <;> simp
      · show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) _ (t, (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) =
          mfderiv (𝓡 3) (𝓡 3) (slabMap id) _ Skein.vertical
        rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
        refine Eq.trans ?_ (fderiv_slabMap contDiff_id _ _).symm
        have hG : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
            (!₂[(γ i p.1).1, (γ i p.1).2, Real.sigmoid (8 * p.2)] : Space) := by
          refine contDiff_euclidean.2 fun j => ?_
          fin_cases j
          exacts [((hγ i).comp contDiff_fst).fst, ((hγ i).comp contDiff_fst).snd,
            (contDiff_sigmoid.of_le le_top).comp (contDiff_const.mul contDiff_snd)]
        have hs := (Real.hasDerivAt_sigmoid (8 * (0 : ℝ))).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_mul 8)
        have hline : HasDerivAt (fun u : ℝ => ((t, u) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) 0 :=
          (hasDerivAt_const 0 t).prodMk (hasDerivAt_id 0)
        have hd := (hG.differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt 0 hline
        refine PiLp.ext fun j => ?_
        have hj := ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hd)
        fin_cases j
        exacts [(hj.unique (hasDerivAt_const (0 : ℝ) (γ i t).1)).trans
            (by simp [Skein.vertical]),
          (hj.unique (hasDerivAt_const (0 : ℝ) (γ i t).2)).trans (by simp [Skein.vertical]),
          (hj.unique hs).trans (by simp [Skein.vertical, Real.sigmoid_zero]; norm_num)]
    rw [FramedLink.support_map, FramedLink.support, image_iUnion, planarLift_iUnion, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← range_comp]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨⟨t, by simp⟩, by simp, rfl⟩, (hband i t).symm⟩
    · rintro ⟨q, ⟨⟨t, e⟩, h2, hv⟩, rfl⟩
      refine ⟨t, (hband i t).trans ?_⟩
      congr 1
      refine Prod.ext ?_ hv.symm
      ext j
      fin_cases j
      exacts [by simpa using congrArg Prod.fst e, by simpa using congrArg Prod.snd e,
        by simp [h2]]
  · rw [transferVector_mk ψ o hψ A n b hb L rfl]
    exact congrArg (Submodule.Quotient.mk) (SkeinModule.mk_eq_mk_of_isIsotopic
      (isIsotopic_bandLink_thinBand hgerm (by norm_num : (0 : ℝ) < 8) hB)).symm

end Canon.BHMVPlanar

end
