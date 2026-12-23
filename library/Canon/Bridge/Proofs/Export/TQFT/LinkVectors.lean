/-
Vectors of fillings with cables of bands and threaded skeins of the other part of the library.
-/
import Canon.Bridge.Proofs.BHMV.SkeinModuleOfBands
import Canon.Bridge.Proofs.BHMV.StateSpaceEquiv
import Canon.Bridge.Proofs.Export.TQFT.CableThreading
import Canon.Lemmas.Skein.Cable
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SkeinVector
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SkeinVectorKilling

/-!
# Vectors of fillings with cables

The vector of `V_p(S)` of a filling with the link of a family of bands is, in the other part of the library,
the vector of the filling with the link of their cores and widths; so a skein threaded along bands
of the interior goes to the combination of the vectors of the filling with the cables.

## Main results

* `Export.vector_withLink_bandLink`
* `Export.stateSpaceEquiv_sum_cable`
-/

open scoped Manifold ContDiff Polynomial
open Set Function BordismB Skein Skein.OtherBridge

noncomputable section

namespace Export

variable {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
  {θ : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ}
  (hθ : ∀ W, Canon.LinkedBordism.IsThetaValue p A W (θ W))
  {S S' : BordismB.ExtendedSurface} [IsEmpty S'.surface.carrier] (M : ExtendedBordismB S' S)

/-- A filling as a weighted bordism of the other part of the library from the empty surface. -/
abbrev fillingWeighted : Canon.WeightedBordism Canon.ExtendedSurface.empty S.toOther :=
  (WRT.fillingLinked M ∅).toWeightedBordism

/-- The links of cores and widths of bands lie in the interior. -/
theorem band_proj_mem_interior {n : ℕ} {b : Fin n → ℝ × ℝ → M.toBordismB.toOther.carrier}
    (hb : IsBandGerm (Canon.collarModel 2) b) (i : Fin (bandLink hb).numComponents) (t : ℝ) :
    ((bandLink hb).band i t).proj ∈ (Canon.collarModel 2).interior (fillingWeighted M).bordism.carrier :=
  (isGermOf_bandLink hb).isInterior _ ((bandLink hb).proj_band_mem_image i t)

include hp hA hθ in
/-- The vector of a filling with the link swept out by bands, through the cores and widths. -/
theorem vector_withLink_bandLink {n : ℕ} {b : Fin n → ℝ × ℝ → M.toBordismB.carrier}
    (hb : IsBandFamily (𝓡∂ (2 + 1)) b) (K : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
    (hK : (K : Set M.toBordismB.carrier) = bandSet b) (hL) :
    Canon.bhmvSpace.vector θ ((fillingWeighted M).withLink
        (bandLink (M.toBordismB.isBandFamily_toOther hb).isBandGerm) hL) =
      WRT.stateSpaceEquiv hp hA hθ S (WRT.StateSpace.mk p A M K) := by
  rw [WRT.stateSpaceEquiv_mk]
  refine WRT.vector_congr hp hA hθ
    ((fillingWeighted M).isEquivalent_withLink (L' := M.toBordismB.toOtherLink K) ?_ hL
      fun i t => M.toBordismB.isInterior_toOtherLink K _
        ((M.toBordismB.toOtherLink K).proj_band_mem_image i t))
  let K' : FramedLink (Canon.collarModel 2) M.toBordismB.toOther.carrier :=
    ⟨M.toBordismB.toOtherDiffeomorph '' (K : Set M.toBordismB.carrier), n, _,
      M.toBordismB.isBandFamily_toOther hb, by rw [hK, bandSet_comp]⟩
  refine M.toBordismB.isIsotopic_toOtherLink (K' := K') rfl (isGermOf_bandLink _).isInterior ?_
  refine (linkClass_eq_germClass (isGermOf_bandLink _)).trans ?_
  exact germClass_eq_of_isBandFamily (M.toBordismB.isBandFamily_toOther hb) K'
    (by show _ '' _ = _; rw [hK, bandSet_comp])

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Canon.ManifoldOrientation (𝓡 3) N}
  {f : N → (fillingWeighted M).bordism.carrier} (hf : ContMDiff (𝓡 3) (Canon.collarModel 2) ∞ f)
  (hfi : Injective f)
  (hfo : Canon.IsOrientationPreserving o (fillingWeighted M).bordism.orientation f)

include hp hA hθ in
/-- **Skeins threaded along bands give the combinations of the vectors of the cables.** -/
theorem stateSpaceEquiv_sum_cable
    (q : Canon.SkeinModule (I := Canon.collarModel 2) (fillingWeighted M).bordism.orientation ℂ A
      →ₗ[ℂ] Canon.bhmvSpace θ S.toOther)
    (hq : ∀ L hL, q (Canon.SkeinModule.mk (I := Canon.collarModel 2)
      (fillingWeighted M).bordism.orientation ℂ A L) =
      Canon.bhmvSpace.vector θ ((fillingWeighted M).withLink L hL))
    {n : ℕ} {e : Fin n → ℝ × ℝ → N} (he : IsBandFamily (𝓡 3) e)
    {b : Fin n → ℝ × ℝ → M.toBordismB.carrier} (hb : IsBandFamily (𝓡∂ (2 + 1)) b)
    (hfe : ∀ i x, f (e i x) = M.toBordismB.toOtherDiffeomorph (b i x)) (P : Fin n → ℂ[X]) :
    q (Canon.SkeinModule.map ℂ A hf hfi hfo
        (Canon.SkeinModule.threadEach o A (bandLink he.isBandGerm) P)) =
      WRT.stateSpaceEquiv hp hA hθ S (∑ k ∈ Fintype.piFinset fun c => (P c).support,
        (∏ c, (P c).coeff (k c)) • WRT.StateSpace.mk p A M (cable (𝓡∂ (2 + 1)) b k)) := by
  rw [threadEach_bandLink_eq_sum o A he P, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, map_smul]
  refine congrArg _ ?_
  have hk := hb.cableBands k
  refine Eq.trans ?_ (vector_withLink_bandLink hp hA hθ M hk _
    (coe_cable_eq_bandSet_cableBands hb k) (band_proj_mem_interior M _))
  rw [(fillingWeighted M).skeinVector_map_mk hf hfi hfo q hq]
  have hfun : (fun i => f ∘ cableBands e k i) =
      fun i x => M.toBordismB.toOtherDiffeomorph (cableBands b k i x) := by
    funext i x
    exact hfe _ _
  have hgerm : IsBandGerm (Canon.collarModel 2) fun i => f ∘ cableBands e k i :=
    hfun ▸ (M.toBordismB.isBandFamily_toOther hk).isBandGerm
  have hmap := map_bandLink (he.cableBands k).isBandGerm hf hfi hfo.injective_mfderiv hgerm
  refine WRT.vector_congr hp hA hθ ((fillingWeighted M).isEquivalent_withLink ?_ _ _)
  rw [hmap]
  simp only [hfun]
  exact Canon.FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun _ => rfl

end Export
