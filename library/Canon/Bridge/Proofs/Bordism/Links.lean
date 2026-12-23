/-
Extended bordisms with framed links in the two parts of the library.
-/
import Canon.Bridge.Proofs.BHMV.Maslov
import Canon.Bridge.Proofs.BHMV.SkeinModuleOfBands
import Canon.Bridge.Proofs.Bordism.OfOther
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Other.Proofs.TQFT.Weighted.LinkedBordism

/-!
# Extended bordisms with framed links in the two parts of the library

A framed link of bands in a bordism becomes, in the other part of the library, the link of cores and widths
of any family of bands sweeping it out; up to isotopy it is the only link whose thickening is
isotopic to the given one.  So extended bordisms with links and linked bordisms correspond, up to
equivalence.

## Main definitions and results

* `BordismB.toOtherLink`: the link, with `BordismB.linkClass_toOtherLink`.
* `BordismB.ExtendedBordismB.toLinked`: the linked bordism.
* `BordismB.ExtendedBordismB.exists_toLinked_isEquivalent`: every linked bordism comes so.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Skein Skein.OtherBridge

noncomputable section

namespace BordismB

variable {S T : ClosedOrientedManifold 2}

/-- The copy in the other part of the library is the same manifold, up to the identity diffeomorphism. -/
theorem injective_mfderiv_toOtherDiffeomorph (W : BordismB S T) (x : W.carrier) :
    Injective (mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) W.toOtherDiffeomorph x) :=
  ((W.toOtherDiffeomorph.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective

/-- Bands in a bordism are bands in its copy. -/
theorem isBandFamily_toOther (W : BordismB S T) {n : ℕ} {b : Fin n → ℝ × ℝ → W.carrier}
    (hb : IsBandFamily (𝓡∂ (2 + 1)) b) :
    IsBandFamily (Canon.collarModel 2) fun i p => W.toOtherDiffeomorph (b i p) :=
  hb.comp_of_injOn W.toOtherDiffeomorph.contMDiff W.toOtherDiffeomorph.injective.injOn
    (fun x _ => W.injective_mfderiv_toOtherDiffeomorph x) fun _ hx => by
      obtain ⟨i, s, t, ht, rfl⟩ := hx
      exact ((W.toOtherDiffeomorph.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1
        (hb.2.2.2.2 i s t ht)

/-- A framed link of bands in the copy of a bordism in the other part of the library comes from one of the
bordism. -/
theorem exists_framedLink_eq_preimage (W : BordismB S T)
    (K : FramedLink (Canon.collarModel 2) W.toOther.carrier) :
    ∃ K₀ : FramedLink (𝓡∂ (2 + 1)) W.carrier,
      (K : Set W.toOther.carrier) = W.toOtherDiffeomorph '' (K₀ : Set W.carrier) := by
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands_image W.toOtherDiffeomorph.symm.contMDiff
    W.toOtherDiffeomorph.symm.injective.injOn
    (fun x _ => ((W.toOtherDiffeomorph.symm.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
      (by simp)).injective) fun x hx => by
      obtain ⟨n, b, hb, hK⟩ := K.exists_bands
      obtain ⟨i, s, t, ht, rfl⟩ := hK.subset hx
      exact ((W.toOtherDiffeomorph.symm.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1
        (hb.2.2.2.2 i s t ht)
  refine ⟨⟨_, n, b, hb, hK⟩, ?_⟩
  exact (W.toOtherDiffeomorph.toEquiv.image_symm_image (K : Set W.toOther.carrier)).symm

/-- The link in the copy of a bordism given by cores and widths of bands of a framed link. -/
def toOtherLink (W : BordismB S T) (K : FramedLink (𝓡∂ (2 + 1)) W.carrier) :
    Canon.FramedLink (Canon.collarModel 2) W.toOther.carrier :=
  bandLink (W.isBandFamily_toOther K.exists_bands.choose_spec.choose_spec.1).isBandGerm

/-- It lies in the interior. -/
theorem isInterior_toOtherLink (W : BordismB S T) (K : FramedLink (𝓡∂ (2 + 1)) W.carrier) :
    IsInterior (W.toOtherLink K) :=
  (isGermOf_bandLink _).isInterior

/-- Its thickening is isotopic to the copy of the framed link. -/
theorem linkClass_toOtherLink (W : BordismB S T) (K : FramedLink (𝓡∂ (2 + 1)) W.carrier)
    (K' : FramedLink (Canon.collarModel 2) W.toOther.carrier)
    (hK' : (K' : Set W.toOther.carrier) = W.toOtherDiffeomorph '' (K : Set W.carrier)) :
    linkClass (W.toOtherLink K) = Quotient.mk (FramedLink.isotopySetoid _ _) K' := by
  rw [toOtherLink, linkClass_eq_germClass (isGermOf_bandLink _)]
  refine germClass_eq_of_isBandFamily
    (W.isBandFamily_toOther K.exists_bands.choose_spec.choose_spec.1) K' ?_
  rw [hK', bandSet_comp]
  exact congrArg _ K.exists_bands.choose_spec.choose_spec.2

/-- The class of the thickening determines an interior link up to isotopy. -/
theorem isIsotopic_of_linkClass_eq {W : Canon.Bordism S.toOther T.toOther}
    {L L' : Canon.FramedLink (Canon.collarModel 2) W.carrier} (hL : IsInterior L)
    (hL' : IsInterior L') (h : linkClass L = linkClass L') : L.IsIsotopic L' :=
  Quotient.exact ((otherClass_linkClass_of_isInterior W.orientation (by simp) hL).symm.trans
    ((congrArg (otherClass W.orientation (by simp)) h).trans
      (otherClass_linkClass_of_isInterior W.orientation (by simp) hL')))

/-- Any link whose thickening is isotopic to the framed link is isotopic to the link of cores and
widths. -/
theorem isIsotopic_toOtherLink (W : BordismB S T) {K : FramedLink (𝓡∂ (2 + 1)) W.carrier}
    {K' : FramedLink (Canon.collarModel 2) W.toOther.carrier}
    (hK' : (K' : Set W.toOther.carrier) = W.toOtherDiffeomorph '' (K : Set W.carrier))
    {L : Canon.FramedLink (Canon.collarModel 2) W.toOther.carrier} (hL : IsInterior L)
    (h : linkClass L = Quotient.mk (FramedLink.isotopySetoid _ _) K') :
    L.IsIsotopic (W.toOtherLink K) :=
  isIsotopic_of_linkClass_eq hL (W.isInterior_toOtherLink K)
    (h.trans (W.linkClass_toOtherLink K K' hK').symm)

namespace ExtendedBordismB

variable {M N : ExtendedSurface}

/-- An extended bordism with a framed link as a linked bordism of the other part of the library. -/
def toLinked (W : ExtendedBordismB M N) (K : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) :
    Canon.LinkedBordism M.toOther N.toOther where
  toWeightedBordism := W.toOtherWeighted
  link := W.toBordismB.toOtherLink K
  link_subset_interior := W.toBordismB.isInterior_toOtherLink K

/-- **Every linked bordism comes from an extended bordism with a link**, up to equivalence. -/
theorem exists_toLinked_isEquivalent (x : Canon.LinkedBordism M.toOther N.toOther) :
    ∃ (W : ExtendedBordismB M N) (K : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier),
      x.IsEquivalent (W.toLinked K) := by
  let W : ExtendedBordismB M N := ⟨BordismB.ofOther x.bordism, x.weight⟩
  set φ := roundTrip (S := M.surface) (T := N.surface) x.bordism
  let L : Canon.FramedLink (Canon.collarModel 2) W.toBordismB.toOther.carrier :=
    x.link.mapAt φ.injective fun _ _ => φ.isLocalDiffeomorph _
  have hL : IsInterior L := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := (Canon.FramedLink.image_mapAt _ _ _).subset hy
    exact ((φ.isLocalDiffeomorph z).isInteriorPoint_iff (by simp)).1
      (x.link_subset_interior hz)
  obtain ⟨K', hK'⟩ := Quotient.exists_rep (linkClass L)
  obtain ⟨K, hK⟩ := W.toBordismB.exists_framedLink_eq_preimage K'
  exact ⟨W, K, rfl, φ, isOrientationPreserving_roundTrip _, fun _ => .rfl, fun _ => .rfl,
    W.toBordismB.isIsotopic_toOtherLink hK hL hK'.symm⟩

end ExtendedBordismB

end BordismB
