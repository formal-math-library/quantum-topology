/-
The transfer of the skein algebra of a planar surface to the standard state space.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.HandlebodyModel.SkeinVectors
import Canon.Bridge.Proofs.GilmerMasbaum.StackingProduct
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Other.Proofs.Lemmas.Skein.ModelReduction
import Canon.WRT.IntegralLattice.Proofs.SkeinVectorMap

/-!
# Transfer to the standard handlebody

A diffeomorphism `ψ` of a surface onto the planar region with `g` holes, times the increasing
reparametrisation of the line by the unit interval, is a diffeomorphism of the thickened surface
onto the standard open handlebody.  It carries the skein algebra of the surface to the state space
of the handlebody, products by stacking to the product of the state space, and, where the
thickened surface is the interior of a handlebody filling, the vectors of skeins factor through it
and the span of the links coloured by powers of `v` becomes the lattice.

## Main definitions

* `Canon.BHMVPlanar.transferMap ψ`: the diffeomorphism;
* `Canon.BHMVPlanar.transferVector A o ψ hψ`: the vector of a skein of the surface.

## Main results

* `Canon.BHMVPlanar.transferVector_mk`: its value on a link;
* `Canon.BHMVPlanar.transferVector_mul`, `Canon.BHMVPlanar.transferVector_one`;
* `WRT.exists_handlebodyTransfer`: the vectors of skeins and the lattice.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open _root_.Skein.OtherBridge
open Skein.Torus (planeManifoldOrientation)

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {g : ℕ}
  (ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion g)

/-- The thickened surface as the open standard handlebody: `ψ` on the surface and the increasing
reparametrisation of the line by the unit interval. -/
def transferMap : (F × ℝ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ standardHandlebodyUnion [g] where
  toFun p := thickenedRegionMap g (ψ p.1, (toThickening p).2)
  invFun x := fromThickening (ψ.symm (thickenedRegionInv g x).1, (thickenedRegionInv g x).2)
  left_inv p := by
    simp only [leftInverse_thickenedRegionInv g _, Diffeomorph.symm_apply_apply]
    exact fromThickening_toThickening p
  right_inv x := by
    simp only [toThickening_fromThickening]
    rw [show (fromThickening (ψ.symm (thickenedRegionInv g x).1,
      (thickenedRegionInv g x).2)).1 = ψ.symm (thickenedRegionInv g x).1 from rfl,
      Diffeomorph.apply_symm_apply]
    exact rightInverse_thickenedRegionInv g x
  contMDiff_toFun := (contMDiff_thickenedRegionMap g).comp
    ((ψ.contMDiff.comp contMDiff_fst).prodMk (contMDiff_snd.comp contMDiff_toThickening))
  contMDiff_invFun := contMDiff_fromThickening.comp
    ((ψ.symm.contMDiff.comp (contMDiff_fst.comp (contMDiff_thickenedRegionInv g))).prodMk
      (contMDiff_snd.comp (contMDiff_thickenedRegionInv g)))

variable [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F)
  (hψ : IsOrientationPreserving o.toOther (planeManifoldOrientation.restrict (planarRegion g)) ψ)
include hψ

/-- The diffeomorphism preserves orientation. -/
theorem isOrientationPreserving_transferMap :
    IsOrientationPreserving (_root_.Skein.thickenedOrientation o).toOther
      (standardHandlebodyOrientation [g]) (transferMap ψ) :=
  ((isOrientationPreserving_thickenedRegionMap g).comp
    ((Skein.isOrientationPreserving_thicken ψ.contMDiff hψ).comp
      (isOrientationPreserving_toThickening o)
      ((Skein.contMDiff_thicken ψ.contMDiff).mdifferentiable (by simp))
      (contMDiff_toThickening.mdifferentiable (by simp)))
    ((contMDiff_thickenedRegionMap g).mdifferentiable (by simp))
    (((Skein.contMDiff_thicken ψ.contMDiff).comp contMDiff_toThickening).mdifferentiable
      (by simp)) :)

variable [T2Space F]

/-- The vector in the standard state space of a skein of the surface. -/
def transferVector (A : ℂˣ) :
    _root_.Skein.SkeinAlgebra o ℂ A →ₗ[ℂ] bhmvStateSpace ℂ A [g] :=
  have : SecondCountableTopology F := ψ.toHomeomorph.secondCountableTopology
  (regionState g ℂ A).comp
    (((skeinAlgebraEquiv ℂ A o finrank_euclideanSpace_fin).symm.trans
      (SkeinAlgebra.mapEquiv ℂ A ψ.contMDiff ψ.symm.contMDiff hψ ψ.symm_apply_apply
        ψ.apply_symm_apply)).toAlgHom.toLinearMap)

/-- The vector of a product is the product of the vectors. -/
theorem transferVector_mul (A : ℂˣ) (x y : _root_.Skein.SkeinAlgebra o ℂ A) :
    transferVector ψ o hψ A (x * y) =
      stateMul g ℂ A (transferVector ψ o hψ A x) (transferVector ψ o hψ A y) := by
  simp only [transferVector, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
    stateMul_regionState]

/-- The vector of the unit is that of the unit of the planar region. -/
theorem transferVector_one (A : ℂˣ) :
    transferVector ψ o hψ A 1 = regionState g ℂ A 1 := by
  simp only [transferVector, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one]

/-- The vector of a link is that of its image in the standard handlebody. -/
theorem transferVector_mk (A : ℂˣ) (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ)
    (hb : _root_.Skein.IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) b)
    (L : _root_.Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hL : (L : Set (F × ℝ)) = _root_.Skein.bandSet b) :
    transferVector ψ o hψ A
        (_root_.Skein.SkeinModule.mk (_root_.Skein.thickenedOrientation o) ℂ A L) =
      bhmvStateSpace.vector ℂ A
        (bandLink (isBandGerm_comp_diffeomorph hb.isBandGerm (transferMap ψ))) := by
  have : SecondCountableTopology F := ψ.toHomeomorph.secondCountableTopology
  set B := bandLink hb.isBandGerm
  set K := B.map contMDiff_toThickening toThickening_injective
    (isOrientationPreserving_toThickening o).injective_mfderiv
  have hK : thickeningClass K = Quotient.mk _ L := by
    have hgerm : IsGermOf (K.map contMDiff_fromThickening fromThickening_injective
        (injective_mfderiv_fromThickening (I := 𝓡 2))) fun i => b i := by
      have h := ((isGermOf_bandLink hb.isBandGerm).map contMDiff_toThickening
        toThickening_injective (isOrientationPreserving_toThickening o).injective_mfderiv).map
          contMDiff_fromThickening fromThickening_injective
          (injective_mfderiv_fromThickening (I := 𝓡 2))
      have he : (fun i => fromThickening ∘ (toThickening ∘ b i)) = fun i => b i := by
        funext i q
        exact fromThickening_toThickening _
      exact he ▸ h
    rw [thickeningClass, linkClass_eq_germClass hgerm]
    exact germClass_eq_of_isBandFamily hb L hL
  have hmk : (skeinAlgebraEquiv ℂ A o finrank_euclideanSpace_fin).symm
      (_root_.Skein.SkeinModule.mk (_root_.Skein.thickenedOrientation o) ℂ A L) =
        SkeinAlgebra.mk o.toOther ℂ A K :=
    (AlgEquiv.symm_apply_eq _).2 (skeinAlgebraEquiv_mk ℂ A o _ K L hK).symm
  simp only [transferVector, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply]
  rw [hmk]
  show regionState g ℂ A (SkeinAlgebra.inducedMap ℂ A ψ.contMDiff ψ.injective hψ
    (SkeinAlgebra.mk o.toOther ℂ A K)) = _
  rw [SkeinAlgebra.inducedMap_mk, regionState, LinearMap.comp_apply, regionSkein_mk]
  refine congrArg (Submodule.mkQ _) (SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_support_eq ?_))
  have hto := contMDiff_toThickening (I := 𝓡 2) (F := F)
  have hth := Skein.contMDiff_thicken ψ.contMDiff
  rw [FramedLink.support_map, FramedLink.support_map, FramedLink.support_map,
    image_image_tangentMap (fun v _ => hto.mdifferentiable (by simp) _)
      (fun v _ => hth.mdifferentiable (by simp) _),
    image_image_tangentMap (fun v _ => (hth.comp hto).mdifferentiable (by simp) _)
      (fun v _ => (contMDiff_thickenedRegionMap g).mdifferentiable (by simp) _),
    ← map_bandLink hb.isBandGerm (transferMap ψ).contMDiff (transferMap ψ).injective
      (isOrientationPreserving_transferMap ψ o hψ).injective_mfderiv
      (isBandGerm_comp_diffeomorph hb.isBandGerm (transferMap ψ)),
    FramedLink.support_map]
  rfl

end Canon.BHMVPlanar

namespace WRT

open PointStateSpace BordismB Skein.OtherBridge
open Canon (bhmvStateSpace)
open Canon.BHMVPlanar (transferVector transferMap vLattice)
open Canon.Skein.SpaceBracket (spaceBracket)

variable {p : ℕ} [hp : Fact p.Prime] {A : ℂˣ}
  {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : Manifold.Orientation (𝓡 2) F} {g : ℕ}

/-- **Transfer to the standard handlebody.**  Where the thickened surface is the interior of a
handlebody filling and the surface is the planar region, the vectors of skeins are the standard
vectors of their transfers, read in the space of the boundary by a map that carries the span of
the links coloured by powers of `v` onto the lattice and vectors of the lattice to integral
pairings. -/
theorem exists_handlebodyTransfer (hp₅ : 5 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {S E : ExtendedSurface} [IsEmpty E.surface.carrier] (H : ExtendedBordismB E S)
    (hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g))
    {ι : F × ℝ → H.toBordismB.carrier}
    (hι : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι) (hι' : Injective ι)
    (hιo : (Skein.thickenedOrientation o).Preserves H.toBordismB.orientation ι)
    (hιr : range ι = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ)
    (ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ Canon.BHMVPlanar.planarRegion g)
    (hψ : Canon.IsOrientationPreserving o.toOther
      (Canon.Skein.Torus.planeManifoldOrientation.restrict (Canon.BHMVPlanar.planarRegion g)) ψ) :
    ∃ (Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
        PointStateSpace p A (BandedPoints.empty S))
      (Θ : bhmvStateSpace ℂ A [g] ≃ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S)),
      IsSkeinVectorMap H Φ ∧
      (∀ x, Φ (Skein.SkeinModule.map (Skein.thickenedOrientation o) H.toBordismB.orientation ℂ A ι
        x) = Θ (transferVector ψ o hψ A x)) ∧
      (vLattice (integralRing p A) A g).map
          (Θ.toLinearMap.restrictScalars (integralRing p A)) =
        lattice p A (BandedPoints.empty S) ∧
      ∀ (K : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (hK : Disjoint K.image
          (Canon.standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3)))),
        ∀ v ∈ lattice p A (BandedPoints.empty S),
          spaceBracket A (Canon.BHMVPlanar.outerPairing ℂ A K hK (Θ.symm v)) ∈
            integralRing p A := by
  obtain ⟨Φ, hΦ⟩ := exists_isSkeinVectorMap (p := p) (by omega)
    (orderOf_units.symm.trans hA.eq_orderOf.symm) H hH
  obtain ⟨Θ, G, hG, hΘG, hlat, hint⟩ := exists_handlebodyModel hp₅ hA H hH hι hι' hιo hιr
    (transferMap ψ) (Canon.BHMVPlanar.isOrientationPreserving_transferMap ψ o hψ) hΦ
  have hG' : G = transferVector ψ o hψ A := Skein.SkeinModule.hom_ext _ ℂ A fun L => by
    obtain ⟨n, b, hb, hL⟩ := L.exists_bands
    rw [hG n b hb L hL, Canon.BHMVPlanar.transferVector_mk ψ o hψ A n b hb L hL]
  exact ⟨Φ, Θ, hΦ, fun x => hG' ▸ hΘG x, hlat, hint⟩

end WRT

end
