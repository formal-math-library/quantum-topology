/-
Skeins of a thickened surface in a handlebody, read in the standard state space.
-/
import Canon.Bridge.Proofs.BHMV.HandlebodyClause
import Canon.Bridge.Proofs.Bordism.LinkImages
import Canon.Bridge.Proofs.GilmerMasbaum.EmptyLattice
import Canon.Bridge.Proofs.GilmerMasbaum.HandlebodyModel.StateSpace
import Canon.Bridge.Proofs.GilmerMasbaum.LatticeTransfer
import Canon.Bridge.Proofs.GilmerMasbaum.VLinkSpan
import Canon.Lemmas.Checks.PointStateSpace.HandlebodySkeins
import Canon.Lemmas.Skein.Embedding

/-!
# The vectors of the skeins of a thickened surface in the standard state space

Where a thickened surface is the interior of a handlebody filling and is diffeomorphic to the
standard open handlebody, the space of the boundary is the standard state space, the vectors of
skeins become those of their images, the span of the links coloured by powers of `v` becomes the
lattice, and vectors of the lattice pair integrally with outer links.

## Main results

* `WRT.exists_handlebodyModel`.
-/

open scoped Manifold ContDiff
open BordismB Set Function
open Canon (bhmvStateSpace standardHandlebodyUnion standardHandlebodyOrientation)
open Canon.Skein.SpaceBracket (spaceBracket)

noncomputable section

namespace WRT

open PointStateSpace Skein.OtherBridge

variable {p : ℕ} [hp : Fact p.Prime] {A : ℂˣ}
  {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : Manifold.Orientation (𝓡 2) F} {g : ℕ}

/-- **The standard model of the skeins of a handlebody.**  Let the thickened surface `F × ℝ` be
the interior of the handlebody filling `H` by `ι` and the standard open handlebody by `e`.  Then
the space of the boundary is the standard state space by a map `Θ`, the vector of a skein is `Θ`
of the standard vector of its image under `e`, the span of the links coloured by powers of `v` is
carried onto the lattice, and what the lattice gives pairs with outer links to elements of `O_p`. -/
theorem exists_handlebodyModel (hp₅ : 5 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {S E : ExtendedSurface} [IsEmpty E.surface.carrier] (H : ExtendedBordismB E S)
    (hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g))
    {ι : F × ℝ → H.toBordismB.carrier}
    (hι : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι) (hι' : Injective ι)
    (hιo : (Skein.thickenedOrientation o).Preserves H.toBordismB.orientation ι)
    (hιr : range ι = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ)
    (e : (F × ℝ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ standardHandlebodyUnion [g])
    (he : Canon.IsOrientationPreserving (Skein.thickenedOrientation o).toOther
      (standardHandlebodyOrientation [g]) e)
    {Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S)} (hΦ : IsSkeinVectorMap H Φ) :
    ∃ (Θ : bhmvStateSpace ℂ A [g] ≃ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S))
      (G : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ A →ₗ[ℂ] bhmvStateSpace ℂ A [g]),
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ)
        (hb : Skein.IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) b)
        (L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)), (L : Set (F × ℝ)) = Skein.bandSet b →
          G (Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ A L) =
            bhmvStateSpace.vector ℂ A
              (bandLink (isBandGerm_comp_diffeomorph hb.isBandGerm e))) ∧
      (∀ x, Φ (Skein.SkeinModule.map (Skein.thickenedOrientation o) H.toBordismB.orientation ℂ A ι
        x) = Θ (G x)) ∧
      (Canon.BHMVPlanar.vLattice (integralRing p A) A g).map
          (Θ.toLinearMap.restrictScalars (integralRing p A)) =
        lattice p A (BandedPoints.empty S) ∧
      ∀ (K : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (hK : Disjoint K.image (standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3)))),
        ∀ v ∈ lattice p A (BandedPoints.empty S),
          spaceBracket A (Canon.BHMVPlanar.outerPairing ℂ A K hK (Θ.symm v)) ∈
            integralRing p A := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hp3 : 3 ≤ p := by omega
  choose θ hθ using fun W =>
    ((Canon.exists_bhmv_tqft_proved _ hp3 A hA).1 W).exists
  -- the model of the interior
  let W := H.toBordismB.toOther.withEmptySource
  let X : Canon.WeightedBordism Canon.ExtendedSurface.empty S.toOther := ⟨W, H.weight⟩
  let d := H.toBordismB.toOtherDiffeomorph
  have hg : Canon.IsHandlebody g X.bordism.carrier := H.toBordismB.isHandlebody_toOther hH
  have : ConnectedSpace X.bordism.carrier := hg.connectedSpace
  have : ConnectedSpace S.toOther.surface.carrier :=
    X.bordism.connectedSpace_of_isHandlebody hg
  have : Nonempty S.surface.carrier := (inferInstance : Nonempty S.toOther.surface.carrier)
  let j : standardHandlebodyUnion [g] → X.bordism.carrier := fun u => d (ι (e.symm u))
  have hιh : Canon.IsOrientationPreserving (Skein.thickenedOrientation o).toOther
      H.toBordismB.orientation.toOther ι :=
    (Manifold.Orientation.preserves_toOther_iff _ _ _).2 hιo
  have hj : Canon.InteriorModel.IsModel X.bordism j := by
    refine ⟨fun u => ((e.symm.isLocalDiffeomorph u).comp _ _ (hι _)).comp _ _
      (d.isLocalDiffeomorph _), d.injective.comp (hι'.comp e.symm.injective), ?_, fun u => ?_⟩
    · rw [show range j = d '' range ι from (range_comp d (ι ∘ e.symm)).trans
          (congrArg _ (e.symm.surjective.range_comp ι)), hιr, ModelWithCorners.compl_boundary]
      ext z
      refine ⟨?_, fun hz => ⟨d.symm z, ?_, d.apply_symm_apply z⟩⟩
      · rintro ⟨w, hw, rfl⟩
        exact ((d.isLocalDiffeomorph w).isInteriorPoint_iff (by simp)).1 hw
      · exact ((d.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).2
          (by rw [d.apply_symm_apply]; exact hz)
    · have h1 : Canon.IsOrientationPreserving (standardHandlebodyOrientation [g])
          H.toBordismB.orientation.toOther (ι ∘ e.symm) :=
        hιh.comp he.symm_diffeomorph (hι.contMDiff.mdifferentiable (by simp))
          (e.symm.mdifferentiable (by simp))
      exact (H.toBordismB.isOrientationPreserving_toOtherDiffeomorph.comp h1
        (d.mdifferentiable (by simp))
        ((hι.contMDiff.comp e.symm.contMDiff).mdifferentiable (by simp))) u
  have : Nonempty (standardHandlebodyUnion [g]) := by
    obtain ⟨y⟩ : Nonempty S.toOther.surface.carrier := inferInstance
    have hy : X.bordism.outCollar (y, Canon.Manifold.halfLineMk 1) ∈ range j := by
      rw [hj.range_eq]
      refine (Canon.InteriorModel.outCollar_mem_interior_iff X.bordism y _).2 ?_
      rw [Canon.Manifold.halfLineCoord_mk]
      norm_num
    exact ⟨hy.choose⟩
  obtain ⟨Θ₀, k, hΘ₀, hpair⟩ := Canon.InteriorModel.exists_linearEquiv_stateSpace hj hp3 hA hθ
  obtain ⟨T, hmk, hTmap⟩ := exists_linearEquiv_map_connectedSpan hp3 hA hθ S
  -- the map of skeins
  obtain ⟨G₀, hG₀⟩ := exists_hom_diffeomorph_of_inverse (Skein.thickenedOrientation o) (by simp)
    ℂ A (fun _ _ _ h => exists_isKauffmanTriple_isInterior_of_isSkeinTriple _ h)
    (fun _ _ h => by
      obtain ⟨L, L', hL, e, e', hi, hi'⟩ := exists_isTrivialCircleExtension h
      exact ⟨L, L', hL, ⟨hi, hi'⟩, e, e'⟩) e he
  refine ⟨Θ₀.trans T, (Submodule.mkQ _).comp G₀, fun n b hb L hL => ?_, fun x => ?_, ?_,
    fun K hK v hv => ?_⟩
  · rw [LinearMap.comp_apply, hG₀ n b hb L hL]
    rfl
  · refine LinearMap.congr_fun (f := Φ.comp (Skein.SkeinModule.map ..))
      (g := (Θ₀.trans T).toLinearMap.comp ((Submodule.mkQ _).comp G₀))
      (Skein.SkeinModule.hom_ext _ ℂ A fun L => ?_) x
    obtain ⟨n, b, hb, hL⟩ := L.exists_bands
    have hb' : Skein.IsBandFamily (𝓡∂ (2 + 1)) fun i q => ι (b i q) :=
      hb.comp_of_preserves hι.contMDiff hι' hιo
    let M : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier :=
      ⟨Skein.bandSet fun i q => ι (b i q), _, _, hb', rfl⟩
    have hM : (M : Set H.toBordismB.carrier) = ι '' (L : Set (F × ℝ)) :=
      (Skein.bandSet_comp ι b).trans (congrArg (ι '' ·) hL.symm)
    let L' := bandLink (isBandGerm_comp_diffeomorph hb.isBandGerm e)
    have hiso : (Canon.InteriorModel.modelLink hj L').IsIsotopic
        (H.toBordismB.toOtherLink M) := by
      refine H.toBordismB.isIsotopic_toOtherLink_of_support hb' rfl ?_
      refine (Canon.FramedLink.support_map ..).trans ?_
      rw [support_bandLink_comp hb.isBandGerm hb'.isBandGerm
          (fun _ _ => hι.contMDiff.mdifferentiable (by simp) _),
        support_bandLink_comp hb.isBandGerm (isBandGerm_comp_diffeomorph hb.isBandGerm e)
          (fun _ _ => e.mdifferentiable (by simp) _),
        Canon.image_image_tangentMap (fun v _ => hι.contMDiff.mdifferentiable (by simp) _)
          (fun v _ => d.mdifferentiable (by simp) _)]
      refine (Canon.image_image_tangentMap (fun v _ => e.mdifferentiable (by simp) _)
        (fun v _ => hj.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) _)).trans ?_
      rw [show j ∘ e = d ∘ ι from funext fun u => congrArg (fun z => d (ι z))
        (e.symm_apply_apply u)]
      rfl
    have hLt := (isTangle_empty_outCollar_iff H (M : Set _)).2 ⟨M, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hG₀ n b hb L hL,
      LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      hΦ.apply_map_mk hι.contMDiff hι' hιo L (hM ▸ hLt)]
    refine Eq.trans ?_ (congrArg T (hΘ₀ L')).symm
    have hinv : ∀ {W W'}, Canon.LinkedBordism.IsEquivalent W W' → θ W = θ W' :=
      fun {W W'} h => Canon.LinkedBordism.thetaValue_congr hp3 hA hθ h
    rw [Canon.bhmvSpace.vector_congr hinv (X.isEquivalent_withLink hiso _
      (fun i t => H.toBordismB.isInterior_toOtherLink M _
        ((H.toBordismB.toOtherLink M).proj_band_mem_image i t)))]
    refine Eq.trans ?_ (hmk E ‹_› H M hLt).symm
    congr 1
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext hM.symm))))
  · rw [← hTmap, ← Canon.InteriorModel.map_vLattice_eq hp2 hA hθ hj (coe_mem_integralRing hp2 hA)
      I_mem_integralRing Θ₀.toLinearMap hΘ₀, ← Submodule.map_comp]
    rfl
  · obtain ⟨y, hy, hval⟩ := hpair K hK
    set C := Canon.LinkDiagram.so3Eta p A * Canon.LinkDiagram.bhmvKappa p A ^ k with hC
    have hη : eta p A ≠ 0 := by
      rw [eta_eq_so3Eta]
      exact Canon.LinkDiagram.eta_ne_zero hA hp3
    have hκ : kappa p A ≠ 0 := by
      rw [kappa_eq_bhmvKappa]
      exact Canon.LinkDiagram.bhmvKappa_ne_zero hA hp3
    have : ConnectedSpace S.surface.carrier := ‹ConnectedSpace S.toOther.surface.carrier›
    rw [lattice_eq_span_connected] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨⟨E', hE'⟩, N, L, hL⟩, hN, rfl⟩ := hv
      obtain ⟨L', rfl⟩ := (isTangle_empty_outCollar_iff N L).1 hL
      rw [← hmk E' hE' N L' hL]
      obtain ⟨E₁, E₂, Z, LZ, hz, hZ⟩ :=
        exists_isExtendedValue_comp hp3 hA hθ (fillingLinked N L') y
      have hc : ConnectedSpace Z.toBordismB.carrier := hZ
        (N.toBordismB.toOtherDiffeomorph.surjective.connectedSpace
          N.toBordismB.toOtherDiffeomorph.continuous) hy
      obtain ⟨r, hr, hre⟩ := KirbyColour.exists_eq_eta_mul_of_isExtendedValue hA hp2
        (coe_mem_integralRing hp2 hA) I_mem_integralRing hc hz
      have h := hval (Θ₀.symm (Canon.bhmvSpace.vector θ (fillingLinked N L')))
      rw [LinearEquiv.apply_symm_apply, Canon.bhmvSpace.evaluate_vector, hre, hC,
        ← eta_eq_so3Eta, ← kappa_eq_bhmvKappa, mul_assoc] at h
      rw [show (Θ₀.trans T).symm (T (Canon.bhmvSpace.vector θ (fillingLinked N L'))) =
        Θ₀.symm (T.symm (T (Canon.bhmvSpace.vector θ (fillingLinked N L')))) from rfl,
        LinearEquiv.symm_apply_apply]
      have h' := mul_left_cancel₀ hη h
      rw [show spaceBracket A (Canon.BHMVPlanar.outerPairing ℂ A K hK
          (Θ₀.symm (Canon.bhmvSpace.vector θ (fillingLinked N L')))) = kappa p A ^ (-k) * r by
        rw [h', zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ hκ)]]
      exact mul_mem (kappa_zpow_mem_integralRing hp2 hA _) hr
    | zero => simp
    | add u w _ _ hu hw => simp only [map_add]; exact add_mem hu hw
    | smul r v _ hv =>
      rw [show r • v = (r : ℂ) • v from rfl, map_smul, map_smul, map_smul, smul_eq_mul]
      exact mul_mem r.2 hv

end WRT

end
