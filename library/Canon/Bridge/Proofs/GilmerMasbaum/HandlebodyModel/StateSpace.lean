/-
The space of the surface of a modelled filling as the state space of the standard handlebody.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.HandlebodyModel.ExteriorTest

/-!
# The state space of a modelled filling

For a filling of a connected surface whose interior is modelled on standard handlebodies, the
space of the surface is the state space of the handlebodies, a link going to the vector of its
image, and the pairings with outer links are, up to one constant `η κ ^ k`, the values of
connected tests.

## Main results

* `Canon.InteriorModel.exists_linearEquiv_stateSpace`.
-/

noncomputable section

open Set Function Topology
open Canon.Manifold
open Canon.Skein.SpaceBracket (spaceBracket)
open scoped Manifold ContDiff

namespace Canon.InteriorModel

variable {genera : List ℕ} {S : ExtendedSurface}
  {H : WeightedBordism ExtendedSurface.empty S} [Nonempty (standardHandlebodyUnion genera)]
  {j : standardHandlebodyUnion genera → H.bordism.carrier}

/-- The image of a link of the handlebodies in the filling. -/
def modelLink (hj : IsModel H.bordism j) (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) :
    FramedLink (collarModel 2) H.bordism.carrier :=
  L.map hj.isLocalDiffeomorph.contMDiff hj.injective hj.isOrientationPreserving.injective_mfderiv

omit [Nonempty (standardHandlebodyUnion genera)] in
theorem modelLink_mem_interior (hj : IsModel H.bordism j)
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) (i t) :
    ((modelLink hj L).band i t).proj ∈ (collarModel 2).interior H.bordism.carrier := by
  have h : ((modelLink hj L).band i t).proj ∈ (modelLink hj L).image :=
    (modelLink hj L).proj_band_mem_image i t
  unfold modelLink at h
  rw [FramedLink.image_map] at h
  obtain ⟨x, -, hx⟩ := h
  rw [← hj.range_eq]
  exact ⟨x, hx⟩

variable (hj : IsModel H.bordism j) {p₀ : standardHandlebodyUnion genera}
  (hp₀ : p₀ ∉ range (collar j))

/-- The handlebodies below the height of coordinate three. -/
def deep : TopologicalSpace.Opens (standardHandlebodyUnion genera) :=
  ⟨(collar j '' (univ ×ˢ Ici (StandardPair.height (Real.log 3))))ᶜ,
    (hj.isBoundaryCollar.isClosed_image_Ici _).isOpen_compl⟩

theorem deep_mem_lowerPart (v : deep hj) :
    ((v : standardHandlebodyUnion genera) : EuclideanSpace ℝ (Fin 3)) ∈
      IsBoundaryCollar.lowerPart (collar j) (StandardPair.height 0) :=
  ⟨v, fun h => v.2 (image_mono (prod_mono Subset.rfl fun _ hu =>
    ((StandardPair.height_le_iff.2 (Real.log_nonneg (by norm_num))).trans_lt hu).le) h), rfl⟩

theorem disjoint_outerLink_deep (K : FramedLink (collarModel 2) (exterior hj hp₀).Space)
    {hK hK0} : Disjoint (outerLink hj hp₀ K hK hK0).image
      (range (Subtype.val ∘ (Subtype.val : deep hj → standardHandlebodyUnion genera))) :=
  (disjoint_outerLink_lowerPart hj hp₀ K).mono_right (range_subset_iff.2 (deep_mem_lowerPart hj))

/-- Every link of the handlebodies is isotopic to one below the height of coordinate three. -/
theorem exists_deep_isIsotopic (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) :
    ∃ M : FramedLink (𝓡 3) (deep hj), L.IsIsotopic (M.map contMDiff_subtype_val
      Subtype.val_injective (ManifoldOrientation.isOrientationPreserving_restrict
        (standardHandlebodyOrientation genera) (deep hj)).injective_mfderiv) := by
  obtain ⟨push, hpush, hinj, himm, h0, -, hdis, -, -⟩ :=
    hj.isBoundaryCollar.exists_push (StandardPair.height (Real.log 3))
  have h1 : ContMDiff (𝓡 3) (𝓡 3) ∞ (push 1) :=
    hpush.comp (contMDiff_const.prodMk contMDiff_id)
  have hiso := L.isotopyStep_map_family hpush hinj himm h0 rfl contMDiff_id h1
    Function.injective_id (hinj 1) (fun x => by rw [mfderiv_id]; exact Function.injective_id)
    (himm 1)
  rw [FramedLink.map_id_eq] at hiso
  obtain ⟨M, hM⟩ := (L.map h1 (hinj 1) (himm 1)).exists_map_subtypeVal_eq (deep hj) (by
    rw [FramedLink.image_map]
    rintro _ ⟨z, -, rfl⟩
    exact fun h => disjoint_left.1 hdis (mem_range_self z) h)
  exact ⟨M, by rw [hM]; exact .rel _ _ hiso⟩

/-- The space of a deep link in space: the inclusion of the deep part in space. -/
theorem isOrientationPreserving_deep :
    IsOrientationPreserving ((standardHandlebodyOrientation genera).restrict (deep hj))
      (standardOrientation 3)
      (Subtype.val ∘ (Subtype.val : deep hj → standardHandlebodyUnion genera)) :=
  (isOrientationPreserving_standardHandlebodyOrientation genera).comp
    (ManifoldOrientation.isOrientationPreserving_restrict _ _)
    (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
    (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))

variable {p : ℕ} {a : ℂˣ}
  {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}

/-- The union in space of a deep link and of a link of the exterior, as a skein of space, linear
in the deep link. -/
def pairSkein (K : FramedLink (collarModel 2) (exterior hj hp₀).Space)
    (hK : ∀ i t, (K.band i t).proj ∈ (collarModel 2).interior (exterior hj hp₀).Space)
    (hK0 : ∀ i t, (exterior hj hp₀).val (K.band i t).proj ≠ 0) :
    SkeinModule ((standardHandlebodyOrientation genera).restrict (deep hj)) ℂ a →ₗ[ℂ]
      SkeinModule (standardOrientation 3) ℂ a :=
  SkeinModule.unionMap ℂ a (contMDiff_subtype_val.comp contMDiff_subtype_val)
    (Subtype.val_injective.comp Subtype.val_injective) (isOrientationPreserving_deep hj)
    (outerLink hj hp₀ K hK hK0) (disjoint_outerLink_deep hj hp₀ K)

variable (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
  (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
include hp ha hθ

/-- The value of the exterior with a link against a deep link is `η κ ^ k` times the bracket of
their union in space. -/
theorem exists_evaluate_eq_bracket :
    ∃ k : ℤ, ∀ (K : FramedLink (collarModel 2) (exterior hj hp₀).Space) (hK hK0)
      (M : FramedLink (𝓡 3) (deep hj)),
      bhmvSpace.evaluate θ ((exteriorTest hj hp₀ 0).withLink K hK)
          (bhmvSpace.vector θ (H.withLink (modelLink hj (M.map contMDiff_subtype_val
            Subtype.val_injective (ManifoldOrientation.isOrientationPreserving_restrict
              (standardHandlebodyOrientation genera) (deep hj)).injective_mfderiv))
            (modelLink_mem_interior hj _))) =
        LinkDiagram.so3Eta p a * LinkDiagram.bhmvKappa p a ^ k *
          spaceBracket a (pairSkein hj hp₀ K hK hK0 (SkeinModule.mk _ ℂ a M)) := by
  have hinv : ∀ {W W'}, LinkedBordism.IsEquivalent W W' → θ W = θ W' :=
    fun {W W'} h => LinkedBordism.thetaValue_congr hp ha hθ h
  obtain ⟨ψ, hψo, hψc, hψv⟩ := exists_diffeomorph_filling hj hp₀
  let F : WeightedBordism ExtendedSurface.empty S := ⟨filling hj hp₀, H.weight⟩
  let ψ' : H.bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ F.bordism.carrier := ψ
  have : ConnectedSpace orientedSphereThree.carrier := Subtype.connectedSpace
    (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      zero_le_one)
  obtain ⟨Φ, hΦ, -⟩ := orientedSphereThree.exists_pairFunctional hp ha
  refine ⟨(F.comp (exteriorTest hj hp₀ 0)).weight, fun K hK hK0 M => ?_⟩
  set L := modelLink hj (M.map contMDiff_subtype_val Subtype.val_injective
    (ManifoldOrientation.isOrientationPreserving_restrict
      (standardHandlebodyOrientation genera) (deep hj)).injective_mfderiv) with hL
  have hLi : ∀ i t, (L.band i t).proj ∈ (collarModel 2).interior H.bordism.carrier :=
    modelLink_mem_interior hj _
  let N : FramedLink (collarModel 2) F.bordism.carrier :=
    L.map ψ'.contMDiff ψ'.injective hψo.injective_mfderiv
  have hNi : ∀ i t, (N.band i t).proj ∈ (collarModel 2).interior F.bordism.carrier := fun i t => by
    have h : (N.band i t).proj ∈ N.image := N.proj_band_mem_image i t
    rw [FramedLink.image_map] at h
    obtain ⟨x, hx, hxe⟩ := h
    rw [← hxe]
    obtain ⟨i', t', rfl⟩ := FramedLink.mem_image.1 hx
    exact ((ψ'.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1 (hLi i' t')
  have he : (H.withLink L hLi).IsEquivalent (F.withLink N hNi) :=
    LinkedBordism.isEquivalent_of_support_eq rfl ψ' hψo
      (fun x => isEmptyElim (show (ClosedOrientedManifold.empty 2).carrier from x)) hψc
      (FramedLink.support_map L ψ'.contMDiff ψ'.injective hψo.injective_mfderiv).symm
  rw [bhmvSpace.vector_congr hinv he, bhmvSpace.evaluate_vector]
  -- the union on the sphere
  set e := farShift (p₀ : EuclideanSpace ℝ (Fin 3))
  set u : deep hj → EuclideanSpace ℝ (Fin 3) := fun v =>
    ((v : standardHandlebodyUnion genera) : EuclideanSpace ℝ (Fin 3))
  have hu : ContMDiff (𝓡 3) (𝓡 3) ∞ u := contMDiff_subtype_val.comp contMDiff_subtype_val
  set U := (M.map hu (Subtype.val_injective.comp Subtype.val_injective)
    (isOrientationPreserving_deep hj).injective_mfderiv).union (outerLink hj hp₀ K hK hK0)
      (M.disjoint_image_map _ _ _ (disjoint_outerLink_deep hj hp₀ K)) with hU
  let sh : EuclideanSpace ℝ (Fin 3) → orientedSphereThree.carrier := e
  have hsh : ContMDiff (𝓡 3) (𝓡 3) ∞ sh := contMDiff_farShift _
  have hshi : Injective sh := injective_farShift _
  have hsho : IsOrientationPreserving (standardOrientation 3) orientedSphereThree.orientation sh :=
    isOrientationPreserving_farShift _
  set X := U.map hsh hshi hsho.injective_mfderiv
  have hb : ∀ v, MDifferentiableAt (collarModel 2) (𝓡 3) (body hj hp₀).val v := fun v =>
    ((body hj hp₀).contMDiff_val v).mdifferentiableAt (by simp)
  refine (EmbeddedDomain.theta_comp_filling hθ hΦ (exterior hj hp₀)
    (isOrientationPreserving_exterior hj hp₀) (zero_mem_exterior hj hp₀)
    (zero_notMem_range_exterior hj hp₀) H.weight 0 N hNi K hK X ?_).trans ?_
  · refine Eq.trans ?_ (FramedLink.support_map ..).symm
    rw [hU, FramedLink.support_union, image_union, FramedLink.support_map,
      show (outerLink hj hp₀ K hK hK0).support = tangentMap (collarModel 2) (𝓡 3)
        (outerMap hj hp₀) '' K.support from FramedLink.support_mapAt K _ _]
    congr 1
    · have hfe : (Tie.farPoint ∘ (body hj hp₀).val) ∘ ψ ∘ j ∘
          (Subtype.val : deep hj → standardHandlebodyUnion genera) = sh ∘ u :=
        funext fun v => congrArg Tie.farPoint (hψv v.1 v.2)
      have hj' := hj.isLocalDiffeomorph.contMDiff.comp
        (contMDiff_subtype_val (n := ∞) (I := 𝓡 3) (U := deep hj))
      have hNs : N.support = tangentMap (𝓡 3) (collarModel 2) (ψ' ∘ j ∘
          (Subtype.val : deep hj → standardHandlebodyUnion genera)) '' M.support :=
        (FramedLink.support_map L ψ'.contMDiff ψ'.injective hψo.injective_mfderiv).trans
          ((congrArg (tangentMap (collarModel 2) (collarModel 2) ψ' '' ·)
            (((FramedLink.support_map ..).trans
              (congrArg (tangentMap (𝓡 3) (collarModel 2) j '' ·)
                (FramedLink.support_map ..))).trans
              (image_image_tangentMap
                (fun v _ => contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _)
                (fun v _ => hj.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) _)))).trans
            (image_image_tangentMap (fun v _ => hj'.mdifferentiable (by simp) _)
              (fun v _ => ψ'.mdifferentiable (by simp) _)))
      exact (congrArg (tangentMap (collarModel 2) (𝓡 3)
          (Tie.farPoint ∘ (body hj hp₀).val) '' ·) hNs).trans
        ((image_image_tangentMap
          (fun v _ => (ψ'.contMDiff.comp hj').mdifferentiable (by simp) _)
          (fun v _ => (Tie.isLocalDiffeomorph_farPoint.mdifferentiable (by simp) _).comp _
            (hb _))).trans
          ((congrArg (fun f => tangentMap (𝓡 3) (𝓡 3) f '' M.support) hfe).trans
            (image_image_tangentMap (fun v _ => hu.mdifferentiable (by simp) _)
              (fun v _ => hsh.mdifferentiable (by simp) _)).symm))
    · rw [image_image]
      refine image_congr fun v hv => ?_
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv |>.imp fun i h => h
      have hloc := isLocalDiffeomorphAt_outerMap hj hp₀ (hK i t) (hK0 i t)
      refine Eq.trans ?_ (tangentMap_comp_at _ (hsh.mdifferentiable (by simp) _)
        (hloc.mdifferentiableAt (by simp)))
      have hev : toSphereThree ∘ (exterior hj hp₀).val =ᶠ[𝓝 (K.band i t).proj]
          e ∘ outerMap hj hp₀ := by
        filter_upwards [(isOpen_ne.preimage (exterior hj hp₀).continuous_val).mem_nhds
          (hK0 i t)] with w hw
        show toSphereThree _ = Tie.farPoint (Tie.inversion _ + _ - _)
        rw [add_sub_cancel_right, Tie.farPoint_inversion hw]
      exact Bundle.TotalSpace.ext hev.eq_of_nhds
        (heq_of_eq (congrFun (congrArg DFunLike.coe hev.mfderiv_eq) _))
  -- linear functionals of space
  have hlink : pairSkein hj hp₀ K hK hK0 (SkeinModule.mk _ ℂ a M) =
      SkeinModule.mk (standardOrientation 3) ℂ a U := SkeinModule.unionMap_mk ..
  obtain ⟨r, hr⟩ := BHMVPlanar.spanSpace ℂ a U
  have hX : SkeinModule.mk orientedSphereThree.orientation ℂ a X =
      r • SkeinModule.mk orientedSphereThree.orientation ℂ a
        ((FramedLink.emptyLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))).map hsh hshi
          hsho.injective_mfderiv) := by
    rw [← SkeinModule.map_mk hsh hshi hsho U,
      ← SkeinModule.map_mk hsh hshi hsho (FramedLink.emptyLink _ _), hr, map_smul]
  obtain ⟨L₀, hL₀, hv⟩ := orientedSphereThree_isPairValue_empty hp ha
  have h0 : Φ (SkeinModule.mk orientedSphereThree.orientation ℂ a
      ((FramedLink.emptyLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))).map hsh hshi
        hsho.injective_mfderiv)) = LinkDiagram.so3Eta p a := by
    rw [hΦ L₀ _ hv]
    refine congrArg Φ (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_))
    rw [hL₀, FramedLink.support_map]
    exact image_eq_empty.2 (iUnion_eq_empty.2 fun i => Fin.elim0 i)
  rw [hX, map_smul, smul_eq_mul, h0, hlink, hr, map_smul, smul_eq_mul,
    Skein.SpaceBracket.spaceBracket_empty, mul_one]
  show LinkDiagram.bhmvKappa p a ^ (F.comp (exteriorTest hj hp₀ 0)).weight *
      (r * LinkDiagram.so3Eta p a) =
    LinkDiagram.so3Eta p a * LinkDiagram.bhmvKappa p a ^ (F.comp (exteriorTest hj hp₀ 0)).weight * r
  ring

/-- **The space of a modelled filling is the state space of the handlebodies.**  A link goes to
the vector of its image, and the bracket with an outer link is, up to one constant `η κ ^ k`, the
value of a connected test. -/
theorem exists_linearEquiv_stateSpace [ConnectedSpace S.surface.carrier]
    [ConnectedSpace H.bordism.carrier] :
    ∃ (Θ : bhmvStateSpace ℂ a genera ≃ₗ[ℂ] bhmvSpace θ S) (k : ℤ),
      (∀ L : FramedLink (𝓡 3) (standardHandlebodyUnion genera),
        Θ (bhmvStateSpace.vector ℂ a L) =
          bhmvSpace.vector θ (H.withLink (modelLink hj L) (modelLink_mem_interior hj L))) ∧
      ∀ (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (hK : Disjoint K.image (standardHandlebodyUnion genera : Set (EuclideanSpace ℝ (Fin 3)))),
        ∃ y : LinkedBordism S ExtendedSurface.empty, ConnectedSpace y.bordism.carrier ∧
          ∀ v, bhmvSpace.evaluate θ y (Θ v) =
            LinkDiagram.so3Eta p a * LinkDiagram.bhmvKappa p a ^ k *
              spaceBracket a (BHMVPlanar.outerPairing ℂ a K hK v) := by
  have hinv : ∀ {W W'}, LinkedBordism.IsEquivalent W W' → θ W = θ W' :=
    fun {W W'} h => LinkedBordism.thetaValue_congr hp ha hθ h
  have huniq : ∀ (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty) x y,
      W.IsThetaValue p a x → W.IsThetaValue p a y → x = y := fun W x y =>
    LinkedBordism.IsThetaValue.unique fun A hA L s t hs ht => by
      obtain ⟨Φ, hΦ, -⟩ := A.exists_pairFunctional hp ha
      exact (hΦ L s hs).trans (hΦ L t ht).symm
  have hlin : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
      ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) A.carrier) v,
        A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K) := fun A _ =>
    (A.exists_pairFunctional hp ha).imp fun _ h => h.1
  have : Nonempty S.surface.carrier := inferInstance
  obtain ⟨p₀, hp₀⟩ := StandardPair.exists_notMem_range hj.isBoundaryCollar
  obtain ⟨k, hk⟩ := exists_evaluate_eq_bracket hj hp₀ hp ha hθ
  set C := LinkDiagram.so3Eta p a * LinkDiagram.bhmvKappa p a ^ k
  have hC : C ≠ 0 := mul_ne_zero (LinkDiagram.eta_ne_zero ha hp)
    (zpow_ne_zero _ (LinkDiagram.bhmvKappa_ne_zero ha hp))
  -- the skein vector of the handlebodies
  obtain ⟨q₀, hq₀⟩ := H.exists_skeinVector hθ (fun _ _ h => hinv h) hlin
  set jmap := SkeinModule.map (I := 𝓡 3) (J := collarModel 2) ℂ a
    hj.isLocalDiffeomorph.contMDiff hj.injective hj.isOrientationPreserving
  let q : SkeinModule (standardHandlebodyOrientation genera) ℂ a →ₗ[ℂ] bhmvSpace θ S :=
    q₀.comp jmap
  have hq : ∀ L, q (SkeinModule.mk _ ℂ a L) =
      bhmvSpace.vector θ (H.withLink (modelLink hj L) (modelLink_mem_interior hj L)) := fun L => by
    rw [LinearMap.comp_apply, SkeinModule.map_mk]
    exact hq₀ _ _
  have hsurj : Surjective q := by
    refine LinearMap.range_eq_top.1 (top_le_iff.1 ?_)
    obtain ⟨z₀⟩ : Nonempty H.bordism.carrier := inferInstance
    rw [← bhmvSpace.span_vector_avoiding_eq_top hp ha hθ H z₀, Submodule.span_le]
    rintro _ ⟨L, hL, -, rfl⟩
    have hLim : L.image ⊆ j '' univ := fun z hz => by
      obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hz
      rw [image_univ, hj.range_eq]
      exact hL i t
    obtain ⟨L', -, hL'⟩ := FramedLink.exists_lift_of_injective (I := 𝓡 3) L (f := j)
      hj.injective isOpen_univ (fun z _ => hj.isLocalDiffeomorph z) hLim
    refine ⟨SkeinModule.mk _ ℂ a L', (hq L').trans ?_⟩
    exact bhmvSpace.vector_congr hinv (WeightedBordism.isEquivalent_withLink _
      (FramedLink.isIsotopic_of_support_eq ((FramedLink.support_map ..).trans hL')) _ _)
  -- classes come from deep ones
  set incl := SkeinModule.map (o := (standardHandlebodyOrientation genera).restrict (deep hj))
    (o' := standardHandlebodyOrientation genera) ℂ a contMDiff_subtype_val Subtype.val_injective
    (ManifoldOrientation.isOrientationPreserving_restrict _ _)
  have hdeep : Surjective incl := fun x => by
    induction x using SkeinModule.induction_on with
    | h0 => exact ⟨0, map_zero _⟩
    | hadd u v hu hv =>
      obtain ⟨y, hy⟩ := hu
      obtain ⟨z, hz⟩ := hv
      exact ⟨y + z, by rw [map_add, hy, hz]⟩
    | hmk r L =>
      obtain ⟨M, hM⟩ := exists_deep_isIsotopic hj L
      exact ⟨r • SkeinModule.mk _ ℂ a M, by
        rw [map_smul, SkeinModule.map_mk, SkeinModule.mk_eq_mk_of_isIsotopic hM]⟩
  -- the values of the exterior
  have hval : ∀ (K : FramedLink (collarModel 2) (exterior hj hp₀).Space) (hK hK0) y,
      bhmvSpace.evaluate θ ((exteriorTest hj hp₀ 0).withLink K hK) (q (incl y)) =
        C * spaceBracket a (pairSkein hj hp₀ K hK hK0 y) := fun K hK hK0 y => by
    refine LinearMap.congr_fun (f := (bhmvSpace.evaluate θ
      ((exteriorTest hj hp₀ 0).withLink K hK)).comp (q.comp incl))
      (g := C • (spaceBracket a).comp (pairSkein hj hp₀ K hK hK0))
      (SkeinModule.hom_ext fun M => ?_) y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, SkeinModule.map_mk, hq]
    exact hk K hK hK0 M
  set Rad := pairingRadical ℂ a (contMDiff_subtype_val (I := 𝓡 3)
    (U := standardHandlebodyUnion genera)) Subtype.val_injective
    (isOrientationPreserving_standardHandlebodyOrientation genera)
  -- the pairing with a link of space outside
  have houter : ∀ (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (hK : Disjoint K.image (standardHandlebodyUnion genera : Set (EuclideanSpace ℝ (Fin 3)))),
      ∃ y : LinkedBordism S ExtendedSurface.empty, ConnectedSpace y.bordism.carrier ∧
        ∀ x, bhmvSpace.evaluate θ y (q x) =
          C * spaceBracket a (BHMVPlanar.outerPairing ℂ a K hK (Rad.mkQ x)) := fun K hK => by
    obtain ⟨L, hL, hL0, hs⟩ := exists_outerLink_support_eq hj hp₀ K hK
    refine ⟨(exteriorTest hj hp₀ 0).withLink L hL, connectedSpace_exterior hj hp₀, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := hdeep x
    rw [hval L hL hL0]
    refine congrArg (fun z => C * spaceBracket a z) (LinearMap.congr_fun
      (g := (BHMVPlanar.outerPairing ℂ a K hK).comp (Rad.mkQ.comp incl))
      (SkeinModule.hom_ext fun M => ?_) y)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, SkeinModule.map_mk]
    unfold pairSkein
    rw [SkeinModule.unionMap_mk]
    refine (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)).trans
      ((Skein.joinClass_eq ℂ a (hK.mono_right (BHMVPlanar.image_inSpace_subset _)).symm).symm.trans
        (BHMVPlanar.outerPairing_vector (R := ℂ) (A := a) K hK _).symm)
    rw [FramedLink.support_union, FramedLink.support_union, hs]
    congr 1
    refine (FramedLink.support_map ..).trans (Eq.trans ?_ (FramedLink.support_map ..).symm)
    rw [FramedLink.support_map, image_image_tangentMap
      (fun v _ => contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _)
      (fun v _ => contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _)]
  -- the kernel is the radical
  have hker : LinearMap.ker q = Rad := by
    refine le_antisymm (fun x hx => mem_pairingRadical.2 fun K hK => ?_) fun x hx => ?_
    · have hK' : Disjoint K.image
          (standardHandlebodyUnion genera : Set (EuclideanSpace ℝ (Fin 3))) := by
        rwa [Subtype.range_coe_subtype] at hK
      obtain ⟨y, -, hy⟩ := houter K hK'
      have h := hy x
      rw [LinearMap.mem_ker.1 hx, map_zero] at h
      have h' := (mul_eq_zero.1 h.symm).resolve_left hC
      change spaceBracket a (SkeinModule.unionMap ℂ a (contMDiff_subtype_val (I := 𝓡 3)
        (U := standardHandlebodyUnion genera)) Subtype.val_injective
        (isOrientationPreserving_standardHandlebodyOrientation genera) K hK x) = 0 at h'
      obtain ⟨r, hr⟩ : ∃ r : ℂ, SkeinModule.unionMap ℂ a (contMDiff_subtype_val (I := 𝓡 3)
          (U := standardHandlebodyUnion genera)) Subtype.val_injective
          (isOrientationPreserving_standardHandlebodyOrientation genera) K hK x =
            r • SkeinModule.mk _ ℂ a (FramedLink.emptyLink _ _) := by
        generalize SkeinModule.unionMap ℂ a (contMDiff_subtype_val (I := 𝓡 3)
          (U := standardHandlebodyUnion genera)) Subtype.val_injective
          (isOrientationPreserving_standardHandlebodyOrientation genera) K hK x = z
        induction z using SkeinModule.induction_on with
        | h0 => exact ⟨0, (zero_smul _ _).symm⟩
        | hadd u v hu hv =>
          obtain ⟨s, hs⟩ := hu
          obtain ⟨t, ht⟩ := hv
          exact ⟨s + t, by rw [hs, ht, add_smul]⟩
        | hmk s U =>
          obtain ⟨t, ht⟩ := BHMVPlanar.spanSpace ℂ a U
          exact ⟨s * t, by rw [ht, smul_smul]⟩
      rw [hr, map_smul, Skein.SpaceBracket.spaceBracket_empty, smul_eq_mul, mul_one] at h'
      rw [hr, h', zero_smul]
    · obtain ⟨y, rfl⟩ := hdeep x
      rw [LinearMap.mem_ker]
      obtain ⟨B, hB⟩ := bhmvSpace.exists_form (S := S) (fun h => hinv h)
        (LinkedBordism.thetaValue_reverse ha hp hθ huniq)
      have hcongr : ∀ {y y' : LinkedBordism S ExtendedSurface.empty}, y.IsEquivalent y' →
          ∀ u, bhmvSpace.evaluate θ y u = bhmvSpace.evaluate θ y' u := fun {y y'} h u => by
        induction u using bhmvSpace.induction_vector with
        | h x => simpa using hinv (.comp (.refl x) h)
        | zero => simp
        | add u u' h h' => simp only [map_add, h, h']
        | smul r u h => simp only [map_smul, h]
      have hBe : ∀ z : LinkedBordism ExtendedSurface.empty S, ∀ u,
          B u (bhmvSpace.vector θ z) = bhmvSpace.evaluate θ z.reverse u := fun z u => by
        induction u using bhmvSpace.induction_vector with
        | h x => rw [hB, bhmvSpace.evaluate_vector]
        | zero => simp
        | add u u' h h' => simp only [map_add, LinearMap.add_apply, h, h']
        | smul r u h => simp only [map_smul, LinearMap.smul_apply, h]
      set E := (exteriorTest hj hp₀ 0).reverse
      have : ConnectedSpace E.bordism.carrier := connectedSpace_exterior hj hp₀
      let z₀ : E.bordism.carrier :=
        (⟨0, zero_mem_exterior hj hp₀⟩ : (exterior hj hp₀).Space)
      refine bhmvSpace.ext_evaluate fun w => ?_
      have hw : B (q (incl y)) (bhmvSpace.vector θ w.reverse) = 0 := by
        refine LinearMap.congr_fun (f := B (q (incl y))) (g := 0) (LinearMap.ext_on
          (bhmvSpace.span_vector_avoiding_eq_top hp ha hθ E z₀) ?_) _
        rintro _ ⟨K, hK, hK0, rfl⟩
        rw [LinearMap.zero_apply, hBe]
        have hK0' : ∀ i t, (exterior hj hp₀).val (K.band i t).proj ≠ 0 := fun i t h =>
          hK0 i t (Subtype.ext h)
        refine ((hcongr (LinkedBordism.reverse_reverse
          ((exteriorTest hj hp₀ 0).withLink K hK))) _).trans ?_
        rw [hval K hK hK0']
        unfold pairSkein
        rw [hj.isBoundaryCollar.unionMap_eq_zero_of_mem_pairingRadical
            (h := StandardPair.height 0) contMDiff_subtype_val Subtype.val_injective
            (ManifoldOrientation.isOrientationPreserving_restrict _ _) (deep_mem_lowerPart hj) hx
            (outerLink hj hp₀ K hK hK0') (disjoint_outerLink_lowerPart hj hp₀ K),
          map_zero, mul_zero]
      rwa [map_zero, hcongr (LinkedBordism.reverse_reverse w).symm, ← hBe]
  refine ⟨(Submodule.quotEquivOfEq Rad _ hker.symm).trans
      (q.quotKerEquivOfSurjective hsurj), k, fun L => ?_, fun K hK => ?_⟩
  · exact hq L
  · obtain ⟨y, hy, hyv⟩ := houter K hK
    refine ⟨y, hy, fun v => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Rad v
    exact hyv x

end Canon.InteriorModel

end
