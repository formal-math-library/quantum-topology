/-
The radical of the pairing of a standard handlebody along arbitrary embeddings in space.
-/
import Canon.Bridge.Proofs.BHMV.DomainLinks
import Canon.Other.Proofs.Lemmas.Algebra.LagrangianExistence
import Canon.Other.Proofs.Lemmas.Manifold.Cup.FormProperties
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SphereValues
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CollarConnected
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SpaceSpan
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Vanishing

/-!
# The radical of a handlebody does not see the knotting

At a root of unity of order `2p`, a skein of the standard handlebody of genus `g` that pairs to
zero with every link outside the handlebody also pairs to zero with every link outside any
orientation-preserving embedded copy, knotted or not.  For the knotted exterior, as every
connected filling of the surface, gives a vector in the span of the links of the standard
exterior, whose pairings with the skein vanish.

## Main results

* `Canon.mem_pairingRadical_of_embedding`: the radical lies in that of every embedding.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open EmbeddedDomain StandardPair

/-- Every class of the handlebody comes from below height one half. -/
theorem EmbeddedDomain.exists_map_eq {g : ℕ} {S : ExtendedSurface}
    {c : S.surface.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g]}
    (hc : IsBoundaryCollar (Skein.thickeningOrientation S.surface.reverse.orientation)
      (standardHandlebodyOrientation [g]) c) {R : Type*} [CommRing R] {A : Rˣ}
    (x : SkeinModule (standardHandlebodyOrientation [g]) R A) :
    ∃ y : SkeinModule ((standardHandlebodyOrientation [g]).restrict (lowerInterior hc)) R A,
      SkeinModule.map R A contMDiff_subtype_val Subtype.val_injective
        (ManifoldOrientation.isOrientationPreserving_restrict _ _) y = x := by
  induction x using SkeinModule.induction_on with
  | h0 => exact ⟨0, map_zero _⟩
  | hadd u v hu hv =>
    obtain ⟨y, hy⟩ := hu
    obtain ⟨z, hz⟩ := hv
    exact ⟨y + z, by rw [map_add, hy, hz]⟩
  | hmk r K =>
    obtain ⟨push, hpush, hinj, himm, h0, -, hdis, -, -⟩ := hc.exists_push (height 0)
    have h1 : ContMDiff (𝓡 3) (𝓡 3) ∞ (push 1) :=
      hpush.comp (contMDiff_const.prodMk contMDiff_id)
    have hiso := K.isotopyStep_map_family hpush hinj himm h0 rfl contMDiff_id h1
      Function.injective_id (hinj 1) (fun x => by rw [mfderiv_id]; exact Function.injective_id)
      (himm 1)
    rw [FramedLink.map_id_eq] at hiso
    obtain ⟨K₀, hK₀⟩ := (K.map h1 (hinj 1) (himm 1)).exists_map_subtypeVal_eq (lowerInterior hc)
      (by
        rw [FramedLink.image_map]
        rintro _ ⟨z, -, rfl⟩
        exact fun h => disjoint_left.1 hdis (mem_range_self z) h)
    refine ⟨r • SkeinModule.mk _ R A K₀, ?_⟩
    rw [map_smul, SkeinModule.map_mk, hK₀, SkeinModule.mk_eq_mk_of_isIsotopic (.rel _ _ hiso)]

/-- At a root of unity of order `2p` the radical of the standard handlebody of genus `g` lies in
the radical of every orientation-preserving embedding of the handlebody in space. -/
theorem mem_pairingRadical_of_embedding {p : ℕ} (hp : 3 ≤ p) {a : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) {g : ℕ}
    {f : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hfi : Injective f)
    (ho : IsOrientationPreserving (standardHandlebodyOrientation [g]) (standardOrientation 3) f)
    {x : SkeinModule (standardHandlebodyOrientation [g]) ℂ a}
    (hx : x ∈ pairingRadical ℂ a
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g])) :
    x ∈ pairingRadical ℂ a hf hfi ho := by
  -- the surface with a Lagrangian
  obtain ⟨T, hT⟩ : ∃ T : ClosedOrientedManifold 2, T.reverse = StandardCollar.surface g :=
    ⟨(StandardCollar.surface g).reverse, ClosedOrientedManifold.reverse_reverse _⟩
  obtain ⟨c, hc⟩ : ∃ c : T.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g],
      IsBoundaryCollar (Skein.thickeningOrientation T.reverse.orientation)
        (standardHandlebodyOrientation [g]) c := by
    rw [hT]
    exact ⟨StandardCollar.collar g, StandardCollar.isBoundaryCollar g⟩
  have : Nonempty T.reverse.carrier := by
    rw [hT]
    exact inferInstanceAs (Nonempty (HandlebodyProfile.Surface g))
  have := ClosedOrientedManifold.finiteDimensional_realFirstCohomology T
  obtain ⟨l, hl⟩ := exists_isLagrangian T.cupForm_isAlt
  let S : ExtendedSurface := ⟨T, l, hl⟩
  have : Nonempty S.surface.reverse.carrier := ‹Nonempty T.reverse.carrier›
  have : Nonempty S.surface.carrier := ‹Nonempty T.reverse.carrier›
  have hc : IsBoundaryCollar (Skein.thickeningOrientation S.surface.reverse.orientation)
      (standardHandlebodyOrientation [g]) c := hc
  have hconn : ConnectedSpace S.surface.carrier := by
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) T.reverse.carrier
    have := BHMVPlanar.pathConnectedSpace_of_collar hc
    exact (inferInstance : ConnectedSpace S.surface.reverse.carrier)
  obtain ⟨p₀, hp₀⟩ := exists_notMem_range (S := S.surface.reverse) hc
  -- the invariant
  obtain ⟨hex, -⟩ := exists_bhmv_tqft_of p hp a ha fun _ hθ _ _ _ _ _ _ _ h _ L hL =>
    WeightedBordism.vector_mem_linkSpan_of_isSurgeryAlong hp ha hθ h L hL
  let θ := fun W => (hex W).choose
  have hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W) := fun W => (hex W).choose_spec.1
  have hlin : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
      ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) A.carrier) v,
        A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K) := fun A hA =>
    (A.exists_pairFunctional hp ha).imp fun _ h => h.1
  have hinv : ∀ {W W'}, LinkedBordism.IsEquivalent W W' → θ W = θ W' := fun {W W'} h =>
    LinkedBordism.thetaValue_congr hp ha hθ h
  refine mem_pairingRadical.2 fun K hK => ?_
  obtain ⟨y, rfl⟩ := EmbeddedDomain.exists_map_eq hc x
  let V := lowerInterior hc
  -- the pairing of the standard pair kills the skein
  have : ConnectedSpace (fillingPair hc hp₀ 0).bordism.carrier :=
    connectedSpace_complement hc hp₀
  let P : bhmvSpace θ S → Prop := fun u => ∃ Λ :
      SkeinModule ((standardHandlebodyOrientation [g]).restrict V) ℂ a →ₗ[ℂ] ℂ,
    (∀ M, Λ (SkeinModule.mk _ ℂ a M) = bhmvSpace.evaluate θ
      ((testPair (p₀ := p₀) hc 0).withLink (lowerLink hc p₀ M)
        (lowerLink_mem_interior hc p₀ M)) u) ∧ Λ y = 0
  let z₀ : (fillingPair hc hp₀ 0).bordism.carrier :=
    (⟨0, Or.inl rfl⟩ : ((reverseDomain hc).outside (zero_mem_carrier hc hp₀)
      (zero_notMem_range hc hp₀)).carrier)
  have hP : ∀ u, P u := by
    intro u
    induction (bhmvSpace.span_vector_avoiding_eq_top hp ha hθ (fillingPair hc hp₀ 0) z₀).ge
      (Submodule.mem_top (x := u)) using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨L, hL, hL0, rfl⟩ := hu
      have hL0' : ∀ i t, ((reverseDomain hc).outside (zero_mem_carrier hc hp₀)
          (zero_notMem_range hc hp₀)).val (L.band i t).proj ≠ 0 := fun i t h =>
        hL0 i t (Subtype.ext h)
      obtain ⟨β, hβ⟩ := exists_theta_comp hc hp₀ hθ hlin 0 0
      refine ⟨β.comp ((SkeinModule.unionMap ℂ a
        (contMDiff_subtype_val.comp (contMDiff_nearMap hc))
        (Subtype.val_injective.comp (injective_nearMap hc))
        (isOrientationPreserving_val_nearMap (p₀ := p₀) hc)
        (farLink hc hp₀ L hL hL0') (disjoint_farLink_nearMap hc hp₀ L)).comp
          (SkeinModule.map (J := collarModel 2) ℂ a (contMDiff_lowerIncl hc p₀)
            (injective_lowerIncl hc p₀) (isOrientationPreserving_lowerIncl hc p₀))),
        fun M => ?_, ?_⟩
      · rw [bhmvSpace.evaluate_vector, LinearMap.comp_apply, LinearMap.comp_apply,
          SkeinModule.map_mk]
        exact (hβ L hL hL0' (lowerLink hc p₀ M) (lowerLink_mem_interior hc p₀ M)).symm
      · rw [LinearMap.comp_apply, LinearMap.comp_apply]
        refine (congrArg β ?_).trans (map_zero β)
        refine IsBoundaryCollar.unionMap_eq_zero_of_mem_pairingRadical (h := height 0) hc
          (contMDiff_nearMap hc) (injective_nearMap hc) (isOrientationPreserving_nearMap hc)
          (nearMap_mem_lowerPart hc) ?_ (farLink hc hp₀ L hL hL0')
          (disjoint_farLink_lowerPart hc hp₀ L) (isOrientationPreserving_val_nearMap hc)
          (disjoint_farLink_nearMap hc hp₀ L)
        convert hx using 1
        refine (Eq.symm ?_)
        refine LinearMap.congr_fun (g := (SkeinModule.map ℂ a (contMDiff_nearMap hc)
          (injective_nearMap hc) (isOrientationPreserving_nearMap hc)).comp
          (SkeinModule.map (J := collarModel 2) ℂ a (contMDiff_lowerIncl hc p₀)
            (injective_lowerIncl hc p₀) (isOrientationPreserving_lowerIncl hc p₀)))
          (SkeinModule.hom_ext fun M => ?_) y
        simp only [LinearMap.comp_apply, SkeinModule.map_mk]
        refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
        rw [FramedLink.support_map, FramedLink.support_map, FramedLink.support_map,
          image_image_tangentMap (fun v _ =>
            (contMDiff_lowerIncl hc p₀).mdifferentiable (by simp) _)
            (fun v _ => (contMDiff_nearMap hc).mdifferentiable (by simp) _), nearMap_lowerIncl]
    | zero => exact ⟨0, fun M => by simp, rfl⟩
    | add u u' _ _ h h' =>
      obtain ⟨Λ, h, hy⟩ := h
      obtain ⟨Λ', h', hy'⟩ := h'
      exact ⟨Λ + Λ', fun M => by simp [h, h'], by simp [hy, hy']⟩
    | smul r u _ h =>
      obtain ⟨Λ, h, hy⟩ := h
      exact ⟨r • Λ, fun M => by simp [h], by simp [hy]⟩
  -- the embedded pair
  set D' := EmbeddedDomain.image hc p₀ hf hfi ho
  have hD' : IsOrientationPreserving (S.surface.orientation.prod ManifoldOrientation.real)
      (standardOrientation 3) D'.collarMap := isOrientationPreserving_imageCollar hc p₀ hf ho
  have h0 := zero_mem_image_carrier hc p₀ hf hfi ho hp₀
  have h0' := zero_notMem_range_image hc p₀ hf hfi ho hp₀
  set Y := D'.outside h0 h0'
  obtain ⟨φ, hφ, hφo⟩ := exists_diffeomorph_compare hc p₀ hf hfi ho
  let W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨(f '' (c '' (univ ×ˢ Ioi (height 0)))ᶜ)ᶜ,
      ((hc.isCompact_compl _).image hf.continuous).isClosed.isOpen_compl⟩
  have hW : ∀ w : W, (w : EuclideanSpace ℝ (Fin 3)) - f p₀ ∉ D'.carrier := fun w h => by
    obtain ⟨q, hq, e⟩ := h
    exact w.2 ⟨q, hq, sub_left_injective e⟩
  have hWne : ∀ w : W, (w : EuclideanSpace ℝ (Fin 3)) - f p₀ ≠ 0 := fun w h => hW w (h ▸ h0)
  let ρ : W → Y.Space := fun w => ⟨Tie.inversion ((w : EuclideanSpace ℝ (Fin 3)) - f p₀),
    .inr fun h => hW w (by rw [Tie.inversion_inversion] at h; exact h.1)⟩
  have hρl : IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ ρ := by
    have hval : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Y.val ∘ ρ) := fun w =>
      ((((W.isLocalDiffeomorph_val w).comp _ _
        (isLocalDiffeomorph_add_const (-f p₀) _)).congr_of_eventuallyEq
          (.of_forall fun u => (sub_eq_add_neg _ _ : _ - f p₀ = _))).comp _ _
        (Tie.isLocalDiffeomorphAt_inversion (hWne w)))
    have hρs : ContMDiff (𝓡 3) (collarModel 2) ∞ ρ := fun w =>
      Y.contMDiffWithinAt_of_val (hval.contMDiff w).contMDiffWithinAt
    refine fun w => (Y.isLocalDiffeomorphAt_val ?_).of_comp hρs.continuous.continuousAt (hval w)
    intro h
    obtain ⟨⟨x, s⟩, hs, hx⟩ := Y.val_mem_image_zero_iff.2 h
    obtain rfl : s = 0 := hs
    refine hW w ?_
    have hx' : Tie.inversion (D'.collarMap (x, -0)) =
        Tie.inversion ((w : EuclideanSpace ℝ (Fin 3)) - f p₀) := hx
    have := congrArg Tie.inversion hx'
    rw [Tie.inversion_inversion, Tie.inversion_inversion, neg_zero] at this
    exact this ▸ (D'.mem_carrier_iff _).2 le_rfl
  have hρi : Injective ρ := fun w w' h => by
    have := congrArg Tie.inversion (congrArg Y.val h)
    exact Subtype.ext (sub_left_injective
      ((Tie.inversion_inversion _).symm.trans (this.trans (Tie.inversion_inversion _))))
  obtain ⟨K₁, hK₁⟩ := K.exists_map_subtypeVal_eq W fun z hz hz' =>
    disjoint_left.1 hK hz (image_subset_range _ _ hz')
  have hK₁' : tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → EuclideanSpace ℝ (Fin 3)) '' K₁.support =
      K.support := by
    conv_rhs => rw [← hK₁ Subtype.val_injective fun w =>
      (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) W w).1]
    exact (FramedLink.support_map ..).symm
  let K₂ : FramedLink (collarModel 2) (D'.filling hD' h0 h0').carrier :=
    K₁.map hρl.contMDiff hρi fun w => (bijective_differential (hρl w) (by simp)).1
  have hK₂s : K₂.support = tangentMap (𝓡 3) (collarModel 2) ρ '' K₁.support :=
    FramedLink.support_map K₁ hρl.contMDiff hρi _
  have hK₂ : ∀ i t, (K₂.band i t).proj ∈
      (collarModel 2).interior (D'.filling hD' h0 h0').carrier := fun i t =>
    ((hρl _).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  let fill' : WeightedBordism ExtendedSurface.empty S := ⟨D'.filling hD' h0 h0', 0⟩
  let test' : WeightedBordism S ExtendedSurface.empty := ⟨D'.cofilling hD', 0⟩
  obtain ⟨Λ, hΛ, hΛy⟩ := hP (bhmvSpace.vector θ (fill'.withLink K₂ hK₂))
  -- the functional of the sphere
  have : ConnectedSpace orientedSphereThree.carrier := Subtype.connectedSpace
    (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      zero_le_one)
  obtain ⟨Φ, hΦ⟩ := hlin orientedSphereThree inferInstance
  let σ : EuclideanSpace ℝ (Fin 3) → SphereThree := sphereShift (f p₀)
  have hσl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ σ := isLocalDiffeomorph_sphereShift _
  have hσi : Injective σ := injective_sphereShift _
  have hσo : IsOrientationPreserving (standardOrientation 3) (ManifoldOrientation.sphere 3) σ :=
    isOrientationPreserving_sphereShift _
  let sph : SkeinModule (standardOrientation 3) ℂ a →ₗ[ℂ] ℂ :=
    Φ.comp (SkeinModule.map ℂ a hσl.contMDiff hσi hσo)
  let incl : SkeinModule ((standardHandlebodyOrientation [g]).restrict V) ℂ a →ₗ[ℂ]
      SkeinModule (standardHandlebodyOrientation [g]) ℂ a :=
    SkeinModule.map ℂ a contMDiff_subtype_val Subtype.val_injective
      (ManifoldOrientation.isOrientationPreserving_restrict _ _)
  set κ := LinkDiagram.bhmvKappa p a ^ (fill'.comp test').weight
  have hkey : ∀ M, κ * sph (SkeinModule.unionMap ℂ a hf hfi ho K hK
      (incl (SkeinModule.mk _ ℂ a M))) = Λ (SkeinModule.mk _ ℂ a M) := fun M => by
    let Me : FramedLink (collarModel 2) (D'.cofilling hD').carrier :=
      M.map ((contMDiff_compare hc p₀ hf hfi ho).comp (contMDiff_lowerIncl hc p₀))
        ((bijective_compare hc p₀ hf hfi ho).1.comp (injective_lowerIncl hc p₀))
        (injective_mfderiv_comp (contMDiff_compare hc p₀ hf hfi ho) (contMDiff_lowerIncl hc p₀)
          (isOrientationPreserving_compare hc p₀ hf hfi ho).injective_mfderiv
          (isOrientationPreserving_lowerIncl hc p₀).injective_mfderiv)
    have hMe : ∀ i t, (Me.band i t).proj ∈ (collarModel 2).interior (D'.cofilling hD').carrier :=
      fun i t => ((isLocalDiffeomorph_compare hc p₀ hf hfi ho _).isInteriorPoint_iff
        (by simp)).1 (lowerIncl_mem_interior hc p₀ _)
    have hMes : Me.support = tangentMap (𝓡 3) (collarModel 2)
        (EmbeddedDomain.compare hc p₀ hf hfi ho ∘ lowerIncl hc p₀) '' M.support :=
      FramedLink.support_map M ((contMDiff_compare hc p₀ hf hfi ho).comp
        (contMDiff_lowerIncl hc p₀)) _ _
    have he : ((testPair (p₀ := p₀) hc 0).withLink (lowerLink hc p₀ M)
        (lowerLink_mem_interior hc p₀ M)).IsEquivalent (test'.withLink Me hMe) := by
      refine LinkedBordism.isEquivalent_of_support_eq rfl φ hφo
        (fun x => .of_forall fun q => ?_) (fun y => isEmptyElim y) ?_
      · show φ ((reverseDomain (p₀ := p₀) hc).collar q) = D'.collar q
        rw [hφ]
        exact compare_collar hc p₀ hf hfi ho q
      · show tangentMap (collarModel 2) (collarModel 2) φ '' (lowerLink hc p₀ M).support = _
        refine (congrArg _ (FramedLink.support_map ..)).trans ((image_image_tangentMap
          (fun v _ => (contMDiff_lowerIncl hc p₀).mdifferentiable (by simp) _)
          (fun v _ => φ.mdifferentiable (by simp) _)).trans ?_)
        rw [hφ]
        exact hMes.symm
    rw [hΛ M, bhmvSpace.evaluate_vector, hinv (.comp (.refl _) he)]
    simp only [incl, SkeinModule.map_mk, SkeinModule.unionMap_mk, sph, LinearMap.comp_apply]
    erw [SkeinModule.map_mk]
    refine (theta_comp_filling hθ hΦ D' hD' h0 h0' 0 0 K₂ hK₂ Me hMe _ ?_).symm
    refine Eq.trans ?_ (FramedLink.support_map ..).symm
    rw [FramedLink.support_union, FramedLink.support_map, FramedLink.support_map, image_union,
      union_comm]
    congr 1
    · rw [image_image_tangentMap
          (fun v _ => (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
          (fun v _ => hf.mdifferentiable (by simp) _),
        image_image_tangentMap
          (fun v _ => (hf.comp (contMDiff_subtype_val (n := ∞))).mdifferentiable (by simp) _)
          (fun v _ => hσl.mdifferentiable (by simp) _)]
      refine (congrArg _ hMes).trans ((image_image_tangentMap
          (fun v _ => ((contMDiff_compare hc p₀ hf hfi ho).comp
            (contMDiff_lowerIncl hc p₀)).mdifferentiable (by simp) _)
          (fun v _ => (contMDiff_toSphereThree.comp D'.contMDiff_val).mdifferentiable
            (by simp) _)).trans ?_)
      refine congrArg (· '' M.support) (congrArg _ (funext fun v => ?_))
      show toSphereThree (f (nearMap hc (lowerIncl hc p₀ v)) - f p₀) =
        toSphereThree (f v.1 - f p₀)
      exact congrArg (fun u => toSphereThree (f u - f p₀)) (congrFun (nearMap_lowerIncl hc p₀) v)
    · rw [← hK₁', image_image_tangentMap
          (fun v _ => (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
          (fun v _ => hσl.mdifferentiable (by simp) _)]
      refine (congrArg _ hK₂s).trans ((image_image_tangentMap
          (fun v _ => hρl.mdifferentiable (by simp) _)
          (fun v _ => (Tie.isLocalDiffeomorph_farPoint.contMDiff.comp
            Y.contMDiff_val).mdifferentiable (by simp) _)).trans ?_)
      refine congrArg (· '' K₁.support) (congrArg _ (funext fun w => ?_))
      exact Tie.farPoint_inversion (hWne w)
  have hzero : κ * sph (SkeinModule.unionMap ℂ a hf hfi ho K hK (incl y)) = 0 :=
    (LinearMap.congr_fun (SkeinModule.hom_ext
      (g := κ • (sph.comp ((SkeinModule.unionMap ℂ a hf hfi ho K hK).comp incl))) (h := Λ)
      hkey) y).trans hΛy
  have hzero' : sph (SkeinModule.unionMap ℂ a hf hfi ho K hK (incl y)) = 0 :=
    (mul_eq_zero.1 hzero).resolve_left
      (zpow_ne_zero _ (LinkDiagram.bhmvKappa_ne_zero ha hp))
  -- the value of the empty link
  obtain ⟨t, ht⟩ : ∃ t : ℂ, SkeinModule.unionMap ℂ a hf hfi ho K hK (incl y) =
      t • SkeinModule.mk (standardOrientation 3) ℂ a (FramedLink.emptyLink _ _) := by
    induction SkeinModule.unionMap ℂ a hf hfi ho K hK (incl y) using SkeinModule.induction_on with
    | h0 => exact ⟨0, (zero_smul _ _).symm⟩
    | hadd u v hu hv =>
      obtain ⟨r, hr⟩ := hu
      obtain ⟨r', hr'⟩ := hv
      exact ⟨r + r', by rw [hr, hr', add_smul]⟩
    | hmk r L =>
      obtain ⟨r', hr'⟩ := BHMVPlanar.spanSpace ℂ a L
      exact ⟨r * r', by rw [hr', smul_smul]⟩
  obtain ⟨L₀, hL₀, hv⟩ := orientedSphereThree_isPairValue_empty hp ha
  have hempty : sph (SkeinModule.mk (standardOrientation 3) ℂ a (FramedLink.emptyLink _ _)) =
      LinkDiagram.so3Eta p a := by
    rw [hΦ L₀ _ hv]
    simp only [sph, LinearMap.comp_apply]
    erw [SkeinModule.map_mk]
    refine congrArg Φ (SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_support_eq ?_))
    refine (FramedLink.support_map ..).trans ?_
    rw [hL₀]
    simp [FramedLink.support, FramedLink.emptyLink]
  rw [ht, map_smul, hempty, smul_eq_mul] at hzero'
  obtain rfl : t = 0 := (mul_eq_zero.1 hzero').resolve_right (LinkDiagram.eta_ne_zero ha hp)
  exact ht.trans (zero_smul _ _)

end Canon

end
