/-
The pairing of the two sides of a standard pair, read as a bracket in space.
-/
import Canon.Bridge.Proofs.BHMV.RadicalEmbedding

/-!
# The two sides of a standard pair and the bracket

The invariant of the two sides of a standard pair with links is a constant `η κ ^ k` times the
bracket in space of the union of the links.  Every link outside the handlebody is that of a link
of the complement, and every vector of the state space of the handlebody is that of a link of the
handlebody side.  The links of the handlebody side separate the vectors of the surface.

## Main results

* `Canon.StandardPair.exists_evaluate_eq_bracket`: the pairing is the bracket;
* `Canon.StandardPair.exists_farLink_support_eq`: outer links come from the complement;
* `Canon.StandardPair.exists_vector_map_nearMap_eq`: vectors come from the handlebody side;
* `Canon.StandardPair.linearCombination_evaluate_eq_zero`: the functional of a combination of
  tests depends on its class in the state space;
* `Canon.StandardPair.eq_zero_of_forall_evaluate_eq_zero`: the tests separate.
-/

noncomputable section

open Set Function Topology
open Canon.Skein.SpaceBracket (spaceBracket)
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.StandardPair

variable {g : ℕ} {S : ExtendedSurface}
  {c : S.surface.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g]}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation S.surface.reverse.orientation)
    (standardHandlebodyOrientation [g]) c)
  {p₀ : standardHandlebodyUnion [g]} (hp₀ : p₀ ∉ range c)

/-- A link outside the handlebody is the link in space of a link of the complement. -/
theorem exists_farLink_support_eq (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hK : Disjoint K.image (standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ (L : FramedLink (collarModel 2) (complement hc hp₀).carrier)
      (hL : ∀ i t, (L.band i t).proj ∈ (collarModel 2).interior (complement hc hp₀).carrier)
      (hL0 : ∀ i t, ((reverseDomain hc).outside (zero_mem_carrier hc hp₀)
        (zero_notMem_range hc hp₀)).val (L.band i t).proj ≠ 0),
      (farLink hc hp₀ L hL hL0).support = K.support := by
  set D := reverseDomain (p₀ := p₀) hc
  set Y := D.outside (zero_mem_carrier hc hp₀) (zero_notMem_range hc hp₀) with hY
  let O : Set (complement hc hp₀).carrier :=
    (collarModel 2).interior (complement hc hp₀).carrier ∩ {z | Y.val z ≠ 0}
  have hO : IsOpen O := ((collarModel 2).isOpen_interior (n := ∞) (by simp)).inter
    (isOpen_ne.preimage Y.continuous_val)
  have : Nonempty (complement hc hp₀).carrier := ⟨(⟨0, Or.inl rfl⟩ : Y.carrier)⟩
  have hKO : K.image ⊆ farMap hc hp₀ '' O := by
    intro v hv
    have hout : v ∉ standardHandlebodyUnion [g] := fun h => disjoint_left.1 hK hv h
    have hv0 : v - p₀ ≠ 0 := fun h => hout (sub_eq_zero.1 h ▸ p₀.2)
    have hD : v - p₀ ∉ D.carrier := fun ⟨q, _, hq⟩ => hout (sub_left_injective hq ▸ q.2)
    let z : Y.Space := ⟨Tie.inversion (v - p₀),
      .inr fun h => hD (by rw [Tie.inversion_inversion] at h; exact h.1)⟩
    have hz0 : Y.val z ≠ 0 := Tie.inversion_ne_zero hv0
    refine ⟨z, ⟨?_, hz0⟩, show Tie.inversion (Tie.inversion (v - p₀)) + p₀ = v by
      rw [Tie.inversion_inversion, sub_add_cancel]⟩
    show (collarModel 2).IsInteriorPoint z
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro h
    have h' : z ∈ (collarModel 2).boundary Y.Space := h
    rw [Y.boundary_eq, ← Y.val_mem_image_zero_iff] at h'
    obtain ⟨⟨x, s⟩, hs, hx⟩ := h'
    obtain rfl : s = 0 := hs
    have hx' : Tie.inversion (D.collarMap (x, -0)) = Tie.inversion (v - p₀) := hx
    have e := congrArg Tie.inversion hx'
    rw [Tie.inversion_inversion, Tie.inversion_inversion, neg_zero] at e
    exact hD (e ▸ (D.mem_carrier_iff _).2 le_rfl)
  let f : (complement hc hp₀).carrier → EuclideanSpace ℝ (Fin 3) := farMap hc hp₀
  have hf : ∀ z ∈ O, IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ f z := fun z hz =>
    isLocalDiffeomorphAt_farMap hc hp₀ hz.1 hz.2
  obtain ⟨L, hLO, hL⟩ := FramedLink.exists_lift_of_injective (I := collarModel 2) K
    (f := f) (injective_farMap hc hp₀) hO hf hKO
  refine ⟨L, fun i t => (hLO (L.proj_band_mem_image i t)).1,
    fun i t => (hLO (L.proj_band_mem_image i t)).2, ?_⟩
  exact (FramedLink.support_mapAt L _ _).trans hL

/-- The vector of a link of the handlebody is that of a link of the handlebody side. -/
theorem exists_vector_map_nearMap_eq {A : ℂˣ} (p₀ : standardHandlebodyUnion [g])
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) :
    ∃ K : FramedLink (collarModel 2) (reverseDomain (p₀ := p₀) hc).Space,
      (∀ i t, (K.band i t).proj ∈
        (collarModel 2).interior (handlebodies (p₀ := p₀) hc).carrier) ∧
      bhmvStateSpace.vector ℂ A (K.map (contMDiff_nearMap hc) (injective_nearMap hc)
        (isOrientationPreserving_nearMap hc).injective_mfderiv) =
          bhmvStateSpace.vector ℂ A L := by
  obtain ⟨push, hpush, hinj, himm, h0, -, hdis, -, -⟩ := hc.exists_push (height 0)
  have h1 : ContMDiff (𝓡 3) (𝓡 3) ∞ (push 1) :=
    hpush.comp (contMDiff_const.prodMk contMDiff_id)
  have hiso := L.isotopyStep_map_family hpush hinj himm h0 rfl contMDiff_id h1
    Function.injective_id (hinj 1) (fun x => by rw [mfderiv_id]; exact Function.injective_id)
    (himm 1)
  rw [FramedLink.map_id_eq] at hiso
  obtain ⟨M, hM⟩ := (L.map h1 (hinj 1) (himm 1)).exists_map_subtypeVal_eq
    (EmbeddedDomain.lowerInterior hc) (by
      rw [FramedLink.image_map]
      rintro _ ⟨z, -, rfl⟩
      exact fun h => disjoint_left.1 hdis (mem_range_self z) h)
  refine ⟨EmbeddedDomain.lowerLink hc p₀ M, EmbeddedDomain.lowerLink_mem_interior hc p₀ M, ?_⟩
  have hval : ∀ w : EmbeddedDomain.lowerInterior hc, Injective (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : EmbeddedDomain.lowerInterior hc → standardHandlebodyUnion [g]) w) :=
    fun w => (ManifoldOrientation.bijective_differential_val (I := 𝓡 3)
      (EmbeddedDomain.lowerInterior hc) w).1
  refine congrArg Submodule.Quotient.mk ((SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_support_eq ?_)).trans
      (SkeinModule.mk_eq_mk_of_isIsotopic (.rel _ _ hiso)).symm)
  rw [← hM Subtype.val_injective hval, FramedLink.support_map M]
  refine (FramedLink.support_map ..).trans ((congrArg _ (FramedLink.support_map ..)).trans
    ((image_image_tangentMap
      (fun v _ => (EmbeddedDomain.contMDiff_lowerIncl hc p₀).mdifferentiable (by simp) _)
      (fun v _ => (contMDiff_nearMap hc).mdifferentiable (by simp) _)).trans ?_))
  rw [EmbeddedDomain.nearMap_lowerIncl]

variable {p : ℕ} {a : ℂˣ}
  {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
  (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
include hp ha hθ

/-- The invariant of the two sides with links is `η κ ^ k` times the bracket of their union. -/
theorem exists_evaluate_eq_bracket :
    ∃ k : ℤ, ∀ (L : FramedLink (collarModel 2) (complement hc hp₀).carrier) (hL hL0)
      (K : FramedLink (collarModel 2) (reverseDomain (p₀ := p₀) hc).Space) (hK),
      bhmvSpace.evaluate θ ((testPair (p₀ := p₀) hc 0).withLink K hK)
          (bhmvSpace.vector θ ((fillingPair hc hp₀ 0).withLink L hL)) =
        LinkDiagram.so3Eta p a * LinkDiagram.bhmvKappa p a ^ k *
          spaceBracket a (SkeinModule.unionMap ℂ a
            (contMDiff_subtype_val.comp (contMDiff_nearMap hc))
            (Subtype.val_injective.comp (injective_nearMap hc))
            (isOrientationPreserving_val_nearMap (p₀ := p₀) hc)
            (farLink hc hp₀ L hL hL0) (disjoint_farLink_nearMap hc hp₀ L)
            (SkeinModule.mk (I := collarModel 2) (reverseDomain (p₀ := p₀) hc).orientation ℂ a
              K)) := by
  have hlin : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
      ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) A.carrier) v,
        A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K) := fun A _ =>
    (A.exists_pairFunctional hp ha).imp fun _ h => h.1
  obtain ⟨β, hβ⟩ := exists_theta_comp hc hp₀ hθ hlin 0 0
  set k := ((fillingPair hc hp₀ 0).comp (testPair (p₀ := p₀) hc 0)).weight
  -- the functional is a multiple of the bracket
  set e := SkeinModule.mk (standardOrientation 3) ℂ a
    (FramedLink.emptyLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) with he
  have hβe : β = β e • spaceBracket a := SkeinModule.hom_ext fun X => by
    obtain ⟨r, hr⟩ := BHMVPlanar.spanSpace ℂ a X
    rw [hr, LinearMap.smul_apply, map_smul, map_smul, ← he, Skein.SpaceBracket.spaceBracket_empty]
    simp only [smul_eq_mul, mul_one, mul_comm]
  suffices hC : β e = LinkDiagram.so3Eta p a * LinkDiagram.bhmvKappa p a ^ k by
    refine ⟨k, fun L hL hL0 K hK => ?_⟩
    rw [bhmvSpace.evaluate_vector, hβ L hL hL0 K hK, hβe, LinearMap.smul_apply, smul_eq_mul, hC]
  -- the value on the empty links
  have : ConnectedSpace orientedSphereThree.carrier := Subtype.connectedSpace
    (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      zero_le_one)
  obtain ⟨Φ, hΦ⟩ := hlin orientedSphereThree inferInstance
  obtain ⟨L₀, hL₀, hv⟩ := orientedSphereThree_isPairValue_empty hp ha
  let L := FramedLink.emptyLink (collarModel 2) (complement hc hp₀).carrier
  let K := FramedLink.emptyLink (collarModel 2) (reverseDomain (p₀ := p₀) hc).Space
  have hL : ∀ i t, (L.band i t).proj ∈ (collarModel 2).interior (complement hc hp₀).carrier :=
    fun i => i.elim0
  have hK : ∀ i t, (K.band i t).proj ∈
      (collarModel 2).interior (handlebodies (p₀ := p₀) hc).carrier := fun i => i.elim0
  have hL0 : ∀ i t, ((reverseDomain hc).outside (zero_mem_carrier hc hp₀)
      (zero_notMem_range hc hp₀)).val (L.band i t).proj ≠ 0 := fun i => i.elim0
  have h := hβ L hL hL0 K hK
  rw [SkeinModule.unionMap_mk, SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_support_eq (L' := FramedLink.emptyLink _ _)
      (show (⋃ i, range _) = ⋃ i, range _ from (iUnion_eq_empty.2 fun i => Fin.elim0 i).trans
        (iUnion_eq_empty.2 fun i => Fin.elim0 i).symm)), ← he] at h
  rw [← h, mul_comm, hΦ L₀ _ hv]
  exact EmbeddedDomain.theta_comp_filling hθ hΦ (reverseDomain (p₀ := p₀) hc)
    (isOrientationPreserving_collarMap hc) (zero_mem_carrier hc hp₀) (zero_notMem_range hc hp₀)
    0 0 L hL K hK L₀ (by
      rw [hL₀]
      exact union_empty_iff.2 ⟨image_eq_empty.2 (iUnion_eq_empty.2 fun i => Fin.elim0 i),
        image_eq_empty.2 (iUnion_eq_empty.2 fun i => Fin.elim0 i)⟩)

include hp₀ in
/-- A combination of tests whose class in the state space of the handlebody is zero gives the
functional zero. -/
theorem linearCombination_evaluate_eq_zero [ConnectedSpace S.surface.carrier]
    (x : {K : FramedLink (collarModel 2) (handlebodies (p₀ := p₀) hc).carrier //
      ∀ i t, (K.band i t).proj ∈
        (collarModel 2).interior (handlebodies (p₀ := p₀) hc).carrier} →₀ ℂ)
    (hx : (Finsupp.linearCombination ℂ fun K => bhmvStateSpace.vector ℂ a
      ((K.1 : FramedLink (collarModel 2) (reverseDomain (p₀ := p₀) hc).Space).map
        (contMDiff_nearMap hc) (injective_nearMap hc)
        (isOrientationPreserving_nearMap hc).injective_mfderiv)) x = 0) :
    (Finsupp.linearCombination ℂ fun K => bhmvSpace.evaluate θ
      ((testPair (p₀ := p₀) hc 0).withLink K.1 K.2)) x = 0 := by
  have : Nonempty S.surface.reverse.carrier :=
    (inferInstance : Nonempty S.surface.carrier)
  have : ConnectedSpace (fillingPair hc hp₀ 0).bordism.carrier :=
    connectedSpace_complement hc hp₀
  let z₀ : (fillingPair hc hp₀ 0).bordism.carrier :=
    (⟨0, Or.inl rfl⟩ : ((reverseDomain hc).outside (zero_mem_carrier hc hp₀)
      (zero_notMem_range hc hp₀)).carrier)
  obtain ⟨k, hk⟩ := exists_evaluate_eq_bracket hc hp₀ hp ha hθ
  refine LinearMap.ext_on (bhmvSpace.span_vector_avoiding_eq_top hp ha hθ
    (fillingPair hc hp₀ 0) z₀) ?_
  rintro _ ⟨L, hL, hL0, rfl⟩
  have hL0' : ∀ i t, ((reverseDomain hc).outside (zero_mem_carrier hc hp₀)
      (zero_notMem_range hc hp₀)).val (L.band i t).proj ≠ 0 := fun i t h =>
    hL0 i t (Subtype.ext h)
  let Test := {K : FramedLink (collarModel 2) (handlebodies (p₀ := p₀) hc).carrier //
    ∀ i t, (K.band i t).proj ∈ (collarModel 2).interior (handlebodies (p₀ := p₀) hc).carrier}
  let skein : (Test →₀ ℂ) →ₗ[ℂ]
      SkeinModule (I := collarModel 2) (reverseDomain (p₀ := p₀) hc).orientation ℂ a :=
    Finsupp.linearCombination ℂ fun K =>
      SkeinModule.mk (I := collarModel 2) (reverseDomain (p₀ := p₀) hc).orientation ℂ a K.1
  have key : ∀ y : Test →₀ ℂ, (Finsupp.linearCombination ℂ fun K => bhmvSpace.evaluate θ
      ((testPair (p₀ := p₀) hc 0).withLink K.1 K.2)) y
        (bhmvSpace.vector θ ((fillingPair hc hp₀ 0).withLink L hL)) =
      LinkDiagram.so3Eta p a * LinkDiagram.bhmvKappa p a ^ k *
        spaceBracket a (SkeinModule.unionMap ℂ a
          (contMDiff_subtype_val.comp (contMDiff_nearMap hc))
          (Subtype.val_injective.comp (injective_nearMap hc))
          (isOrientationPreserving_val_nearMap (p₀ := p₀) hc)
          (farLink hc hp₀ L hL hL0') (disjoint_farLink_nearMap hc hp₀ L) (skein y)) := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf', mul_add]
    | single K r =>
      simp only [skein, Finsupp.linearCombination_single, LinearMap.smul_apply, map_smul,
        hk L hL hL0' K.1 K.2, smul_eq_mul]
      ring
  have hstate : Submodule.Quotient.mk (SkeinModule.map ℂ a (contMDiff_nearMap hc)
      (injective_nearMap hc) (isOrientationPreserving_nearMap (p₀ := p₀) hc) (skein x)) =
        (0 : bhmvStateSpace ℂ a [g]) := by
    refine Eq.trans ?_ hx
    refine LinearMap.congr_fun (f := (Submodule.mkQ _).comp ((SkeinModule.map ℂ a
      (contMDiff_nearMap hc) (injective_nearMap hc)
      (isOrientationPreserving_nearMap (p₀ := p₀) hc)).comp skein)) ?_ x
    refine Finsupp.lhom_ext fun K r => ?_
    simp only [skein, LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul]
    exact congrArg (r • ·) (congrArg Submodule.Quotient.mk (SkeinModule.map_mk
      (contMDiff_nearMap hc) (injective_nearMap hc)
      (isOrientationPreserving_nearMap (p₀ := p₀) hc) _))
  rw [LinearMap.zero_apply, key x, IsBoundaryCollar.unionMap_eq_zero_of_mem_pairingRadical hc
    (contMDiff_nearMap hc) (injective_nearMap hc) (isOrientationPreserving_nearMap (p₀ := p₀) hc)
    (nearMap_mem_lowerPart hc) ((Submodule.Quotient.mk_eq_zero _).1 hstate)
    (farLink hc hp₀ L hL hL0') (disjoint_farLink_lowerPart hc hp₀ L)
    (isOrientationPreserving_val_nearMap hc) (disjoint_farLink_nearMap hc hp₀ L), map_zero,
    mul_zero]

include hp₀ in
/-- The tests of the handlebody side separate the vectors of the surface. -/
theorem eq_zero_of_forall_evaluate_eq_zero [ConnectedSpace S.surface.carrier] {v : bhmvSpace θ S}
    (hv : ∀ (K : FramedLink (collarModel 2) (handlebodies (p₀ := p₀) hc).carrier) (hK),
      bhmvSpace.evaluate θ ((testPair (p₀ := p₀) hc 0).withLink K hK) v = 0) : v = 0 := by
  have hinv : ∀ {W W'}, LinkedBordism.IsEquivalent W W' → θ W = θ W' :=
    fun {W W'} h => LinkedBordism.thetaValue_congr hp ha hθ h
  have huniq : ∀ (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty) x y,
      W.IsThetaValue p a x → W.IsThetaValue p a y → x = y := fun W x y =>
    LinkedBordism.IsThetaValue.unique fun A hA L s t hs ht => by
      obtain ⟨Φ, hΦ, -⟩ := A.exists_pairFunctional hp ha
      exact (hΦ L s hs).trans (hΦ L t ht).symm
  obtain ⟨B, hB⟩ := bhmvSpace.exists_form (S := S) (fun h => hinv h)
    (LinkedBordism.thetaValue_reverse ha hp hθ huniq)
  have hcongr : ∀ {y y' : LinkedBordism S ExtendedSurface.empty}, y.IsEquivalent y' →
      ∀ u, bhmvSpace.evaluate θ y u = bhmvSpace.evaluate θ y' u := fun {y y'} h u => by
    induction u using bhmvSpace.induction_vector with
    | h x => simpa using hinv (.comp (.refl x) h)
    | zero => simp
    | add u u' h h' => simp only [map_add, h, h']
    | smul r u h => simp only [map_smul, h]
  have he : ∀ z : LinkedBordism ExtendedSurface.empty S, ∀ u,
      B u (bhmvSpace.vector θ z) = bhmvSpace.evaluate θ z.reverse u := fun z u => by
    induction u using bhmvSpace.induction_vector with
    | h x => rw [hB, bhmvSpace.evaluate_vector]
    | zero => simp
    | add u u' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | smul r u h => simp only [map_smul, LinearMap.smul_apply, h]
  set H := (testPair (p₀ := p₀) hc 0).reverse
  have : ConnectedSpace H.bordism.carrier := connectedSpace_handlebodies hc hp₀
  refine bhmvSpace.ext_evaluate fun y => ?_
  have hy : B v (bhmvSpace.vector θ y.reverse) = 0 := by
    refine LinearMap.congr_fun (f := B v) (g := 0) (LinearMap.ext_on
      (bhmvSpace.span_vector_avoiding_eq_top hp ha hθ H (Classical.arbitrary _)) ?_) _
    rintro _ ⟨K, hK, -, rfl⟩
    rw [LinearMap.zero_apply, he]
    exact (hcongr (LinkedBordism.reverse_reverse
      ((testPair (p₀ := p₀) hc 0).withLink K hK)) v).trans (hv K hK)
  rwa [map_zero, hcongr (LinkedBordism.reverse_reverse y).symm, ← he]

end Canon.StandardPair

end
