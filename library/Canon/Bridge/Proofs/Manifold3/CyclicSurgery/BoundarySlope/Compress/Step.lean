/-
One compression, seen on the fundamental groups of the components.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Transfer

/-!
# One compression on fundamental groups

When a pinned surface is compressed, the free product of the groups of its components maps onto
that of the compressed surface with one more letter if the compressing circle does not separate its
component, over the fundamental group of the space, and the loops off the chart keep their classes
up to conjugation.

## Main results

* `CyclicSurgery.Compress.exists_step`
-/

open Set Metric Topology Function Canon
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk mk_trans mk_map trans_assoc symm_trans trans_symm trans_refl
  refl_trans)

noncomputable section

namespace CyclicSurgery.Compress

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}
  {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M} [T2Space M]
  (he : IsCompressionChart S e)
include he

omit [T2Space M] in
/-- The band lies in one component. -/
theorem mk_eq_of_mem_target {x : S} (hx : (x : M) ∈ e.target) :
    (ConnectedComponents.mk x : ConnectedComponents S) =
      ConnectedComponents.mk (anchor he true : S) := by
  have himage : Subtype.val '' (Subtype.val ⁻¹' e.target : Set S) =
      e '' (sphere 0 1 ×ˢ Ioo (-1) 1) := by
    rw [Subtype.image_preimage_coe]
    ext y
    constructor
    · rintro ⟨hyS, hyt⟩
      obtain ⟨h1, ht, -⟩ := he.band_coordinates hyS hyt
      exact ⟨e.symm y, ⟨mem_sphere_zero_iff_norm.2 h1, abs_lt.1 ht⟩, e.right_inv hyt⟩
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      have hs : p ∈ e.source :=
        he.mem_source (by rw [mem_sphere_zero_iff_norm.1 h1]; exact one_lt_two) (abs_lt.2 h2)
      exact ⟨(he.mem_iff p hs).2 (mem_sphere_zero_iff_norm.1 h1), e.map_source hs⟩
  have hsphere : IsPathConnected (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one
  have hband : IsPreconnected (Subtype.val ⁻¹' e.target : Set S) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, himage]
    refine ((hsphere.isConnected.isPreconnected.prod isPreconnected_Ioo).image e
      (e.continuousOn.mono ?_))
    intro p hp
    exact he.mem_source (by rw [mem_sphere_zero_iff_norm.1 hp.1]; exact one_lt_two)
      (abs_lt.2 hp.2)
  exact ConnectedComponents.coe_eq_coe'.2
    (hband.subset_connectedComponent (anchor he true).2.1 hx)

variable [LocallyPathConnectedSpace (compressed S e)]
  (hT : IsTopologicalManifoldWithBoundary 2 (compressed S e))
  (hint : (Subtype.val ⁻¹' compressionCentres e : Set (compressed S e)) ⊆
    manifoldInterior 2 (compressed S e))

include hT hint in
/-- Points off the rim with images in one component lie in one component. -/
theorem mk_eq_of_mk_toComp_eq {z z' : restSet S e}
    (h : (ConnectedComponents.mk (toComp he z) : ConnectedComponents (compressed S e)) =
      ConnectedComponents.mk (toComp he z')) :
    (ConnectedComponents.mk (z' : S) : ConnectedComponents S) = ConnectedComponents.mk (z : S) := by
  have hj := ConnectedComponents.coe_eq_coe'.1 h.symm
  rw [← pathComponent_eq_connectedComponent] at hj
  obtain ⟨δ, -⟩ := exists_map_toComp_eq he hT hint (mk hj.somePath)
  induction δ using Path.Homotopic.Quotient.ind with | mk δ => ?_
  exact Pinned.mk_eq_of_path (mk (δ.map continuous_subtype_val))

/-- A component of the surface over a component of the compressed surface without centres. -/
theorem exists_mk_toComp_eq {E : ConnectedComponents (compressed S e)}
    (hp : E ≠ ConnectedComponents.mk (centre he true))
    (hq : E ≠ ConnectedComponents.mk (centre he false)) {z : restSet S e}
    (hz : ConnectedComponents.mk (toComp he z) = E) {x : S}
    (hx : (ConnectedComponents.mk x : ConnectedComponents S) = ConnectedComponents.mk (z : S)) :
    ∃ h : x ∈ restSet S e, ConnectedComponents.mk (toComp he ⟨x, h⟩) = E := by
  set W : Set (compressed S e) := {w | ConnectedComponents.mk w = E}
  have hW : IsClopen W := by
    obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe E
    have : W = connectedComponent w := Set.ext fun v => ConnectedComponents.coe_eq_coe'
    rw [this]
    exact ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hR : IsOpen (restSet S e) :=
    (isClosed_rim he).1.isOpen_compl.preimage continuous_subtype_val
  set U : Set S := Subtype.val '' (toComp he ⁻¹' W)
  have hU : IsClopen U := by
    refine ⟨?_, hR.isOpenMap_subtype_val _ (hW.2.preimage (toComp he).continuous)⟩
    have hUc : Uᶜ = Subtype.val ⁻¹' e.target ∪ Subtype.val '' (toComp he ⁻¹' Wᶜ) := by
      ext y
      constructor
      · intro hy
        by_cases hyr : y ∈ restSet S e
        · exact .inr ⟨⟨y, hyr⟩, fun h => hy ⟨⟨y, hyr⟩, h, rfl⟩, rfl⟩
        · exact .inl ((isClosed_rim he).2 (not_not.1 hyr))
      · rintro (hyt | ⟨w, hw, rfl⟩) ⟨v, hv, hvy⟩
        · subst hvy
          obtain ⟨b, hb⟩ := exists_mem_sideSet he hyt v.2
          have hc := mk_toComp_of_mem he (⟨v, hb⟩ : sideSet S e b)
          cases b
          · exact hq (hv.symm.trans hc)
          · exact hp (hv.symm.trans hc)
        · exact hw (Subtype.ext hvy ▸ hv)
    rw [← isOpen_compl_iff, hUc]
    exact (e.open_target.preimage continuous_subtype_val).union
      (hR.isOpenMap_subtype_val _ (hW.compl.2.preimage (toComp he).continuous))
  obtain ⟨⟨_, h⟩, hw, rfl⟩ := hU.connectedComponent_subset
    (show (z : S) ∈ U from ⟨z, hz, rfl⟩) (ConnectedComponents.coe_eq_coe'.1 hx)
  exact ⟨h, hw⟩

include hT hint in
/-- **One compression on fundamental groups.** -/
theorem exists_step [LocallyPathConnectedSpace S] (hS : IsTopologicalManifoldWithBoundary 2 S)
    {x₀ : M} (P : Pinned S x₀) :
    ∃ (P' : Pinned (compressed S e) x₀) (ψ : P.Factors →* P'.Group (Crossing he)),
      (P'.toM (crossLetter he x₀ P')).comp ψ = P.factorsToM ∧ Surjective ψ ∧
      ∀ (D : ConnectedComponents S) (a : S) (a' : compressed S e), (a : M) = a' →
        (a : M) ∉ e.target → ∀ c : Quotient (P.base D) a, ∃ g : P'.Group (Crossing he),
          ∀ (k : Path a a) (k' : Path a' a'), (∀ t, (k t : M) = k' t) →
            (∀ t, (k t : M) ∉ e.target) →
              ψ (P.factor D (FundamentalGroup.fromPath ((c.trans (mk k)).trans c.symm))) =
                g * Monoid.Coprod.inl ((P'.value (mk k'))⁻¹) * g⁻¹ := by
  classical
  obtain ⟨P', z, hz, hzp, hout, hacross⟩ := exists_pinned_compressed he P
  obtain ⟨Θ, hΘ, hrest, hband⟩ := exists_transport he P' hS
  have hM : ∀ {a b : S} (q : Quotient a b), P'.toM (crossLetter he x₀ P') (Θ q) =
      conjLoop (connect he P' a) (q.map ⟨Subtype.val, continuous_subtype_val⟩)
        (connect he P' b) := toM_transport he P' hacross hΘ hrest hband
  set p : ConnectedComponents (compressed S e) := ConnectedComponents.mk (centre he true)
  set q : ConnectedComponents (compressed S e) := ConnectedComponents.mk (centre he false)
  set A₁ : restSet S e := ⟨anchor he true, sideSet_subset_restSet he true (anchor he true).2⟩
  set A₂ : restSet S e := ⟨anchor he false, sideSet_subset_restSet he false (anchor he false).2⟩
  have hA₁ : (ConnectedComponents.mk (toComp he A₁) : ConnectedComponents (compressed S e)) = p :=
    mk_toComp_of_mem he _
  have hA₂ : (ConnectedComponents.mk (toComp he A₂) : ConnectedComponents (compressed S e)) = q :=
    mk_toComp_of_mem he _
  -- the chosen points keep their connecting paths
  have hconn : ∀ E, (E = p ∨ E ≠ q) → connect he P' (z E : S) = P.outTo (z E : S) := fun E hE => by
    show dite _ _ _ = _
    rw [dif_pos (z E).2]
    show (P'.outTo (toComp he (z E))).trans (slidePath he (z E)).symm = _
    rw [hout E hE, trans_assoc, trans_symm, trans_refl]
  -- a point in each component
  have hex : ∀ D : ConnectedComponents S, ∃ (a : S) (c : Quotient (P.base D) a),
      (P.out D).trans (c.map ⟨Subtype.val, continuous_subtype_val⟩) = connect he P' a ∧
        (D = ConnectedComponents.mk (A₁ : S) → a = (A₁ : S)) ∧
        ∀ E, E ≠ p → E ≠ q →
          (ConnectedComponents.mk (z E : S) : ConnectedComponents S) = D → a = (z E : S) := by
    intro D
    have hc : ∀ (D : ConnectedComponents S) (a : S), ConnectedComponents.mk a = D →
        connect he P' a = P.outTo a → ∃ c : Quotient (P.base D) a,
          (P.out D).trans (c.map ⟨Subtype.val, continuous_subtype_val⟩) = connect he P' a := by
      rintro _ a rfl ha
      exact ⟨P.toPoint a, ha.symm⟩
    by_cases hD : D = ConnectedComponents.mk (A₁ : S)
    · obtain ⟨c, hc⟩ := hc D (z p : S) (by rw [hzp]; exact hD.symm) (hconn p (.inl rfl))
      refine ⟨_, c, hc, fun _ => by rw [hzp], fun E hEp hEq hE => absurd ?_ hEp⟩
      obtain ⟨h, hh⟩ := exists_mk_toComp_eq he hEp hEq (hz E) (x := (A₁ : S))
        (hD.symm.trans hE.symm)
      exact hh.symm.trans hA₁
    have hb : P.base D ∈ restSet S e := fun h => hD <| (P.mk_base D).symm.trans
      (mk_eq_of_mem_target he ((isClosed_rim he).2 h))
    set E₀ : ConnectedComponents (compressed S e) :=
      ConnectedComponents.mk (toComp he ⟨P.base D, hb⟩)
    have hzD : (ConnectedComponents.mk (z E₀ : S) : ConnectedComponents S) = D :=
      (mk_eq_of_mk_toComp_eq he hT hint (z := ⟨P.base D, hb⟩) (z' := z E₀) (hz E₀).symm).trans
        (P.mk_base D)
    have hq' : E₀ ≠ q := fun h => hD <| (P.mk_base D).symm.trans <|
      ((mk_eq_of_mk_toComp_eq he hT hint (z := ⟨P.base D, hb⟩) (z' := A₂)
        (h.trans hA₂.symm)).symm).trans (mk_eq_of_mem_target he (anchor he false).2.1)
    obtain ⟨c, hc⟩ := hc D (z E₀ : S) hzD (hconn E₀ (.inr hq'))
    refine ⟨_, c, hc, fun h => absurd h hD, fun E hEp hEq hE => ?_⟩
    obtain ⟨h, hh⟩ := exists_mk_toComp_eq he hEp hEq (hz E) (x := P.base D)
      ((P.mk_base D).trans hE.symm)
    rw [show E₀ = E from hh]
  choose a c hc ha₁ haz using hex
  let ψ : P.Factors →* P'.Group (Crossing he) :=
    Monoid.CoprodI.lift (M := fun D => FundamentalGroup S (P.base D))
      fun D => (hΘ.hom (a D)).comp (pull (c D).symm)
  have hψ : ∀ (D : ConnectedComponents S) (g : FundamentalGroup S (P.base D)),
      ψ (P.factor D g) = hΘ.hom (a D) (pull (c D).symm g) := fun D g =>
    Monoid.CoprodI.lift_of (M := fun D => FundamentalGroup S (P.base D)) _ g
  refine ⟨P', ψ, ?_, ?_, ?_⟩
  · refine Monoid.CoprodI.ext_hom (M := fun D => FundamentalGroup S (P.base D)) _ _ fun D => ?_
    refine MonoidHom.ext fun g => ?_
    show P'.toM _ (ψ (P.factor D g)) = P.factorsToM (P.factor D g)
    rw [hψ]
    show P'.toM _ (Θ _)⁻¹ = _
    rw [map_inv, hM, conjLoop, inv_inv, ← hc D]
    refine Eq.trans ?_
      (Monoid.CoprodI.lift_of (M := fun D => FundamentalGroup S (P.base D)) _ g).symm
    let ι : C(S, M) := ⟨Subtype.val, continuous_subtype_val⟩
    show FundamentalGroup.fromPath ((((P.out D).trans ((c D).map ι)).trans
        ((((c D).symm.trans (FundamentalGroup.toPath g)).trans (c D).symm.symm).map ι)).trans
          ((P.out D).trans ((c D).map ι)).symm) =
      FundamentalGroup.fromPath (((P.out D).trans ((FundamentalGroup.toPath g).map ι)).trans
        (P.out D).symm)
    simp only [map_trans', map_symm', symm_trans', symm_symm', trans_assoc]
    congr 2
    simp only [← trans_assoc, trans_symm, refl_trans]
  · -- the image holds the values of the loops at the chosen points
    set K := ψ.range
    have hloop : ∀ D (ℓ : Quotient (a D) (a D)), Θ ℓ ∈ K := fun D ℓ => by
      refine inv_mem_iff.1 ⟨P.factor D (pull (c D) (FundamentalGroup.fromPath ℓ)), ?_⟩
      rw [hψ]
      show (Θ (((c D).symm.trans (((c D).trans ℓ).trans (c D).symm)).trans (c D).symm.symm))⁻¹ = _
      rw [symm_symm']
      simp only [trans_assoc, symm_trans, trans_refl]
      rw [← trans_assoc, symm_trans, refl_trans]
    set K' : Subgroup P'.Factors := K.comap Monoid.Coprod.inl
    have hfac : ∀ y : compressed S e, (∀ ℓ : Quotient y y, P'.value ℓ ∈ K') → ∀ E,
        (ConnectedComponents.mk y : ConnectedComponents (compressed S e)) = E →
          (P'.factor E).range ≤ K' := by
      rintro y hy E rfl
      exact P'.range_of_le hy
    have hlift : ∀ w : restSet S e, (∀ ℓ : Quotient (w : S) (w : S), Θ ℓ ∈ K) →
        ∀ ℓ : Quotient (toComp he w) (toComp he w), P'.value ℓ ∈ K' := by
      intro w hw ℓ
      obtain ⟨δ, rfl⟩ := exists_map_toComp_eq he hT hint ℓ
      induction δ using Path.Homotopic.Quotient.ind with | mk δ => ?_
      show Monoid.Coprod.inl _ ∈ K
      rw [← hrest]
      exact hw _
    have hK₁ : ∀ ℓ : Quotient (A₁ : S) (A₁ : S), Θ ℓ ∈ K := fun ℓ => by
      have h := hloop (ConnectedComponents.mk (A₁ : S))
      rw [ha₁ _ rfl] at h
      exact h ℓ
    have hp : (P'.factor p).range ≤ K' := hfac _ (hlift A₁ hK₁) p hA₁
    -- the path across the band
    have hsrc : ∀ t : I, ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)),
        1 / 2 - (t : ℝ)) ∈ e.source := fun t =>
      he.mem_source (by simp) (abs_lt.2 ⟨by linarith [t.2.2], by linarith [t.2.1]⟩)
    have hmem : ∀ t : I,
        e (EuclideanSpace.single 0 1, 1 / 2 - (t : ℝ)) ∈ S := fun t =>
      (he.mem_iff _ (hsrc t)).2 (by simp)
    let β : Path (A₁ : S) (A₂ : S) :=
      { toFun := fun t => ⟨_, hmem t⟩
        continuous_toFun :=
          (e.continuousOn.comp_continuous (by fun_prop) hsrc).subtype_mk hmem
        source' := Subtype.ext (by simp [A₁, anchor])
        target' := Subtype.ext (by norm_num [A₂, anchor]) }
    have hβ : ∀ t, (β t : M) ∈ e.target := fun t => e.map_source (hsrc t)
    set v₁ := P'.value (radialPath he true (anchor he true))
    set v₂ := P'.value (radialPath he false (anchor he false))
    have hv₁ : v₁ ∈ K' := hp (P'.value_mem_range _)
    have hΘβ : Θ (mk β) = (Monoid.Coprod.inl v₁)⁻¹ *
        (crossValue he P' false * Monoid.Coprod.inl v₂) := by
      rw [hband β hβ, show (A₁ : S) = ((anchor he true : sideSet S e true) : S) from rfl,
        show (A₂ : S) = ((anchor he false : sideSet S e false) : S) from rfl,
        bandValue_of_mem, bandValue_of_mem, crossValue, dif_neg (by simp), one_mul]
    have hall : ∀ E, (P'.factor E).range ≤ K' := by
      intro E
      by_cases hEp : E = p
      · exact hEp ▸ hp
      by_cases hEq : E = q
      · refine hfac (centre he false) (fun ℓ => ?_) E hEq.symm
        obtain ⟨δ, hδ⟩ := exists_map_toComp_eq he hT hint (z := A₂) (z' := A₂)
          (((radialPath he false (anchor he false)).symm.trans ℓ).trans
            (radialPath he false (anchor he false)))
        induction δ using Path.Homotopic.Quotient.ind with | mk δ => ?_
        have hcr : crossValue he P' false = 1 := dif_neg fun h => hEp (hEq.trans h.2.symm)
        have h := hK₁ (((mk β).trans (mk (δ.map continuous_subtype_val))).trans (mk β).symm)
        have hval : P'.value ((mk δ).map (toComp he)) = v₂⁻¹ * P'.value ℓ * v₂ := by
          rw [hδ, P'.isTransport_value, P'.isTransport_value, P'.isTransport_value.map_symm]
        rw [hΘ, hΘ, hΘ.map_symm, hΘβ, hcr, one_mul, hrest δ, hval] at h
        show Monoid.Coprod.inl (P'.value ℓ) ∈ K
        have hv : (Monoid.Coprod.inl v₁ : P'.Group (Crossing he)) ∈ K := hv₁
        convert K.mul_mem (K.mul_mem hv h) (K.inv_mem hv) using 1
        simp only [map_mul, map_inv]
        group
      · refine hfac (toComp he (z E)) (hlift (z E) fun ℓ => ?_) E (hz E)
        have h := hloop (ConnectedComponents.mk (z E : S))
        rw [haz _ E hEp hEq rfl] at h
        exact h ℓ
    have hin : ∀ x : P'.Factors, Monoid.Coprod.inl x ∈ K := fun x => by
      show x ∈ K'
      induction x using Monoid.CoprodI.induction_on with
      | one => exact K'.one_mem
      | of E g => exact hall E ⟨g, rfl⟩
      | mul u v hu hv => exact K'.mul_mem hu hv
    have hletter : ∀ l : Crossing he, Monoid.Coprod.inr (FreeGroup.of l) ∈ K := by
      intro l
      have hj := ConnectedComponents.coe_eq_coe'.1 (hA₁.trans (l.2.trans hA₂.symm))
      rw [← pathComponent_eq_connectedComponent] at hj
      obtain ⟨δ, -⟩ := exists_map_toComp_eq he hT hint (mk hj.somePath)
      induction δ using Path.Homotopic.Quotient.ind with | mk δ => ?_
      have h := hK₁ ((mk β).trans (mk (δ.map continuous_subtype_val)))
      rw [hΘ, hΘβ, hrest δ] at h
      have hcr : crossValue he P' false = Monoid.Coprod.inr (FreeGroup.of l) :=
        dif_pos ⟨rfl, l.2⟩
      rw [← hcr]
      convert K.mul_mem (K.mul_mem (hin v₁) h)
        (K.inv_mem (K.mul_mem (hin v₂) (hin (P'.value ((mk δ).map (toComp he)))))) using 1
      group
    refine MonoidHom.range_eq_top.1 (eq_top_iff.2 fun x hx => ?_)
    clear hx
    induction x using Monoid.Coprod.induction_on with
    | inl x => exact hin x
    | inr w =>
      induction w using FreeGroup.induction_on with
      | C1 => rw [map_one]; exact K.one_mem
      | of l => exact hletter l
      | inv_of l _ => rw [map_inv]; exact K.inv_mem (hletter l)
      | mul u v hu hv => rw [map_mul]; exact K.mul_mem hu hv
    | mul u v hu hv => exact K.mul_mem hu hv
  · intro D s s' hss hs cs
    have hs' : s ∈ restSet S e := fun h => hs ((isClosed_rim he).2 h)
    obtain rfl : s' = toComp he ⟨s, hs'⟩ := Subtype.ext <| by
      show (s' : M) = toCompressed e (s : M)
      rw [toCompressed, if_neg hs, hss]
    refine ⟨Θ ((c D).symm.trans cs), fun k k' hk hkt => ?_⟩
    have hkr : ∀ t, k t ∈ restSet S e := fun t h => hkt t ((isClosed_rim he).2 h)
    let κ : Path (⟨s, hs'⟩ : restSet S e) ⟨s, hs'⟩ :=
      { toFun := fun t => ⟨k t, hkr t⟩
        source' := Subtype.ext k.source
        target' := Subtype.ext k.target }
    have hk' : (mk κ).map (toComp he) = mk k' := by
      rw [← mk_map]
      refine congrArg mk (Path.ext (funext fun t => Subtype.ext ?_))
      show toCompressed e (k t : M) = _
      rw [toCompressed, if_neg (hkt t), hk t]
    have hval : Θ (mk k) = Monoid.Coprod.inl (P'.value (mk k')) := by
      rw [show k = κ.map continuous_subtype_val from Path.ext rfl, hrest κ, hk']
    rw [hψ, map_inv, ← hval]
    show (Θ (((c D).symm.trans ((cs.trans (mk k)).trans cs.symm)).trans (c D).symm.symm))⁻¹ = _
    simp only [hΘ _ _, hΘ.map_symm, mul_inv_rev, inv_inv, mul_assoc]

end CyclicSurgery.Compress

end
