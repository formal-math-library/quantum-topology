/-
Two handles of index one which do not meet stand on four discs.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Configuration
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Lifting

/-!
# Configurations exist

When the belt of the first of two handles of index one is carried to a circle which is apart from
the belt of the second, the feet of the second are pushed off the tube of the first and down to
the bottom surface, where they are smoothed off the feet of the first.

## Main results

* `BordismPresentation.Surgery.exists_isConfiguration`: the configuration.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

variable {K L M : ClosedOrientedManifold 2}

/-- The pieces of a handle with a belt. -/
theorem IsBelt.exists_handlePieces {x : L ⟶ M} {γ : C(Circle, M.carrier)} (hx : IsBelt x γ) :
    ∃ (W : BordismB L M) (d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier)
      (e : L.carrier × I → W.carrier)
      (h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier),
      x = Hom.mk W ∧ IsHandlePieces W d e h ∧
        ∀ u, W.outEnd (γ u) = h (⟨1 / 2, by norm_num, by norm_num⟩, discBoundary u) := by
  obtain ⟨W, d, c, h, e, hd, hc, hh, hhi, hu, h0, h1, hm, hγ⟩ := hx
  exact ⟨W, d, c, h, e, ⟨hd, hc, hh, hhi, hu, fun i z => by cases i <;> simp [h0, h1], hm⟩, hγ⟩

/-- Circles which a class carries are the same in any of its bordisms. -/
theorem Carried.sameCircle {x : L ⟶ M} {a : C(Circle, L.carrier)} {b : C(Circle, M.carrier)}
    (hc : Carried x (some a) (some b)) {W : BordismB L M} (e : x = Hom.mk W) :
    SameCircle (W.inEnd.comp a) (W.outEnd.comp b) := by
  obtain ⟨hc⟩ := hc
  obtain ⟨W', hW', hab⟩ := hc
  obtain ⟨ψ, hin, hout⟩ :=
    BordismB.Equiv.exists_homeomorph (Hom.mk_eq_mk_iff.1 (hW'.symm.trans e))
  have h := hab.map ⟨ψ, ψ.continuous⟩
  rwa [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc,
    show (⟨ψ, ψ.continuous⟩ : C(W'.carrier, W.carrier)).comp W'.inEnd = W.inEnd from
      ContinuousMap.ext hin,
    show (⟨ψ, ψ.continuous⟩ : C(W'.carrier, W.carrier)).comp W'.outEnd = W.outEnd from
      ContinuousMap.ext hout] at h

/-- Two embedded closed discs off the closed feet are moved onto smooth ones there, disjoint
from shrunk planes of the feet. -/
theorem exists_family_smooth_feet {d : Bool → EuclideanSpace ℝ (Fin 2) → K.carrier}
    (hd : IsDiscPair d) {D₀ : Bool → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → K.carrier}
    (hD₀ : ∀ i, Continuous (D₀ i)) (hD₀i : Injective (uncurry D₀))
    (hoff : ∀ i z, D₀ i z ∉ feet d) :
    ∃ (P : I → K.carrier ≃ₜ K.carrier) (d' D : Bool → EuclideanSpace ℝ (Fin 2) → K.carrier)
      (S : Set K.carrier), Continuous (fun p : I × K.carrier => P p.1 p.2) ∧
        P 0 = Homeomorph.refl K.carrier ∧ IsCompact S ∧ Disjoint S (feet d) ∧
        (∀ t x, x ∉ S → P t x = x) ∧ IsDiscPair d' ∧
        (∀ i, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, d' i v = d i v) ∧
        (∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (D i)) ∧ Injective (uncurry (fourPlanes d' D)) ∧
        ∀ i z, P 1 (D₀ i z) = D i z := by
  have hdc : ∀ i, Continuous (d i) := fun i => (hd.isLocalDiffeomorph i).contMDiff.continuous
  have hfeet : IsClosed (feet d) := (isCompact_iUnion fun i =>
    (isCompact_closedBall _ _).image (hdc i)).isClosed
  have : LocallyCompactSpace K.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) K.carrier
  obtain ⟨U₀, U₁, hU₀, hU₁, hD₀U, hD₁U, hUd⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_range (hD₀ false)) (isCompact_range (hD₀ true)) (by
      refine disjoint_left.2 ?_
      rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
      exact Bool.false_ne_true (Prod.ext_iff.1 (@hD₀i (false, z) (true, z') hz'.symm)).1)
  obtain ⟨L₀, hL₀, hDL₀, hLU₀⟩ := exists_compact_between (isCompact_range (hD₀ false))
    (hU₀.inter hfeet.isOpen_compl) (subset_inter hD₀U (range_subset_iff.2 (hoff false)))
  obtain ⟨L₁, hL₁, hDL₁, hLU₁⟩ := exists_compact_between (isCompact_range (hD₀ true))
    (hU₁.inter hfeet.isOpen_compl) (subset_inter hD₁U (range_subset_iff.2 (hoff true)))
  have hLd : ∀ x ∈ L₀, x ∉ L₁ := fun x h h' => disjoint_left.1 hUd (hLU₀ h).1 (hLU₁ h').1
  obtain ⟨P₀, D₀', C₀, hP₀, hP₀0, hP₀s, hD₀s, hD₀si, hC₀, hC₀L, hD₀C, hPD₀⟩ :=
    exists_family_smooth_plane (hD₀ false)
      (fun z z' h => (Prod.ext_iff.1 (@hD₀i (false, z) (false, z') h)).2) isOpen_interior hDL₀
  obtain ⟨P₁, D₁', C₁, hP₁, hP₁0, hP₁s, hD₁s, hD₁si, hC₁, hC₁L, hD₁C, hPD₁⟩ :=
    exists_family_smooth_plane (hD₀ true)
      (fun z z' h => (Prod.ext_iff.1 (@hD₀i (true, z) (true, z') h)).2) isOpen_interior hDL₁
  -- shrink the planes of the feet
  have hO : ∀ i, ∃ δ > 0, thickening δ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ⊆
      d i ⁻¹' (L₀ ∪ L₁)ᶜ := fun i =>
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_thickening_subset_open
      ((hL₀.union hL₁).isClosed.isOpen_compl.preimage (hdc i)) fun v hv hm =>
        hm.elim (fun h => (hLU₀ h).2 (mem_iUnion.2 ⟨i, v, hv, rfl⟩))
          fun h => (hLU₁ h).2 (mem_iUnion.2 ⟨i, v, hv, rfl⟩)
  choose δ hδ hδO using hO
  have hm : 0 < min (δ false) (δ true) := lt_min (hδ _) (hδ _)
  obtain ⟨r, hr, hri, hrρ, hr1⟩ := Handle.exists_squash (EuclideanSpace ℝ (Fin 2))
    (show 1 < (1 + min (δ false) (δ true)) ^ 2 by nlinarith)
  have hrO : ∀ i v, d i (r v) ∉ L₀ ∪ L₁ := fun i v => hδO i <| by
    rw [thickening_closedBall (hδ i) zero_le_one, mem_ball_zero_iff]
    have : ‖r v‖ < 1 + min (δ false) (δ true) := by
      nlinarith [hrρ v, norm_nonneg (r v)]
    have : min (δ false) (δ true) ≤ δ i := by cases i <;> simp
    linarith
  let D : Bool → EuclideanSpace ℝ (Fin 2) → K.carrier := fun i => cond i D₁' D₀'
  have hDL : ∀ i v, D i v ∈ cond i L₁ L₀ := by
    rintro (_ | _) v
    exacts [interior_subset (hC₀L (hD₀C (mem_range_self v))),
      interior_subset (hC₁L (hD₁C (mem_range_self v)))]
  refine ⟨fun t => (P₀ t).trans (P₁ t), fun i v => d i (r v), D, L₀ ∪ L₁,
    hP₁.comp (continuous_fst.prodMk hP₀), ?_, hL₀.union hL₁, ?_, ?_, ⟨fun i v => ?_, ?_⟩,
    fun i v hv => congrArg (d i) (hr1 v (mem_closedBall_zero_iff.1 hv)), ?_, ?_, ?_⟩
  · ext x
    simp [hP₀0, hP₁0]
  · exact disjoint_union_left.2 ⟨disjoint_left.2 fun x h => (hLU₀ h).2,
      disjoint_left.2 fun x h => (hLU₁ h).2⟩
  · intro t x hx
    rw [Homeomorph.trans_apply, hP₀s t x fun h => hx (.inl (interior_subset h)),
      hP₁s t x fun h => hx (.inr (interior_subset h))]
  · exact (hr v).comp (g := d i) (hg := hd.isLocalDiffeomorph i _)
  · rintro ⟨i, v⟩ ⟨i', v'⟩ h
    obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 (@hd.injective (i, r v) (i', r v') h)
    exact Prod.ext rfl (hri h')
  · rintro (_ | _)
    exacts [hD₀s, hD₁s]
  · rintro ⟨⟨_ | _, i⟩, v⟩ ⟨⟨_ | _, i'⟩, v'⟩ h
    · obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 (@hd.injective (i, r v) (i', r v') h)
      rw [hri h']
    · exfalso
      refine hrO i v ((show d i (r v) = D i' v' from h) ▸ ?_)
      cases i'
      exacts [.inl (hDL false v'), .inr (hDL true v')]
    · exfalso
      refine hrO i' v' ((show D i v = d i' (r v') from h) ▸ ?_)
      cases i
      exacts [.inl (hDL false v), .inr (hDL true v)]
    · obtain rfl : i = i' := by
        cases i <;> cases i'
        exacts [rfl, (hLd _ (hDL false v) ((show D false v = D true v' from h) ▸ hDL true v')).elim,
          (hLd _ ((show D true v = D false v' from h) ▸ hDL false v') (hDL true v)).elim, rfl]
      rw [show v = v' by cases i; exacts [hD₀si h, hD₁si h]]
  · rintro (_ | _) z
    · show P₁ 1 (P₀ 1 (D₀ false z)) = D₀' z
      rw [hPD₀]
      exact hP₁s 1 _ fun h => hLd _ (hDL false z) (interior_subset h)
    · show P₁ 1 (P₀ 1 (D₀ true z)) = D₁' z
      rw [hP₀s 1 _ fun h => hLd _ (interior_subset h)
        (interior_subset (hDL₁ (mem_range_self z))), hPD₁]

/-- **Configurations exist.**  Two handles of index one such that the belt of the first is carried
to a circle apart from the belt of the second stand on four discs. -/
theorem exists_isConfiguration {x : K ⟶ L} {y : L ⟶ M} {a : C(Circle, L.carrier)}
    {b a' : C(Circle, M.carrier)} (hx : IsBelt x a) (hy : IsBelt y b)
    (hc : Carried y (some a) (some a')) (hap : Apart (some a') (some b)) :
    ∃ pts, IsConfiguration x y a b a' pts := by
  obtain ⟨W₁, d, e₁, h₁, hW₁, H₁, hbelt₁⟩ := hx.exists_handlePieces
  obtain ⟨W₂, d₂, e₂, h₂, hW₂, H₂, hbelt₂⟩ := hy.exists_handlePieces
  obtain ⟨a₁, a₂, ha₁, hoff, haa₁, ha₁₂, haa₂⟩ :=
    exists_lifted_circle H₂ hbelt₂ (hc.sameCircle hW₂) hap
  have hae := isEmbedding_of_belt H₁ hbelt₁
  obtain ⟨P, hP, hP0, -, hPa⟩ := isotopic_of_sameCircle ha₁ hae haa₁.symm
  obtain ⟨τ, hτ, hband, hmid⟩ := H₁.exists_openTube
  have hmid' : ∀ u, a u ∈ τ '' (univ ×ˢ {0}) := fun u => by
    obtain ⟨y, hy, he⟩ : W₁.outEnd (a u) ∈ W₁.outEnd '' (τ '' (univ ×ˢ {0})) :=
      hmid ▸ ⟨_, ⟨rfl, (LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe u)⟩,
        (hbelt₁ u).symm⟩
    exact injective_outEnd W₁ he ▸ hy
  have hda : τ '' (univ ×ˢ {0}) ⊆ range a := by
    rintro y hy
    obtain ⟨⟨t, z⟩, ⟨ht, hz⟩, he⟩ : W₁.outEnd y ∈
        h₁ '' {q | (q.1 : ℝ) = 1 / 2 ∧ ‖(q.2 : EuclideanSpace ℝ (Fin 2))‖ = 1} :=
      hmid ▸ mem_image_of_mem _ hy
    refine ⟨⟨Complex.orthonormalBasisOneI.repr.symm z, mem_sphere_zero_iff_norm.2
      ((LinearIsometryEquiv.norm_map _ _).trans hz)⟩,
      injective_outEnd W₁ ((hbelt₁ _).trans (.trans ?_ he))⟩
    exact congrArg h₁ (Prod.ext (Subtype.ext ht.symm)
      (Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply _)))
  -- the feet of the second handle pushed off the tube of the first
  have hd₂ : ∀ i, Continuous fun z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => d₂ i z :=
    fun i => (H₂.disc.isLocalDiffeomorph i).contMDiff.continuous.comp continuous_subtype_val
  obtain ⟨G, hG, hG0, hGfix, hGd⟩ := exists_family_off_band hτ
    (C := ⋃ i, range fun z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => P 1 (d₂ i z))
    (isCompact_iUnion fun i => isCompact_range ((P 1).continuous.comp (hd₂ i))) (by
      refine Disjoint.mono_right hda (disjoint_left.2 ?_)
      rintro y hy hya
      obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy
      rw [← hPa] at hya
      obtain ⟨_, ⟨u, rfl⟩, he⟩ := hya
      exact hoff u (mem_iUnion.2 ⟨i, z, z.2, ((P 1).injective he).symm⟩))
  obtain ⟨T, hT, hTe, hTr⟩ := H₁.exists_topMap
  have hout : ∀ i (z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      G 1 (P 1 (d₂ i z)) ∈ range T := fun i z => by
    rw [hTr, mem_compl_iff, ← hband]
    exact fun hm => disjoint_left.1 hGd ⟨_, mem_iUnion.2 ⟨i, z, rfl⟩, rfl⟩ hm
  choose D₀ hD₀ using hout
  have hD₀c : ∀ i, Continuous fun z => (D₀ i z : K.carrier) := fun i =>
    continuous_subtype_val.comp (hT.isInducing.continuous_iff.2
      (((G 1).continuous.comp ((P 1).continuous.comp (hd₂ i))).congr fun z => (hD₀ i z).symm))
  obtain ⟨Q, d', D, S, hQ, hQ0, hS, hSd, hQS, hd', hdd', hD, hinj, hQD⟩ :=
    exists_family_smooth_feet H₁.disc (D₀ := fun i z => (D₀ i z : K.carrier)) hD₀c
      (fun p q h => by
        have h' : T (D₀ p.1 p.2) = T (D₀ q.1 q.2) := congrArg T (Subtype.ext h)
        rw [hD₀, hD₀] at h'
        have h'' : d₂ p.1 p.2 = d₂ q.1 q.2 := (P 1).injective ((G 1).injective h')
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (@H₂.disc.injective
          (p.1, (p.2 : EuclideanSpace ℝ (Fin 2))) (q.1, (q.2 : EuclideanSpace ℝ (Fin 2))) h'')
        exact Prod.ext e₁ (Subtype.ext e₂))
      fun i z => (D₀ i z).2
  -- the motion of the bottom, lifted
  have hQoff : ∀ t x, x ∉ feet d → Q t x ∉ feet d := fun t x hx hm => hx <| by
    rwa [(Q t).injective (hQS t _ (fun h => disjoint_left.1 hSd h hm))] at hm
  obtain ⟨R, hR, hR0, hRT, hRout⟩ := exists_family_extend hT
    (g := fun t z => ⟨Q t z, hQoff t z z.2⟩)
    ((hQ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
    (fun t => ⟨fun z z' h => Subtype.ext ((Q t).injective (congrArg Subtype.val h)), fun z =>
      ⟨⟨(Q t).symm z, fun hm => z.2 (by
        have := hQS t _ (fun h => disjoint_left.1 hSd h hm)
        rw [Homeomorph.apply_symm_apply] at this
        rw [this]
        exact hm)⟩, Subtype.ext ((Q t).apply_symm_apply _)⟩⟩)
    (fun z => Subtype.ext (by simp [hQ0]))
    (IsInducing.subtypeVal.isCompact_preimage' hS fun x hx =>
      ⟨⟨x, disjoint_left.1 hSd hx⟩, rfl⟩)
    (fun t z hz => Subtype.ext (hQS t z hz))
  let H : I → L.carrier ≃ₜ L.carrier := fun t => (P t).trans ((G t).trans (R t))
  have hH : Continuous fun p : I × L.carrier => H p.1 p.2 :=
    hR.comp (continuous_fst.prodMk (hG.comp (continuous_fst.prodMk hP)))
  have hH0 : H 0 = Homeomorph.refl L.carrier := by
    ext
    simp [H, hP0, hG0, hR0]
  -- the motions after the first fix the belt
  have hfix : ∀ u, R 1 (G 1 (a u)) = a u := fun u => by
    obtain ⟨⟨θ, s⟩, ⟨-, rfl⟩, hθ⟩ := hmid' u
    rw [← hθ, hGfix, hRout]
    rintro ⟨z, -, hz⟩
    have hm : τ (θ, 0) ∉ range T := by
      rw [hTr, notMem_compl_iff, ← hband]
      exact ⟨_, ⟨mem_univ _, by norm_num⟩, rfl⟩
    exact hm ⟨z, hz⟩
  have hsymm : ∀ u, (H 1).symm (a u) = (P 1).symm (a u) := fun u =>
    (H 1).symm_apply_eq.2 (by
      show a u = R 1 (G 1 (P 1 ((P 1).symm (a u))))
      rw [Homeomorph.apply_symm_apply, hfix])
  have hmem : ∀ u, ∃ v, a₁ v = (H 1).symm (a u) := fun u => by
    have : a u ∈ P 1 '' range a₁ := hPa.symm ▸ mem_range_self u
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := this
    exact ⟨v, by rw [hsymm, ← hv, Homeomorph.symm_apply_apply]⟩
  obtain ⟨T₂, hT₂, hT₂e, -⟩ := H₂.exists_topMap
  have hoff' : ∀ u, (H 1).symm (a u) ∉ feet d₂ := fun u => by
    obtain ⟨v, hv⟩ := hmem u
    exact hv ▸ hoff v
  let a₀' : C(Circle, M.carrier) := ⟨fun u => T₂ ⟨_, hoff' u⟩,
    hT₂.continuous.comp (((H 1).symm.continuous.comp a.continuous).subtype_mk _)⟩
  have ha₀ : SameCircle a₂ a₀' := by
    have ha₂ : ∀ v, a₂ v = T₂ ⟨a₁ v, hoff v⟩ := fun v =>
      injective_outEnd W₂ ((ha₁₂ v).trans (hT₂e ⟨a₁ v, hoff v⟩).symm)
    refine sameCircle_of_range_eq (a₂.continuous.isClosedEmbedding fun v v' h => ?_).isEmbedding
      (a₀'.continuous.isClosedEmbedding fun u u' h => hae.injective ((H 1).symm.injective
        (congrArg Subtype.val (hT₂.injective h)))).isEmbedding (Subset.antisymm ?_ ?_)
    · rw [ha₂, ha₂] at h
      exact ha₁.injective (congrArg Subtype.val (hT₂.injective h))
    · rintro _ ⟨v, rfl⟩
      have : P 1 (a₁ v) ∈ range a := hPa ▸ mem_image_of_mem _ (mem_range_self v)
      obtain ⟨u, hu⟩ := this
      exact ⟨u, (congrArg T₂ (Subtype.ext (show (H 1).symm (a u) = a₁ v by
        rw [hsymm, hu, Homeomorph.symm_apply_apply]))).trans
        (ha₂ v).symm⟩
    · rintro _ ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := hmem u
      exact ⟨v, (ha₂ v).trans (congrArg T₂ (Subtype.ext hv))⟩
  refine ⟨fun p => fourPlanes d' D p 0, W₁, W₂, d', D, fun i z => H 1 (d₂ i z), e₁, h₁,
    fun p => e₂ ((H p.2).symm p.1, p.2), h₂, a, b, a₀', hW₁, hW₂,
    { first := ⟨hd', H₁.cylinder, H₁.continuous, H₁.injective, H₁.cover,
        fun i z => (H₁.apply_end i z).trans (by rw [hdd' i z z.2]), H₁.meet⟩
      second := H₂.feetParts.move hH hH0
      isLocalDiffeomorph := hD
      injective := hinj
      outEnd_feet := fun i z => ?_
      origin := ⟨d₂, H 1, H₂.isOneHandle, Surface.homeomorphPreserves_of_isotopy hH hH0
        (fun _ _ _ => BoundarylessManifold.isInteriorPoint) 1, fun i z => rfl⟩
      belt₁ := hbelt₁
      belt₂ := hbelt₂
      lift := fun u => hT₂e _ }, .refl a, .refl b, haa₂.trans ha₀,
    fun p => mem_connectedComponent⟩
  show W₁.outEnd (R 1 (G 1 (P 1 (d₂ i z)))) = _
  rw [← hD₀, hRT, hTe]
  exact congrArg (fun w => e₁ (w, (1 : I))) (hQD i z)

end BordismPresentation.Surgery
