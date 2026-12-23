import Canon.Bridge.Proofs.Export.Skein.FlatAxis
import Canon.Bridge.Proofs.Export.Skein.LinkTransferHom
import Canon.Bridge.Proofs.Export.Skein.SeparatedEnds
import Canon.Export.Skein.NormalLink
import Canon.Lemmas.Skein.MarkedLinkMap
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.BackPiece

/-!
# The tangle of a link in normal position

A surface embedded in a marked surface carries a link in normal position to a flat link, whose
class is that of a vertical tangle.  Carried on to a second marked surface, its shadow is the
image of the middle curves, so its ends are separable, it is tangent to no edge and no piece of
it returns to its side.

## Main results

* `Export.exists_normalTangle`.
-/

noncomputable section

open Set Function Filter Canon Canon.MarkedSurface Canon.Skein Skein Skein.MarkedBridge
open scoped Manifold ContDiff Topology

namespace Export

section Velocity

variable {V W : Type*} [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace 2) V]
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]

/-- The velocity of the image of a curve is the image of its velocity. -/
theorem planeVelocity_comp {G : V → W} {γ : ℝ → V} {D : Set ℝ} {t : ℝ}
    (hG : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) G (γ t))
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) γ D t)
    (hD : UniqueMDiffWithinAt 𝓘(ℝ) D t) :
    planeVelocity (G ∘ γ) D t = mfderiv (𝓡∂ 2) (𝓡∂ 2) G (γ t) (planeVelocity γ D t) := by
  show mfderivWithin _ _ (G ∘ γ) D t (1 : ℝ) = _
  rw [mfderiv_comp_mfderivWithin t hG hγ hD]
  rfl

/-- The domains of the middle curves have unique derivatives. -/
theorem uniqueMDiffWithinAt_linkCurveDomain {p q : ℕ} (x : Fin p ⊕ Fin q) {t : ℝ}
    (ht : t ∈ linkCurveDomain x) : UniqueMDiffWithinAt 𝓘(ℝ) (linkCurveDomain x) t := by
  rcases x with i | j
  · exact uniqueMDiffOn_univ t ht
  · exact (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht

end Velocity

variable {M M' : Canon.MarkedSurface} {V : Type*} [TopologicalSpace V]
  [ChartedSpace (EuclideanHalfSpace 2) V] [IsManifold (𝓡∂ 2) ∞ V] {B : Set V}
  {B' : Set M'.carrier} {J : V → M'.carrier} {G : V → M.carrier}

omit [IsManifold (𝓡∂ 2) ∞ V] in
/-- **The tangle of a link in normal position.**  Embed `V` in `M'`, with `B` over the points
`B'` dual to the marks, and carry on to `M` by a transfer under which the embedding becomes `G`.
A link in normal position gives there a vertical tangle of the class of its image whose ends are
separable, whose shadow is tangent to no edge, whose loops meet the edges, no piece of which
returns to its side, and which has `n e` parameters over the edge `e`. -/
theorem exists_normalTangle (hB' : IsDual M' B') (E : LinkTransfer M' M)
    (hall : ∀ α, M'.IsLink α → M'.IsLinkIn E.source α)
    (hJ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ J) (hJinj : Injective J)
    (hJd : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) J x))
    (hJbd : ∀ x, J x ∈ (𝓡∂ 2).boundary M'.carrier ↔ x ∈ (𝓡∂ 2).boundary V)
    (hJB : ∀ x, J x ∈ B' ↔ x ∈ B) (hB : B ⊆ (𝓡∂ 2).boundary V)
    (hG : ∀ x (h : J x ∈ E.source), (E.toDiffeomorph ⟨J x, h⟩ : M.carrier) = G x)
    (hGs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G) (hGinj : Injective G)
    (hGd : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G x))
    (hGbd : ∀ x, G x ∈ M.boundary ↔ x ∈ (𝓡∂ 2).boundary V)
    {F Ed : Type*} (Δ : Surface.IdealTriangulation V F Ed) {L : MarkedLink (𝓡∂ 2) B}
    {n : Ed → ℕ} (hL : IsNormalLink Δ L n) {L' : MarkedLink (𝓡∂ 2) B'}
    (hL' : L'.1 = Prod.map J (id : ℝ → ℝ) '' L.1) :
    ∃ (β : Canon.Skein.StatedTangle M'.punctured) (hβ : M'.IsLink β),
      classEquiv hB' (MarkedLinkClass.mk L') =
          .op ⟨TangleClass.mk β, Submonoid.subset_closure ⟨β, hβ, rfl⟩⟩ ∧
        let α := (transferExact E β (hall β hβ)).toTangle
        HasSeparableEnds α ∧
        (∀ c, ∀ t ∈ times c, ∀ e, α.strandShadow c t ∈ G '' Δ.edgeSet e →
          ¬∃ γ : ℝ → M.carrier, γ 0 = α.strandShadow c t ∧ (∀ u, γ u ∈ G '' Δ.edgeSet e) ∧
            (∃ γ' : ℝ → V, G ∘ γ' = γ ∧ MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) γ' 0) ∧
            planeVelocity γ univ 0 = planeVelocity (α.strandShadow c) (times c) t) ∧
        (∀ l, ∃ t e, α.strandShadow (.inl l) t ∈ G '' Δ.edgeSet e) ∧
        (∀ f c (u v : ℝ) (η : unitInterval → Surface.idealTriangle) (k : Fin 3),
          u < v → Icc u v ⊆ times c → Continuous η →
          (∀ τ, τ ≠ 0 → τ ≠ 1 → ∀ i, 0 < (η τ : Fin 3 → ℝ) i) →
          (∀ τ : unitInterval,
            G (Δ.faceMap f (η τ)) = α.strandShadow c (u + τ * (v - u))) →
          (η 0 : Fin 3 → ℝ) (k + 2) = 0 → (η 1 : Fin 3 → ℝ) (k + 2) ≠ 0) ∧
        ∀ e, (n e : ℕ∞) = {z : (Fin α.numLoops ⊕ Fin α.numArcs) × ℝ | z.2 ∈ times z.1 ∧
          (z.1.isLeft → z.2 < 1 ∧ 0 ≤ z.2) ∧
          α.strandShadow z.1 z.2 ∈ G '' Δ.edgeSet e}.encard := by
  obtain ⟨p, q, c, a, σ, hP, hLs, hfc, hfa, hσ, hcross, htan, hloop, hback, -, hn⟩ := hL
  set J' := Prod.map J (id : ℝ → ℝ)
  set c' : Fin p → ℝ × ℝ → M'.carrier × ℝ := fun i => J' ∘ c i
  set a' : Fin q → ℝ × ℝ → M'.carrier × ℝ := fun j => J' ∘ a j
  have hP' : IsMarkedLinkParam (𝓡∂ 2) B' c' a' := hP.map hJ hJinj hJd hJbd hJB
  have hLs' : L'.1 = bandSystemSet c' a' := by
    rw [hL', hLs, TangleStack.bandSystemSet_comp]
  have hfl : ∀ i, IsFlatCore (c' i) := fun i t => by
    show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (J ∘ fun w => (c i w).1) (t, (0 : ℝ)))
    rw [mfderiv_comp (t, (0 : ℝ)) (f := fun w => (c i w).1) (hJ.mdifferentiableAt (by simp))
      ((contMDiff_fst.comp (hP.1.1.1 i)).mdifferentiableAt (by simp))]
    exact (hJd _).comp (hfc i (t, 0) (by simp))
  have hfa' : ∀ j, IsFlatBand (𝓡∂ 2) (a' j) := fun j w hw => by
    show Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (J ∘ fun w => (a j w).1) bandRect w)
    rw [mfderiv_comp_mfderivWithin w (f := fun w => (a j w).1) (hJ.mdifferentiableAt (by simp))
      (((contMDiff_fst.comp_contMDiffOn (hP.1.2.1 j)).mdifferentiableOn (by simp)) w hw)
      (TangleStack.uniqueMDiffOn_bandRect w hw)]
    exact (hJd _).comp (hfa j w hw)
  obtain ⟨loop, arc, hT, ⟨hβ, hcls⟩, -, hvert, hlsh, hash⟩ :=
    exists_verticalTangle hB' hP' hfa' hfl L' hLs'
  refine ⟨_, hβ, hcls, ?_⟩
  intro α
  -- the levels of the middle lines
  have hlevel : ∀ j, ∀ t, coreLevel B' (a' j) t = (1 - t) * (σ j).1 + t * (σ j).2 := by
    intro j t
    have hend : ∀ (b : Bool) (s : ℝ), |s| ≤ 1 → (a j (endTime b, s)).1 ∈ B →
        endLevel B' (a' j) (endTime b) = s := fun b s hs hsB => by
      have hu := uniqueEnd_of_param hP' j b
      obtain ⟨hmem, hB''⟩ := endLevel_spec hu
      have h1 : (endTime b, s) ∈ bandRect := ⟨endTime_mem b, abs_le.1 hs⟩
      have := hu.unique ⟨⟨endTime_mem b, hmem⟩, rfl, hB''⟩ ⟨h1, rfl, (hJB _).2 hsB⟩
      exact (Prod.ext_iff.1 this).2
    have h0 := hend false _ (hσ j).1 (by simpa [endTime] using (hσ j).2.2.1)
    have h1 := hend true _ (hσ j).2.1 (by simpa [endTime] using (hσ j).2.2.2)
    show (1 - t) * endLevel B' (a' j) _ + t * endLevel B' (a' j) _ = _
    simp [endTime] at h0 h1
    rw [h0, h1]
  -- the shadow of the tangle is the image of the middle curves
  have hsh : ∀ (x : Fin p ⊕ Fin q), ∀ t ∈ times x,
      α.strandShadow x t = G (linkCurve c a σ x t) := by
    rintro (i | j) t ht
    · have he : ((loop i t).proj.1 : M'.carrier) = J (linkCurve c a σ (.inl i) t) := hlsh i t
      refine (transferExact_loop_shadow E (hall _ hβ) i t).trans ?_
      refine Eq.trans ?_ (hG _ (he ▸ loop_mem_source E (hall _ hβ) i t))
      exact congrArg (fun z => ((E.toDiffeomorph z : E.target) : M.carrier)) (Subtype.ext he)
    · have he : ((arc j t).proj.1 : M'.carrier) = J (linkCurve c a σ (.inr j) t) := by
        rw [hash j t ht, hlevel j t]
        rfl
      refine (transferExact_arc_shadow E (hall _ hβ) j ht).trans ?_
      refine Eq.trans ?_ (hG _ (he ▸ arc_mem_source E (hall _ hβ) j ht))
      exact congrArg (fun z => ((E.toDiffeomorph z : E.target) : M.carrier)) (Subtype.ext he)
  have hdiff : ∀ (x : Fin p ⊕ Fin q), ∀ t ∈ times x,
      MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (linkCurve c a σ x) (times x) t := by
    rintro (i | j) t ht
    · exact (((contMDiff_fst.comp (hP.1.1.1 i)).comp
        (contDiff_id.prodMk contDiff_const).contMDiff).mdifferentiableAt
          (by simp)).mdifferentiableWithinAt
    · have hline : ContDiff ℝ ∞ fun u : ℝ =>
          (u, (1 - u) * (σ j).1 + u * (σ j).2) := by fun_prop
      exact ((contMDiff_fst.comp_contMDiffOn (hP.1.2.1 j)).comp
        hline.contMDiff.contMDiffOn fun u hu => ⟨hu, (convex_Icc (-1 : ℝ) 1)
          (abs_le.1 (hσ j).1) (abs_le.1 (hσ j).2.1) (sub_nonneg.2 hu.2) hu.1
            (sub_add_cancel 1 u)⟩).mdifferentiableOn (by simp) t ht
  have hvel : ∀ (x : Fin p ⊕ Fin q), ∀ t ∈ times x,
      planeVelocity (α.strandShadow x) (times x) t = mfderiv (𝓡∂ 2) (𝓡∂ 2) G
        (linkCurve c a σ x t) (planeVelocity (linkCurve c a σ x) (times x) t) := fun x t ht => by
    rw [← planeVelocity_comp (hGs.mdifferentiableAt (by simp)) (hdiff x t ht)
      (uniqueMDiffWithinAt_linkCurveDomain x ht)]
    have heq : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (α.strandShadow x) (times x) t =
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (G ∘ linkCurve c a σ x) (times x) t :=
      mfderivWithin_congr (hsh x) (hsh x t ht)
    exact DFunLike.congr_fun heq (1 : ℝ)
  -- a shared point is a pair of ends
  have hend : ∀ (x : Fin p ⊕ Fin q), ∀ t ∈ times x, linkCurve c a σ x t ∈ B →
      ∃ e : α.End, x = .inr e.1 ∧ t = endTime e.2 := by
    intro x t ht hmem
    have hbd : α.strandShadow x t ∈ M.boundary := by
      rw [hsh x t ht]
      exact (hGbd _).2 (hB hmem)
    rcases x with i | j
    · exact absurd (isBoundaryPoint_punctured_iff.2 hbd)
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (α.isTangleBand.loop_interior i t))
    · rcases eq_or_lt_of_le ht.1 with h | h
      · exact ⟨(j, false), rfl, h.symm⟩
      rcases eq_or_lt_of_le ht.2 with h' | h'
      · exact ⟨(j, true), rfl, h'⟩
      exact absurd (isBoundaryPoint_punctured_iff.2 hbd)
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (α.isTangleBand.arc_interior j t ⟨h, h'⟩))
  let pr : α.Param → (Fin p ⊕ Fin q) × ℝ :=
    Sum.elim (fun z => (.inl z.1, z.2)) fun z => (.inr z.1, (z.2 : ℝ))
  have hpr : ∀ z : α.Param, (pr z).2 ∈ times (pr z).1 ∧
      ((α.pointAt z).proj.1 : M.carrier) = α.strandShadow (pr z).1 (pr z).2 := by
    rintro (⟨i, s⟩ | ⟨j, s⟩)
    exacts [⟨mem_univ _, rfl⟩, ⟨s.2, rfl⟩]
  have hpr_end : ∀ (z : α.Param) (e : α.End), (pr z).1 = .inr e.1 → (pr z).2 = endTime e.2 →
      z = α.endParam e := by
    rintro (⟨i, s⟩ | ⟨j, s⟩) e h1 h2
    · exact absurd h1 Sum.inl_ne_inr
    · obtain rfl := Sum.inr.inj h1
      exact congrArg Sum.inr (Prod.ext rfl (Subtype.ext h2))
  have hsep : HasSeparableEnds α := by
    refine ⟨transferExact_isVertical E (hall _ hβ) hvert, fun z w hzw => ?_,
      fun e e' hne he => ?_⟩
    · obtain ⟨hz, ez⟩ := hpr z
      obtain ⟨hw, ew⟩ := hpr w
      have heq : linkCurve c a σ (pr z).1 (pr z).2 = linkCurve c a σ (pr w).1 (pr w).2 :=
        hGinj (by rw [← hsh _ _ hz, ← hsh _ _ hw, ← ez, ← ew]; exact congrArg Subtype.val hzw)
      rcases hcross _ _ _ hz _ hw heq with ⟨hxy, hst⟩ | ⟨hmem, -⟩
      · left
        rcases z with ⟨i, s⟩ | ⟨i, s⟩ <;> rcases w with ⟨j, t⟩ | ⟨j, t⟩
        · obtain rfl := Sum.inl.inj hxy
          rcases hst with h | ⟨-, k, hk⟩
          · obtain rfl : s = t := h
            rfl
          · obtain rfl : t = s + k := hk
            have := (α.isTangleBand.loops.periodic i).int_mul k s
            rw [mul_one] at this
            exact congrArg (fun x : FramedPoint M.punctured => x.proj) this.symm
        · exact absurd hxy Sum.inl_ne_inr
        · exact absurd hxy Sum.inr_ne_inl
        · obtain rfl := Sum.inr.inj hxy
          rcases hst with h | ⟨h, -⟩
          · obtain rfl : s = t := Subtype.ext h
            rfl
          · exact Bool.noConfusion (h : false = true)
      · obtain ⟨e, he1, he2⟩ := hend _ _ hz hmem
        obtain ⟨e', he1', he2'⟩ := hend _ _ hw (heq ▸ hmem)
        exact .inr ⟨e, e', hpr_end z e he1 he2, hpr_end w e' he1' he2'⟩
    · have hv : ∀ d : α.End, mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : M.punctured → M.carrier)
          (α.arc d.1 (endTime d.2)).proj.1
          (shadowVelocity (fun u => (α.arc d.1 u).proj.1) (endTime d.2)) =
            planeVelocity (α.strandShadow (.inr d.1)) (Icc 0 1) (endTime d.2) := fun d =>
        (planeVelocity_comp ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
          ((α.contMDiffOn_arcShadow d.1).mdifferentiableOn (by simp) _ (endTime_mem _))
          ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn _ (endTime_mem _))).symm
      have hneq : ∀ (d d' : α.End), d ≠ d' → (α.endPoint d).proj.1 = (α.endPoint d').proj.1 →
          ∀ r : ℝ, r • shadowVelocity (fun u => (α.arc d'.1 u).proj.1) (endTime d'.2) ≠
            shadowVelocity (fun u => (α.arc d.1 u).proj.1) (endTime d.2) := by
        intro d d' hdd hd r hr
        have hs : endTime d.2 ∈ times (.inr d.1 : Fin p ⊕ Fin q) := endTime_mem _
        have ht : endTime d'.2 ∈ times (.inr d'.1 : Fin p ⊕ Fin q) := endTime_mem _
        have heq : linkCurve c a σ (.inr d.1) (endTime d.2) =
            linkCurve c a σ (.inr d'.1) (endTime d'.2) :=
          hGinj ((hsh _ _ hs).symm.trans ((congrArg Subtype.val hd).trans (hsh _ _ ht)))
        rcases hcross _ _ _ hs _ ht heq with ⟨hxy, hst⟩ | ⟨-, hdir⟩
        · rcases hst with h | ⟨h, -⟩
          · refine hdd (Prod.ext (Sum.inr.inj hxy) ?_)
            revert h
            cases d.2 <;> cases d'.2 <;> simp [endTime]
          · exact Bool.noConfusion (h : false = true)
        · let D : V → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun x =>
            mfderiv (𝓡∂ 2) (𝓡∂ 2) G x
          let D' : M.punctured → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
            fun x => mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : M.punctured → M.carrier) x
          have hD : ∀ x y, x = y → ∀ v, D x v = D y v := by rintro x _ rfl v; rfl
          have hD' : ∀ x y, x = y → ∀ v, D' x v = D' y v := by rintro x _ rfl v; rfl
          refine hdir r (hGd (linkCurve c a σ (.inr d.1) (endTime d.2)) ?_)
          refine ((hvel _ _ hs).symm.trans ?_).trans ((D _).map_smul r _).symm
          refine Eq.trans ?_ (congrArg (r • ·) ((hvel _ _ ht).trans (hD _ _ heq.symm _)))
          exact (hv d).symm.trans ((congrArg (D' _) hr.symm).trans (((D' _).map_smul r _).trans
            (congrArg (r • ·) ((hD' _ _ hd _).trans (hv d')))))
      refine linearIndependent_fin2.2 ⟨fun h0 => ?_, hneq e e' hne he⟩
      refine hneq e' e hne.symm he.symm 0 ?_
      rw [zero_smul]
      exact h0.symm
  refine ⟨hsep, fun x t ht e hmem => ?_, fun l => ?_,
    fun f x u v η k huv hsub hη hpos hface hk hk' => ?_, fun e => ?_⟩
  · rintro ⟨γ, hγ0, hγe, ⟨γ', rfl, hγd⟩, hγv⟩
    rw [hsh x t ht] at hmem hγ0
    refine htan x t ht e (hGinj.mem_set_image.1 hmem)
      ⟨γ', hGinj hγ0, fun u => hGinj.mem_set_image.1 (hγe u), hγd, hGd (linkCurve c a σ x t) ?_⟩
    refine Eq.trans ?_ ((planeVelocity_comp (hGs.mdifferentiableAt (by simp))
      hγd.mdifferentiableWithinAt (uniqueMDiffOn_univ _ (mem_univ _))).symm.trans
        (hγv.trans (hvel x t ht)))
    rw [hGinj hγ0]
  · obtain ⟨t, e, he⟩ := hloop l
    exact ⟨t, e, (hsh (.inl l) t (mem_univ _)).symm ▸ mem_image_of_mem G he⟩
  · refine hback f x u v η k k huv hsub hη hpos (fun τ => hGinj ?_) hk hk' rfl
    rw [hface τ]
    exact hsh x _ (hsub ⟨by nlinarith [τ.2.1, huv],
      by nlinarith [τ.2.2, huv]⟩)
  · rw [hn e]
    congr 1
    ext z
    refine and_congr_right fun hz => and_congr_right fun _ => ?_
    rw [hsh z.1 z.2 hz, hGinj.mem_set_image]

end Export

end
