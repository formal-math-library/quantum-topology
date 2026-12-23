/-
Redrawing a link inside a disc is a shaped step.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.Assembly
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.Conjugated
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.Forwards
import Canon.FoamCategories.Ball.Proofs.RoundFlat.ChainShapes
import Canon.FoamCategories.Ball.Proofs.RoundFlat.CleanRims
import Canon.FoamCategories.Ball.Proofs.RoundFlat.PictureSlide
import Canon.Lemmas.FloerLinks.Sweep.Proofs.WindowChain

/-!
# Redrawings

Two drawings of one link that are the same outside a round disc, without crossings in it, are
joined by moves inside the disc.  The flat map of these moves is the map of the comparison of the
drawings, so of planar events along which the link rests, and its piece, slid along the picture,
has the shape of the link times the interval.

## Main results

* `FloerLinks.EventValues.isMorseMovie_of_isComparison`: comparisons are sequences of planar
  events.
* `FloerLinks.EventValues.isShapedMovie_redrawing`: **redrawings are shaped**.
-/

noncomputable section

open FoamCat Set GlFoam
open scoped Manifold

namespace FloerLinks.EventValues

open FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

set_option maxHeartbeats 1000000 in
-- the diagrams of `onLink` and `Drawn.kom` are compared through the instances of the homology
/-- **A comparison is a sequence of planar events** along which the link rests. -/
theorem isMorseMovie_of_isComparison {A B : LocalMaps.Drawn L.toPeriodOne}
    {φ : A.kom N ⟶ B.kom N} (h : LocalMaps.IsComparison A B φ) :
    IsMorseMovie N k (Sweep.onLink A) (Sweep.onLink B) (Knot.LinkCobordism.cylinder L)
      (FoamKom.homologyMap k φ) := by
  have hcyl : (Knot.LinkCobordism.cylinder L).IsotopicB (Knot.LinkCobordism.cylinder L) :=
    (Knot.LinkCobordism.SameFrames.refl _).isotopicB
  have htraced : ∀ A B : LocalMaps.Drawn L.toPeriodOne,
      IsTracedBy (Sweep.onLink A) (Sweep.onLink B) (Knot.LinkCobordism.cylinder L) fun _ => L :=
    fun A B => ⟨fun i => (contMDiff_iff_contDiff.1 (L.contMDiff i)).comp contDiff_snd,
      fun t _ x => Iff.rfl⟩
  induction h with
  | @step A B ψ σ F H hF hH hdraw h₀ h₁ =>
    exact .planar (X := Sweep.onLink A) (Y := Sweep.onLink B)
      ⟨ψ, σ, F, fun _ => L, H, hF.isIsotopyMap, rfl, htraced A B, hH,
        fun t ht => Sweep.draws_ofPeriodOne_iff.1 (hdraw t ht), h₀, h₁⟩ hcyl
  | refl A =>
    obtain ⟨F, hF, hid⟩ := TraceMatching.exists_isTracingMap_id (N := N) A.uncoloured
    refine .planar (X := Sweep.onLink A) (Y := Sweep.onLink A)
      ⟨PlaneIsotopy.refl, Equiv.refl _, F, fun _ => L, fun _ => A.chart, hF.isIsotopyMap, ?_,
        htraced A A, A.chart.continuous.comp continuous_snd,
        fun t _ => Sweep.draws_ofPeriodOne_iff.1 A.draws, fun _ _ => rfl, fun _ _ => rfl⟩ hcyl
    rw [← hid]
    rfl
  | @trans A B C φ χ _ _ ih ih' =>
    rw [FoamKom.homologyMap_comp]
    exact .comp (X := Sweep.onLink A) (Y := Sweep.onLink B) (Z := Sweep.onLink C) ih ih'
      (Knot.LinkCobordism.isotopic_cylinder_stack (Knot.LinkCobordism.cylinder L))

/-- A shape times the interval is moved by a slide of the picture that ends at the second
chart. -/
theorem isShaped_slid {T : LocalTerm N} {Z P : Set (ℝ × ℝ)} {h₀ h₁ h₂ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (h : IsShaped h₀ h₁ Z T (P ×ˢ Icc (0 : ℝ) 1)) {K : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    (hK : ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ P))
    (hbij : ∀ t ∈ Icc (0 : ℝ) 1,
      InjOn (fun z => K (t, z)) P ∧ (fun z => K (t, z)) '' P = P ∧
        ∀ z ∈ P, z ∈ h₀ '' Z → K (t, z) = z)
    (hzero : ∀ z ∈ P, K (0, z) = z)
    (hone : ∀ x ∈ h₁.symm '' P, K (1, h₁ x) = h₂ x) :
    IsShaped h₀ h₂ Z T (P ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨a, ha, hai, haS, har, hab⟩ := h
  have haP : ∀ x ∈ T.support, (a x).1 ∈ P ∧ (a x).2 ∈ Icc (0 : ℝ) 1 := fun x hx =>
    haS.subset (mem_image_of_mem a hx)
  refine ⟨fun x => (K ((a x).2, (a x).1), (a x).2), ?_, fun x hx y hy e => ?_, ?_,
    fun x hx => ?_, fun x hx hr => hab x hx ?_⟩
  · exact (hK.comp ((continuous_snd.prodMk continuous_fst).comp_continuousOn ha)
      fun x hx => ⟨(haP x hx).2, (haP x hx).1⟩).prodMk (continuous_snd.comp_continuousOn ha)
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [e₂] at e₁
    exact hai hx hy (Prod.ext ((hbij _ (haP y hy).2).1 (haP x hx).1 (haP y hy).1 e₁) e₂)
  · refine Subset.antisymm (image_subset_iff.2 fun x hx => ⟨?_, (haP x hx).2⟩) fun y hy => ?_
    · exact (hbij _ (haP x hx).2).2.1.subset (mem_image_of_mem _ (haP x hx).1)
    · obtain ⟨z, hz, hzy⟩ := (hbij _ hy.2).2.1.superset hy.1
      obtain ⟨x, hx, hxa⟩ := haS.superset (show (z, y.2) ∈ P ×ˢ Icc (0 : ℝ) 1 from ⟨hz, hy.2⟩)
      exact ⟨x, hx, Prod.ext (by simp only [hxa]; exact hzy) (by simp only [hxa])⟩
  · have hax := har hx
    have hP := haP x hx.1
    show (K ((a x).2, (a x).1), (a x).2) = _
    rw [hax] at hP ⊢
    unfold endMap at hP ⊢
    split_ifs at hP ⊢ with h1
    · exact Prod.ext (hone x.1 ⟨_, hP.1, h₁.symm_apply_apply _⟩) rfl
    · refine Prod.ext ?_ rfl
      show K (x.2, h₀ x.1) = h₀ x.1
      rcases hx.2 with hZ | h0 | h1'
      · exact (hbij _ hP.2).2.2 _ hP.1 (mem_image_of_mem _ hZ)
      · rw [h0]
        exact hzero _ hP.1
      · exact absurd h1' h1
  · rcases hr with hr | hr | hr
    · obtain ⟨z, hz, hzy⟩ : K ((a x).2, (a x).1) ∈ h₀ '' Z := hr
      have hP := haP x hx
      obtain ⟨hinj, himg, hfix⟩ := hbij _ hP.2
      have hzP : h₀ z ∈ P := by
        rw [hzy]
        exact himg.subset (mem_image_of_mem _ hP.1)
      exact .inl ⟨z, hz, (hinj hP.1 hzP (show K ((a x).2, (a x).1) = K ((a x).2, h₀ z) by
        rw [hfix _ hzP (mem_image_of_mem _ hz), hzy])).symm⟩
    · exact .inr (.inl hr)
    · exact .inr (.inr hr)

variable {X : DrawnLink} {o c : ℝ × ℝ} {ρ r : ℝ}

set_option maxHeartbeats 1000000 in
-- the homology of the two diagrams is compared through the instances of the coefficients
/-- **Redrawing a link inside a disc is a shaped step** of the product cobordism. -/
theorem isShapedMovie_redrawing (hρ : 0 < ρ) (D : DrawnDiagram) (hu : D.IsUncoloured)
    (ha : CrossingsApart D) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd : Draws D X.link h)
    (hag : AgreeOutside X.diagram D (Canon.roundDisc o ρ) X.diagram.numCrossings)
    (hm : D.numCrossings = X.diagram.numCrossings)
    (hrim : TouchesRimAtEnds X.diagram (Canon.roundDisc o ρ))
    (hrim' : TouchesRimAtEnds D (Canon.roundDisc o ρ))
    (himg : X.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (heq : EqOn X.chart h (interior (Canon.roundDisc o ρ))ᶜ)
    (hclean : X.link.toPeriodOne.HasCleanRim c r) :
    IsShapedMovie N k (Canon.roundDisc o ρ) (Canon.roundDisc c r) X
      ⟨D, hu, ha, X.numComponents, X.link, h, hd⟩ (Knot.LinkCobordism.cylinder X.link) := by
  set U := Canon.roundDisc o ρ with hUdef
  set E := X.diagram with hEdef
  have hself : AgreeOutside E E U E.numCrossings := hag.trans hag.symm
  obtain ⟨hU, hUc, -, -, -, hfit, hfit', -⟩ := id hag
  have hinner : InnerMoves.IsInner E U E.numCrossings :=
    ⟨hself, X.apart, hrim, fun c hc => absurd c.isLt (not_lt.2 hc)⟩
  have hinner' : InnerMoves.IsInner D U E.numCrossings :=
    ⟨hag.symm.trans hag, ha, hrim', fun c hc => absurd (hm ▸ c.isLt) (not_lt.2 hc)⟩
  -- the moves
  set G := X.chart.trans h.symm with hGdef
  have hG : ∀ x ∉ interior U, G x = x := fun x hx => h.symm_apply_eq.2 (heq hx)
  obtain ⟨-, himage, σ₀, hσ₀⟩ := SameLink.exists_matchesCrossings X.draws hd
  obtain ⟨s, hs, hsG⟩ := InnerMoves.exists_innerChain_of_transition (o := o) hρ hinner hinner' hag
    G hG himage hσ₀ (InnerMoves.carriesForwards_of_draws X.draws hd)
  obtain ⟨ω, T, f, F, σ, hflat, hF, hfF, hfix, hdisc, hshape, hdraw, hfollow⟩ :=
    InnerMoves.InnerChain.exists_isShaped (U := U) hs hself hrim N
  -- the comparison
  obtain ⟨P, hP⟩ := X.draws.2.1
  let A : LocalMaps.Drawn X.link.toPeriodOne :=
    ⟨E, X.uncoloured, X.apart, X.chart, Sweep.draws_ofPeriodOne_iff.2 X.draws⟩
  let B : LocalMaps.Drawn X.link.toPeriodOne :=
    ⟨D, hu, ha, h, Sweep.draws_ofPeriodOne_iff.2 hd⟩
  obtain ⟨φ, hφ⟩ := (TraceMatching.hasComparisons N).exists_comparison
    hP.isGeneric_toPeriodOne A B
  obtain ⟨ψ, τ, F', hF', hψ, hF'φ⟩ := TraceMatching.exists_follower hφ
  have hjoined : ∀ x ∈ plainSupport E,
      JoinedIn (TraceMatching.freeSupport D) (ω.toFun 1 x) (G x) := fun x hx =>
    (hfollow x hx).trans (hsG x (TraceMatching.plainSupport_subset_freeSupport hx))
  have hω : TraceMatching.Follows A B ω := LocalMaps.follows_of_joinedIn hjoined
  have hfφ : FoamKom.homMk (X := A.kom N) (Y := B.kom N) f = φ :=
    hfF.trans ((LocalMaps.homMk_eq_of_follows (A := A) (B := B) hF hF' hω hψ).trans hF'φ)
  have hmovie := isMorseMovie_of_isComparison (k := k) (A := A) (B := B) hφ
  -- the slide of the picture
  set k₁ := (ω.toFun 1).symm.trans X.chart with hk₁def
  have hk₁ : Draws D X.link k₁ := hdraw X.draws
  have hωfix : ∀ x ∉ interior U, (ω.toFun 1).symm x = x := fun x hx =>
    (ω.toFun 1).symm_apply_eq.2 (hfix x hx).symm
  have hout : ∀ x ∉ interior U, h x = k₁ x := fun x hx =>
    (heq hx).symm.trans (congrArg X.chart (hωfix x hx)).symm
  have hcross : ∀ c, EqOn h k₁ (segment ℝ (D.tail (D.overEdge c)) (D.head (D.overEdge c)) ∪
      segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c))) := fun c x hx => hout x fun hi =>
    eq_empty_iff_forall_notMem.1 (hfit'.2.2.1 c (hm ▸ c.isLt)) x
      ⟨hx.elim (fun h => segment_subset_convexHull (by simp [corners]) (by simp [corners]) h)
        (fun h => segment_subset_convexHull (by simp [corners]) (by simp [corners]) h), hi⟩
  have hjoin : ∀ x ∈ plainSupport D,
      JoinedIn (k₁ '' TraceMatching.freeSupport D) (k₁ x) (h x) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hF.plain.superset hx
    rw [TraceMatching.image_freeSupport_eq hk₁ hd]
    obtain ⟨p, hp⟩ := (hjoined y hy).symm
    refine ⟨(p.map h.continuous).cast ?_ rfl, fun u => mem_image_of_mem h (hp u)⟩
    show X.chart ((ω.toFun 1).symm (ω.toFun 1 y)) = h (h.symm (X.chart y))
    rw [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
  obtain ⟨K, hKc, hKbij, hKends⟩ := exists_pictureSlide hk₁ hd ha hcross hjoin
  -- the part over the disc
  have hr : r ≠ 0 := fun h0 => by
    have hc : ∀ z ∈ U, X.chart z = c := fun z hz => by
      have hz' : X.chart z ∈ Canon.roundDisc c r := himg ▸ mem_image_of_mem _ hz
      have hz'' : ((X.chart z).1 - c.1) ^ 2 + ((X.chart z).2 - c.2) ^ 2 ≤ 0 := by
        simpa [Canon.roundDisc, h0] using hz'
      exact Prod.ext (by nlinarith) (by nlinarith)
    have h₁ : ((o.1 + ρ, o.2) : ℝ × ℝ) ∈ U := by
      show (o.1 + ρ - o.1) ^ 2 + (o.2 - o.2) ^ 2 ≤ ρ ^ 2
      ring_nf
      rfl
    have h₂ : o ∈ U := by
      show (o.1 - o.1) ^ 2 + (o.2 - o.2) ^ 2 ≤ ρ ^ 2
      nlinarith
    have := congrArg Prod.fst (X.chart.injective ((hc _ h₁).trans (hc _ h₂).symm))
    simp at this
    exact hρ.ne' this
  have hsupp : ∀ {F : DrawnDiagram} {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}, Draws F X.link g →
      FitsDisc F U E.numCrossings → g '' U = Canon.roundDisc c r →
      diagramSupport F ∩ U = discSupport F U := fun hFd hFf hFi =>
    Subset.antisymm (inter_subset_discSupport hFd hFf hr hFi hclean) fun q hq => by
      obtain ⟨x, ⟨e, he, rfl⟩, hqx⟩ := mem_iUnion₂.1 hq
      exact ⟨mem_iUnion.2 ⟨e, hqx⟩, hU.convex.segment_subset he.1 he.2 hqx⟩
  have hωU : (ω.toFun 1).symm '' U = U := by
    rw [Homeomorph.image_symm]
    ext x
    refine ⟨fun hx => by_contra fun hn => hn ?_, fun hx => by_contra fun hn => hn ?_⟩
    · have e := hfix x fun hi => hn (interior_subset hi)
      exact e ▸ (hx : ω.toFun 1 x ∈ U)
    · show ω.toFun 1 x ∈ U
      by_cases hi : x ∈ interior U
      · by_contra hx'
        have e := hfix _ fun hi' => hx' (interior_subset hi')
        exact hx' (by rw [(ω.toFun 1).injective e]; exact hx)
      · exact (hfix x hi).symm ▸ hx
  have himg₁ : k₁ '' U = Canon.roundDisc c r := by
    rw [hk₁def]
    show (X.chart ∘ (ω.toFun 1).symm) '' U = _
    rw [image_comp, hωU, himg]
  have hS : flatShadow (X := X) (Y := ⟨D, hu, ha, X.numComponents, X.link, h, hd⟩)
      (Knot.LinkCobordism.cylinder X.link) (Canon.roundDisc c r) =
      (X.chart '' discSupport E U) ×ˢ Icc (0 : ℝ) 1 := by
    have e : X.chart '' discSupport E U =
        planeProj '' X.link.carrier ∩ Canon.roundDisc c r := by
      rw [← hsupp X.draws hfit himg, image_inter X.chart.injective, himg,
        Placement.image_support X.draws]
    rw [e]
    ext ⟨z, t⟩
    constructor
    · rintro ⟨ht, hz, p, hp, hmem⟩
      exact ⟨⟨⟨p, hmem, hp⟩, hz⟩, ht⟩
    · rintro ⟨⟨⟨p, hp, hpz⟩, hz⟩, ht⟩
      exact ⟨ht, hz, p, hpz, hp⟩
  have hPk : X.chart '' discSupport E U = k₁ '' (diagramSupport D ∩ U) := by
    rw [hsupp hk₁ hfit' himg₁, hk₁def]
    show _ = (X.chart ∘ (ω.toFun 1).symm) '' _
    rw [image_comp, ← hdisc, ← image_comp (ω.toFun 1).symm, Homeomorph.symm_comp_self, image_id]
  have hrimU : rimPoints E U ⊆ (interior U)ᶜ := rimPoints_subset
  refine ⟨heq.mono hrimU, T, 0, f, hflat, ?_, ?_⟩
  · rw [hS]
    -- the piece seen through the first chart and its drawing of the second diagram
    have hbase : IsShaped X.chart k₁ (rimPoints E U) T
        ((X.chart '' discSupport E U) ×ˢ Icc (0 : ℝ) 1) := by
      obtain ⟨a, hca, hia, hSa, hra, hba⟩ := hshape
      refine ⟨fun x => (X.chart (a x).1, (a x).2), ?_, fun x hx y hy e => ?_, ?_, fun x hx => ?_,
        fun x hx hr => hba x hx ?_⟩
      · exact (X.chart.continuous.comp_continuousOn (continuous_fst.comp_continuousOn hca)).prodMk
          (continuous_snd.comp_continuousOn hca)
      · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
        exact hia hx hy (Prod.ext (X.chart.injective e₁) e₂)
      · show (Prod.map X.chart id ∘ a) '' T.support = _
        rw [image_comp, hSa, prodMap_image_prod, image_id]
      · show (X.chart (a x).1, (a x).2) = _
        rw [hra hx]
        unfold endMap
        split_ifs with h1 <;> rfl
      · rcases hr with hr | hr | hr
        · obtain ⟨z, hz, e⟩ : X.chart (a x).1 ∈ X.chart '' rimPoints E U := hr
          exact .inl ⟨z, hz, X.chart.injective e⟩
        · exact .inr (.inl hr)
        · exact .inr (.inr hr)
    rw [hPk] at hbase ⊢
    have hsub : k₁ '' (diagramSupport D ∩ U) ⊆ k₁ '' diagramSupport D :=
      image_mono inter_subset_left
    refine isShaped_slid hbase (hKc.mono (prod_mono subset_rfl hsub)) (fun t ht => ?_)
      (fun z hz => ?_) fun x hx => ?_
    · obtain ⟨hinj, himgK, hsame⟩ := hKbij t ht
      have hstay : ∀ y ∈ diagramSupport D, y ∉ interior U → K (t, k₁ y) = k₁ y := fun y hy hy' =>
        hsame y hy (hout y hy')
      refine ⟨hinj.mono hsub, Subset.antisymm (image_subset_iff.2 fun z hz => ?_)
        fun z hz => ?_, fun z hz hzZ => ?_⟩
      · obtain ⟨y, hy, rfl⟩ := hz
        obtain ⟨w, hw, hwe⟩ : K (t, k₁ y) ∈ k₁ '' diagramSupport D :=
          himgK.subset (mem_image_of_mem _ (mem_image_of_mem k₁ hy.1))
        refine ⟨w, ⟨hw, by_contra fun hn => ?_⟩, hwe⟩
        have e := hinj (mem_image_of_mem k₁ hy.1) (mem_image_of_mem k₁ hw)
          (show K (t, k₁ y) = K (t, k₁ w) by
            rw [hstay w hw fun hi => hn (interior_subset hi), hwe])
        exact hn (k₁.injective e ▸ hy.2)
      · obtain ⟨y, hy, rfl⟩ := hz
        obtain ⟨-, ⟨w, hw, rfl⟩, hwe⟩ := himgK.superset (mem_image_of_mem k₁ hy.1)
        refine ⟨k₁ w, ⟨w, ⟨hw, by_contra fun hn => ?_⟩, rfl⟩, hwe⟩
        change K (t, k₁ w) = k₁ y at hwe
        rw [hstay w hw fun hi => hn (interior_subset hi)] at hwe
        exact hn (k₁.injective hwe ▸ hy.2)
      · obtain ⟨y, hy, rfl⟩ := hz
        obtain ⟨z', hz', e⟩ := hzZ
        refine hstay y hy.1 fun hi => ?_
        rw [← hωfix z' (hrimU hz')] at e
        exact hrimU hz' (k₁.injective (show k₁ z' = k₁ y from e) ▸ hi)
    · obtain ⟨y, hy, rfl⟩ := hz
      exact (hKends y hy.1).1
    · obtain ⟨-, ⟨y, hy, rfl⟩, rfl⟩ := hx
      rw [k₁.symm_apply_apply]
      exact (hKends y hy.1).2
  · rw [← hfφ] at hmovie
    exact hmovie

end FloerLinks.EventValues

end
