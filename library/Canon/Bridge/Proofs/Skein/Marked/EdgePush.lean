/-
Moving the ends of a tangle over the dual points by diffeomorphisms which depend on the height.
-/
import Canon.Bridge.Proofs.Skein.Marked.Lift
import Canon.Other.Proofs.Lemmas.Manifold.GroupIsotopy
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.LinkSpan
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.EdgeChartInside

/-!
# Ends moved over the dual points by a layered motion

Every end of a link of a marked surface lies on an edge with exactly one dual point, and two ends
on one edge differ in height.  So a family of diffeomorphisms of the surface, one for every
height, moves all ends onto the dual points at once.  The link moves by an isotopy, and in the
thickened surface the whole move is one diffeomorphism which keeps heights; in particular it
carries discs between an arc and the boundary along.

## Main definitions and results

* `Skein.MarkedBridge.exists_layerMotion_near`: the motion, the identity near given points too.
* `Skein.MarkedBridge.exists_layerMotion_endsOver`: the motion, for all links with the same ends.
* `Skein.MarkedBridge.exists_layered_endsOver`: the move.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface}

/-- Points of one edge of the surface without its marked points lie on one boundary edge of the
punctured surface. -/
theorem sameBoundaryEdge_of_mem_connectedComponentIn {x y : S.punctured}
    (h : (y : S.carrier) ∈
      connectedComponentIn (S.boundary \ (S.marked : Set S.carrier)) (x : S.carrier)) :
    SameBoundaryEdge x y := by
  set C := connectedComponentIn (S.boundary \ (S.marked : Set S.carrier)) (x : S.carrier)
  have hsub : C ⊆ range (Subtype.val : S.punctured → S.carrier) := fun z hz =>
    ⟨⟨z, (connectedComponentIn_subset _ _ hz).2⟩, rfl⟩
  have hP : IsPreconnected (Subtype.val ⁻¹' C : Set S.punctured) := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert (isPreconnected_connectedComponentIn :
      IsPreconnected C) using 1
    exact image_preimage_eq_of_subset hsub
  have hx : (x : S.carrier) ∈ C :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩)
  exact hP.subset_connectedComponentIn hx
    (fun z hz => ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2
      (connectedComponentIn_subset _ _ hz).1) h

/-- An end of a link is moved onto the dual point of its edge by a family of diffeomorphisms with
one parameter, which moves no other end at the same height, extends to the whole surface and is
the identity near the complement of a given neighbourhood of the edge. -/
theorem exists_endShift {X : Set S.carrier} (hX : IsDual S X) {x : S.punctured}
    (hx : (𝓡∂ 2).IsBoundaryPoint x) (hm : HasMarkedCircle x) {W : Set S.punctured} (hW : IsOpen W)
    (hxW : ∀ y, SameBoundaryEdge x y → y ∈ W) :
    ∃ (w : ℝ) (Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured)
      (Φ' : ℝ → S.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier),
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × S.punctured => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × S.carrier => Φ' p.1 p.2) ∧
      (∀ z, Φ 0 z = z) ∧ (∀ z, Φ' 0 z = z) ∧ (∀ (a : ℝ) (z : S.punctured), Φ' a z = Φ a z) ∧
      ((Φ w x : S.punctured) : S.carrier) ∈ X ∧
      (∀ z, (𝓡∂ 2).IsBoundaryPoint z → ¬SameBoundaryEdge x z → ∀ a, Φ a z = z) ∧
      ∀ y ∉ W, ∀ᶠ z in 𝓝 y, ∀ a, Φ a z = z := by
  have hxc : (x : S.carrier) ∈ S.boundary \ S.marked :=
    ⟨ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 hx, x.2⟩
  obtain ⟨b, hbX, hbC⟩ := (hX.existsUnique _ hxc hm).exists
  set y : S.punctured := ⟨b, (connectedComponentIn_subset _ _ hbC).2⟩ with hy
  have hxy : SameBoundaryEdge x y := sameBoundaryEdge_of_mem_connectedComponentIn hbC
  -- a chart along the edge with both points in its middle, inside the neighbourhood
  obtain ⟨ψ₀, hψ₀, hs⟩ := exists_edgeChart_finite (o := S.puncturedOrientation) hx
    (finite_singleton y) (by simpa using hxy)
  obtain ⟨c₀, hc₀⟩ := hψ₀.eq_edgePoint hx (hs (mem_insert _ _))
  obtain ⟨d₀, hd₀⟩ := hψ₀.eq_edgePoint hxy.symm.mem_boundary (hs (mem_insert_of_mem _ rfl))
  set K : Set S.punctured := (fun u => ψ₀ (edgePoint u)) '' uIcc c₀ d₀
  have hcont : Continuous fun u => ψ₀ (edgePoint u) :=
    hψ₀.1.continuous.comp continuous_edgePoint
  have hKx : ∀ z ∈ K, SameBoundaryEdge x z := by
    rintro _ ⟨u, -, rfl⟩
    rw [← hc₀]
    exact hψ₀.sameBoundaryEdge_edgePoint c₀ u
  have hxK : x ∈ K := ⟨c₀, left_mem_uIcc, hc₀⟩
  have hyK : y ∈ K := ⟨d₀, right_mem_uIcc, hd₀⟩
  obtain ⟨ψ₁, hψ₁, hK₁, h₁W⟩ := exists_edgeChart_inside hx hm
    (isCompact_uIcc.image hcont) (isPreconnected_uIcc.image _ hcont.continuousOn) hxK hKx hW
    fun z hz => hxW z (hKx z hz)
  obtain ⟨c, hc⟩ := hψ₁.eq_edgePoint hx (hK₁ hxK)
  obtain ⟨d, hd⟩ := hψ₁.eq_edgePoint hxy.symm.mem_boundary (hK₁ hyK)
  obtain ⟨δ, hδ, -, hshift⟩ := exists_chartShift (F := S.punctured) (o := S.puncturedOrientation)
  set r := (|d - c| + 1) / δ
  have hr : 0 < r := by positivity
  obtain ⟨ψ, hψ, hrange, hψv⟩ := hψ₁.exists_rescale c hr
  obtain ⟨Φ, hΦ, hΦ0, ⟨C, hC, hCψ, hΦout⟩, hΦv⟩ := hshift hψ
  -- the extension to the surface
  have : Nonempty S.punctured := ⟨x⟩
  obtain ⟨Φ', hΦ', hΦ'v, hΦ'0, -⟩ := exists_diffeomorph_extend (I := 𝓡∂ 2) (J := 𝓡∂ 2)
    (ψ := (Subtype.val : S.punctured → S.carrier)) S.punctured.isOpenEmbedding'
    contMDiff_subtype_val
    (fun z => by rw [mfderiv_subtypeVal_opens]; exact bijective_id)
    (g := fun a => ⇑(Φ a)) hΦ (fun a => (Φ a).bijective)
    (fun a z => ((Φ a).mfderivToContinuousLinearEquiv (by simp) z).bijective) hC hΦout
  refine ⟨(d - c) / r, Φ, Φ', hΦ, hΦ', hΦ0, hΦ'0 0 (funext hΦ0), fun a z => hΦ'v a z, ?_,
    fun z hz hne a => ?_, fun z hz => ?_⟩
  · have hw : |(d - c) / r| < δ := by
      rw [abs_div, abs_of_pos hr, div_lt_iff₀ hr, mul_div_cancel₀ _ hδ.ne']
      linarith
    have := hΦv 0 ((d - c) / r) (by simpa using hδ) hw
    rw [sub_zero, hψv, hψv, mul_zero, add_zero, hc, mul_div_cancel₀ _ hr.ne',
      add_sub_cancel, hd] at this
    rw [this]
    exact hbX
  · refine hΦout a z fun hzC => hne ?_
    obtain ⟨v, hv⟩ := hψ₁.eq_edgePoint hz (hrange (hCψ hzC))
    rw [← hc, ← hv]
    exact hψ₁.sameBoundaryEdge_edgePoint c v
  · have hzC : z ∉ C := fun h => hz (h₁W (hrange (hCψ h)))
    exact eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hzC) fun v hv a => hΦout a v hv

/-- One family of diffeomorphisms of the surface without its marked points, one for every height,
which extends to the surface and is the identity near a closed set of heights without ends and
near a closed set of interior points, moves all links with the same ends over the dual points. -/
theorem exists_layerMotion_near {X : Set S.carrier} (hX : IsDual S X)
    (α : Canon.Skein.StatedTangle S.punctured) (hα : S.IsLink α) {J : Set ℝ} (hJ : IsClosed J)
    (hαJ : ∀ p : α.End, (α.endPoint p).proj.2 ∉ J) {Q : Set S.punctured} (hQ : IsClosed Q)
    (hQi : ∀ x ∈ Q, ¬(𝓡∂ 2).IsBoundaryPoint x) :
    ∃ (Ψ : ℝ → S.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier)
      (Ψ₀ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured),
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × S.carrier => Ψ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × S.punctured => Ψ₀ p.1 p.2) ∧
      (∀ (u : ℝ) (z : S.punctured), Ψ u z = Ψ₀ u z) ∧
      (∀ u ∈ J, ∀ᶠ v in 𝓝 u, ∀ x, Ψ v x = x) ∧
      (∀ x ∈ Q, ∀ᶠ z in 𝓝 x, ∀ u, Ψ₀ u z = z) ∧
      ∀ γ : Canon.Skein.StatedTangle S.punctured, γ.statedEnds = α.statedEnds →
        ∃ (loop : Fin γ.numLoops → ℝ → FramedPoint S.punctured)
          (arc : Fin γ.numArcs → ℝ → FramedPoint S.punctured) (hb : IsTangleBand loop arc),
          γ.IsIsotopic ⟨⟨γ.numLoops, γ.numArcs, loop, arc, hb⟩, γ.state⟩ ∧
          EndsOver S X ⟨⟨γ.numLoops, γ.numArcs, loop, arc, hb⟩, γ.state⟩ ∧
          (∀ i t, loop i t =
            tangentMap thickeningModel thickeningModel (layerMap Ψ₀ id) (γ.loop i t)) ∧
          ∀ i t, arc i t =
            tangentMap thickeningModel thickeningModel (layerMap Ψ₀ id) (γ.arc i t) := by
  classical
  induction hn : {p : α.End | ((α.endPoint p).proj.1 : S.carrier) ∉ X}.ncard
    using Nat.strong_induction_on generalizing α with
  | _ k ih =>
  by_cases hall : ∀ p : α.End, ((α.endPoint p).proj.1 : S.carrier) ∈ X
  · have hid : (layerMap (fun _ : ℝ => Diffeomorph.refl (𝓡∂ 2) S.punctured ∞) id) = id := rfl
    refine ⟨fun _ => Diffeomorph.refl _ _ _, fun _ => Diffeomorph.refl _ _ _, contMDiff_snd,
      contMDiff_snd, fun _ _ => rfl, fun u _ => Eventually.of_forall fun _ _ => rfl,
      fun _ _ => Eventually.of_forall fun _ _ => rfl, fun γ hγ => ⟨γ.loop, γ.arc, γ.isTangleBand,
        .refl _, fun p => ?_, fun i t => by rw [hid, tangentMap_id, id],
        fun i t => by rw [hid, tangentMap_id, id]⟩⟩
    obtain ⟨q, hq⟩ : ((γ.endPoint p).proj, γ.state p) ∈ α.statedEnds := hγ ▸ mem_range_self p
    show ((γ.endPoint p).proj.1 : S.carrier) ∈ X
    rw [← show (α.endPoint q).proj = (γ.endPoint p).proj from congrArg Prod.fst hq]
    exact hall q
  push Not at hall
  obtain ⟨q, hq⟩ := hall
  set pos : α.End → S.punctured := fun p => (α.endPoint p).proj.1
  set hgt : α.End → ℝ := fun p => (α.endPoint p).proj.2
  obtain ⟨w, Φ, Φ', hΦ, hΦ', h0, hΦ'0, hΦΦ', hwX, hfix, hout⟩ :=
    exists_endShift hX (α.isTangleBand.end_boundary q.1 q.2) (hα.2 q) hQ.isOpen_compl
      fun y hy hyQ => hQi y hyQ hy.symm.mem_boundary
  obtain ⟨χ, hχ, hχ1, -, hχO⟩ := exists_contDiff_bump (isCompact_singleton (x := hgt q))
    ((((finite_range hgt).subset (sdiff_subset (t := {hgt q}))).isClosed.union hJ).isOpen_compl)
    (singleton_subset_iff.2 fun hh => hh.elim (fun h => h.2 rfl) (hαJ q))
  rw [nhdsSet_singleton] at hχ1
  have hχ0 : ∀ p, hgt p ≠ hgt q → ∀ᶠ u in 𝓝 (hgt p), χ u = 0 := fun p hne =>
    notMem_tsupport_iff_eventuallyEq.1 fun hmem => hχO hmem (.inl ⟨⟨p, rfl⟩, hne⟩)
  set ρ : ℝ → ℝ := fun u => w * χ u
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.mul hχ
  have hT : ∀ p : α.End, IsLayerPoint Φ ρ (α.endPoint p).proj := fun p => by
    refine .inl ?_
    by_cases hh : hgt p = hgt q
    · show ∀ᶠ u in 𝓝 (hgt p), ρ u = ρ (hgt p)
      rw [hh]
      filter_upwards [hχ1] with u hu
      simp only [ρ, hu, hχ1.self_of_nhds]
    · filter_upwards [hχ0 p hh] with u hu
      show ρ u = ρ (hgt p)
      simp only [ρ, hu, (hχ0 p hh).self_of_nhds]
  set β : Canon.Skein.StatedTangle S.punctured := ⟨layerTangle hΦ hρ h0 α.toTangle hT, α.state⟩
  have hiso : α.IsIsotopic β := isIsotopic_layerTangle hΦ hρ h0 α.toTangle hT α.state
  have hβ : S.IsLink β := hα.of_isIsotopic hiso
  -- the end q arrives and the ends over dual points stay
  have hpos : ∀ p : α.End, ((β.endPoint p).proj.1 : S.punctured) =
      if hgt p = hgt q then Φ w (pos p) else pos p := fun p => by
    show Φ (ρ (hgt p)) (pos p) = _
    split_ifs with e
    · simp only [ρ, e, hχ1.self_of_nhds, mul_one]
    · simp only [ρ, (hχ0 p e).self_of_nhds, mul_zero, h0]
  have hstay : ∀ p : α.End, p ≠ q → (β.endPoint p).proj.1 = pos p := fun p hp => by
    rw [hpos]
    split_ifs with e
    · refine hfix _ (α.isTangleBand.end_boundary p.1 p.2) (fun hs => ?_) w
      exact α.isTangleBand.heights_ne q p (Ne.symm hp) hs e.symm
    · rfl
  have hqX : ((β.endPoint q).proj.1 : S.carrier) ∈ X := by
    rw [hpos, if_pos rfl]
    exact hwX
  have hlt : {p : β.End | ((β.endPoint p).proj.1 : S.carrier) ∉ X}.ncard < k := by
    rw [← hn]
    refine ncard_lt_ncard ((ssubset_iff_of_subset fun (p : α.End) hp => ?_).2
      ⟨q, hq, fun h => h hqX⟩) (toFinite _)
    rcases eq_or_ne p q with rfl | hne
    · exact absurd hqX hp
    · intro h
      exact hp ((congrArg Subtype.val (hstay p hne)) ▸ h :)
  obtain ⟨Ψ, Ψ₀, h3, h30, hΨΨ₀, hΨJ, hΨQ, hall'⟩ := ih _ hlt β hβ hαJ rfl
  refine ⟨fun u => (Φ' (ρ u)).trans (Ψ u), fun u => (Φ (ρ u)).trans (Ψ₀ u),
    h3.comp (contMDiff_fst.prodMk
      (hΦ'.comp (((hρ.contMDiff).comp contMDiff_fst).prodMk contMDiff_snd))),
    h30.comp (contMDiff_fst.prodMk
      (hΦ.comp (((hρ.contMDiff).comp contMDiff_fst).prodMk contMDiff_snd))),
    fun u z => (congrArg (Ψ u) (hΦΦ' (ρ u) z)).trans (hΨΨ₀ u _),
    fun u hu => ?_, fun x hx => ?_, fun γ hγ => ?_⟩
  · filter_upwards [hΨJ u hu, notMem_tsupport_iff_eventuallyEq.1 fun hmem =>
      hχO hmem (.inr hu)] with v hv hv' x
    show Ψ v (Φ' (ρ v) x) = x
    rw [hv, show ρ v = 0 by simp [ρ, show χ v = 0 from hv']]
    exact hΦ'0 x
  · filter_upwards [hΨQ x hx, hout x fun h => h hx] with z hz hz' u
    show Ψ₀ u (Φ (ρ u) z) = z
    rw [hz', hz]
  have hends : ∀ (δ : Canon.Skein.StatedTangle S.punctured)
      (hTδ : ∀ p, IsLayerPoint Φ ρ (δ.endPoint p).proj),
      StatedTangle.statedEnds ⟨layerTangle hΦ hρ h0 δ.toTangle hTδ, δ.state⟩ =
        (fun z : (S.punctured × ℝ) × ℤˣ => (layerMap Φ ρ z.1, z.2)) '' δ.statedEnds := by
    intro δ hTδ
    simp only [StatedTangle.statedEnds, ← range_comp]
    rfl
  have hTγ : ∀ p : γ.End, IsLayerPoint Φ ρ (γ.endPoint p).proj := fun p => by
    obtain ⟨q', hq'⟩ : ((γ.endPoint p).proj, γ.state p) ∈ α.statedEnds := hγ ▸ mem_range_self p
    rw [← show (α.endPoint q').proj = (γ.endPoint p).proj from congrArg Prod.fst hq']
    exact hT q'
  obtain ⟨loop, arc, hb, h1, h2, h4, h5⟩ := hall' ⟨layerTangle hΦ hρ h0 γ.toTangle hTγ, γ.state⟩
    ((hends γ hTγ).trans ((congrArg _ hγ).trans (hends α hT).symm))
  refine ⟨loop, arc, hb, (isIsotopic_layerTangle hΦ hρ h0 γ.toTangle hTγ γ.state).trans _ _ _ h1,
    h2, ?_, ?_⟩
  all_goals
    intro i t
    have hcomp : layerMap (fun u => (Φ (ρ u)).trans (Ψ₀ u)) id =
        layerMap Ψ₀ id ∘ layerMap Φ ρ := rfl
    rw [hcomp, tangentMap_comp ((contMDiff_layerMap h30 contDiff_id).mdifferentiable (by simp))
      ((contMDiff_layerMap hΦ hρ).mdifferentiable (by simp)), comp_apply]
  · exact h4 i t
  · exact h5 i t

/-- One family of diffeomorphisms of the surface, one for every height and the identity near a
closed set of heights without ends, moves all links with the same ends over the dual points. -/
theorem exists_layerMotion_endsOver {X : Set S.carrier} (hX : IsDual S X)
    (α : Canon.Skein.StatedTangle S.punctured) (hα : S.IsLink α) {J : Set ℝ} (hJ : IsClosed J)
    (hαJ : ∀ p : α.End, (α.endPoint p).proj.2 ∉ J) :
    ∃ Ψ : ℝ → S.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × S.carrier => Ψ p.1 p.2) ∧
      (∀ u ∈ J, ∀ᶠ v in 𝓝 u, ∀ x, Ψ v x = x) ∧
      ∀ γ : Canon.Skein.StatedTangle S.punctured, γ.statedEnds = α.statedEnds →
        ∃ (loop : Fin γ.numLoops → ℝ → FramedPoint S.punctured)
          (arc : Fin γ.numArcs → ℝ → FramedPoint S.punctured) (hb : IsTangleBand loop arc),
          γ.IsIsotopic ⟨⟨γ.numLoops, γ.numArcs, loop, arc, hb⟩, γ.state⟩ ∧
          EndsOver S X ⟨⟨γ.numLoops, γ.numArcs, loop, arc, hb⟩, γ.state⟩ ∧
          (∀ i t, inclPoint (loop i t) = tangentMap thickeningModel thickeningModel (layerMap Ψ id)
            (inclPoint (γ.loop i t))) ∧
          ∀ i t, inclPoint (arc i t) = tangentMap thickeningModel thickeningModel (layerMap Ψ id)
            (inclPoint (γ.arc i t)) := by
  obtain ⟨Ψ, Ψ₀, h3, h30, hΨΨ₀, hΨJ, -, hall⟩ :=
    exists_layerMotion_near hX α hα hJ hαJ isClosed_empty fun _ h => h.elim
  refine ⟨Ψ, h3, hΨJ, fun γ hγ => ?_⟩
  obtain ⟨loop, arc, hb, h1, h2, h4, h5⟩ := hall γ hγ
  have hcomm : inclMap S.punctured ∘ layerMap Ψ₀ id = layerMap Ψ id ∘ inclMap S.punctured :=
    funext fun z => Prod.ext (hΨΨ₀ _ _).symm rfl
  have hd4 := (contMDiff_inclMap (U := S.punctured)).mdifferentiable (by simp)
  have key : ∀ z : FramedPoint S.punctured,
      inclPoint (tangentMap thickeningModel thickeningModel (layerMap Ψ₀ id) z) =
        tangentMap thickeningModel thickeningModel (layerMap Ψ id) (inclPoint z) := fun z => by
    have e1 := congrFun (tangentMap_comp hd4
      ((contMDiff_layerMap h30 contDiff_id).mdifferentiable (by simp))) z
    have e2 := congrFun (tangentMap_comp
      ((contMDiff_layerMap h3 contDiff_id).mdifferentiable (by simp)) hd4) z
    rw [hcomm] at e1
    rw [← tangentMap_inclMap, ← tangentMap_inclMap]
    exact e1.symm.trans e2
  exact ⟨loop, arc, hb, h1, h2, fun i t => (congrArg inclPoint (h4 i t)).trans (key _),
    fun i t => (congrArg inclPoint (h5 i t)).trans (key _)⟩

/-- The ends of a link are moved over the dual points by an isotopy which is given by one
diffeomorphism of the surface for every height. -/
theorem exists_layered_endsOver {X : Set S.carrier} (hX : IsDual S X)
    (α : Canon.Skein.StatedTangle S.punctured) (hα : S.IsLink α) :
    ∃ (loop : Fin α.numLoops → ℝ → FramedPoint S.punctured)
      (arc : Fin α.numArcs → ℝ → FramedPoint S.punctured) (hb : IsTangleBand loop arc)
      (Ψ : ℝ → S.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier),
      α.IsIsotopic ⟨⟨α.numLoops, α.numArcs, loop, arc, hb⟩, α.state⟩ ∧
      EndsOver S X ⟨⟨α.numLoops, α.numArcs, loop, arc, hb⟩, α.state⟩ ∧
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × S.carrier => Ψ p.1 p.2) ∧
      (∀ i t, inclPoint (loop i t) =
        tangentMap thickeningModel thickeningModel (layerMap Ψ id) (inclPoint (α.loop i t))) ∧
      ∀ i t, inclPoint (arc i t) =
        tangentMap thickeningModel thickeningModel (layerMap Ψ id) (inclPoint (α.arc i t)) := by
  obtain ⟨Ψ, hΨ, -, h⟩ := exists_layerMotion_endsOver hX α hα isClosed_empty fun _ => id
  obtain ⟨loop, arc, hb, h1, h2, h4, h5⟩ := h α rfl
  exact ⟨loop, arc, hb, Ψ, h1, h2, hΨ, h4, h5⟩

end Skein.MarkedBridge
