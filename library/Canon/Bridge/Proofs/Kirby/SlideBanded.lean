/-
A band sum beside a tube is a banded slide up to isotopy.
-/
import Canon.Bridge.Proofs.Kirby.ParallelTube
import Canon.Bridge.Proofs.Kirby.SlideFramings
import Canon.Bridge.Proofs.Kirby.SlideSumIsotopy
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.GridLinking
import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Linking
import Canon.Other.Proofs.Manifold.Surgery.OrientedSlide

/-!
# A band sum beside a tube is an oriented band slide

Let the components of a framed link in space other than `i` miss a band from `i` to the parallel of
a tube about the component `j`, whose linking number with `j` is the framing number.  A framed
link that has the band sum in the place of `i`, with the framing number of a slide, is, up to
isotopy that keeps the numbering and the directions, an oriented band slide of the first.

## Main results

* `Kirby.exists_isOrientedBandSlide_of_band`
-/

noncomputable section

open Set Filter Function Canon Canon.Skein.Slide Real
open Canon.GridPolygon (linkingNumber_eq_of_deformation)
open scoped Topology ContDiff

namespace Kirby

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **Moving one component.** A motion of an embedded loop off the other components of a link is
followed by an ambient isotopy that keeps those. -/
theorem exists_ambientIsotopy_component (X : Canon.Link) (j : Fin X.numComponents)
    {H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (hH : ContDiff ℝ ∞ (uncurry H))
    (hl : ∀ u, IsEmbeddedLoop (H u)) (hne : ∀ u t, ∀ k, k ≠ j → ∀ s, H u t ≠ X.curve k s) :
    ∃ ψ : AmbientIsotopy, (∀ t, ψ.toFun 1 (H 0 t) = H 1 t) ∧
      ∀ k, k ≠ j → ∀ t, ψ.toFun 1 (X.curve k t) = X.curve k t := by
  set M : Fin X.numComponents → ℝ → ℝ → E3 := fun k u => update X.curve j (H u) k
  have hs : ∀ k, ContDiff ℝ ∞ (uncurry (M k)) := fun k => by
    rcases eq_or_ne k j with rfl | hk
    · simpa [M] using hH
    · simp only [M, update_of_ne hk]
      exact (X.smooth k).comp contDiff_snd
  have hcases : ∀ k u, (k = j ∧ M k u = H u) ∨ (k ≠ j ∧ M k u = X.curve k) := fun k u => by
    rcases eq_or_ne k j with rfl | hk
    · exact .inl ⟨rfl, update_self ..⟩
    · exact .inr ⟨hk, update_of_ne hk ..⟩
  have hfam : ∀ u ∈ uIcc (0 : ℝ) 1, ∃ (L : Canon.Link)
      (e : Fin X.numComponents ≃ Fin L.numComponents), ∀ k, L.curve (e k) = M k u := fun u _ =>
    ⟨{ numComponents := X.numComponents
       curve := fun k => M k u
       smooth := fun k => (hs k).comp (contDiff_const.prodMk contDiff_id)
       periodic := fun k => by
         rcases hcases k u with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
         exacts [(hl u).periodic, X.periodic k]
       deriv_ne_zero := fun k => by
         rcases hcases k u with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
         exacts [(hl u).deriv_ne_zero, X.deriv_ne_zero k]
       eq_imp := fun k l s t h => by
         rcases hcases k u with ⟨rfl, e⟩ | ⟨hk, e⟩ <;>
         rcases hcases l u with ⟨rfl, e'⟩ | ⟨hl', e'⟩ <;>
           simp only [e, e'] at h
         exacts [⟨rfl, (hl u).eq_imp s t h⟩, absurd h (hne u s l hl' t),
           absurd h.symm (hne u t k hk s), X.eq_imp k l s t h] },
      Equiv.refl _, fun k => rfl⟩
  obtain ⟨ψ, hψ⟩ := Canon.Link.exists_ambientIsotopy_of_family hs (a := 0) (b := 1) hfam
  refine ⟨ψ, fun t => by simpa [M] using hψ j t, fun k hk t => ?_⟩
  simpa [M, update_of_ne hk] using hψ k t

/-- A point of a loop in another parameter. -/
theorem comp_reparam_symm (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (g : CircleReparam) (t : ℝ) :
    γ (g.toFun (g.symm.toFun t)) = γ t :=
  congrArg γ (g.toFun_symm t)

/-- Linking numbers do not depend on the parameter of the second loop. -/
theorem linkingNumber_reparam_right {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : AreDisjointLoops γ δ) (g : CircleReparam)
    (h' : AreDisjointLoops γ fun t => δ (g.toFun t)) : linkingNumber h = linkingNumber h' :=
  linkingNumber_eq_of_deformation h h' (H := fun u t => δ ((1 - u) * t + u * g.toFun t))
    (h.contDiff_right.continuous.comp
      (((continuous_const.sub continuous_fst).mul continuous_snd).add
        (continuous_fst.mul (g.smooth.continuous.comp continuous_snd))))
    (fun u => by
      have := g.map_add_one 0
      rw [zero_add] at this
      rw [show (1 - u) * 1 + u * g.toFun 1 = (1 - u) * 0 + u * g.toFun 0 + 1 by rw [this]; ring,
        h.periodic_right])
    (fun t => by simp) (fun t => by simp) fun u t s => h.apply_ne s _

/-- **The core as far edge.** Along a motion of the core of a tube to the far edge of an annulus
below the parallel, off that parallel, the linking number of core and parallel is kept. -/
theorem linkingNumber_motion {c β : ℝ → E3} {H : ℝ → ℝ → E3} (hH : Continuous (uncurry H))
    (hp : ∀ u, Periodic (H u) 1) (g : CircleReparam) (h0 : ∀ t, H 0 t = c (g.toFun t))
    (hne : ∀ u t s, H u t ≠ β s) (hd : AreDisjointLoops c β)
    (hd₁ : AreDisjointLoops (H 1) fun t => β (g.toFun t)) :
    linkingNumber hd₁ = linkingNumber hd := by
  set δ : ℝ → E3 := fun t => β (g.toFun t)
  set γ : ℝ → E3 := fun t => c (g.toFun t)
  have hg : ContDiff ℝ 1 g.toFun := g.smooth.of_le (by simp)
  have hdβ : AreDisjointLoops γ β :=
    ⟨hd.contDiff_left.comp hg, hd.contDiff_right, periodic_comp_circleReparam hd.periodic_left _,
      hd.periodic_right, fun s t => hd.apply_ne _ t⟩
  have hdγ : AreDisjointLoops γ δ :=
    ⟨hdβ.contDiff_left, hd.contDiff_right.comp hg, hdβ.periodic_left,
      periodic_comp_circleReparam hd.periodic_right _, fun s t => hd.apply_ne _ _⟩
  calc linkingNumber hd₁ = linkingNumber hd₁.symm := (linkingNumber_comm hd₁).symm
    _ = linkingNumber hdγ.symm := (linkingNumber_eq_of_deformation hdγ.symm hd₁.symm (H := H) hH
        (fun u => by simpa using hp u 0) h0 (fun t => rfl) fun u t s => (hne u t _).symm).symm
    _ = linkingNumber hdγ := linkingNumber_comm hdγ
    _ = linkingNumber hdβ := (linkingNumber_reparam_right hdβ g hdγ).symm
    _ = linkingNumber hdβ.symm := (linkingNumber_comm hdβ).symm
    _ = linkingNumber hd.symm := (linkingNumber_reparam_right hd.symm g hdβ.symm).symm
    _ = linkingNumber hd := linkingNumber_comm hd

/-- An isotopy of framed links along a numbering of the components keeps the framing numbers. -/
theorem framingNumber_eq_of_isIsotopicVia {F G : Canon.SpatialFramedLink}
    {e : Fin F.numComponents ≃ Fin G.numComponents} (h : F.IsIsotopicVia G e)
    (k : Fin F.numComponents) : G.framingNumber (e k) = F.framingNumber k :=
  let ⟨ψ, g, hg, hK⟩ := h
  Canon.SpatialFramedLink.framingNumber_eq_of_isotopy e ψ g hg hK k

open SpatialFramedLink in
/-- **A band sum beside a tube is an oriented band slide.** -/
theorem exists_isOrientedBandSlide_of_band {F G : Canon.SpatialFramedLink}
    (e : Fin F.numComponents ≃ Fin G.numComponents) {i j : Fin F.numComponents} (hij : i ≠ j)
    {P : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hP : IsSmoothTubeMap P)
    (hcore : ∀ t, P (t, 0) = F.curve j t)
    (hPne : ∀ k, k ≠ j → ∀ t, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ s, P (t, z) ≠ F.curve k s)
    {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hB : BandCurves (F.curve i) (fun t => P (t, 1)) (G.curve (e i)) b)
    (hkeep : ∀ k, k ≠ i → G.curve (e k) = F.curve k)
    (hband : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ k, k ≠ i → b p ∉ range (F.curve k))
    (htorus : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ t, ∀ z ∈ Metric.ball (0 : ℂ) 1, P (t, z) ≠ b p)
    (hd : AreDisjointLoops (F.curve j) fun t => P (t, 1))
    (hnum : linkingNumber hd = F.framingNumber j)
    (hnum' : ∀ k, k ≠ i → G.framingNumber (e k) = F.framingNumber k)
    (hsum : G.framingNumber (e i) =
      F.framingNumber i + F.framingNumber j + 2 * F.linkingMatrix i j) :
    ∃ (A B : Canon.SpatialFramedLink) (a : Fin F.numComponents ≃ Fin A.numComponents)
      (c : Fin G.numComponents ≃ Fin B.numComponents),
      F.IsIsotopicVia A a ∧ G.IsIsotopicVia B c ∧
      A.IsOrientedBandSlide B ((a.symm.trans e).trans c) (a i) (a j) := by
  classical
  -- the spectators and the sides of the band
  set S₀ : Set E3 := spectators F i j
  have hS₀ : IsClosed S₀ :=
    (isCompact_iUnion fun k : {k // k ≠ i ∧ k ≠ j} => F.toLink.isCompact_range_curve k.1).isClosed
  have hmem : ∀ k, k ≠ i → k ≠ j → range (F.curve k) ⊆ S₀ := fun k hi hj =>
    subset_iUnion (fun k : {k // k ≠ i ∧ k ≠ j} => range (F.curve k)) ⟨k, hi, hj⟩
  have hS : IsClosed (S₀ ∪ range (F.curve j)) :=
    hS₀.union (F.toLink.isCompact_range_curve j).isClosed
  have hdisS : ∀ {x}, x ∈ S₀ → ∃ k, k ≠ i ∧ k ≠ j ∧ x ∈ range (F.curve k) := fun hx => by
    obtain ⟨⟨k, hi, hj⟩, hk⟩ := mem_iUnion.1 hx
    exact ⟨k, hi, hj, hk⟩
  obtain ⟨B⟩ := hB.exists_sides hS fun p hp h => by
    rcases h with h | h
    · obtain ⟨k, hi, -, hk⟩ := hdisS h
      exact hband p hp k hi hk
    · exact hband p hp j hij.symm h
  obtain ⟨D, H, hφ, ha, hb, hva, hH, hHl, hH0, hH1, hHS, hHγ, hHβ, hHsum⟩ :=
    B.exists_slideData hB hP (fun t => rfl) htorus
      (fun s t z hz h => hPne i hij t z hz s h.symm) hS₀ subset_union_left
      (fun s h => by
        obtain ⟨k, hi, -, u, hu⟩ := hdisS h
        exact hi (F.eq_imp k i u s hu).1)
      (fun t z hz h => by
        obtain ⟨k, -, hj, u, hu⟩ := hdisS h
        exact hPne k hj t z hz u hu.symm) (F.framingNumber i)
  have hw := D.width_pos
  have hc := isBandCap_bandCap
  -- the first link, and the one with the parallel
  have hfi : FitsAt F i D.a D.va :=
    { smooth := D.smooth_a, periodic := D.periodic_a
      deriv_ne_zero := fun t => (D.independent_a t).ne_zero 0
      eq_imp := D.injective_a
      ne_curve := fun k hk s t h => by
        rw [ha] at h
        exact hk (F.eq_imp i k _ _ h).1.symm
      isFraming := ⟨D.smooth_va, D.periodic_va, fun t r h => by
        have := (LinearIndependent.pair_iff.1 (D.independent_a t) r (-1) (by rw [h]; module)).2
        norm_num at this⟩ }
  set A₁ := replace hfi
  have hA₁ : ∀ k, k ≠ i → A₁.curve k = F.curve k := fun k hk => replace_curve_of_ne hfi hk
  have hfj : ∀ s ∈ Icc 0 D.width, FitsAt A₁ j (fun t => D.b t - s • D.vb t) D.vb := fun s hs =>
    { smooth := D.smooth_b.sub (D.smooth_vb.const_smul s)
      periodic := fun t => by simp only [D.periodic_b t, D.periodic_vb t]
      deriv_ne_zero := fun t => (D.independent_b s hs t).ne_zero 0
      eq_imp := fun x y h => (D.injective_annulus s hs s hs x y h).2
      ne_curve := fun k hk x y h => by
        by_cases hki : k = i
        · rw [hki, show A₁.curve i = D.a from replace_curve_self hfi] at h
          exact D.annulus_ne_a s hs x y h
        · rw [hA₁ k hki] at h
          exact D.spectators_annulus s hs x (h ▸ hmem k hki hk (mem_range_self y))
      isFraming := ⟨D.smooth_vb, D.periodic_vb, fun t r h => by
        have := (LinearIndependent.pair_iff.1 (D.independent_b s hs t) r (-1)
          (by rw [h]; module)).2
        norm_num at this⟩ }
  have hwm : D.width ∈ Icc 0 D.width := right_mem_Icc.2 hw.le
  have h0m : (0 : ℝ) ∈ Icc 0 D.width := left_mem_Icc.2 hw.le
  set A := replace (hfj _ hwm)
  set L₁ := replace (hfj _ h0m)
  have hAi : A.curve i = D.a ∧ A.framing i = D.va :=
    ⟨(replace_curve_of_ne (hfj _ hwm) hij).trans (replace_curve_self hfi),
      (replace_framing_of_ne (hfj _ hwm) hij).trans (replace_framing_self hfi)⟩
  have hAj : A.curve j = (fun t => D.b t - D.width • D.vb t) ∧ A.framing j = D.vb :=
    ⟨replace_curve_self (hfj _ hwm), replace_framing_self (hfj _ hwm)⟩
  have hAk : ∀ k, k ≠ i → k ≠ j → A.curve k = F.curve k ∧ A.framing k = F.framing k :=
    fun k hki hkj => ⟨(replace_curve_of_ne (hfj _ hwm) hkj).trans (hA₁ k hki),
      (replace_framing_of_ne (hfj _ hwm) hkj).trans (replace_framing_of_ne hfi hki)⟩
  have hLi : L₁.curve i = D.a ∧ L₁.framing i = D.va :=
    ⟨(replace_curve_of_ne (hfj _ h0m) hij).trans (replace_curve_self hfi),
      (replace_framing_of_ne (hfj _ h0m) hij).trans (replace_framing_self hfi)⟩
  have hLj : L₁.curve j = D.b ∧ L₁.framing j = D.vb :=
    ⟨(replace_curve_self (hfj _ h0m)).trans (funext fun t => by simp),
      replace_framing_self (hfj _ h0m)⟩
  have hLA : L₁.IsIsotopicVia A (Equiv.refl _) := by
    have hs : ∀ u, smoothTransition u * D.width ∈ Icc 0 D.width := fun u =>
      ⟨mul_nonneg (smoothTransition.nonneg u) hw.le,
        mul_le_of_le_one_left hw.le (smoothTransition.le_one u)⟩
    exact isIsotopicVia_replace
      (C := fun u t => D.b t - (smoothTransition u * D.width) • D.vb t) (W := fun _ => D.vb)
      ((D.smooth_b.comp contDiff_snd).sub
        (((smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).smul
          (D.smooth_vb.comp contDiff_snd)))
      (D.smooth_vb.comp contDiff_snd) (fun u => hfj _ (hs u)) _ _
      (by simp [smoothTransition.zero]) rfl (by simp [smoothTransition.one]) rfl
  -- the numbers of the first link
  have hnA : ∀ k, A.framingNumber k = F.framingNumber k := fun k => by
    rcases eq_or_ne k i with hki | hki
    · rw [hki]
      exact A.framingNumber_eq_of_hasPushOffLinking _ (by rw [hAi.1, hAi.2]; exact hva)
    rcases eq_or_ne k j with hkj | hkj
    · rw [hkj]
      have hd₁ : AreDisjointLoops (A.curve j) D.b :=
        ⟨(A.smooth j).of_le (by simp), D.smooth_b.of_le (by simp), A.periodic j, D.periodic_b,
          fun s t h => by
            rw [hAj.1] at h
            exact hHβ 1 s _ ((hH1 s).trans (h.trans (congrFun hb t)))⟩
      have hd₂ : AreDisjointLoops (H 1) fun t => P (B.gb.toFun t, 1) :=
        ⟨(hHl 1).smooth.of_le (by simp), by simpa [hb] using hd₁.contDiff_right, (hHl 1).periodic,
          by simpa [hb] using D.periodic_b, fun s t => hHβ 1 s _⟩
      rw [← D.linkingNumber_far_edge hAj.1 hAj.2 hd₁, ← hnum,
        ← linkingNumber_motion (β := fun t => P (t, 1)) hH.continuous (fun u => (hHl u).periodic)
          B.gb (fun t => by rw [hH0, hcore]) hHβ hd hd₂]
      have e1 : H 1 = A.curve j := (funext hH1).trans hAj.1.symm
      simp only [Canon.linkingNumber, e1, hb]
    · exact A.framingNumber_eq_of_hasPushOffLinking _
        (by rw [(hAk k hki hkj).1, (hAk k hki hkj).2]; exact F.hasPushOffLinking_framingNumber k)
  -- the first link is isotopic to the given one
  let h₁ : Fin F.numComponents → CircleReparam := fun k =>
    if k = i then B.ga.symm else if k = j then B.gb.symm else .id
  obtain ⟨ψ₁, hψj, hψk⟩ := exists_ambientIsotopy_component F.toLink j hH hHl fun u t k hk s h => by
    by_cases hki : k = i
    · exact hHγ u t s (hki ▸ h)
    · exact hHS u t (h ▸ hmem k hki hk (mem_range_self s))
  have hFA : F.IsIsotopicVia A (Equiv.refl _) := by
    refine isIsotopicVia_of_framingNumber_eq _ ψ₁ h₁ (fun k t => ?_) hnA
    show ψ₁.toFun 1 (F.curve k t) = A.curve k ((h₁ k).toFun t)
    rcases eq_or_ne k i with rfl | hki
    · rw [hψk k hij t, hAi.1, ha]
      simp only [h₁, if_true]
      exact (comp_reparam_symm _ _ t).symm
    rcases eq_or_ne k j with rfl | hkj
    · rw [hAj.1]
      simp only [h₁, if_neg hki, if_true, ← hH1]
      rw [← hψj, hH0, comp_reparam_symm (fun s => P (s, 0)), hcore]
    · rw [hψk k hkj t, (hAk k hki hkj).1]
      simp only [h₁, if_neg hki, if_neg hkj]
      rfl
  -- the slide
  obtain ⟨M, f, φ, hM, hMc, hMf, hflat⟩ := SlideData.exists_isBandedAlong_flat (L := A) hij D hc hc
    (fun k hi hj => (hAk k hi hj).1 ▸ hmem k hi hj) hAi.1.symm hAi.2.symm
    (by
      funext t
      show D.b t = A.curve j t + D.width • A.framing j t
      rw [hAj.1, hAj.2, sub_add_cancel]) hAj.2.symm
  obtain ⟨-, -, -, -, -, hMk, -⟩ := id hM
  have hsumM : D.IsSumLink L₁ i j bandCap bandCap M f :=
    { ne := hij, curve_sum := hMc, framing_sum := hMf
      curve_over := (hMk j hij.symm).1.trans hAj.1
      framing_over := (hMk j hij.symm).2.trans hAj.2
      curve_of_ne := fun k hi hj => ((hMk k hi).1.trans (hAk k hi hj).1).trans
        ((replace_curve_of_ne (hfj _ h0m) hj).trans (hA₁ k hi)).symm
      framing_of_ne := fun k hi hj => ((hMk k hi).2.trans (hAk k hi hj).2).trans
        ((replace_framing_of_ne (hfj _ h0m) hj).trans (replace_framing_of_ne hfi hi)).symm }
  have hnL : ∀ k, L₁.framingNumber k = F.framingNumber k := fun k =>
    (framingNumber_eq_of_isIsotopicVia hLA k).symm.trans (hnA k)
  have hnM : ∀ k, M.framingNumber (f k) = G.framingNumber (e k) := fun k => by
    rcases eq_or_ne k i with hki | hk
    · rw [hki]
      refine (hsumM.framingNumber_eq hc hc hLi.1.symm hLi.2.symm hLj.1.symm hLj.2.symm).trans ?_
      exact (congrArg₂ (· + 2 * ·) (congrArg₂ (· + ·) (hnL i) (hnL j))
        ((hLA.linkingMatrix_eq i j).symm.trans (hFA.linkingMatrix_eq i j))).trans hsum.symm
    · exact ((hsumM.framingNumber_eq_of_ne hLj.1.symm hLj.2.symm hk).trans (hnL k)).trans
        (hnum' k hk).symm
  -- the sum is isotopic to the given one
  obtain ⟨Φ, hΦ, hΦS⟩ := B.exists_ambientIsotopy_sumCurve (F.periodic i)
    (fun t => hP.periodic t 1) hB.sum D hφ ha hb hc hc hS
  obtain ⟨ψ₂, hψ₂j, hψ₂k⟩ := exists_ambientIsotopy_component M.toLink (f j) hH hHl
    fun u t k hk s h => by
      obtain ⟨k, rfl⟩ := f.surjective k
      replace hk : k ≠ j := fun h => hk (h ▸ rfl)
      by_cases hki : k = i
      · rw [hki, hMc] at h
        exact hHsum u t s h
      · rw [(hMk k hki).1, (hAk k hki hk).1] at h
        exact hHS u t (h ▸ hmem k hki hk (mem_range_self s))
  let c : Fin G.numComponents ≃ Fin M.numComponents := e.symm.trans f
  have hck : ∀ k, c (e k) = f k := fun k => congrArg f (e.symm_apply_apply k)
  let h₂ : Fin G.numComponents → CircleReparam := fun k =>
    if e.symm k = i then B.g.symm else if e.symm k = j then B.gb.symm else .id
  have hGM : G.IsIsotopicVia M c := by
    refine isIsotopicVia_of_framingNumber_eq c (Φ.trans ψ₂) h₂ (fun k t => ?_) fun k => ?_
    · obtain ⟨k, rfl⟩ := e.surjective k
      show ψ₂.toFun 1 (Φ.toFun 1 (G.curve (e k) t)) = _
      simp only [h₂, hck, Equiv.symm_apply_apply]
      rcases eq_or_ne k i with rfl | hki
      · rw [if_pos rfl, ← comp_reparam_symm (G.curve (e k)) B.g t, hΦ, ← hMc,
          hψ₂k _ (fun h => hij (f.injective h))]
      rcases eq_or_ne k j with rfl | hkj
      · rw [if_neg hki, if_pos rfl, hkeep k hki, hΦS _ (.inr (mem_range_self t)),
          (hMk k hki).1, hAj.1]
        simp only [← hH1]
        rw [← hψ₂j, hH0, comp_reparam_symm (fun s => P (s, 0)), hcore]
      · rw [if_neg hki, if_neg hkj, hkeep k hki,
          hΦS _ (.inl (hmem k hki hkj (mem_range_self t)))]
        have hk' : M.curve (f k) = F.curve k := (hMk k hki).1.trans (hAk k hki hkj).1
        rw [← hk', hψ₂k _ (fun h => hkj (f.injective h))]
        rfl
    · obtain ⟨k, rfl⟩ := e.surjective k
      rw [hck]
      exact hnM k
  refine ⟨A, M, Equiv.refl _, c, hFA, hGM, ?_⟩
  have hf : ((Equiv.refl (Fin F.numComponents)).symm.trans e).trans c = f :=
    Equiv.ext fun k => hck k
  show A.IsOrientedBandSlide M (((Equiv.refl (Fin F.numComponents)).symm.trans e).trans c) i j
  refine hf.symm ▸ ⟨D.width, φ, hM, ?_⟩
  show KeepsFraming (φ '' bandCube) (A.curve i) (deriv (A.curve i)) (M.curve (f i))
    (deriv (M.curve (f i)))
  rw [hMc, hAi.1]
  exact D.keepsFraming_deriv_sumCurve hc hc fun q hq h2 => ⟨q, hq, hflat q h2⟩

end Kirby
