/-
Graphs which complete the part of a graph outside a piece.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.NewEdge
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarShrink

/-!
# Completions of the part outside a piece

A completion consists outside a piece of the vertices and edges of a given graph, the intervals
of edges being completed by legs to centres inside; its other vertices and edges are in the piece.
It agrees with the given graph outside the piece, and its vertices outside have star discs.

## Main definitions

* `BordismPresentation.StringNets.IsCompletion`: the notion.

## Main results

* `BordismPresentation.StringNets.IsCompletion.exists_star`: the discs at the vertices outside.
* `BordismPresentation.StringNets.IsCompletion.agreeOutside`: agreement outside.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology Function CategoryTheory MonoidalCategory
open BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s}

/-- Outside the piece `G'` has the vertices of `G` with their colours and ordered half-edges, and
one edge for each interval of an edge of `G` outside, completed by legs to the centres `f`; its
other edges are in the piece. -/
structure IsCompletion (G : GraphData C S) (h : ℂ → S) (Q : Set ℂ) (f : ℂ → ℂ)
    (G' : GraphData C S) : Prop where
  vertex_outside : ∀ w, G'.vertex w ∉ h '' Q →
    ∃ w₀, G.vertex w₀ ∉ h '' Q ∧ G'.vertex w = G.vertex w₀
  edge_cases : ∀ j, MapsTo (G'.edge j) (Icc 0 1) (h '' Q) ∨ ∃ p, IsOutside G h Q p ∧
    G'.colour j = G.colour p.1 ∧ G'.edge j = newEdge (G.edge p.1) h f p.2.1 p.2.2
  exists_edge : ∀ p, IsOutside G h Q p → ∃ j,
    G'.colour j = G.colour p.1 ∧ G'.edge j = newEdge (G.edge p.1) h f p.2.1 p.2.2
  old : ∀ w₀, G.vertex w₀ ∉ h '' Q → ∃ w, G'.vertex w = G.vertex w₀ ∧
    ∃ he : G.ends w₀ = G'.ends w, G.vertexColour w₀ ≫ castLine he = G'.vertexColour w ∧
      ∀ (i : ℕ) a, (G.halfEdges w₀)[i]? = some a → ∃ j p,
        (G'.halfEdges w)[i]? = some (j, a.2) ∧ IsOutside G h Q p ∧
        G'.edge j = newEdge (G.edge p.1) h f p.2.1 p.2.2 ∧
        p.1 = a.1 ∧ endTime p a.2 = cond a.2 0 1

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}
  {G : ColouredGraph C σ U} {Q : Set ℂ} {L : List (Leg C)} {f : ℂ → ℂ}
  {G' : GraphData C S} {p : Fin G.numEdges × ℝ × ℝ} {j : Fin G'.numEdges}

omit [T2Space S] in
/-- Outside the piece a point of a completed interval is a point of the edge at the matching
time. -/
theorem edge_of_notMem (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hf : IsLegCentre Q f)
    (hp : IsOutside G.toGraphData h Q p)
    (he : G'.edge j = newEdge (G.edge p.1) h f p.2.1 p.2.2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hn : G'.edge j t ∉ h '' Q) :
    t ∈ Icc (joinLo p.2.1) (joinHi p.2.2) ∧ joinTime p.2.1 p.2.2 t ∈ Icc (0 : ℝ) 1 ∧
      G'.edge j t = G.edge p.1 (joinTime p.2.1 p.2.2 t) := by
  have hI : t ∈ Icc (joinLo p.2.1) (joinHi p.2.2) := by
    rcases newEdge_cases hd hQ hp f ht with h1 | ⟨b, hb, r, hr, -, e⟩ | ⟨b, hb, rfl, -⟩
    · exact Ioo_subset_Icc_self h1.1
    · rw [he, e] at hn
      exact absurd (mem_image_of_mem h (leg_mem hd hQ hf hp hb hr)) hn
    · cases b
      · exact ⟨(joinLo_mem _).2.trans (by norm_num),
          le_of_eq ((if_pos hb).symm : (1 : ℝ) = joinHi _)⟩
      · exact ⟨le_of_eq (if_pos hb : joinLo _ = (0 : ℝ)),
          le_trans (by norm_num) (joinHi_mem _).1⟩
  have hm := (strictMono_joinTime hp.2.2.1).monotone
  refine ⟨hI, ⟨?_, ?_⟩, by rw [he, newEdge_mid hI]⟩
  · exact (breaks_subset _ _ _ _ hp.1).1.trans ((joinTime_joinLo _ _).symm.trans_le (hm hI.1))
  · exact ((hm hI.2).trans_eq (joinTime_joinHi _ _)).trans (breaks_subset _ _ _ _ hp.2.1).2

omit [T2Space S] in
/-- A half-edge at a vertex outside runs like the old one, faster or slower. -/
theorem exists_germ_eq (hp : IsOutside G.toGraphData h Q p)
    (he : G'.edge j = newEdge (G.edge p.1) h f p.2.1 p.2.2) {a : Fin G.numEdges × Bool}
    (hj : p.1 = a.1) (hb : endTime p a.2 = cond a.2 0 1) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ w : ℝ, 0 < w ∧ δ * w ∈ Ioc (0 : ℝ) 1 ∧
      ∀ y ∈ Icc 0 δ, G'.germ (j, a.2) (y * w) = G.germ a y := by
  obtain ⟨-, -, hlt, -⟩ := id hp
  have h0 := breaks_subset _ _ _ _ hp.1
  have h1 := breaks_subset _ _ _ _ hp.2.1
  have hd := sub_pos.2 hlt
  have hw := sub_pos.2 (joinLo_lt_joinHi p.2.1 p.2.2)
  refine ⟨p.2.2 - p.2.1, ⟨hd, by linarith [h0.1, h1.2]⟩, _, div_pos hw hd, ?_, fun y hy => ?_⟩
  · rw [mul_div_cancel₀ _ hd.ne']
    exact ⟨hw, by linarith [(joinLo_mem p.2.1).1, (joinHi_mem p.2.2).2]⟩
  · have := newEdge_end hp hb f hy (h := h)
    rw [← he, hj] at this
    exact this

omit [T2Space S] in
/-- Away from its ends a completed interval stays in the part and off the vertices, if no vertex
inside is on a leg but as its centre. -/
theorem IsCompletion.edge_mem (hR : IsCompletion G.toGraphData h Q f G')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hf : IsLegCentre Q f)
    (hV : ∀ w, G'.vertex w ∈ h '' Q → ∀ x ∈ frontier Q, ∀ y ∈ segment ℝ (f x) x,
      h y = G'.vertex w → y = f x)
    (hp : IsOutside G.toGraphData h Q p)
    (he : G'.edge j = newEdge (G.edge p.1) h f p.2.1 p.2.2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    G'.edge j t ∈ U \ range G'.vertex := by
  rw [he]
  rcases newEdge_cases hd hQ hp f (Ioo_subset_Icc_self ht) with ⟨-, hτ, e, hn⟩ |
    ⟨b, hb, r, hr, hxr, e⟩ | ⟨b, -, hxb, -⟩
  · rw [e] at hn ⊢
    obtain ⟨hU, hVG⟩ := G.edge_mem p.1 _ ⟨(breaks_subset _ _ _ _ hp.1).1.trans_lt hτ.1,
      hτ.2.trans_le (breaks_subset _ _ _ _ hp.2.1).2⟩
    refine ⟨hU, fun ⟨w, hw⟩ => ?_⟩
    obtain ⟨w₀, -, e₀⟩ := hR.vertex_outside w (by rw [hw]; exact hn)
    exact hVG ⟨w₀, e₀.symm.trans hw⟩
  · have hQr := leg_mem hd hQ hf hp hb hr
    rw [e]
    refine ⟨hd.mapsTo (hQ.subset hQr), fun ⟨w, hw⟩ => ?_⟩
    obtain ⟨hwf, -⟩ := invFunOn_endTime hd hQ hp hb
    set x := invFunOn h unitSquare (G.edge p.1 (endTime p b))
    have h0 := hV w ⟨_, hQr, hw.symm⟩ x hwf _ (mem_segment_iff_exists.2 ⟨r, hr, rfl⟩) hw.symm
    have hr0 : r ≠ 0 := by
      rintro rfl
      cases b <;> simp [hxr] at ht
    refine hwf.2 ?_
    push_cast at h0
    rw [show x = f x from mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr0)
      (by linear_combination h0)]
    exact hf.mem_interior x hwf
  · cases b <;> simp [hxb] at ht

/-- Every vertex outside has a star disc. -/
theorem IsCompletion.exists_star (hR : IsCompletion G.toGraphData h Q f G')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hf : IsLegCentre Q f) (hinj : Injective G'.vertex)
    {w : Fin G'.numVertices} (hw : G'.vertex w ∉ h '' Q) :
    ∃ g : ℂ → S, IsEmbeddedDisc σ U g ∧ G'.IsStar g unitSquare w squareCentre
      ((List.range (G'.halfEdges w).length).map fun i =>
        bottomPoint (G'.halfEdges w).length i) := by
  obtain ⟨w₀, hw₀, e₀⟩ := hR.vertex_outside w hw
  obtain ⟨w', e', he, -, hold⟩ := hR.old w₀ hw₀
  obtain rfl := hinj (e'.trans e₀.symm)
  have hlen : (G'.halfEdges w').length = (G.halfEdges w₀).length := by
    simpa [GraphData.ends] using (congrArg List.length he).symm
  rw [hlen]
  obtain ⟨g, hg, hst⟩ := G.star w₀
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
    comp_def] at hst
  obtain ⟨hm, hfr, -, hv, hlegs, huniq, hedge⟩ := hst
  have hK : IsClosed (h '' Q) :=
    (hQ.isCompact.image_of_continuousOn ((continuousOn_disc hd).mono hQ.subset)).isClosed
  -- shrink so far that each half-edge stays within its first interval
  have hfirst : ∀ i : Fin (G.halfEdges w₀).length, ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧
      δ * c ∈ Ioc (0 : ℝ) 1 ∧ ∃ j, (G'.halfEdges w')[i.1]? = some (j, (G.halfEdges w₀)[i.1].2) ∧
      ∀ y ∈ Icc 0 δ, G'.germ (j, (G.halfEdges w₀)[i.1].2) (y * c) =
        G.germ (G.halfEdges w₀)[i.1] y := fun i => by
    obtain ⟨j, p, hj, hp, hje, h1, h2⟩ := hold i.1 _ (List.getElem?_eq_getElem i.2)
    obtain ⟨δ, hδ, c, hc, hcδ, hg⟩ := exists_germ_eq hp hje h1 h2
    exact ⟨δ, hδ, c, hc, hcδ, j, hj, hg⟩
  choose δ hδ c hc hcδ hgerm using hfirst
  choose ψ h0 hmo hcont hI hψ using fun i : Fin (G.halfEdges w₀).length =>
    hlegs i.1 _ (bottomPoint (G.halfEdges w₀).length i) (List.getElem?_eq_getElem i.2)
      (by simp [i.2])
  have hev : ∀ᶠ ε in 𝓝[Icc (0 : ℝ) 1] 0, ∀ i, ψ i ε < δ i := eventually_all.2 fun i =>
    ((hcont i 0 (left_mem_Icc.2 zero_le_one)).eventually_lt_const (by rw [h0]; exact (hδ i).1))
  obtain ⟨δ₀, hδ₀, hδI⟩ := Metric.mem_nhdsWithin_iff.1 hev
  obtain ⟨ε, ⟨hε, hε1⟩, hgd, hgO⟩ := exists_isEmbeddedDisc_homothety hg
    (hK.isOpen_compl.mem_nhds (show g squareCentre ∈ (h '' Q)ᶜ from hv ▸ hw₀))
  -- a second shrinking by `r`
  obtain ⟨r, hr0, hrδ, hr1⟩ : ∃ r : ℝ, 0 < r ∧ r * ε < δ₀ ∧ r ≤ 1 := by
    refine ⟨min 1 (δ₀ / (2 * ε)), lt_min one_pos (by positivity), ?_, min_le_left _ _⟩
    calc min 1 (δ₀ / (2 * ε)) * ε ≤ δ₀ / (2 * ε) * ε :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hε.le
      _ < δ₀ := by field_simp; linarith
  set k := r * ε with hk
  have hk0 : 0 < k := mul_pos hr0 hε
  have hk1 : k ≤ 1 := mul_le_one₀ hr1 hε.le hε1
  have hsq : ∀ x ∈ unitSquare, squareCentre + r • (x - squareCentre) ∈ unitSquare := fun x hx =>
    isPiece_unitSquare.convex.add_smul_sub_mem (interior_subset squareCentre_mem_interior) hx
      ⟨hr0.le, hr1⟩
  have hcomp : ∀ x, squareCentre + ε • (squareCentre + r • (x - squareCentre) - squareCentre) =
      squareCentre + k • (x - squareCentre) := fun x => by
    rw [add_sub_cancel_left, smul_smul, mul_comm]
  refine ⟨fun x => g (squareCentre + k • (x - squareCentre)), ?_, ?_⟩
  · have := isEmbeddedDisc_comp hgd (R := fun x => squareCentre + r • (x - squareCentre))
      (by fun_prop)
      (fun x y e => sub_left_injective (smul_right_injective ℂ hr0.ne' (add_right_injective _ e)))
      hsq (fun x hx => by
        rw [← interior_unitSquare] at hx ⊢
        exact isPiece_unitSquare.convex.interior.add_smul_sub_mem squareCentre_mem_interior hx
          ⟨hr0.le, hr1⟩)
      (isSignedAffineSelectionAt_coneMap isPositiveConeMap_id hr0 squareCentre squareCentre)
    simpa only [comp_def, hcomp] using this
  have hout : ∀ x ∈ unitSquare, squareCentre + k • (x - squareCentre) ∈ unitSquare ∧
      g (squareCentre + k • (x - squareCentre)) ∉ h '' Q := fun x hx => hcomp x ▸ hgO _ (hsq x hx)
  refine ⟨squareCentre_mem_interior, fun x hx => ?_, by simp [hlen], ?_, fun i a x ha hx => ?_,
    fun u hu => ?_, fun j t ht hj => ?_⟩
  · simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact bottomPoint_mem_frontier hi
  · show G'.vertex w' = g _
    rw [sub_self, smul_zero, add_zero, ← hv]
    exact e'
  · obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 ha
    rw [hlen] at hi
    simp [hi] at hx
    subst hx
    obtain ⟨j, hj, hgj⟩ := hgerm ⟨i, hi⟩
    obtain rfl := Option.some_inj.1 (hj.symm.trans ha)
    have hkI : MapsTo (fun t => k * t) (Icc 0 1) (Icc 0 1) := fun t ht =>
      ⟨mul_nonneg hk0.le ht.1, mul_le_one₀ hk1 ht.1 ht.2⟩
    have hsmall : ∀ t ∈ Icc (0 : ℝ) 1, ψ ⟨i, hi⟩ (k * t) ∈ Icc 0 (δ ⟨i, hi⟩) := fun t ht => by
      refine ⟨(hI _ (hkI ht)).1, (hδI (a := k * t) ⟨?_, hkI ht⟩ ⟨i, hi⟩).le⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (hkI ht).1]
      exact (mul_le_of_le_one_right hk0.le ht.2).trans_lt hrδ
    refine ⟨fun t => ψ ⟨i, hi⟩ (k * t) * c ⟨i, hi⟩, by simp [h0],
      fun s hs t ht hst => mul_lt_mul_of_pos_right
        (hmo _ (hkI hs) (hkI ht) (mul_lt_mul_of_pos_left hst hk0)) (hc _),
      ((hcont _).comp (by fun_prop) hkI).mul continuousOn_const,
      fun t ht => ⟨mul_nonneg (hsmall t ht).1 (hc _).le,
        (mul_le_mul_of_nonneg_right (hsmall t ht).2 (hc _).le).trans (hcδ _).2⟩, fun t ht => ?_⟩
    rw [hgj _ (hsmall t ht), hψ _ _ (hkI ht)]
    congr 1
    simp [Complex.real_smul]
    ring_nf
  · obtain ⟨x, hx, hxu⟩ := hu
    simp only at hxu
    have hn := hxu ▸ (hout x hx).2
    obtain ⟨u₀, -, eu⟩ := hR.vertex_outside u hn
    exact hinj (eu.trans ((congrArg _ (huniq u₀ ⟨_, (hout x hx).1, hxu.trans eu⟩)).trans e'.symm))
  · obtain ⟨x, hx, hxt⟩ := hj
    simp only at hxt
    have hn := hxt ▸ (hout x hx).2
    obtain hin | ⟨p, hp, -, he⟩ := hR.edge_cases j
    · exact absurd (hin ht) hn
    obtain ⟨-, hτ, hje⟩ := edge_of_notMem hd hQ hf hp he ht hn
    obtain ⟨q, hq, y, hy, hye⟩ :=
      hedge _ _ hτ ⟨_, (hout x hx).1, hxt.trans hje⟩
    refine ⟨q, hq, x, ?_, hxt⟩
    simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    have hyx := hg.injOn (hout x hx).1 (isPiece_unitSquare.segment_subset
      squareCentre_mem_interior (bottomPoint_mem_frontier hi) hy)
      (hxt.trans (hje.trans hye.symm))
    rw [segment_eq_image'] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    refine mem_segment_bottom rfl hx (k := s / k) (div_nonneg hs.1 hk0.le) ?_
    rw [← sub_eq_iff_eq_add']
    refine smul_right_injective ℂ hk0.ne' ?_
    simp only [smul_smul, mul_div_cancel₀ _ hk0.ne']
    exact add_right_injective _ hyx

/-- Outside the piece the two graphs agree. -/
theorem IsCompletion.agreeOutside (hR : IsCompletion G.toGraphData h Q f G')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hP : HasLegs G.toGraphData h Q L)
    (hf : IsLegCentre Q f) (hinj : Injective G'.vertex) :
    G.AgreeOutside G' (h '' Q) := by
  refine ⟨⟨fun e a ha b hb hab hn => ?_, fun w₀ hw₀ => ?_⟩,
    fun j a ha b hb hab hn => ?_, fun w hw => ?_⟩
  · obtain ⟨x, hax, hxb⟩ := exists_between hab
    obtain ⟨a', b', hp, hx⟩ := exists_outside_mem hd hQ hP ⟨ha.1.trans_lt hax, hxb.trans_le hb.2⟩
      (hn x ⟨hax.le, hxb.le⟩)
    obtain ⟨j, hjc, hje⟩ := hR.exists_edge _ hp
    have hd0 := sub_pos.2 hp.2.2.1
    have hsub : Icc a b ⊆ Icc a' b' := by
      have key : ∀ y ∈ breaks G.toGraphData h Q e, y ∉ Ioo a b := fun y hy hyI =>
        hn y (Ioo_subset_Icc_self hyI) (image_mono hQ.frontier_subset
          (mem_of_mem_breaks hy ⟨ha.1.trans_lt hyI.1, hyI.2.trans_le hb.2⟩))
      refine Icc_subset_Icc (le_of_not_gt fun h1 => key a' hp.1 ⟨h1, hx.1.trans hxb⟩)
        (le_of_not_gt fun h1 => key b' hp.2.1 ⟨hax.trans hx.2, h1⟩)
    have hw := sub_pos.2 (joinLo_lt_joinHi a' b')
    refine ⟨j, fun t => joinLo a' + (t - a') * ((joinHi b' - joinLo a') / (b' - a')),
      hjc,
      fun s _ t _ hst => by simp only; gcongr, by fun_prop,
      fun t ht => ?_, fun t ht => ?_⟩
    all_goals
      have h1 : (t - a') * ((joinHi b' - joinLo a') / (b' - a')) ≤ joinHi b' - joinLo a' := by
        rw [← mul_div_assoc, div_le_iff₀ hd0]
        nlinarith [(hsub ht).2]
      have h0 : 0 ≤ (t - a') * ((joinHi b' - joinLo a') / (b' - a')) :=
        mul_nonneg (sub_nonneg.2 (hsub ht).1) (div_nonneg hw.le hd0.le)
    · exact ⟨by linarith [(joinLo_mem a').1], by linarith [(joinHi_mem b').2]⟩
    · rw [hje, newEdge_mid ⟨by linarith, by linarith⟩]
      congr 1
      simp only [joinTime]
      field_simp [hw.ne', hd0.ne']
      ring
  · obtain ⟨w, e, he, hc, hold⟩ := hR.old w₀ hw₀
    refine ⟨w, e, he, hc, fun i a ha => ?_⟩
    obtain ⟨j, p, hj, hp, hje, h1, h2⟩ := hold i a ha
    obtain ⟨δ, hδ, c, hc, hcδ, hg⟩ := exists_germ_eq hp hje h1 h2
    exact ⟨_, hj, δ, hδ, fun t => t * c, zero_mul c,
      (strictMono_mul_right_of_pos hc).strictMonoOn _,
      by fun_prop, fun t ht => ⟨mul_nonneg ht.1 hc.le,
        (mul_le_mul_of_nonneg_right ht.2 hc.le).trans hcδ.2⟩, hg⟩
  · obtain hin | ⟨p, hp, hc, he⟩ := hR.edge_cases j
    · exact absurd (hin ha) (hn a (left_mem_Icc.2 hab.le))
    have key := fun t (ht : t ∈ Icc a b) =>
      edge_of_notMem hd hQ hf hp he (Icc_subset_Icc ha.1 hb.2 ht) (hn t ht)
    exact ⟨p.1, joinTime p.2.1 p.2.2, hc.symm,
      (strictMono_joinTime hp.2.2.1).strictMonoOn _,
      (by unfold joinTime; fun_prop), fun t ht => (key t ht).2.1, fun t ht => (key t ht).2.2.symm⟩
  · obtain ⟨w₀, hw₀, e₀⟩ := hR.vertex_outside w hw
    obtain ⟨w', e', he, hc, hold⟩ := hR.old w₀ hw₀
    obtain rfl := hinj (e'.trans e₀.symm)
    refine ⟨w₀, e₀.symm, he.symm, by rw [← hc]; simp, fun i a ha => ?_⟩
    have hi : i < (G.halfEdges w₀).length := by
      obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 ha
      have := congrArg List.length he
      simp [GraphData.ends] at this
      omega
    obtain ⟨j, p, hj, hp, hje, h1, h2⟩ := hold i _ (List.getElem?_eq_getElem hi)
    obtain ⟨δ, hδ, c, hc, hcδ, hg⟩ := exists_germ_eq hp hje h1 h2
    obtain rfl := Option.some_inj.1 (hj.symm.trans ha)
    refine ⟨_, List.getElem?_eq_getElem hi, δ * c, hcδ, fun t => t / c, zero_div c,
      fun s _ t _ hst => div_lt_div_of_pos_right hst hc, by fun_prop,
      fun t ht => ⟨div_nonneg ht.1 hc.le, ((div_le_iff₀ hc).2 ht.2).trans hδ.2⟩, fun t ht => ?_⟩
    rw [← hg _ ⟨div_nonneg ht.1 hc.le, (div_le_iff₀ hc).2 ht.2⟩, div_mul_cancel₀ _ hc.ne']

end BordismPresentation.StringNets
