/-
A second or third move traced over a disc keeps the writhe.
-/
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.ArcTracks
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.MatchedArcs
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.PairCount
import Canon.LinkPoly.FoamEvaluation.ColouredInvariant

/-!
# The writhe along a traced move

Between two arcs of a move the linking turn of the lifted extended arcs counts the crossings with
their signs and is the same before and after, so in a move of two or three arcs, none of which
crosses itself, the sum of the signs in the disc is kept.  Outside the crossings are the same.

## Main results

* `FloerLinks.OnePigment.MoveWrithe.sum_between_eq`: two arcs keep their signed crossings.
* `FloerLinks.OnePigment.MoveWrithe.sum_crossingSign_eq`: **the writhe is kept.**
-/

noncomputable section

open Set Complex GlFoam FoamCat
open scoped Manifold Real
open FloerLinks.MovePlacement (EdgeChain IsArcIndex exists_isArcIndex)
open FloerLinks.SameLink (point overParam underParam overParam_mem underParam_mem)

namespace FloerLinks.OnePigment.MoveWrithe

set_option maxSynthPendingDepth 3

variable {X Y : DrawnLink} {U : Set (ℝ × ℝ)} {m n : ℕ} {ε : ℝ}
  {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The linking turn of two lifted extended arcs read through the chart counts their crossings. -/
theorem linkTurn_chainLift {D : DrawnDiagram} {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {γ : Fin D.numEdges → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : IsSegmentLift D L h γ) (hcut : IsCut D ε) (hU : StrictConvex ℝ U)
    (hfit : FitsDisc D U m) {C C' : EdgeChain D} (hC : IsExtendedArc D U ε C)
    (hC' : IsExtendedArc D U ε C') (hne : C.edge 1 ≠ C'.edge 1) {V : ℝ × ℝ → ℂ × ℂ}
    (hV : IsLiftOn (fun p => spaceDiff h.symm (chainLift γ C p.1) (chainLift γ C' p.2)) V
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    [DecidablePred (IsBetween C C')] :
    linkTurn (fun p => spaceDiff h.symm (chainLift γ C p.1) (chainLift γ C' p.2)) V 0 1 0 1 =
      2 * π * I * ((∑ c, if IsBetween C C' c then D.crossingSign c else 0 : ℤ) : ℂ) := by
  rw [linkTurn_extendedArcs hC hC' hcut hU hfit hne (Z := fun u => chainLift γ C u 2)
    (Z' := fun v => chainLift γ C' v 2) (fun c k l hm => ?_) (fun p hp => ?_) hV]
  · push_cast
    congr 1
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> rfl
  · obtain ⟨⟨hk₀, hk₁⟩, ⟨hl₀, hl₁⟩, -⟩ := hm
    have hval : ∀ {K : EdgeChain D} {j : ℕ}, 0 < j → j + 1 < K.length → ∀ {τ : ℝ},
        τ ∈ Ioo (0 : ℝ) 1 → chainLift γ K (K.time j τ) = γ (K.edge j) τ := by
      intro K j h₀ h₁ τ hτ
      refine hg.chainLift_time K (by omega) ?_
      rw [EdgeChain.lo, if_neg h₀.ne', EdgeChain.hi, if_neg h₁.ne]
      exact Ioo_subset_Icc_self hτ
    refine ⟨fun e e' => ?_, fun e e' => ?_⟩ <;> dsimp only
    · rw [hval hk₀ hk₁ (overParam_mem c), hval hl₀ hl₁ (underParam_mem c), e, e']
      exact hg.over c
    · rw [hval hk₀ hk₁ (underParam_mem c), hval hl₀ hl₁ (overParam_mem c), e, e']
      exact hg.over c
  · rw [spaceDiff, hg.planeProj_chainLift C hp.1, hg.planeProj_chainLift C' hp.2,
      Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

/-- Where a track runs, a path that runs through it passes. -/
theorem RunsTrack.exists_eq {i : Fin n} {α β : ℝ → ℝ} {t : ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (h : RunsTrack Φ i α β t c) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ∃ u ∈ Icc (0 : ℝ) 1, trackPoint Φ i α β t s = c u := by
  obtain ⟨φ, hφ, -, h₀, h₁, he⟩ := h
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc zero_le_one hφ (by rwa [h₀, h₁])
  exact ⟨u, hu, he u hu⟩

open Classical in
/-- **Two arcs keep their signed crossings.** -/
theorem sum_between_eq (hfam : IsDiscFamily X Y U Φ)
    (hA : AgreeOutside X.diagram Y.diagram U m)
    {γ : Fin X.diagram.numEdges → ℝ → EuclideanSpace ℝ (Fin 3)}
    {γ' : Fin Y.diagram.numEdges → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : IsSegmentLift X.diagram X.link X.chart γ)
    (hg' : IsSegmentLift Y.diagram Y.link Y.chart γ') (hcut : IsCut X.diagram ε)
    (hcut' : IsCut Y.diagram ε) {C K : EdgeChain X.diagram} {C' K' : EdgeChain Y.diagram}
    (hC : IsExtendedArc X.diagram U ε C) (hK : IsExtendedArc X.diagram U ε K)
    (hC' : IsExtendedArc Y.diagram U ε C') (hK' : IsExtendedArc Y.diagram U ε K')
    (htC : IsArcTrack Φ γ γ' C C') (htK : IsArcTrack Φ γ γ' K K')
    (hne : C.edge 1 ≠ K.edge 1) (hne' : C'.edge 1 ≠ K'.edge 1) :
    (∑ c, if IsBetween C K c then X.diagram.crossingSign c else 0) =
      ∑ c, if IsBetween C' K' c then Y.diagram.crossingSign c else 0 := by
  obtain ⟨hU, hUc, hUi, -, -, hfit, hfit', -, -⟩ := id hA
  obtain ⟨i, α, β, hi, hc, hd, hal⟩ := htC
  obtain ⟨j, α', β', hj, hc', hd', hal'⟩ := htK
  have h00 := left_mem_Icc.2 (zero_le_one' ℝ)
  have h11 := right_mem_Icc.2 (zero_le_one' ℝ)
  have hover : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ (Φ t).carrier, ∀ R,
      R = chainLift γ C 0 ∨ R = chainLift γ C 1 ∨ R = chainLift γ K 0 ∨ R = chainLift γ K 1 →
        planeProj x = planeProj R → x = R := by
    rintro t ht x hx R (rfl | rfl | rfl | rfl) hp
    exacts [hal t ht x hx 0 (.inl rfl) hp, hal t ht x hx 1 (.inr rfl) hp,
      hal' t ht x hx 0 (.inl rfl) hp, hal' t ht x hx 1 (.inr rfl) hp]
  have hoff : ∀ s ∈ Icc (0 : ℝ) 1, trackPoint Φ j α' β' 0 s ≠ chainLift γ C 0 ∧
      trackPoint Φ j α' β' 0 s ≠ chainLift γ C 1 := fun s hs => by
    obtain ⟨u, hu, e⟩ := hc'.exists_eq hs
    rw [e]
    exact ⟨hg.chainLift_ne hK hC hcut hU hfit hne.symm hu h00,
      hg.chainLift_ne hK hC hcut hU hfit hne.symm hu h11⟩
  have hoff' : ∀ s ∈ Icc (0 : ℝ) 1, trackPoint Φ i α β 0 s ≠ chainLift γ K 0 ∧
      trackPoint Φ i α β 0 s ≠ chainLift γ K 1 := fun s hs => by
    obtain ⟨u, hu, e⟩ := hc.exists_eq hs
    rw [e]
    exact ⟨hg.chainLift_ne hC hK hcut hU hfit hne hu h00,
      hg.chainLift_ne hC hK hcut hU hfit hne hu h11⟩
  obtain ⟨V, W, hV, hW, e⟩ := exists_linkTurn_eq_of_tracks hfam.continuous hi hj hover hoff hoff'
    hc hc' hd hd' hU.convex hUc hUi hfam.chart_eq
  rw [linkTurn_chainLift hg hcut hU hfit hC hK hne hV,
    linkTurn_chainLift hg' hcut' hU hfit' hC' hK' hne' hW] at e
  exact_mod_cast mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero) e

open Classical in
/-- Summed over the ordered pairs of different arcs the signed crossings count each crossing in
the disc twice. -/
theorem sum_pairs_eq {D : DrawnDiagram} {a k : ℕ} (hU : StrictConvex ℝ U)
    (hfit : FitsDisc D U m) (hs : IsMoveShape D U m a k) (ha : 2 ≤ a) {L : Fin a → ℕ}
    {g : Fin a → ℕ → Fin D.numEdges} (hi : IsArcIndex D U L g) {C : Fin a → EdgeChain D}
    (hlen : ∀ i, (C i).length = L i + 2) (hedge : ∀ i, ∀ j < L i, (C i).edge (j + 1) = g i j) :
    (∑ x : Fin a × Fin a,
        if x.1 ≠ x.2 then (∑ c, if IsBetween (C x.1) (C x.2) c then D.crossingSign c else 0)
        else 0) =
      2 * ∑ c : Fin D.numCrossings, if m ≤ (c : ℕ) then D.crossingSign c else 0 := by
  have inner : ∀ {i : Fin a} {l : ℕ}, 0 < l → l + 1 < (C i).length →
      l - 1 < L i ∧ (C i).edge l = g i (l - 1) := fun {i l} h₀ h₁ => by
    have := hlen i
    refine ⟨by omega, ?_⟩
    have h := hedge i (l - 1) (by omega)
    rwa [Nat.sub_add_cancel h₀] at h
  calc _ = ∑ c, ∑ x : Fin a × Fin a,
        if x.1 ≠ x.2 ∧ IsBetween (C x.1) (C x.2) c then D.crossingSign c else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : x.1 = x.2 <;> simp [h]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const]
      split_ifs with hc
      · obtain ⟨ho, hu⟩ := hfit.2.2.2 c hc
        obtain ⟨p, kp, hkp, ep⟩ := hi.cover _ ho
        obtain ⟨q, kq, hkq, eq'⟩ := hi.cover _ hu
        have hpq : p ≠ q := fun e => hs.2.2.2.1 ha c hc <| by
          rw [← ep, ← eq', hi.sameArc_iff hkp hkq]; exact e
        have hset : (Finset.univ.filter fun x : Fin a × Fin a =>
            x.1 ≠ x.2 ∧ IsBetween (C x.1) (C x.2) c) = {(p, q), (q, p)} := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨-, l, r, ⟨l₀, l₁⟩, ⟨r₀, r₁⟩, ⟨e, e'⟩ | ⟨e, e'⟩⟩
            · obtain ⟨hl, el⟩ := inner l₀ l₁
              obtain ⟨hr, er⟩ := inner r₀ r₁
              exact .inl ⟨(hi.inj _ _ _ hl _ hkp (el.symm.trans (e.trans ep.symm))).1,
                (hi.inj _ _ _ hr _ hkq (er.symm.trans (e'.trans eq'.symm))).1⟩
            · obtain ⟨hl, el⟩ := inner l₀ l₁
              obtain ⟨hr, er⟩ := inner r₀ r₁
              exact .inr ⟨(hi.inj _ _ _ hl _ hkq (el.symm.trans (e.trans eq'.symm))).1,
                (hi.inj _ _ _ hr _ hkp (er.symm.trans (e'.trans ep.symm))).1⟩
          · have hin : ∀ {i : Fin a} {j : ℕ}, j < L i →
                0 < j + 1 ∧ j + 1 + 1 < (C i).length := fun {i j} hj => by
              rw [hlen]; omega
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hpq, kp + 1, kq + 1, hin hkp, hin hkq,
                .inl ⟨by rw [hedge _ _ hkp, ep], by rw [hedge _ _ hkq, eq']⟩⟩
            · exact ⟨hpq.symm, kq + 1, kp + 1, hin hkq, hin hkp,
                .inr ⟨by rw [hedge _ _ hkq, eq'], by rw [hedge _ _ hkp, ep]⟩⟩
        rw [hset, Finset.card_pair fun e => hpq (Prod.ext_iff.1 e).1]
        simp
      · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)]
        · simp
        rintro x - ⟨-, l, r, ⟨l₀, l₁⟩, ⟨r₀, r₁⟩, h⟩
        obtain ⟨hl, el⟩ := inner l₀ l₁
        have hin : InDisc D U ((C x.1).edge l) := el ▸ hi.inDisc _ _ hl
        rcases h with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hin
        exacts [hc ((le_crossing_iff hU hfit c).1 (.inl hin)),
          hc ((le_crossing_iff hU hfit c).1 (.inr hin))]

open Classical in
/-- Outside the disc the signs are the same. -/
theorem sum_outer_eq (hA : AgreeOutside X.diagram Y.diagram U m) :
    (∑ c : Fin X.diagram.numCrossings, if m ≤ (c : ℕ) then 0 else X.diagram.crossingSign c) =
      ∑ c : Fin Y.diagram.numCrossings, if m ≤ (c : ℕ) then 0 else Y.diagram.crossingSign c := by
  obtain ⟨-, -, -, -, -, hfit, hfit', -, hsame⟩ := hA
  simp only [← ite_not (m ≤ _) (_ : ℤ) (0 : ℤ), not_le, ← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun c hc => ⟨c, (Finset.mem_filter.1 hc).2.trans_le hfit'.1⟩)
    (fun c hc => ⟨c, (Finset.mem_filter.1 hc).2.trans_le hfit.1⟩)
    (fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2⟩)
    (fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2⟩)
    (fun c _ => rfl) (fun c _ => rfl) fun c hc => ?_
  obtain ⟨a, b, x, y⟩ := hsame c ⟨c, (Finset.mem_filter.1 hc).2.trans_le hfit'.1⟩ rfl
    (Finset.mem_filter.1 hc).2
  simp only [DrawnDiagram.crossingSign, DrawnDiagram.IsPositive, a, b, x, y]
  rfl

open Classical in
/-- **A second or third move traced over the disc keeps the writhe.** -/
theorem sum_crossingSign_eq (hA : AgreeOutside X.diagram Y.diagram U m) {a k k' : ℕ} (ha : 2 ≤ a)
    (hs : IsMoveShape X.diagram U m a k) (hs' : IsMoveShape Y.diagram U m a k')
    (hfam : IsDiscFamily X Y U Φ) :
    (∑ c, if X.diagram.IsPositive c then 1 else -1 : ℤ) =
      ∑ c, if Y.diagram.IsPositive c then 1 else -1 := by
  obtain ⟨hU, -, -, -, -, hfit, hfit', -, -⟩ := id hA
  obtain ⟨ε, hcut, hcut'⟩ := exists_isCut X.diagram Y.diagram
  obtain ⟨γ, hg⟩ := exists_isSegmentLift X.draws
  obtain ⟨γ', hg'⟩ := exists_isSegmentLift Y.draws
  obtain ⟨L, g, hi⟩ := exists_isArcIndex hs
  obtain ⟨L', g', hi'⟩ := exists_isArcIndex hs'
  choose C hC hlen hedge using fun i => exists_extendedArc hi hcut i
  choose C' hC' hlen' hedge' using fun i => exists_extendedArc hi' hcut' i
  have first : ∀ i, (C i).edge 1 = g i 0 := fun i => hedge i 0 (hi.length_pos i)
  have first' : ∀ i, (C' i).edge 1 = g' i 0 := fun i => hedge' i 0 (hi'.length_pos i)
  obtain ⟨π₀, hπ⟩ := exists_matchedArcs hA hi hi' hC hC' first first'
  have htrack : ∀ i, IsArcTrack Φ γ γ' (C i) (C' (π₀ i)) := fun i =>
    (hfam.exists_isArcTrack hA hg hg' hcut hcut' (hC i) (hC' (π₀ i)) (hπ i).1 (hπ i).2).1
  have hinner :
      (∑ c : Fin X.diagram.numCrossings, if m ≤ (c : ℕ) then X.diagram.crossingSign c else 0) =
      ∑ c : Fin Y.diagram.numCrossings, if m ≤ (c : ℕ) then Y.diagram.crossingSign c else 0 := by
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    rw [← sum_pairs_eq hU hfit hs ha hi hlen hedge,
      ← sum_pairs_eq hU hfit' hs' ha hi' hlen' hedge']
    refine Fintype.sum_equiv (π₀.prodCongr π₀) _ _ fun x => ?_
    show _ = if π₀ x.1 ≠ π₀ x.2 then _ else _
    simp only [π₀.injective.ne_iff]
    split_ifs with hx
    · refine sum_between_eq hfam hA hg hg' hcut hcut' (hC _) (hC _) (hC' _) (hC' _) (htrack _)
        (htrack _) ?_ ?_
      · rw [first, first]
        exact fun e => hx (hi.inj _ _ 0 (hi.length_pos _) 0 (hi.length_pos _) e).1
      · rw [first', first']
        exact fun e => hx (π₀.injective (hi'.inj _ _ 0 (hi'.length_pos _) 0 (hi'.length_pos _) e).1)
    · rfl
  have split : ∀ D : DrawnDiagram, (∑ c, if D.IsPositive c then 1 else -1 : ℤ) =
      (∑ c : Fin D.numCrossings, if m ≤ (c : ℕ) then D.crossingSign c else 0) +
        ∑ c : Fin D.numCrossings, if m ≤ (c : ℕ) then 0 else D.crossingSign c := fun D => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : m ≤ (c : ℕ) <;> simp [hc, DrawnDiagram.crossingSign]
  rw [split, split, hinner, sum_outer_eq hA]

end FloerLinks.OnePigment.MoveWrithe

end
