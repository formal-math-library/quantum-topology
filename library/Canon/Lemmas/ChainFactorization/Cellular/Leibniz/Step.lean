/-
Splitting passes through gluing.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Classified
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.States

/-!
# Splitting passes through gluing

In a composite with a reduced second cell splitting after gluing a boundary and gluing it after
splitting have the same sums, if the nodes that take units along give nothing.  So do series of
gluings.

* `ChainFactorization.CellList.IsGlueState.signedSum_selfGlue_splitList`: one boundary.
* `ChainFactorization.CellList.glueValue_splitList`: a series of boundaries.
-/

universe u v w

namespace ChainFactorization.CellList

open CellItem

variable {L : Type u} {K : Type v} [CommRing K] {M : Type w} [AddCommGroup M] [Module K M]
  {α β γ : OpenClosedBoundary L} {d : ℤ} {F : List (PairItem α β γ) → M}
  {l : CellList α β} {r : CellList β γ}

/-- A scalar passes through a signed sum. -/
theorem smul_signedSum {Y : Type*} (a : K) (g : Y → M) (ts : List (ℤ × Y)) :
    a • signedSum K g ts = signedSum K (fun y => a • g y) ts :=
  map_signedSum (LinearMap.lsmul K M a) g ts

/-- Finitely many lists move up by two under one permutation of all slots. -/
theorem exists_perm_forall_map_mapSlots (Ls : List (List (PairItem α β γ))) :
    ∃ τ : Equiv.Perm ℕ, ∀ g ∈ Ls, g.map (mapSlots τ) = g.map (mapSlots (· + 2)) := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ g ∈ Ls, ∀ a ∈ itemSlots g ++ g.flatMap CellItem.ends, a < N := by
    refine ⟨(Ls.flatMap fun g => itemSlots g ++ g.flatMap CellItem.ends).sum + 1,
      fun g hg a ha => ?_⟩
    have := List.le_sum_of_mem (List.mem_flatMap.2 ⟨g, hg, ha⟩ :
      a ∈ Ls.flatMap fun g => itemSlots g ++ g.flatMap CellItem.ends)
    omega
  obtain ⟨τ, hτ⟩ := exists_perm_eqOn (Set.finite_Iio N) (f := (· + 2))
    fun a _ b _ e => by simpa using e
  refine ⟨τ, fun g hg => List.map_congr_left fun x hx =>
    mapSlots_eq_of_eq x (fun z hz => hτ _ (hN g hg _ ?_))
      fun a ha => hτ _ (hN g hg _ ?_)⟩
  · exact List.mem_append_left _ (mem_itemSlots.2 ⟨x, hx, List.mem_map_of_mem hz⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, ha⟩)

/-- Splitting a list moved up by two, in normalised values. -/
theorem IsGlueState.signedSum_splitList_shift {cs : List (Fin β.numClosed)}
    (hF : IsLocalInvariant (K := K) d F) {v : List (PairItem α β γ)}
    (hv : IsGlueState l r cs v) :
    signedSum K F (splitList d (v.map (mapSlots (· + 2)))) =
      sign K (itemsDegree d v) •
        (paritySign K (markerParity (itemLetters d (v.map (mapSlots (· + 2))))) •
          itemSum (splitValue K d F) [] (v.map (mapSlots (· + 2)))) := by
  have hs : itemSlots (v.map (mapSlots (· + 2))) = (itemSlots v).map (· + 2) := by
    simp [itemSlots, List.flatMap_map, List.map_flatMap, word_mapSlots, Function.comp_def]
  rw [signedSum_splitList_eq hF _
      (hs ▸ hv.wellFormed.nodup_slots.map (fun a b e => by simpa using e))
      (fun a ha => by
        rw [hs] at ha
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
        omega),
    paritySign_add, mul_smul, sign_eq_paritySign]
  congr 2
  simp [itemsDegree, List.map_map, CellItem.degree_mapSlots, Function.comp_def]

variable {c : Fin β.numClosed} {cs : List (Fin β.numClosed)} {G : List (PairItem α β γ)}

open Classical in
/-- **Splitting passes through one gluing.** -/
theorem IsGlueState.signedSum_selfGlue_splitList (hl : l.IsNodal) (hr : r.IsNodal)
    (hred : r.IsReduced) (hF : IsGlueInvariant (K := K) d F) (h : IsGlueState l r (c :: cs) G)
    (hn : KeepsNarrow l r (c :: cs) G) (hcomp : KeepsComponents l r G) (hcs : (c :: cs).Nodup)
    (hU : ∀ first rest s R C, (G.map (mapSlots (· + 2))).Perm
        (withCircle (.inr c) first rest (.inr c) s R) →
      IsSplitGlue (.inr c) first rest (.inr c) s R C →
      (∀ x ∈ stableSlots R, x ≠ s → (∃ lb, CellItem.disc [(oppositeEnd R x, lb)] ∈ R) →
        fillSum (hasRoom R) C rest (pairTerm K d F s first R x) = 0) ∧
      ((∃ lb, CellItem.disc [(s, lb)] ∈ R) → cutSum (fun P B Q => if WrapCond P B Q then
        fillSum (hasRoom R) C B (fun bl =>
          normalValue K d F (insertCircle s (0, lastBrane P) bl
            (R ++ [.disc (Q ++ P ++ [(1, lastBrane (P ++ B))]), .edge 0 1]))) else 0)
        (first :: rest) = 0)) :
    signedSum K (fun v => signedSum K F (splitList d (v.map (mapSlots (· + 2)))))
        (selfGlue d c G) =
      signedSum K (fun z => signedSum K F (selfGlue d c z))
        (splitList d (G.map (mapSlots (· + 2)))) := by
  obtain ⟨pre, post, first, rest, s, hg, hlook, hready, R, C, hR, hsg, hedge, hmark⟩ :=
    h.exists_isSplitGlue hl hr hred hcomp hcs
  have he := h.glueClosed_eq_selfGlue hr d hcs hn
  obtain ⟨τ, hτ⟩ := exists_perm_forall_map_mapSlots (G :: (selfGlue d c G).map Prod.snd)
  set Ψ : List (PairItem α β γ) → M := fun u =>
    paritySign K (markerParity (itemLetters d u)) • itemSum (splitValue K d F) [] u with hΨ
  rw [signedSum_congr (g := fun v => sign K (itemsDegree d G) • Ψ (v.map (mapSlots τ)))
    fun t ht => ?_]
  swap
  · obtain ⟨hst, hdeg⟩ := IsGlueState.of_mem_glueClosed hr (t := (0, G)) h hcs (d := d) (he ▸ ht)
    rw [hst.signedSum_splitList_shift hF.toIsLocalInvariant, hdeg,
      hτ t.2 (List.mem_cons_of_mem _ (List.mem_map_of_mem ht))]
  rw [← smul_signedSum (sign K (itemsDegree d G)),
    show signedSum K (fun v => Ψ (v.map (mapSlots τ)))
    (selfGlue d c G) = signedSum K Ψ (selfGlue d c (G.map (mapSlots τ))) by
      rw [selfGlue_map, signedSum_map_snd]; rfl,
    hτ G List.mem_cons_self]
  obtain ⟨h2, hwf, hC, hroom⟩ := circle_facts hg hlook hready hR hsg
  have hperm := perm_withCircle hg hlook hready hR
  rw [signedSum_selfGlue_eq hg hlook hready hC, ← hR,
    signedSum_splitList_selfGlue hF hg hlook hready hR hsg,
    fillSum_room_congr (fun x hx => (hroom x hx).2),
    fillSum_congr (H := fun bl => itemSum (splitValue K d F) [] (insertCircle s first bl R))
      fun bl _ => by rw [normalValue, hΨ, smul_smul, paritySign_mul_self, one_smul]]
  obtain ⟨hu, hw⟩ := hU first rest s R C hperm hsg
  rw [hsg.fillSum_itemSum_splitValue hF.toIsLocalInvariant hF.renameAll (fun x hx hxs hx' hC => ?_)
      (fun hs => hw (hmark.resolve_left hs)), smul_smul, sign_eq_paritySign, ← paritySign_add,
    ← add_assoc]
  · congr 3
    simp [itemsDegree, List.map_map, CellItem.degree_mapSlots, Function.comp_def]
  · refine hu x hx hxs ?_
    obtain ⟨a, b, hab, hor⟩ := hsg.exists_edge
      (mem_itemSlots_of_mem_stableSlots hx) fun e => hx' (e.symm ▸ hx)
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ((hedge _ _ (.inl hab) hC hx).resolve_left hx').1
    · exact ((hedge _ _ (.inr hab) hC hx).resolve_left hx').1

open Classical in
/-- **Splitting passes through a series of gluings.** -/
theorem glueValue_splitList (hl : l.IsNodal) (hr : r.IsNodal)
    (hred : r.IsReduced) (hF : IsGlueInvariant (K := K) d F)
    (hU : ∀ c cs G first rest s R C, IsGlueState l r (c :: cs) G → (c :: cs).Nodup →
      (G.map (mapSlots (· + 2))).Perm (withCircle (.inr c) first rest (.inr c) s R) →
      IsSplitGlue (.inr c) first rest (.inr c) s R C →
      (∀ x ∈ stableSlots R, x ≠ s → (∃ lb, CellItem.disc [(oppositeEnd R x, lb)] ∈ R) →
        fillSum (hasRoom R) C rest (pairTerm K d (glueValue K d F cs) s first R x) = 0) ∧
      ((∃ lb, CellItem.disc [(s, lb)] ∈ R) → cutSum (fun P B Q => if WrapCond P B Q then
        fillSum (hasRoom R) C B (fun bl =>
          normalValue K d (glueValue K d F cs) (insertCircle s (0, lastBrane P) bl
            (R ++ [.disc (Q ++ P ++ [(1, lastBrane (P ++ B))]), .edge 0 1]))) else 0)
        (first :: rest) = 0)) :
    ∀ (cs : List (Fin β.numClosed)) (G : List (PairItem α β γ)), cs.Nodup →
      IsGlueState l r cs G → KeepsNarrow l r cs G → KeepsComponents l r G →
      glueValue K d (fun g => signedSum K F (splitList d (g.map (mapSlots (· + 2))))) cs G =
        signedSum K (glueValue K d F cs) (splitList d (G.map (mapSlots (· + 2))))
  | [], _, _, _, _, _ => rfl
  | c :: cs, G, hcs, h, hn, hcomp => by
    have he := h.glueClosed_eq_selfGlue hr d hcs hn
    rw [glueValue_cons, signedSum_congr (g := fun v =>
      signedSum K (glueValue K d F cs) (splitList d (v.map (mapSlots (· + 2))))) fun t ht => ?_,
      h.signedSum_selfGlue_splitList hl hr hred (hF.glueValue cs) hn hcomp hcs
        (hU c cs G · · · · · h hcs)]
    · rfl
    · exact glueValue_splitList hl hr hred hF hU cs t.2 (List.nodup_cons.1 hcs).2
        (IsGlueState.of_mem_glueClosed hr (t := (0, G)) h hcs (d := d) (he ▸ ht)).1
        (hn.of_mem_glueClosed hr h hcs (d := d) (he ▸ ht))
        (hcomp.of_mem_glueClosed hl hr h hcs (d := d) (he ▸ ht))

end ChainFactorization.CellList
