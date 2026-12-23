/-
Slot caps: their words, uniqueness, and existence for commutators of pure braids.
-/
import Canon.Bridge.Proofs.Braid.Group
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.WordClass
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.DeepBands
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Forms
import Canon.Other.Proofs.Lemmas.Braid.Word.Invariance

/-!
# Slot caps

The word of a slot cap depends only on the braid, so a slot cap is one class.  A commutator of
pure braids links no two strands, so it has a slot cap.  A pure braid with linked strands has
none, as top arcs of a Lagrangian class do not link.

## Main results

* `FiniteTypeFoundations.signSum_eq_zero_of_mem`: commutators of pure braids have weight zero.
* `FiniteTypeFoundations.IsSlotCap.unique`, `FiniteTypeFoundations.exists_isSlotCap`.
-/

open TangleB Braid
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings (permuteBy_positions_of_mem)

noncomputable section

namespace FiniteTypeFoundations

variable {m n : ℕ} {α : Type*}

/-- A braid word read in the other presentation is the same word. -/
theorem groupEquiv_mk (v : List (Fin (n - 1) × Bool)) :
    Bridge.Braid.groupEquiv n (BraidGroup.mk n (FreeGroup.mk v)) =
      Canon.BraidGroup.ofWord v := by
  induction v with
  | nil => rw [← FreeGroup.one_eq_mk, map_one, map_one]; rfl
  | cons c v ih =>
    rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, map_mul, ih,
      List.singleton_append, Canon.BraidGroup.ofWord_cons]
    refine congrArg (· * _) ?_
    obtain ⟨i, p⟩ := c
    have e : BraidGroup.mk n (FreeGroup.of i) = BraidGroup.σ i := rfl
    cases p
    · rw [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv, map_inv, e,
        Bridge.Braid.groupEquiv_σ]
      rfl
    · rw [show FreeGroup.mk [(i, true)] = FreeGroup.of i from rfl, e, Bridge.Braid.groupEquiv_σ]
      rfl

/-- Every braid is that of a word. -/
theorem exists_mk_eq (b : BraidGroup n) :
    ∃ v : List (Fin (n - 1) × Bool), BraidGroup.mk n (FreeGroup.mk v) = b := by
  obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective n b
  exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩

/-- The weight of a word of crossings depends only on its braid. -/
theorem signSum_positions_congr {G : α → α → ℤ} (hG : ∀ a b, G a b = G b a)
    {v v' : List (Fin (n - 1) × Bool)}
    (e : BraidGroup.mk n (FreeGroup.mk v) = BraidGroup.mk n (FreeGroup.mk v'))
    {L : List α} (hL : L.length = n) :
    signSum G (positions v) L = signSum G (positions v') L := by
  have e' : Canon.BraidGroup.ofWord v = Canon.BraidGroup.ofWord v' := by
    rw [← groupEquiv_mk, e, groupEquiv_mk]
  obtain ⟨f, rfl⟩ : ∃ f : Fin n → α, L = List.ofFn f :=
    ⟨fun i => L[(i : ℕ)]'(hL.symm ▸ i.2), List.ext_getElem (by simp [hL]) (by simp)⟩
  rw [signSum_positions hG, signSum_positions hG, e',
    Canon.BraidWord.crossingLabelSum_eq_of_ofWord_eq hG e']

/-- **Commutators of pure braids have weight zero.** -/
theorem signSum_eq_zero_of_mem {G : α → α → ℤ} (hG : ∀ a b, G a b = G b a)
    {v : List (Fin (n - 1) × Bool)} (hv : BraidGroup.mk n (FreeGroup.mk v) ∈ PureBraidGroup n)
    (hc : (⟨_, hv⟩ : ↥(PureBraidGroup n)) ∈ pureLCS n 1) {L : List α} (hL : L.length = n) :
    signSum G (positions v) L = 0 := by
  choose w hw using exists_mk_eq (n := n)
  let χ : ↥(PureBraidGroup n) →* Multiplicative ℤ :=
    MonoidHom.mk' (fun p => Multiplicative.ofAdd (signSum G (positions (w p.1)) L)) fun p q => by
      rw [← ofAdd_add]
      refine congrArg Multiplicative.ofAdd ?_
      have e : BraidGroup.mk n (FreeGroup.mk (w (p * q : ↥(PureBraidGroup n)).1)) =
          BraidGroup.mk n (FreeGroup.mk (w p.1 ++ w q.1)) := by
        rw [hw, ← FreeGroup.mul_mk, map_mul, hw, hw]
        rfl
      have hp : positions (w p.1 ++ w q.1) = positions (w q.1) ++ positions (w p.1) := by
        simp [positions]
      rw [signSum_positions_congr hG e hL, hp, signSum_append,
        permuteBy_positions_of_mem (by rw [hw]; exact q.2) hL, add_comm]
  have h1 : χ ⟨_, hv⟩ = 1 := by
    rw [pureLCS, Subgroup.top_lowerCentralSeries_one] at hc
    exact Abelianization.commutator_subset_ker χ hc
  rw [signSum_positions_congr hG (hw _).symm hL]
  exact Multiplicative.ofAdd.injective h1

/-- A word on the first strands. -/
theorem positions_shiftLetter (h : 0 + m ≤ n) (v : List (Fin (m - 1) × Bool)) :
    positions (v.map (shiftLetter 0 h)) = positions v := by
  simp [positions, ← List.map_reverse, shiftLetter]

/-- Crossings and the crossings undone restore every list. -/
theorem permuteBy_undoCrossings (w : List (ℕ × Bool)) (L : List α) :
    permuteBy (undoCrossings w) (permuteBy w L) = L := by
  have h := LinkedRings.permuteBy_undo (undoCrossings w) L
  have e : ((undoCrossings w).reverse.map fun c : ℕ × Bool => (c.1, !c.2)) = w := by
    simp [undoCrossings, List.map_reverse, Function.comp_def]
  rwa [e] at h

/-- The crossings undone have the opposite weight. -/
theorem signSum_undoCrossings {G : α → α → ℤ} (hG : ∀ a b, G a b = G b a) :
    ∀ (w : List (ℕ × Bool)) (L : List α),
      signSum G (undoCrossings w) (permuteBy w L) = -signSum G w L
  | [], L => rfl
  | c :: w, L => by
    have ih := signSum_undoCrossings hG w (swapAt c.1 L)
    have hundo : undoCrossings (c :: w) = undoCrossings w ++ [(c.1, !c.2)] := by
      simp [undoCrossings]
    rw [hundo, signSum_append, show permuteBy (c :: w) L = permuteBy w (swapAt c.1 L) from rfl,
      ih, permuteBy_undoCrossings]
    simp only [signSum, add_zero]
    rcases le_or_gt L.length (c.1 + 1) with h | h
    · rw [signAt_of_le _ _ _ (by rwa [length_swapAt]), signAt_of_le _ _ _ h]
      ring
    · obtain ⟨l, a, b, r, rfl, hl⟩ : ∃ l a b r, L = l ++ a :: b :: r ∧ l.length = c.1 :=
        ⟨L.take c.1, L[c.1], L[c.1 + 1], L.drop (c.1 + 2),
          by rw [List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop],
          by simp; omega⟩
      rw [← hl, swapAt_append, signAt_append, signAt_append, hG b a]
      cases c.2 <;> simp

/-- The gathering crossings lie on the ends of `m` arcs. -/
theorem lt_of_mem_gatherLegs {c : ℕ × Bool} (h : c ∈ gatherLegs m) : c.1 + 1 < 2 * m := by
  simp only [gatherLegs, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨a, ha, i, hi, rfl⟩ := h
  show 2 * a - 1 - i + 1 < 2 * m
  omega

/-- The crossings of a slot cap. -/
def capWord (v : List (Fin (m - 1) × Bool)) : List (ℕ × Bool) :=
  gatherLegs m ++ positions v ++ undoCrossings (gatherLegs m)

/-- A pure braid on the first `m` strands keeps every longer list. -/
theorem permuteBy_positions_block {v : List (Fin (m - 1) × Bool)}
    (hv : BraidGroup.mk m (FreeGroup.mk v) ∈ PureBraidGroup m) {L : List α}
    (hL : m ≤ L.length) : permuteBy (positions v) L = L := by
  rw [← positions_shiftLetter (n := L.length) (by omega) v]
  refine permuteBy_positions_of_mem ?_ rfl
  rw [mk_map_shiftLetter]
  exact shiftHom_mem_pureBraidGroup 0 _ hv

/-- The crossings of a slot cap keep every list on the ends of `m` arcs. -/
theorem permuteBy_capWord {v : List (Fin (m - 1) × Bool)}
    (hv : BraidGroup.mk m (FreeGroup.mk v) ∈ PureBraidGroup m) {L : List α}
    (hL : L.length = 2 * m) : permuteBy (capWord v) L = L := by
  rw [capWord, permuteBy_append, permuteBy_append,
    permuteBy_positions_block hv (by rw [length_permuteBy]; omega), permuteBy_undoCrossings]

/-- The crossings of a slot cap lie on the ends of its arcs. -/
theorem lt_of_mem_capWord {v : List (Fin (m - 1) × Bool)} {c : ℕ × Bool} (h : c ∈ capWord v) :
    c.1 + 1 < 2 * m := by
  simp only [capWord, List.mem_append] at h
  rcases h with (h | h) | h
  · exact lt_of_mem_gatherLegs h
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 h
    have := a.1.isLt
    show (a.1 : ℕ) + 1 < 2 * m
    omega
  · simp only [undoCrossings, List.mem_map, List.mem_reverse] at h
    obtain ⟨d, hd, rfl⟩ := h
    exact lt_of_mem_gatherLegs (c := d) hd

/-- The signs of `n` pairs are `2 n`. -/
theorem length_pairSigns (n : ℕ) : (pairSigns n).length = 2 * n := by
  simp [pairSigns, mul_comm]

/-- The slabs of `n` cups. -/
def cupSlabs (n : ℕ) : List (Slab RibbonCat.sig) :=
  (List.range n).map fun i => ⟨pairSigns i, .cup true, []⟩

/-- The cups go from nothing to pairs. -/
theorem isPath_cupSlabs : ∀ n, IsPath [] (cupSlabs n) (pairSigns n)
  | 0 => rfl
  | n + 1 => by
    rw [cupSlabs, List.range_succ, List.map_append]
    refine (isPath_cupSlabs n).append ⟨by simp [Slab.src, Autonomous.WordCat.Gen.dom], ?_⟩
    show _ = pairSigns (n + 1)
    simp [Slab.tgt, Autonomous.WordCat.Gen.cod, pairSigns, List.replicate_succ',
      List.flatten_append]

/-- The word of a plat without bottom arcs. -/
theorem platSlabs_zero (ts : Fin 0 → ℤ) (w : List (ℕ × Bool)) :
    platSlabs m 0 ts w = cupSlabs m ++ crossingSlabs w (pairSigns m) := by
  simp [platSlabs, cupSlabs]

/-- The word of a slot cap is a path. -/
theorem isPath_capWord {v : List (Fin (m - 1) × Bool)}
    (hv : BraidGroup.mk m (FreeGroup.mk v) ∈ PureBraidGroup m) :
    IsPath [] (cupSlabs m ++ crossingSlabs (capWord v) (pairSigns m)) (pairSigns m) := by
  refine (isPath_cupSlabs m).append ?_
  have h := isPath_crossingSlabs (capWord v) (M := pairSigns m) fun c hc => by
    rw [length_pairSigns]; exact lt_of_mem_capWord hc
  rwa [permuteBy_capWord hv (length_pairSigns m)] at h

/-- **The morphism of the word of a slot cap depends only on the braid.** -/
theorem ofWord_capWord_congr {v v' : List (Fin (m - 1) × Bool)}
    (hv : BraidGroup.mk m (FreeGroup.mk v) ∈ PureBraidGroup m)
    (e : BraidGroup.mk m (FreeGroup.mk v) = BraidGroup.mk m (FreeGroup.mk v'))
    (h : IsPath [] (cupSlabs m ++ crossingSlabs (capWord v) (pairSigns m)) (pairSigns m))
    (h' : IsPath [] (cupSlabs m ++ crossingSlabs (capWord v') (pairSigns m)) (pairSigns m)) :
    RibbonCat.ofWord _ h = RibbonCat.ofWord _ h' := by
  have hv' : BraidGroup.mk m (FreeGroup.mk v') ∈ PureBraidGroup m := e ▸ hv
  set N := permuteBy (gatherLegs m) (pairSigns m)
  have hN : N.length = 2 * m := (length_permuteBy _ _).trans (length_pairSigns m)
  have split : ∀ {u : List (Fin (m - 1) × Bool)},
      BraidGroup.mk m (FreeGroup.mk u) ∈ PureBraidGroup m →
      cupSlabs m ++ crossingSlabs (capWord u) (pairSigns m) =
        cupSlabs m ++ crossingSlabs (gatherLegs m) (pairSigns m) ++ crossingSlabs (positions u) N ++
          crossingSlabs (undoCrossings (gatherLegs m)) N := fun {u} hu => by
    rw [capWord, crossingSlabs_append, crossingSlabs_append, permuteBy_append,
      permuteBy_positions_block hu (by show m ≤ N.length; omega)]
    simp only [List.append_assoc, N]
  have hp : ∀ {u : List (Fin (m - 1) × Bool)},
      BraidGroup.mk m (FreeGroup.mk u) ∈ PureBraidGroup m →
      IsPath N (crossingSlabs (positions u) N) N := fun {u} hu => by
    have h := isPath_crossingSlabs (positions u) (M := N) fun c hc => by
      have := lt_of_mem_capWord (v := u) (c := c) (by simp [capWord, hc])
      omega
    rwa [permuteBy_positions_block hu (by omega)] at h
  have hg : IsPath [] (cupSlabs m ++ crossingSlabs (gatherLegs m) (pairSigns m)) N :=
    (isPath_cupSlabs m).append (isPath_crossingSlabs _ fun c hc => by
      rw [length_pairSigns]; exact lt_of_mem_gatherLegs hc)
  have hu : IsPath N (crossingSlabs (undoCrossings (gatherLegs m)) N) (pairSigns m) := by
    have h := isPath_crossingSlabs (undoCrossings (gatherLegs m)) (M := N) fun c hc => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      have := lt_of_mem_gatherLegs (List.mem_reverse.1 hd)
      show d.1 + 1 < N.length
      omega
    rwa [permuteBy_undoCrossings] at h
  refine (RibbonCat.ofWord_congr (split hv) h ((hg.append (hp hv)).append hu)).trans
    (Eq.trans ?_ (RibbonCat.ofWord_congr (split hv') h' ((hg.append (hp hv')).append hu)).symm)
  rw [RibbonCat.ofWord_append (hg.append (hp hv)) hu, RibbonCat.ofWord_append hg (hp hv),
    RibbonCat.ofWord_append (hg.append (hp hv')) hu, RibbonCat.ofWord_append hg (hp hv')]
  have hcast : ∀ {k : ℕ} (_ : k = 2 * m) (u u' : List (Fin (k - 1) × Bool)),
      BraidGroup.mk k (FreeGroup.mk u) = BraidGroup.mk k (FreeGroup.mk u') →
      ∀ (q : IsPath N (crossingSlabs (positions u) N) N)
        (q' : IsPath N (crossingSlabs (positions u') N) N),
        RibbonCat.ofWord _ q = RibbonCat.ofWord _ q' := fun hk u u' he q q' =>
    ofWord_crossingSlabs_congr (by rw [← groupEquiv_mk, he, groupEquiv_mk])
      (hN.trans hk.symm) q q'
  have hle : 0 + m ≤ 2 * m := by omega
  have key := hcast rfl (v.map (shiftLetter 0 hle)) (v'.map (shiftLetter 0 hle))
    (by rw [mk_map_shiftLetter, mk_map_shiftLetter, e])
  simp only [positions_shiftLetter] at key
  rw [key (hp hv) (hp hv')]

/-- **A pure braid has one slot cap.** -/
theorem IsSlotCap.unique {c : ↥(PureBraidGroup m)} {X Y : LagrangianClass m 0}
    (hX : IsSlotCap ↑c X) (hY : IsSlotCap ↑c Y) : X = Y := by
  obtain ⟨v, hv, hX⟩ := hX
  obtain ⟨v', hv', hY⟩ := hY
  rw [IsPlatClass, ← capWord, platSlabs_zero] at hX hY
  exact Subtype.ext (hX.eq_of_ofWord_eq hY fun h h' =>
    ofWord_capWord_congr (hv ▸ c.2) (hv.trans hv'.symm) h h')

/-- The reading of cups. -/
theorem foldl_readSlab_cups {κ : Type*} [DecidableEq κ] (ls : List κ) :
    (cupSlabs ls.length).foldl readSlab (some (([] : List κ), ls, [])) =
      some (ls.flatMap fun a => [a, a], [], []) := by
  have key : ∀ (l r : List κ), (cupSlabs l.length).foldl readSlab
      (some (([] : List κ), l ++ r, [])) = some (l.flatMap fun a => [a, a], r, []) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro r; rfl
    | append_singleton l a ih =>
      intro r
      rw [List.length_append, List.length_singleton, cupSlabs, List.range_succ, List.map_append,
        List.foldl_append, List.append_assoc, ← cupSlabs, ih]
      simp [readSlab, length_pairSigns, List.flatMap_append, mul_comm 2, List.take_of_length_le,
        List.drop_eq_nil_of_le]
  simpa using key ls []

/-- The reading of crossings. -/
theorem foldl_readSlab_crossingSlabs {κ : Type*} [DecidableEq κ] :
    ∀ (w : List (ℕ × Bool)) (L : List (κ × Bool)), (∀ c ∈ w, c.1 + 1 < L.length) →
    ∀ (new : List κ) (acc₀ : List (ℤ × κ × κ)), ∃ acc,
      (crossingSlabs w (L.map Prod.snd)).foldl readSlab (some (L.map Prod.fst, new, acc₀)) =
        some ((permuteBy w L).map Prod.fst, new, acc) ∧
      ∀ u v, labelWeight u v acc =
        labelWeight u v acc₀ + signSum (DeltaTangle.dirWeight (labelPair u v)) w L
  | [], L, _, new, acc₀ => ⟨acc₀, rfl, fun u v => by simp [signSum]⟩
  | c :: w, L, h, new, acc₀ => by
    have hc := h c List.mem_cons_self
    obtain ⟨l, a, b, r, rfl, hl⟩ : ∃ l a b r, L = l ++ a :: b :: r ∧ l.length = c.1 :=
      ⟨L.take c.1, L[c.1], L[c.1 + 1], L.drop (c.1 + 2),
        by rw [List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop],
        by simp; omega⟩
    obtain ⟨acc, he, hw⟩ := foldl_readSlab_crossingSlabs w (l ++ b :: a :: r)
      (fun c' hc' => by simpa using h c' (List.mem_cons_of_mem _ hc')) new
      (((if c.2 then 1 else -1) * (if a.2 = b.2 then 1 else -1), a.1, b.1) :: acc₀)
    refine ⟨acc, ?_, fun u v => ?_⟩
    · have e : permuteBy (c :: w) (l ++ a :: b :: r) = permuteBy w (l ++ b :: a :: r) := by
        show permuteBy w (swapAt c.1 _) = _
        rw [← hl, swapAt_append]
      rw [e, ← he, crossingSlabs, List.foldl_cons, ← map_swapAt, ← hl, swapAt_append]
      rw [show (l ++ a :: b :: r).map Prod.snd =
        l.map Prod.snd ++ a.2 :: b.2 :: r.map Prod.snd by simp,
        crossingSlab_eq _ (List.length_map _)]
      refine congrArg (fun st => List.foldl readSlab st _) ?_
      simp [readSlab]
    · rw [hw, signSum, ← hl, signAt_append, swapAt_append]
      simp only [labelWeight, List.map_cons, List.sum_cons, DeltaTangle.dirWeight]
      split_ifs <;> ring

/-- **Commutators of pure braids have slot caps.** -/
theorem exists_isSlotCap (c : ↥(PureBraidGroup m)) (hc : c ∈ pureLCS m 1) :
    ∃ X : LagrangianClass m 0, IsSlotCap ↑c X := by
  obtain ⟨v, hv⟩ := exists_mk_eq c.1
  have hpure : BraidGroup.mk m (FreeGroup.mk v) ∈ PureBraidGroup m := hv ▸ c.2
  let ls : List (ArcIndex m 0) := (List.finRange m).map Sum.inl
  let L : List (ArcIndex m 0 × Bool) := pairEnds ls
  have hlen : ls.length = m := by simp [ls]
  have hL : L.map Prod.snd = pairSigns m := by rw [map_snd_pairEnds, hlen]
  have hL2 : L.length = 2 * m := by
    rw [← List.length_map (as := L) Prod.snd, hL, length_pairSigns]
  obtain ⟨acc, hread, hw⟩ := foldl_readSlab_crossingSlabs (capWord v) L
    (fun c hc => hL2 ▸ lt_of_mem_capWord hc) [] []
  rw [permuteBy_capWord hpure hL2, hL] at hread
  have hzero : ∀ u u', labelWeight u u' acc = 0 := fun u u' => by
    have hG := DeltaTangle.dirWeight_symm (κ := ArcIndex m 0) (labelPair_symm u u')
    have hle : 0 + m ≤ L.length := by omega
    have hmid : signSum (DeltaTangle.dirWeight (labelPair u u')) (positions v)
        (permuteBy (gatherLegs m) L) = 0 := by
      have hlift := signSum_eq_zero_of_mem (n := L.length) hG
        (v := v.map (shiftLetter 0 hle))
        (by rw [mk_map_shiftLetter]; exact shiftHom_mem_pureBraidGroup 0 _ hpure)
        (by
          have h := Subgroup.map_mem_lowerCentralSeries
            (PureBraidGroup.inclLE (by omega : m ≤ L.length)) le_top hc
          convert h using 1
          refine Subtype.ext ?_
          rw [BraidGroup.coe_inclLE, ← hv]
          exact mk_map_shiftLetter 0 hle v)
        (length_permuteBy (gatherLegs m) L)
      rwa [positions_shiftLetter] at hlift
    rw [hw, capWord, signSum_append, signSum_append, permuteBy_append,
      permuteBy_positions_block hpure (by rw [length_permuteBy]; omega), hmid,
      signSum_undoCrossings hG]
    simp [labelWeight]
  obtain ⟨X, hX, -⟩ := exists_presentsWord_of_readWord (n := m) (m := 0)
    (cupSlabs m ++ crossingSlabs (capWord v) (pairSigns m)) (isPath_capWord hpure)
    (new := ls) (acc := acc) (A := 0) (B := 0) (by
      rw [readWord, List.foldl_append]
      have h := foldl_readSlab_cups ls
      rw [hlen] at h
      simp only [List.finRange_zero, List.flatMap_nil, h]
      rw [show (ls.flatMap fun a => [a, a]) = L.map Prod.fst from (map_fst_pairEnds ls).symm,
        hread]
      simp [L, ls, map_fst_pairEnds, List.flatMap_map])
    (List.Perm.refl _) (fun u u' => by
      rw [hzero]
      rcases u with i | i
      · rcases u' with j | j
        · simp
        · exact j.elim0
      · exact i.elim0)
  exact ⟨X, v, hv, by rw [IsPlatClass, ← capWord, platSlabs_zero]; exact hX⟩

end FiniteTypeFoundations

end
