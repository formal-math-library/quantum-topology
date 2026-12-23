/-
Codes of parts of a diagram that grow by single crossings and clasps.
-/
import Canon.JonesUnknot.Proofs.Halves.Table
import Canon.Lemmas.Diagram.EightEnds

/-!
# From parts of a diagram to codes

A part of a prime diagram that a disc cuts out has a code.  If one crossing is added to the part, or
a clasp, then the code of the new part is made from the old one in the way that tables of discs
know.  So the parts of a diagram that can be taken off crossing by crossing, or clasp by clasp, have
a class in every complete table.

## Main definition

* `RefinedNotions.JonesUnknot.Disc.GrowsOver`: a part of a diagram has a code that arises from a disc.

## Main results

* `RefinedNotions.JonesUnknot.Disc.GrowsOver.insert`, `RefinedNotions.JonesUnknot.Disc.GrowsOver.clasp`:
  one crossing is added, or a clasp.
* `RefinedNotions.JonesUnknot.Disc.GrowsOver.of_sdiff`: what comes off a part can be put on again.
* `RefinedNotions.JonesUnknot.exists_draws_of_growsOver`: the codes of the two parts of a diagram.
-/

open Diagram
open scoped Manifold

namespace RefinedNotions.JonesUnknot

namespace Disc

variable {S : Disc} {m : ℕ → ℕ} {P : PD} {X : Set P.Crossing} {c d : P.Crossing} {k : ℕ}

/-- The part `X` of the diagram `P` has a code whose place can be taken by a disc that arises from
`S`. -/
def GrowsOver (S : Disc) (m : ℕ → ℕ) (P : PD) (X : Set P.Crossing) : Prop :=
  ∃ (A A' : Disc) (φ : ℕ → P.Dart), A.IsPartOf P φ ∧ A.crossings φ = X ∧ A ≈ A' ∧
    A.size = A'.size ∧ S.GrowsTo m A'

/-- A crossing is added to a part of a diagram. -/
protected theorem GrowsOver.insert (h : S.GrowsOver m P X) (hS : S.IsGrown k) (hP : P.IsPrime)
    (hX : P.IsDiscPart X) (hc : c ∉ X) (hi : ∃ i, (P.edge (c, i)).1 ∈ X)
    (hX' : P.IsDiscPart (insert c X)) (hne : (insert c X)ᶜ.Nonempty)
    (hm : P.numOut (insert c X) ≤ m (insert c X).ncard) : S.GrowsOver m P (insert c X) := by
  obtain ⟨A, A', φ, hA, rfl, hAA', hs, hG⟩ := h
  obtain ⟨p, r, b, ψ, h0, h4, hr, hψ, -, hcr⟩ := hA.exists_attach hP hX hc hi hX' hne
  have h1 := attach_equiv (hA.rotate p).toIsWellFormed ((hG.exists_isGrown hS).1.rotate p)
    (rotate_equiv hAA' p) h0 h4 (by rw [length_rim_rotate]; exact hr.le) b
  refine ⟨_, _, ψ, hψ, hcr, h1, congrArg (· + 1) hs, (hG.rotate p).attach h0 h4 ?_ b ?_⟩
  · rw [length_rim_rotate, ← hAA'.1]
    exact hr
  · have h2 := hψ.isRim.length_eq
    rw [List.length_map] at h2
    rw [← h1.1, h2]
    change P.numOut (crossings _ _) ≤ _
    rw [hcr]
    refine hm.trans_eq (congrArg m ?_)
    rw [← hcr, hψ.ncard_crossings]
    exact congrArg (· + 1) hs

/-- The first arcs on the rim of a disc lead to the darts of the crossing that is added. -/
theorem IsPlaced.edge_rim {A : Disc} {r : ℕ} {b : Bool} {ψ : ℕ → P.Dart}
    (h : (A.attach r b).IsPlaced P ψ) {j : ℕ} (hj : j < r) (hr : r ≤ A.rim.length) :
    P.edge (ψ (4 * A.size + (r - 1 - j))) = ψ (A.rim[j]'(hj.trans_le hr)) := by
  have h1 : (A.rim[j]'(hj.trans_le hr), 4 * A.size + (r - 1 - j)) ∈
      (A.rim.take r).zip (List.range' (4 * A.size) r).reverse :=
    List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩
  rw [← h.edge _ (List.mem_append_right _ h1), P.edge_edge]

/-- If two crossings are added to a disc with eight ends so that each of them has one arc to the
disc, then the second one is a neighbour of the first one on the rim. -/
theorem IsPartOf.eq_one_or_eq_nine {A : Disc} {q : ℕ} {b b' : Bool} {ψ : ℕ → P.Dart}
    (h : (((A.attach 1 b).rotate q).attach 3 b').IsPartOf P ψ) (h8 : A.rim.length = 8)
    (hA : A.IsWellFormed) (hq : q < 10)
    (hd : P.numTo (ψ (4 * (A.size + 1))).1 (A.crossings ψ) = 1) : q = 1 ∨ q = 9 := by
  have hl : ((A.attach 1 b).rotate q).rim.length = 10 := by
    rw [length_rim_rotate, length_rim_attach, h8]
  have hturn : ∀ j < 4, ψ (4 * (A.size + 1) + j) =
      ((ψ (4 * (A.size + 1))).1, (ψ (4 * (A.size + 1))).2 + j) :=
    fun j hj => h.turn (A.size + 1) (Nat.lt_succ_self _) j hj
  have hedge : ∀ j (hj : j < 3), P.edge ((ψ (4 * (A.size + 1))).1,
      (ψ (4 * (A.size + 1))).2 + (2 - j : ℕ)) = ψ (((A.attach 1 b).rotate q).rim[j]'(by omega)) :=
    fun j hj => by
      rw [← hturn _ (by omega)]
      exact h.toIsPlaced.edge_rim hj (by omega)
  have hrim : ∀ j (hj : j < 3), ((A.attach 1 b).rotate q).rim[j]'(by omega) =
      if (j + q) % 10 < 3 then 4 * A.size + 1 + (j + q) % 10 else
        A.rim.getD ((j + q) % 10 - 2) 0 := fun j hj => by
    have h1 : (A.attach 1 b).rim.length = 10 := by rw [length_rim_attach, h8]
    have h2 : (A.attach 1 b).rim = List.range' (4 * A.size + 1) 3 ++ A.rim.drop 1 := rfl
    have h3 := Nat.mod_lt (j + q) (by norm_num : 0 < 10)
    simp only [Disc.rotate, List.getElem_rotate, h1]
    split_ifs with h4
    · rw [List.getElem_of_eq h2, List.getElem_append_left (by simpa using h4), List.getElem_range',
        one_mul]
    · rw [List.getElem_of_eq h2, List.getElem_append_right (by simp; omega), List.getElem_drop,
        List.getD_eq_getElem _ _ (by omega)]
      congr 1
      simp
      omega
  have hin : ∀ j (hj : j < 3), ¬ (j + q) % 10 < 3 → (P.edge ((ψ (4 * (A.size + 1))).1,
      (ψ (4 * (A.size + 1))).2 + (2 - j : ℕ))).1 ∈ A.crossings ψ := fun j hj h3 => by
    have h4 := Nat.mod_lt (j + q) (by norm_num : 0 < 10)
    rw [hedge j hj, hrim j hj, if_neg h3, List.getD_eq_getElem _ _ (by omega)]
    have h5 := hA.rim_lt _ (List.getElem_mem (l := A.rim) (n := (j + q) % 10 - 2) (by omega))
    refine ⟨A.rim[(j + q) % 10 - 2] / 4, by omega, (h.fst_eq ?_).symm⟩
    exact h5.trans (Nat.mul_lt_mul_of_pos_left (by exact Nat.lt_add_of_pos_right two_pos) four_pos)
  by_contra! hne
  have hne' : ∀ j < 2, ¬ (j + q) % 10 < 3 → (j + 1 + q) % 10 < 3 := fun j hj h1 => by
    by_contra h2
    have h3 := PD.eq_of_numTo_le_one hd.le (hin j (by omega) h1) (hin (j + 1) (by omega) h2)
    rw [add_right_inj] at h3
    interval_cases j <;> exact absurd h3 (by decide)
  obtain rfl : q = 0 := by
    have h1 := hne' 0 (by norm_num)
    have h2 := hne' 1 (by norm_num)
    omega
  obtain ⟨i, hi⟩ := PD.numTo_pos_iff.1 (hd.symm ▸ one_pos)
  obtain ⟨t, ht, rfl⟩ : ∃ t < 4, i = (ψ (4 * (A.size + 1))).2 + (t : ℕ) :=
    ⟨(i - (ψ (4 * (A.size + 1))).2).val, ZMod.val_lt _, by simp⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
  · have h1 := hedge (2 - t) (by omega)
    rw [hrim _ (by omega), if_pos (by omega), show 2 - (2 - t) = t by omega] at h1
    rw [h1, h.fst_eq (show _ < 4 * (A.size + 1 + 1) by omega)] at hi
    obtain ⟨c, hc, hc'⟩ := hi
    have h2 := h.injective c (hc.trans (Nat.lt_add_of_pos_right two_pos)) _
      (show _ < A.size + 1 + 1 by omega) hc'
    omega
  · rw [← hturn 3 (by norm_num)] at hi
    obtain ⟨c, hc, hc'⟩ := hi
    refine ((h.isRim.mem_iff (ψ (4 * (A.size + 1) + 3))).1 (List.mem_map_of_mem ?_)).2
      ⟨c, hc.trans (Nat.lt_add_of_pos_right two_pos), hc'⟩
    exact List.mem_append_left _ (List.mem_singleton.2 rfl)

/-- Two crossings that are neighbours on the rim make a clasp, whichever comes first. -/
theorem GrowsTo.exists_clasp {A : Disc} (h : S.GrowsTo m A) (hA : A.IsWellFormed)
    (h8 : A.rim.length = 8) (hm : 8 ≤ m (A.size + 2)) {q : ℕ} (hq : q = 1 ∨ q = 9) (b b' : Bool) :
    ∃ A', ((A.attach 1 b).rotate q).attach 3 b' ≈ A' ∧ A'.size = A.size + 2 ∧ S.GrowsTo m A' := by
  rcases hq with rfl | rfl
  · exact ⟨_, Setoid.refl _, rfl, h.clasp h8 hm b b'⟩
  · have h1 : exchangeLetters A.rim.length b.toNat (58 + b'.toNat) =
        some (42 + b'.toNat, 10 + b.toNat, 4 * 7) := by
      rw [h8]
      cases b <;> cases b' <;> rfl
    have h2 := act_act_equiv hA h1
    rw [turn_four_mul] at h2
    refine ⟨_, ?_, ?_, ((h.rotate 7).clasp (by rwa [length_rim_rotate]) hm b' b).rotate 7⟩
    · have h0 : A.rotate 0 = A := rotate_eq_self _ (dvd_zero _)
      cases b <;> cases b' <;> simpa [act, h0] using h2
    · rfl

/-- If a disc cuts out a part of a diagram before and after two crossings are added, it does so
between, provided that the first crossing has an arc to the part and the second one an arc to the
rest. -/
theorem _root_.Diagram.PD.IsDiscPart.insert_of_insert (hX : P.IsDiscPart X) (hc : c ∉ X)
    (hd : d ∉ insert c X) (hX' : P.IsDiscPart (insert d (insert c X)))
    (hcX : ∃ i, (P.edge (c, i)).1 ∈ X) (hdX : ∃ i, (P.edge (d, i)).1 ∉ insert d (insert c X)) :
    P.IsDiscPart (insert c X) := by
  refine ⟨Set.insert_nonempty _ _, PD.preconnected_induce_insert hX.inside hc hcX, ?_⟩
  have h1 : (insert c X)ᶜ = insert d (insert d (insert c X))ᶜ := by
    ext x
    rcases eq_or_ne x d with rfl | hx
    · simpa using hd
    · simp [hx]
  rw [h1]
  exact PD.preconnected_induce_insert hX'.outside (by simp) hdX

/-- **A clasp is added** to a part of a diagram with eight ends: each of its crossings has one arc
to the part, and eight ends are left. -/
theorem GrowsOver.clasp (h : S.GrowsOver m P X) (hS : S.IsGrown k) (hP : P.IsPrime)
    (hX : P.IsDiscPart X) (hc : c ∉ X) (hd : d ∉ insert c X) (h8 : P.numOut X = 8)
    (hcX : P.numTo c X = 1) (hdX : P.numTo d X = 1) (hX' : P.IsDiscPart (insert d (insert c X)))
    (hne : (insert d (insert c X))ᶜ.Nonempty) (h8' : P.numOut (insert d (insert c X)) = 8)
    (hm : 8 ≤ m (insert d (insert c X)).ncard) : S.GrowsOver m P (insert d (insert c X)) := by
  obtain ⟨A, A', φ, hA, rfl, hAA', hs, hG⟩ := h
  have hloop : ∀ x i, (P.edge (x, i)).1 ≠ x := hP.edge_fst_ne_self fun h : c = d =>
    hd (h ▸ Set.mem_insert c _)
  have n1 := PD.numOut_insert hc (hloop c)
  have n2 := PD.numOut_insert hd (hloop d)
  have n3 := PD.numTo_add_numTo_compl d (insert c (A.crossings φ))
  obtain ⟨i, hi⟩ := PD.numTo_pos_iff.1 (show 0 < P.numTo d (insert c (A.crossings φ))ᶜ by omega)
  have hdisc := hX.insert_of_insert hc hd hX' (PD.numTo_pos_iff.1 (by omega))
    ⟨i, fun h => h.elim (hloop d i) hi⟩
  obtain ⟨p, r, b, ψ, h0, h4, hr, hψ, hψφ, hcr⟩ :=
    hA.exists_attach hP hX hc (PD.numTo_pos_iff.1 (by omega)) hdisc ⟨d, hd⟩
  have hl := hA.isRim.length_eq
  change _ = P.numOut (A.crossings φ) at hl
  rw [List.length_map, h8] at hl
  obtain rfl : r = 1 := by
    have h1 := hψ.isRim.length_eq
    change _ = P.numOut (crossings _ ψ) at h1
    rw [List.length_map, length_rim_attach, length_rim_rotate, hcr] at h1
    omega
  have h10 : P.numOut (insert c (A.crossings φ)) = 10 := by omega
  rw [← hcr] at hd hX' hne h8' hm hdisc n2 h10 ⊢
  obtain ⟨p', r', b', χ, h0', h4', hr', hχ, hχψ, hcr'⟩ :=
    hψ.exists_attach hP hdisc hd (PD.numTo_pos_iff.1 (by omega)) hX' hne
  obtain rfl : r' = 3 := by
    have h1 := hχ.isRim.length_eq
    change _ = P.numOut (crossings _ χ) at h1
    rw [List.length_map, length_rim_attach, length_rim_rotate, length_rim_attach, length_rim_rotate,
      hcr'] at h1
    omega
  -- the second crossing is a neighbour of the first one
  obtain ⟨q, hq, hq'⟩ : ∃ q < 10, ((A.rotate p).attach 1 b).rotate p' =
      ((A.rotate p).attach 1 b).rotate q := by
    refine ⟨p' % 10, Nat.mod_lt _ (by norm_num), ?_⟩
    have h1 : ((A.rotate p).attach 1 b).rim.length = 10 := by
      rw [length_rim_attach, length_rim_rotate, hl]
    rw [← h1, rotate_mod]
  rw [hq'] at hχ hcr'
  have hd' : (χ (4 * ((A.rotate p).size + 1))).1 = d := by
    have h1 : (χ (4 * ((A.rotate p).size + 1))).1 ∈
        ((((A.rotate p).attach 1 b).rotate q).attach 3 b').crossings χ :=
      ⟨_, Nat.lt_succ_self _, rfl⟩
    rw [hcr'] at h1
    refine h1.resolve_right fun ⟨x, hx, hx'⟩ => hx.ne ?_
    rw [← hχψ _ (Nat.mul_lt_mul_of_pos_left hx four_pos)] at hx'
    exact hχ.injective x (hx.trans (Nat.lt_succ_self _)) _ (Nat.lt_succ_self _) hx'
  have hφ : (A.rotate p).crossings χ = A.crossings φ := by
    have h1 : ∀ x < A.size, χ (4 * x) = φ (4 * x) := fun x hx => by
      rw [hχψ _ (Nat.mul_lt_mul_of_pos_left (hx.trans (Nat.lt_succ_self _)) four_pos),
        hψφ _ (Nat.mul_lt_mul_of_pos_left hx four_pos)]
    ext y
    exact exists_congr fun x => and_congr_right fun hx => by rw [h1 x hx]
  have h19 := hχ.eq_one_or_eq_nine (by rw [length_rim_rotate, hl]) (hA.rotate p).toIsWellFormed hq
    (by rw [hd', hφ, hdX])
  have hw := (hG.exists_isGrown hS).1.rotate p
  have hsize : (insert d (((A.rotate p).attach 1 b).crossings ψ)).ncard = A'.size + 2 := by
    rw [← hcr', hχ.ncard_crossings, ← hs]
    rfl
  obtain ⟨A'', h1, h2, h3⟩ := (hG.rotate p).exists_clasp hw
    (by rw [length_rim_rotate, ← hAA'.1, hl]) (hsize ▸ hm) h19 b b'
  refine ⟨_, A'', χ, hχ, hcr', Setoid.trans ?_ h1, (congrArg (· + 2) hs).trans h2.symm, h3⟩
  have h4 := attach_equiv (hA.rotate p).toIsWellFormed hw (rotate_equiv hAA' p) one_pos
    (by norm_num) (by rw [length_rim_rotate]; omega) b
  exact attach_equiv (hψ.rotate q).toIsWellFormed ((hw.attach (by norm_num) b).rotate q)
    (rotate_equiv h4 q) h0' h4' (by rw [length_rim_rotate, length_rim_attach]; omega) b'

/-- An arc leads from a part of a connected set of crossings to the rest of the set. -/
theorem _root_.Diagram.PD.exists_edge_mem {T Y : Set P.Crossing}
    (hT : ((SimpleGraph.fromRel P.Adj).induce T).Preconnected) (hY : Y ⊆ T) (hne : Y.Nonempty)
    (hne' : (T \ Y).Nonempty) : ∃ d : P.Dart, d.1 ∈ T \ Y ∧ (P.edge d).1 ∈ Y := by
  by_contra! hcon
  obtain ⟨y, hy, hy'⟩ := hne'
  refine hy' ((SimpleGraph.preconnected_iff_closed.1 hT Y hY hne fun a ha b hb hab => ?_).ge hy)
  by_contra hbY
  obtain ⟨i, hi⟩ : P.Adj b a := by
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with h | h
    exacts [P.adj_symm h, h]
  exact hcon (b, i) ⟨hb, hbY⟩ (hi ▸ ha)

/-- Two crossings are added to a part of a diagram. -/
theorem GrowsOver.insert_insert (h : S.GrowsOver m P X) (hS : S.IsGrown k) (hP : P.IsPrime)
    (hX : P.IsDiscPart X) (hc : c ∉ X) (hd : d ∉ insert c X) (h8 : P.numOut X ≤ 8)
    (hcd : P.numOut {d, c} = 4) (hle : P.numTo d X ≤ P.numTo c X)
    (hX' : P.IsDiscPart (insert d (insert c X))) (hne : (insert d (insert c X))ᶜ.Nonempty)
    (h8' : P.numOut (insert d (insert c X)) ≤ 8)
    (hm : P.numOut (insert d (insert c X)) ≤ m (X.ncard + 2)) (hm' : 8 ≤ m (X.ncard + 1)) :
    S.GrowsOver m P (insert d (insert c X)) := by
  have hcd' : c ≠ d := fun h => hd (h ▸ Set.mem_insert c _)
  have hloop : ∀ x i, (P.edge (x, i)).1 ≠ x := hP.edge_fst_ne_self hcd'
  have n1 := PD.numOut_insert hc (hloop c)
  have n2 := PD.numOut_insert hd (hloop d)
  have n3 := PD.numOut_insert (S := {c}) (c := d) (by simpa using hcd'.symm) (hloop d)
  have n4 := PD.numOut_insert (S := {d}) (c := c) (by simpa using hcd') (hloop c)
  rw [PD.numOut_singleton (hloop _)] at n3 n4
  rw [Set.pair_comm] at n4
  have n5 := PD.numTo_union (D := P) (S := {c}) (T := X) (by simpa using hc) d
  rw [Set.singleton_union] at n5
  have n6 := PD.numTo_union (D := P) (S := {d}) (T := X)
    (by simpa using fun h => hd (Or.inr h)) c
  have n7 := PD.numTo_add_numTo_compl c ({d} ∪ X)
  have n8 := PD.numTo_add_numTo_compl d (insert c X)
  have hsub : X ⊆ insert d (insert c X) := fun x hx => Or.inr (Or.inr hx)
  -- an arc leads from the first crossing to the part
  have hcX : 0 < P.numTo c X := by
    obtain ⟨e, ⟨he, heX⟩, he'⟩ :=
      PD.exists_edge_mem hX'.inside hsub hX.nonempty ⟨c, Or.inr (Or.inl rfl), hc⟩
    rcases he with he | he | he
    · exact (PD.numTo_pos_iff.2 ⟨e.2, he ▸ he'⟩).trans_le hle
    · exact PD.numTo_pos_iff.2 ⟨e.2, he ▸ he'⟩
    · exact absurd he heX
  -- an arc leads from the second crossing to the rest
  have hdX : P.numTo d X ≤ 1 := by
    by_contra hlt
    obtain ⟨⟨x, i⟩, ⟨hx, hxX⟩, hi⟩ := PD.exists_edge_mem hX.outside
      (Set.compl_subset_compl.2 hsub) hne ⟨c, hc, fun h => h (Or.inr (Or.inl rfl))⟩
    have hx' : x ∈ insert d (insert c X) := Set.notMem_compl_iff.1 hxX
    rcases hx' with rfl | rfl | h1
    · have h2 := (PD.numTo_pos_iff (S := (insert c X)ᶜ)).2 ⟨i, fun h => hi (Or.inr h)⟩
      omega
    · have h2 := (PD.numTo_pos_iff (S := ({d} ∪ X)ᶜ)).2 ⟨i, fun h => hi (h.imp id Or.inr)⟩
      omega
    · exact hx h1
  obtain ⟨i, hi⟩ := PD.numTo_pos_iff.1 (show 0 < P.numTo d (insert c X)ᶜ by omega)
  have hdisc := hX.insert_of_insert hc hd hX' (PD.numTo_pos_iff.1 hcX)
    ⟨i, fun h => h.elim (hloop d i) hi⟩
  have h1 := Set.ncard_insert_of_notMem hc
  have h2 := Set.ncard_insert_of_notMem hd
  rw [h1] at h2
  rcases le_or_gt (P.numOut (insert c X)) 8 with h9 | h9
  · exact (h.insert hS hP hX hc (PD.numTo_pos_iff.1 hcX) hdisc ⟨d, hd⟩
      (h1 ▸ h9.trans hm')).insert hS hP hdisc hd (PD.numTo_pos_iff.1 (by omega)) hX' hne (h2 ▸ hm)
  · obtain ⟨t, ht⟩ := P.even_numOut X
    exact h.clasp hS hP hX hc hd (by omega) (by omega) (by omega) hX' hne (by omega)
      (h2 ▸ (by omega : 8 ≤ m (X.ncard + 2)))

/-- **What comes off a part of a diagram can be put on again**, if it is one crossing or a clasp. -/
theorem GrowsOver.of_sdiff {U : Set P.Crossing} (h : S.GrowsOver m P (X \ U)) (hS : S.IsGrown k)
    (hP : P.IsPrime) (hX : P.IsDiscPart X) (hne : Xᶜ.Nonempty) (h8 : P.numOut X ≤ 8) (hUX : U ⊆ X)
    (hU : U.Nonempty) (hU2 : U.ncard ≤ 2) (hU4 : P.numOut U = 4) (hXU : P.IsDiscPart (X \ U))
    (h8' : P.numOut (X \ U) ≤ 8) (hm : P.numOut X ≤ m X.ncard)
    (hm' : U.ncard = 2 → 8 ≤ m (X.ncard - 1)) : S.GrowsOver m P X := by
  have h1 := hU.ncard_pos
  rcases (show U.ncard = 1 ∨ U.ncard = 2 by omega) with h2 | h2
  · obtain ⟨c, rfl⟩ := Set.ncard_eq_one.1 h2
    have hc : c ∈ X := hUX rfl
    have e : insert c (X \ {c}) = X := by
      ext x
      rcases eq_or_ne x c with rfl | hx <;> simp [*]
    obtain ⟨⟨x, i⟩, ⟨hx, hxX⟩, hi⟩ := PD.exists_edge_mem hX.inside Set.sdiff_subset hXU.nonempty
      ⟨c, hc, fun h => h.2 rfl⟩
    obtain rfl : x = c := by_contra fun h => hxX ⟨hx, h⟩
    rw [← e] at hX hne hm ⊢
    exact h.insert hS hP hXU (fun h => h.2 rfl) ⟨i, hi⟩ hX hne hm
  · obtain ⟨c, d, hcd, rfl⟩ := Set.ncard_eq_two.1 h2
    have key : ∀ x y : P.Crossing, x ≠ y → ({c, d} : Set P.Crossing) = {y, x} →
        P.numTo y (X \ {c, d}) ≤ P.numTo x (X \ {c, d}) → S.GrowsOver m P X := by
      intro x y hxy hxy' hle
      rw [hxy'] at h hUX hU4 hXU h8' hle h2
      have e : insert y (insert x (X \ {y, x})) = X := by
        ext z
        have h3 : z = y → z ∈ X := fun h => hUX (Or.inl h)
        have h4 : z = x → z ∈ X := fun h => hUX (Or.inr h)
        simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        tauto
      have h3 := Set.ncard_sdiff_add_ncard_of_subset hUX
      rw [h2] at h3
      rw [← h3] at hm hm'
      have h4 := h.insert_insert hS hP hXU (c := x) (d := y) (fun h => h.2 (Or.inr rfl))
        (fun h => h.elim hxy.symm fun h => h.2 (Or.inl rfl)) h8' hU4 hle
      rw [e] at h4
      exact h4 hX hne h8 hm (hm' (hxy' ▸ h2))
    rcases le_total (P.numTo d (X \ {c, d})) (P.numTo c (X \ {c, d})) with hle | hle
    exacts [key c d hcd (Set.pair_comm c d) hle, key d c hcd.symm rfl hle]

/-- A crossing of a prime diagram, as a part of the diagram. -/
theorem growsOver_singleton (hP : P.IsPrime) (c : P.Crossing)
    (hne : ({c} : Set P.Crossing)ᶜ.Nonempty) : (single true).GrowsOver m P {c} := by
  obtain ⟨h1, h2⟩ := isPartOf_single hP c hne
  refine ⟨_, _, _, h1, h2, Setoid.refl _, rfl, ?_⟩
  cases P.isOver (c, 1)
  exacts [.turn 1, .turn 0]

/-- A part of a diagram that has a picture of the disc `S` as its code. -/
theorem IsPartOf.growsOver {A : Disc} {φ : ℕ → P.Dart} {s : ℕ} (h : A.IsPartOf P φ)
    (hA : A ≈ S.turn s) (hs : A.size = S.size) : S.GrowsOver m P (A.crossings φ) :=
  ⟨A, S.turn s, φ, h, rfl, hA, hs.trans (S.size_turn s).symm, .turn s⟩

end Disc

/-- **A knot is drawn by the discs that arise over the two parts of its diagram.** -/
theorem exists_draws_of_growsOver
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {P : PD}
    {o : P.Orientation} (hK : P.IsDiagramOfSphere o K)
    (hmin : ∀ (Q : PD) (q : Q.Orientation), Q.IsDiagramOfSphere q K →
      P.numCrossings ≤ Q.numCrossings ∧ (Q.numCrossings = P.numCrossings → Q.IsPrime))
    {X : Set P.Crossing} {S S' : Disc} {m m' : ℕ → ℕ} (h : S.GrowsOver m P X)
    (h' : S'.GrowsOver m' P Xᶜ) (hX : P.IsDiscPart Xᶜ) :
    ∃ A B : Disc, S.GrowsTo m A ∧ S'.GrowsTo m' B ∧ A.size = X.ncard ∧ B.size = Xᶜ.ncard ∧
      Draws K A B := by
  obtain ⟨A, A', φ, hA, rfl, hAA', hs, hG⟩ := h
  obtain ⟨B, B', ψ, hB, hB', hBB', hs', hG'⟩ := h'
  obtain ⟨p, hp⟩ := hA.exists_areHalves hB (hB' ▸ hX) hB'
  exact ⟨A', B'.rotate p, hG, hG'.rotate p, by rw [hA.ncard_crossings, hs],
    by rw [← hB', hB.ncard_crossings, hs']; rfl,
    Draws.congr ⟨P, o, φ, ψ, hK, hp, hmin⟩ hAA' (Disc.rotate_equiv hBB' p)⟩

end RefinedNotions.JonesUnknot
