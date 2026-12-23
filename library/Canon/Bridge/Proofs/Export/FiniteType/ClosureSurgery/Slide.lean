import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitSlide
import Canon.Bridge.Proofs.Export.FiniteType.ClosureSurgery.Twists

/-!
# A handle slide drawn at a crossing

A strand slides over the last one at their crossing. The presented manifolds are kept.

## Main results

* `Export.ClosureSurgery.presented_pairSlide`
-/

noncomputable section

open Canon Canon.BraidGroup Canon.BraidWord Canon.CableFormula Function
open scoped Manifold ContDiff

namespace Export.ClosureSurgery

variable {n : ℕ}

open Classical in
/-- At a positive letter the upper component slides over the lower one: the block cable with that
letter deleted presents what the word presents, with the numbers shifted by the slide. -/
theorem exists_presented_slide (w : BraidWord n) (c₀ : Fin w.length)
    (T R : Fin n) (hT : topOf w c₀ (left (w.get c₀).1) = T)
    (hR : topOf w c₀ (right (w.get c₀).1) = R)
    (a : Fin n → ℤ) (hTT : crossingCount (ofWord w) w.componentAt
      s(w.componentAt T, w.componentAt T) = a T)
    (l : ℤ) (hRT : crossingCount (ofWord w) w.componentAt
      s(w.componentAt R, w.componentAt T) = 2 * l)
    (hdrawn : ∃ (F B : SpatialFramedLink) (i j : Fin F.numComponents) (p : ℝ × ℝ) (r : ℝ)
      (hs : F.CrossingSite i j p r) (W : w.closureDiagram.Drawing F.toLink)
      (f : Fin n → Fin F.numComponents),
      AreFramingsHomotopic (F.curve j) (F.framing j) (blackboardField (F.curve j)) ∧
      w.LabelsPositions F.toLink W.strand f ∧ SameParam (W.strand (c₀, true)) (i, hs.upper) ∧
      (∀ q, f q ≠ j → F.framingNumber (f q) = a q) ∧ F.IsSlideAt i j p B)
    (ha : ∀ q, a (toPerm (ofWord w) q) = a q)
    (s : Fin n → ℕ) (hs : ∀ q, s q = if (toPerm (ofWord w)).SameCycle T q then 2 else 1) :
    ∃ c : ℕ, (blockLetters (w.take c₀) s).length ≤ c ∧
      c < (blockLetters (w.take c₀) s).length + 2 ∧
      ∀ M, ∑ q, s q = M → ∃ (col : Fin M → Bool) (ψ : Fin M → ℤ),
        (∀ P, col (toPerm (lettersValue M ((blockLetters w s).eraseIdx c)) P) = col P) ∧
        (∀ P, ψ (toPerm (lettersValue M ((blockLetters w s).eraseIdx c)) P) = ψ P) ∧
        (∃ P, col P = true) ∧
        (∀ P : Fin M, ∃ q, blockStart s q ≤ P ∧ (P : ℕ) < blockStart s q + s q ∧
          if (toPerm (ofWord w)).SameCycle T q then
            ψ P = if col P then a T else a R + (a T + 2 * l)
          else col P = false ∧
            ψ P = a q + if (toPerm (ofWord w)).SameCycle R q then a T + 2 * l else 0) ∧
        presented (ofWord w) a =
          presented (lettersValue M ((blockLetters w s).eraseIdx c)) ψ := by
  obtain ⟨F, B, i, j, p, r, hsite, W, f, hbb, hf, hc, hfn, hB⟩ := hdrawn
  have hcl : IsLabelledClosure (ofWord w) (F.toLink.blackboard W.generic.immersed) f :=
    ⟨w, rfl, F.toLink, W.generic, W.strand, Equiv.refl _, W.toVisits.isProjectionVia,
      hf, SpatialFramedLink.isIsotopicVia_refl _⟩
  obtain ⟨-, -, hfi, hfj⟩ := hsite.crossing_labels W hf hc
  rw [hR] at hfi
  rw [hT] at hfj
  have hiff : ∀ q, f q = j ↔ (toPerm (ofWord w)).SameCycle T q := fun q => by
    rw [← hfj, eq_comm]; exact hcl.apply_eq_iff T q
  have hiffR : ∀ q, f q = i ↔ (toPerm (ofWord w)).SameCycle R q := fun q => by
    rw [← hfi, eq_comm]; exact hcl.apply_eq_iff R q
  -- the counts in the labels of the drawing
  obtain ⟨e, he, hinj⟩ : ∃ e : Fin w.closedLink.numComponents → Fin F.numComponents,
      (∀ q, e (w.componentAt q) = f q) ∧ Injective e := by
    have key : ∀ q, f (surjInv w.componentAt_surjective (w.componentAt q)) = f q := fun q =>
      (hcl.apply_eq_iff _ _).2 ((w.componentAt_eq_iff _ _).1 (surjInv_eq _ _))
    refine ⟨fun x => f (surjInv w.componentAt_surjective x), key, fun x y hxy => ?_⟩
    obtain ⟨x, rfl⟩ := w.componentAt_surjective x
    obtain ⟨y, rfl⟩ := w.componentAt_surjective y
    simp only [key] at hxy
    exact (w.componentAt_eq_iff _ _).2 ((hcl.apply_eq_iff _ _).1 hxy)
  have hcount : ∀ x y, crossingCount (ofWord w) f s(f x, f y) =
      crossingCount (ofWord w) w.componentAt s(w.componentAt x, w.componentAt y) := fun x y => by
    rw [← crossingCount_comp (ofWord w) w.componentAt hinj, Sym2.map_mk, he, he,
      show e ∘ w.componentAt = f from funext he]
  have hjn : F.framingNumber j = a T := by
    rw [SpatialFramedLink.framingNumber_eq_of_areFramingsHomotopic (G := F.toLink)
      (hw := fun k => (F.toLink.blackboard W.generic.immersed).isFraming k) hbb]
    refine (hcl.framingNumber_eq_crossingCount j).trans ?_
    rw [← hTT, ← hfj]
    exact hcount T T
  have hlk : F.linkingMatrix i j = l := by
    have h := hcl.crossingCount_eq hsite.ne
    have h' : crossingCount (ofWord w) f s(i, j) = 2 * l := by
      rw [← hRT, ← hfi, ← hfj]
      exact hcount R T
    have h2 := mul_left_cancel₀ two_ne_zero (h'.symm.trans h)
    rw [SpatialFramedLink.linkingMatrix, dif_neg hsite.ne]
    exact ((h2.trans (dif_neg hsite.ne))).symm
  have hfa : ∀ q, F.framingNumber (f q) = a q := fun q => by
    by_cases hq : f q = j
    · rw [hq, hjn]
      exact apply_eq_of_sameCycle ha ((hiff q).1 hq)
    · exact hfn q hq
  -- the slide
  obtain ⟨C, c, g, φ, hφ, hc1, hc2, hC, ⟨χ, hχ, hχj, hval⟩, hiso⟩ :=
    hsite.exists_componentEquiv_blockCable_of_isSlideAt hbb W hf hc hB
  obtain ⟨k, hk⟩ : ∃ k, (c : ℕ) = k := ⟨_, rfl⟩
  rw [hk] at hc1 hc2 hC
  let s' : Fin n → ℕ := fun q => if f q = j then 2 else 1
  have hK : F.IsKirbyEquivalent ⟨C.toLink, φ, hφ⟩ := by
    obtain ⟨A, B', hA, hAB, hB'⟩ := hB.isHandleSlide
    exact .rel _ _ (.inr (.inr (.inr ⟨A, B', hA, hAB, hB'.trans hiso.symm⟩)))
  have hss : s' = s := funext fun q => (if_congr (hiff q) rfl rfl).trans (hs q).symm
  set L := (blockLetters w s').eraseIdx k with hL
  replace hC : IsLabelledClosure (lettersValue (∑ q, s' q) L) C g := by
    rw [hL, ← ofWord_toWord fun x hx =>
        add_two_le_of_mem_blockLetters (List.mem_of_mem_eraseIdx hx),
      toWord_eraseIdx fun _ => add_two_le_of_mem_blockLetters]
    exact hC
  set num : Fin C.numComponents → ℤ := fun k =>
    SpatialFramedLink.framingNumber ⟨C.toLink, φ, hφ⟩ k
  have hnum : ∀ q, num (χ (f q)) =
      a q + if (toPerm (ofWord w)).SameCycle R q then a T + 2 * l else 0 := fun q => by
    refine (hval (f q)).2.trans ?_
    rw [hfa, hjn, hlk]
    exact congrArg _ (if_congr (hiffR q) rfl rfl)
  have hnumj : num (χ j) = a T := by
    rw [← hfj, hnum, if_neg, add_zero]
    exact fun h => hsite.ne (((hiffR T).2 h).symm.trans hfj)
  have hnumi : num (χ i) = a R + (a T + 2 * l) := by
    rw [← hfi, hnum, if_pos (Equiv.Perm.SameCycle.refl _ _)]
  have key : ∀ M, ∑ q, s' q = M → ∃ g' : Fin M → Fin C.numComponents,
      IsLabelledClosure (lettersValue M L) C g' ∧ ∀ P : Fin M, ∃ q,
        blockStart s' q ≤ P ∧ (P : ℕ) < blockStart s' q + s' q ∧
          if f q = j then g' P = χ i ∨ g' P = χ j else g' P = χ (f q) := by
    rintro M rfl
    refine ⟨g, hC, fun P => ⟨(finSigmaFinEquiv.symm P).1, ?_, ?_, ?_⟩⟩
    · rw [eq_blockStart_add s' P]; omega
    · rw [eq_blockStart_add s' P]; omega
    · split_ifs with h
      exacts [hχj P h, hχ P h]
  refine ⟨k, hss ▸ hc1, hss ▸ hc2, fun M hM => ?_⟩
  obtain ⟨g', hg', hblock⟩ := key M (hss ▸ hM)
  rw [hL, hss] at hg'
  rw [hss] at hblock
  have hinv : ∀ P, g' (toPerm (lettersValue M ((blockLetters w s).eraseIdx k)) P) = g' P :=
    fun P => (hg'.apply_eq_iff _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  refine ⟨fun P => decide (g' P = χ j), num ∘ g', fun P => by simp only [hinv],
    fun P => congrArg num (hinv P), ?_, fun P => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := hg'.surjective (χ j)
    exact ⟨P, decide_eq_true hP⟩
  · obtain ⟨q, h₁, h₂, h₃⟩ := hblock P
    refine ⟨q, h₁, h₂, ?_⟩
    by_cases hq : f q = j
    · rw [if_pos ((hiff q).1 hq)]
      rw [if_pos hq] at h₃
      rcases h₃ with h₃ | h₃ <;> simp [h₃, hnumj, hnumi, hsite.ne]
    · rw [if_neg (mt (hiff q).2 hq)]
      rw [if_neg hq] at h₃
      exact ⟨decide_eq_false (by rw [h₃]; exact fun h => hq (χ.injective h)),
        by rw [comp_apply, h₃, hnum]⟩
  · exact presented_eq_of_isKirbyEquivalent (L := F.toLink) hcl hfa hg'
      (hv' := hφ) (fun P => rfl) hK

/-- The component of the position beside the last strand slides over that strand. -/
theorem presented_pairSlide (n : ℕ) (X : BraidGroup (n + 1)) (u : FreeGroup (Fin n))
    (φ : Fin (n + 2) → ℤ) :
    presented (inclusion (n + 1).le_succ X * pairLoop n u *
        natGen (n + 2) n ^ (2 * φ (Fin.last (n + 1)))) (slideFraming X u φ) =
      presented (inclusion (n + 1).le_succ X * outerLoop n u) φ := by
  classical
  set ιX := inclusion (n + 1).le_succ X with hιX
  set r := φ (Fin.last (n + 1)) with hr
  have hpR : toPerm (ιX * outerLoop n u) = toPerm ιX := by simp [toPerm_outerLoop]
  have hpL : toPerm (ιX * pairLoop n u * natGen (n + 2) n ^ (2 * r)) = toPerm ιX := by
    rw [map_mul, map_mul, toPerm_pairLoop, toPerm_natGen_zpow_two_mul, mul_one, mul_one]
  by_cases hφ : ∀ p, φ (toPerm ιX p) = φ p
  swap
  · push Not at hφ
    obtain ⟨p, hp⟩ := hφ
    rw [presented_eq_empty (p := p) (by
        rw [hpL]; exact fun h => hp (by linarith [slideFraming_sub_apply_toPerm X u φ p])),
      presented_eq_empty (p := p) (by rwa [hpR])]
  -- the word
  obtain ⟨Xw, hXw⟩ := ofWord_surjective X
  obtain ⟨lw, hlw, hlc⟩ := exists_word_cableValue_outerLoop u
  let e : Fin (n + 2 - 1) := ⟨n, by omega⟩
  let u₁ : BraidWord (n + 2) :=
    (Xw.map fun l => (widenLetter (n + 1).le_succ l.1, l.2) : BraidWord (n + 2)) ++
      ([(e, false)] : BraidWord (n + 2))
  obtain ⟨v, hvdef⟩ : ∃ v : BraidWord (n + 1 + 1),
      v = u₁ ++ ((e, true) :: lw : BraidWord (n + 2)) := ⟨_, rfl⟩
  have hu₁ : ofWord u₁ = ιX * (σ e)⁻¹ := by
    show ofWord (List.append _ _ : BraidWord (n + 2)) = _
    rw [List.append_eq, ofWord_append, ofWord_cons, ofWord_nil, mul_one, hιX, ← hXw,
      ofWord_map_inclusion (n + 1).le_succ Xw (widenLetter _) fun _ => rfl]
    rfl
  have hv : ofWord v = ιX * outerLoop n u := by
    rw [hvdef, ofWord_append, ofWord_cons, hu₁, hlw]
    simp [mul_assoc]
  set N := r.natAbs
  set o := decide (0 ≤ r)
  have hN : (N : ℤ) * (if o then 1 else -1) = r := by
    simp only [N, o, decide_eq_true_eq]
    split_ifs <;> omega
  obtain ⟨t, ht⟩ := exists_addKinks_eq v o N
  have hle : n + 1 + 1 ≤ n + 1 + N + 1 := by omega
  set u₁' : BraidWord (n + 1 + N + 1) := u₁.map fun l => (widenLetter hle l.1, l.2) with hu₁'
  have hsplit : addKinks v o N = u₁' ++ ((widenLetter hle e, true) ::
      (lw.map fun l => (widenLetter hle l.1, l.2)) ++ t :) := by
    rw [ht, hvdef, hu₁']
    simp
  have hlen : u₁'.length < (addKinks v o N).length := by rw [hsplit]; simp
  set c₀ : Fin (addKinks v o N).length := ⟨u₁'.length, hlen⟩
  have hget : (addKinks v o N).get c₀ = (widenLetter hle e, true) := by
    rw [List.get_eq_getElem]
    simp [c₀, hsplit]
  have htake : (addKinks v o N).take c₀ = u₁' := by simp [c₀, hsplit]
  have htop : ∀ p, topOf (addKinks v o N) c₀ (Fin.castLE hle p) =
      Fin.castLE hle (toPerm ιX (Equiv.swap (left e) (right e) p)) := fun p => by
    rw [topOf, htake, hu₁', show ofWord (u₁.map fun l => (widenLetter hle l.1, l.2) : BraidWord _)
      = inclusion hle (ofWord u₁) from ofWord_map_inclusion hle _ _ fun _ => rfl,
      (toPerm_inclusion_apply hle _).1, hu₁, map_mul, map_inv, toPerm_σ, Equiv.swap_inv]
    rfl
  have hT : topOf (addKinks v o N) c₀ (left ((addKinks v o N).get c₀).1) =
      Fin.castLE hle (Fin.last (n + 1)) := by
    rw [hget, show left (widenLetter hle e) = Fin.castLE hle (left e) from Fin.ext rfl, htop,
      Equiv.swap_apply_left, show right e = Fin.last (n + 1) from Fin.ext rfl, hιX,
      toPerm_inclusion_last]
  have hR : topOf (addKinks v o N) c₀ (right ((addKinks v o N).get c₀).1) =
      Fin.castLE hle (toPerm X (Fin.last n)).castSucc := by
    rw [hget, show right (widenLetter hle e) = Fin.castLE hle (right e) from Fin.ext rfl, htop,
      Equiv.swap_apply_right, show left e = (Fin.last n).castSucc from Fin.ext rfl, hιX,
      toPerm_inclusion_castSucc]
  set a : Fin (n + 1 + N + 1) → ℤ := fun q => φ ⟨min (q : ℕ) (n + 1), by omega⟩ with hadef
  have haT : a (Fin.castLE hle (Fin.last (n + 1))) = r := congrArg φ (Fin.ext (by simp))
  have hvlast := toPerm_slideWord_last hv
  have ha : ∀ q, a (toPerm (ofWord (addKinks v o N)) q) = a q :=
    apply_min_toPerm_addKinks hvlast o (fun p => by rw [toPerm_slideWord hv]; exact hφ p) N
  have hJ := sameCycle_slideWord_last_iff hv o N
  have hs : ∀ q : Fin (n + 1 + N + 1), pairSizes (n + 1) q =
      if (toPerm (ofWord (addKinks v o N))).SameCycle (Fin.castLE hle (Fin.last (n + 1))) q
      then 2 else 1 := fun q => by
    rw [pairSizes, if_congr (hJ q) rfl rfl]
    split_ifs <;> omega
  -- the slide
  obtain ⟨c, hc1, hc2, hM⟩ := exists_presented_slide (addKinks v o N) c₀ _ _ hT hR a
    (by rw [crossingCount_slideWord_self hv o N, hN, haT]) _
    (crossingCount_slideWord_neighbour hv o N) (exists_drawn_slide _ c₀ (by rw [hget]) (by
      rw [hT, hR]
      exact (componentAt_slideWord_ne hv o N _).symm) a ha) ha (pairSizes (n + 1)) hs
  obtain ⟨col, ψ, hcol, hψ, ⟨P₀, hP₀⟩, hval, hcls⟩ := hM (n + 1 + 2 * N + 2) (by
    refine (Fin.sum_univ_add (a := n + 1) (b := N + 1) _).trans ?_
    rw [Finset.sum_congr rfl (g := fun _ => 1) fun q _ =>
        show pairSizes (n + 1) (Fin.castAdd (N + 1) q) = 1 from if_pos q.isLt,
      Finset.sum_congr rfl (g := fun _ => 2) fun q _ =>
        show pairSizes (n + 1) (Fin.natAdd (n + 1) q) = 2 from
          if_neg (Nat.not_lt.2 (Nat.le_add_right _ _))]
    simp
    omega)
  -- the letters
  set L₁ := blockLetters (Xw.map fun l => (widenLetter (n + 1).le_succ l.1, l.2) :
    BraidWord (n + 2)) (pairSizes (n + 1)) ++ [(n, false), (n + 1, false)] with hL₁
  have htakeL : blockLetters ((addKinks v o N).take c₀) (pairSizes (n + 1)) = L₁ := by
    rw [htake, hu₁', blockLetters_map_widenLetter, hL₁]
    exact (blockLetters_crossingWord Xw lw).1
  rw [htakeL] at hc1 hc2
  obtain ⟨Y, b, D, hYp, hDp, hED, hDr, hY⟩ := exists_lettersValue_erase hXw hlc L₁ hL₁ hc1 hc2 r
  set E := (L₁ ++ ([(n + 1, true), (n, true)] ++
    blockLetters lw (pairSizes (n + 1)))).eraseIdx c with hE
  have hcable : blockLetters v (pairSizes (n + 1)) = L₁ ++ ([(n + 1, true), (n, true)] ++
      blockLetters lw (pairSizes (n + 1))) := by
    rw [hvdef]; exact (blockLetters_crossingWord Xw lw).2
  have herase : (blockLetters (addKinks v o N) (pairSizes (n + 1))).eraseIdx c =
      E ++ doubledKinks (n + 1) o N := by
    rw [blockLetters_addKinks hvlast o N, hcable, List.eraseIdx_append_of_lt_length]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hEbound : ∀ x ∈ E, x.1 + 2 ≤ n + 1 + 2 := fun x hx => by
    rw [hE, ← hcable] at hx
    refine (add_two_le_of_mem_blockLetters (List.mem_of_mem_eraseIdx hx)).trans ?_
    rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl (g := fun _ => 1) fun q _ =>
      show pairSizes (n + 1) (Fin.castSucc q) = 1 from if_pos q.isLt]
    simp [pairSizes]
  rw [herase] at hcol hψ hcls
  have hstep := presented_doubledKinks hEbound o N 0 ψ hψ
  simp only [mul_zero, pow_zero, mul_one, zero_add] at hstep
  have htw : letterElement (n + 3) (n + 1, o) ^ (2 * N) = natGen (n + 3) (n + 1) ^ (2 * r) := by
    rw [← hN]
    cases o <;> simp [letterElement, ← zpow_natCast]
  -- the numbers
  set ψs : Fin (n + 1) → ℤ := fun p => slideFraming X u φ p.castSucc with hψsdef
  have hψs : ψs ∘ toPerm X = ψs := funext fun p => by
    have h₁ := slideFraming_sub_apply_toPerm X u φ p.castSucc
    have h₂ := hφ p.castSucc
    rw [hιX, toPerm_inclusion_castSucc] at h₂
    rw [toPerm_inclusion_castSucc] at h₁
    show slideFraming X u φ _ = slideFraming X u φ _
    linarith
  obtain ⟨hlow, hhigh⟩ := apply_of_slideBlocks hv o N (φ := φ) (by simpa using hφ) hle hval
  have hnums := comp_castLE_eq_snoc hEbound o N hcol (ψs := ψs) (r := r) hlow hhigh hP₀ b
    (by rw [show lettersValue (n + 1 + 2) E = D from hED, hDp, Equiv.Perm.mul_apply, hYp,
      show (⟨n, by omega⟩ : Fin (n + 3)) = Fin.castLE (by omega) (Fin.last n) from rfl,
      (toPerm_inclusion_apply (show n + 1 ≤ n + 3 by omega) X).1 (Fin.last n)]
        exact (toPerm X (Fin.last n)).isLt)
  set P := pairLoop n u * natGen (n + 2) n ^ (2 * r)
  have hP : toPerm P = 1 := by simp [P, toPerm_pairLoop, toPerm_natGen_zpow_two_mul]
  have hPb : Commute P (natGen (n + 2) n) :=
    (pairLoop_commute_natGen u).mul_left ((Commute.refl _).zpow_left _)
  have hfinal : slideFraming X u φ = Fin.snoc ψs r := funext fun p => by
    induction p using Fin.lastCases with
    | last => simp [slideFraming, hr]
    | cast p => simp [ψs]
  calc presented (ιX * pairLoop n u * natGen (n + 2) n ^ (2 * r)) (slideFraming X u φ)
      = presented (ιX * P) (Fin.snoc ψs r) := by rw [hfinal, mul_assoc]
    _ = presented (inclusion (show n + 1 ≤ n + 3 by omega) X * Y *
          (natGen (n + 3) n * natGen (n + 3) (n + 1) * inclusion (n + 2).le_succ P *
            (natGen (n + 3) n * natGen (n + 3) (n + 1))⁻¹))
          (ψ ∘ Fin.castLE (by omega)) := by
        rw [hnums, hY]
        cases b
        · exact (presented_pairBraid X P hP hPb ψs hψs r).symm
        · exact (presented_pairBraid' X P hP hPb ψs hψs r).symm
    _ = presented (lettersValue (n + 3) E * letterElement (n + 3) (n + 1, o) ^ (2 * N))
          (ψ ∘ Fin.castLE (by omega)) := by rw [hED, htw, hDr]
    _ = presented (ofWord (addKinks v o N)) a := (hcls.trans hstep).symm
    _ = presented (ofWord v) φ := presented_addKinks v o φ N
    _ = presented (ιX * outerLoop n u) φ := by rw [hv]

end Export.ClosureSurgery

end
