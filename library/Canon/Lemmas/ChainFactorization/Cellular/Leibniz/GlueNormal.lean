/-
Gluing and splitting in normalised values.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Classes
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Invariance
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Base

/-!
# Gluing and splitting in normalised values

In normalised values gluing a circle is the sum over the fillings of the circle, with one sign.
When a component is split first, the circle gets the two ends of the new node behind the last
slots before them, so that the fillings of the split list are the openings of those of the list.

* `ChainFactorization.CellList.signedSum_selfGlue_eq`: gluing.
* `ChainFactorization.CellList.signedSum_splitList_selfGlue`: splitting, then gluing.
-/

universe u v w

namespace ChainFactorization

open CellItem

variable {L : Type u} {K : Type v} [CommRing K] {M : Type w} [AddCommGroup M] [Module K M]
  {W CI OI OO : Type}

/-- The boundary step keeps the slots, if every slot has one end. -/
theorem boundaryStep_mem_of_ends_perm {g : List (CellItem L W CI OI OO)}
    (he : (g.flatMap CellItem.ends).Perm (itemSlots g)) {a : ℕ} (ha : a ∈ itemSlots g) :
    boundaryStep g a ∈ itemSlots g := by
  have hfix : ∀ b, b ∉ itemSlots g → boundaryStep g b = b := fun b hb => by
    rw [boundaryStep_apply, nextSlot_of_notMem hb, CellItem.oppositeEnd_eq,
      prod_formPerm_apply_of_notMem fun hm => hb (he.mem_iff.1 (by rwa [List.flatMap_def]))]
  by_contra hc
  exact hc (by rwa [(boundaryStep g).injective (hfix _ hc)])

/-- A sum over the items of two lists. -/
theorem itemSum_append {f : List (CellItem L W CI OI OO) → CellItem L W CI OI OO →
    List (CellItem L W CI OI OO) → M} (P A B : List (CellItem L W CI OI OO)) :
    itemSum f P (A ++ B) =
      itemSum (fun a x b => f a x (b ++ B)) P A + itemSum f (P ++ A) B := by
  induction A generalizing P with
  | nil => simp [itemSum]
  | cons x A ih => simp [itemSum, ih, add_assoc]

/-- A sum over items in which some items give nothing. -/
theorem itemSum_filter {f h : List (CellItem L W CI OI OO) → CellItem L W CI OI OO →
    List (CellItem L W CI OI OO) → M} (p : CellItem L W CI OI OO → Bool)
    {P l : List (CellItem L W CI OI OO)} (hf : ∀ A x B, l = A ++ x :: B → f (P ++ A) x B =
      if p x then h (P.filter p ++ A.filter p) x (B.filter p) else 0) :
    itemSum f P l = itemSum h (P.filter p) (l.filter p) := by
  induction l generalizing P with
  | nil => rfl
  | cons x l ih =>
    have e := hf [] x l rfl
    simp only [List.append_nil, List.filter_nil] at e
    have e' := ih (P := P ++ [x]) fun A y B hl => by
      have := hf (x :: A) y B (by simp [hl])
      cases hx : p x <;> simp [List.filter_append, hx] at this ⊢ <;> exact this
    rw [itemSum, e, e']
    cases hx : p x <;> simp [List.filter_append, hx, itemSum]

/-- Sums over fillings add up. -/
theorem fillSum_add {A E : Type*} (room : A → Bool) (C : List A) (r : List E)
    (G H : List (A × List E) → M) :
    fillSum room C r (fun P => G P + H P) = fillSum room C r G + fillSum room C r H := by
  simp only [fillSum, List.sum_map_add]

/-- Sums over fillings pass through sums over cuts. -/
theorem fillSum_cutSum {A E E' : Type*} (room : A → Bool) (C : List A) (r : List E) (w : List E')
    (G : List (A × List E) → List E' → List E' → List E' → M) :
    fillSum room C r (fun P => cutSum (G P) w) =
      cutSum (fun a b c => fillSum room C r fun P => G P a b c) w := by
  simp only [fillSum]
  induction fillings room C r with
  | nil => simp [cutSum, wordSum_zero]
  | cons P l ih => simp only [List.map_cons, List.sum_cons, cutSum_add, ih]

/-- Sums over fillings pass through sums over items. -/
theorem fillSum_itemSum {A E : Type*} (room : A → Bool) (C : List A) (r : List E)
    (h : List (A × List E) → List (CellItem L W CI OI OO) → CellItem L W CI OI OO →
      List (CellItem L W CI OI OO) → M) (P l : List (CellItem L W CI OI OO)) :
    fillSum room C r (fun bl => itemSum (h bl) P l) =
      itemSum (fun a x b => fillSum room C r fun bl => h bl a x b) P l := by
  induction l generalizing P with
  | nil => exact fillSum_eq_zero fun _ _ => rfl
  | cons x l ih => simp only [itemSum, fillSum_add, ih]

/-- The last slot of a word. -/
theorem getLast_map_fst {P : List (ℕ × Option L)} (h : P.map Prod.fst ≠ []) :
    (P.map Prod.fst).getLast h = lastSlot P := by
  obtain ⟨Q, z, rfl⟩ : ∃ Q z, P = Q ++ [z] :=
    ⟨_, _, (List.dropLast_append_getLast (fun e => h (by simp [e]))).symm⟩
  simp [lastSlot_append_singleton]

/-- The last slot of a word is one of its slots. -/
theorem lastSlot_mem {P : List (ℕ × Option L)} (h : P ≠ []) : lastSlot P ∈ P.map Prod.fst := by
  rw [← getLast_map_fst (by simpa using h : P.map Prod.fst ≠ [])]
  exact List.getLast_mem _

/-- The boundary step does not see the order of the items and the direction of an edge. -/
theorem boundaryStep_eq_of_perm {g g' : List (CellItem L W CI OI OO)} (h : g.Perm g')
    (hn : (itemSlots g).Nodup) (he : (g.flatMap CellItem.ends).Nodup) :
    boundaryStep g' = boundaryStep g := by
  rw [boundaryStep, boundaryStep, CellItem.nextSlot_eq, CellItem.nextSlot_eq,
    CellItem.oppositeEnd_eq, CellItem.oppositeEnd_eq,
    prod_formPerm_perm (h.map fun x => x.word.map Prod.fst) (by rwa [← itemSlots_eq_flatten]),
    prod_formPerm_perm (h.map CellItem.ends) (by rwa [← List.flatMap_def])]

/-- A scalar passes through a sum over items. -/
theorem smul_itemSum (a : K) {f : List (CellItem L W CI OI OO) → CellItem L W CI OI OO →
    List (CellItem L W CI OI OO) → M} (P l : List (CellItem L W CI OI OO)) :
    a • itemSum f P l = itemSum (fun A x B => a • f A x B) P l := by
  induction l generalizing P with
  | nil => simp [itemSum]
  | cons x l ih => simp [itemSum, ih]

/-- The last slot of a word with something at its end. -/
theorem lastSlot_append {P Q : List (ℕ × Option L)} (h : Q ≠ []) :
    lastSlot (P ++ Q) = lastSlot Q := by
  obtain ⟨Q', z, rfl⟩ : ∃ Q' z, Q = Q' ++ [z] :=
    ⟨_, _, (List.dropLast_append_getLast h).symm⟩
  rw [← List.append_assoc, lastSlot_append_singleton, lastSlot_append_singleton]

namespace CellList

variable {α β γ : OpenClosedBoundary L} {d : ℤ} {F : List (PairItem α β γ) → M}
  {c : Fin β.numClosed} {g pre post : List (PairItem α β γ)} {first : ℕ × Option L}
  {rest : List (ℕ × Option L)} {s : ℕ} {C : List ℕ}

/-- In a ready list the corners of a circle are its only circle list. -/
theorem IsGlueReady.circleCorners_eq_of_isCircleList (hr : IsGlueReady c g)
    (hs : s ∈ itemSlots g) (hC : IsCircleList (boundaryStep g) s C) : circleCorners g s = C := by
  have h := isCircleList_takeWhile (f := boundaryStep g) hs
    fun a ha => boundaryStep_mem_of_ends_perm hr.ends_perm ha
  rw [show (itemSlots g).length = (g.flatMap CellItem.word).length by simp [itemSlots]] at h
  exact IsCircleList.eq h hC

/-- **Gluing in normalised values**: the sum over the fillings of the circle. -/
theorem signedSum_selfGlue_eq (hg : g = pre ++ .annulus (.inr c) (first :: rest) :: post)
    (hs : (g.filterMap CellItem.closedInIndex).lookup (.inr c) = some s) (hr : IsGlueReady c g)
    (hC : IsCircleList (boundaryStep g) s C) :
    signedSum K F (selfGlue d c g) =
      paritySign K (markerParity (itemLetters d g) + glueParity d s pre g) •
        fillSum (hasRoom g) C rest (fun bl => normalValue K d F (insertCircle s first bl
          ((pre ++ post).filter fun x => (x.closedInIndex.map Prod.fst) != some (.inr c)))) := by
  have := lawfulBEq_sum (A := Fin α.numClosed) (B := Fin β.numClosed)
  subst hg
  set A : PairItem α β γ := .annulus (.inr c) (first :: rest) with hA
  have hclosed : CellItem.closedIn (.inr c) s ∈ pre ++ A :: post := by
    obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.1 hs
    obtain ⟨y, hy, hyv⟩ := List.mem_filterMap.1
      (show ((Sum.inr c : Fin α.numClosed ⊕ Fin β.numClosed), s) ∈ _ by rw [hl]; simp)
    cases y <;> simp [CellItem.closedInIndex] at hyv
    obtain ⟨rfl, rfl⟩ := hyv
    exact hy
  have hsg : s ∈ itemSlots (pre ++ A :: post) :=
    hr.ends_perm.mem_iff.1 (List.mem_flatMap.2 ⟨_, hclosed, by simp [CellItem.ends]⟩)
  have hcor := hr.circleCorners_eq_of_isCircleList hsg hC
  have hoff : ∀ x ∈ C, x ∉ (first :: rest).map Prod.fst :=
    fun x hx => hr.disjoint s _ hs (by simp [hA]) x (by rwa [hcor])
  have hsub : (pre ++ post).Sublist (pre ++ A :: post) :=
    (List.sublist_cons_self _ _).append_left pre
  have hn := hr.nodup_slots
  have hsR : s ∈ itemSlots (pre ++ post) := by
    obtain ⟨y, hy, hsy⟩ := mem_itemSlots.1 hsg
    refine mem_itemSlots.2 ⟨y, ?_, hsy⟩
    simp only [List.mem_append, List.mem_cons] at hy ⊢
    rcases hy with hy | rfl | hy
    exacts [.inl hy, absurd hsy (hoff s hC.self_mem), .inr hy]
  have hnR : (itemSlots (pre ++ post)).Nodup := hn.sublist ((hsub.flatMap _).map _)
  have hpre : ∀ y ∈ pre, y.annulusIndex ≠ some (.inr c) := fun y hy e => by
    have h := hr.nodup_annulus
    rw [List.filterMap_append, List.nodup_append] at h
    exact h.2.2 _ (List.mem_filterMap.2 ⟨y, hy, e⟩) _ (by simp [hA, CellItem.annulusIndex]) rfl
  have htake : (pre ++ A :: post).takeWhile (fun x => x.annulusIndex != some (.inr c)) = pre := by
    rw [List.takeWhile_append_of_pos fun y hy => (bne_some_inr _ _).2 (hpre y hy),
      List.takeWhile_cons_of_neg, List.append_nil]
    simp [(bne_some_inr_false _ _).2 (rfl : A.annulusIndex = some (.inr c))]
  have hitems := map_snd_glueClosed d (g₀ := pre ++ A :: post) (e := 0) (first := first)
    (rest := rest) (post := post) hs hpre (by rw [hcor]; exact hC.nodup)
    (fun x hx hm => hoff x (by rwa [← hcor]) (List.mem_cons_of_mem _ hm)) hnR
  simp only [hA] at hs hcor htake hn hsub hr hitems ⊢
  rw [selfGlue, if_pos hr]
  unfold glueClosed at hitems ⊢
  simp only [htake, List.drop_left, hs, hcor, zero_add, List.map_map,
    List.map_eq_map_iff] at hitems ⊢
  simp only [signedSum, fillSum, fillings, List.map_map, List.smul_sum]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  obtain ⟨hfit, hflat⟩ := mem_distributions.1 hp
  have hlen := length_of_mem_distributions hp
  rw [List.length_map] at hlen
  have hkeys : (C.zip p).map Prod.fst = C := List.map_fst_zip hlen.ge
  have hexp := glueExponent_eq (d := d) (c := Sum.inr c) (first := first) (rest := rest) (s := s)
    (blocks := C.zip p) hn hsR (by rw [hkeys]; exact hC.nodup) (fun b hb => ?_)
    (by rw [hkeys]; exact hoff) (by rw [List.flatMap_def, List.map_snd_zip hlen.le, hflat])
    (by rw [hkeys]; exact hC.self_mem)
  · have hmp : markerParity (itemLetters d (insertCircle s first (C.zip p) (pre ++ post))) =
        markerParity (itemLetters d (insertCircle s first (C.zip p) ((pre ++ post).filter fun x =>
          (x.closedInIndex.map Prod.fst) != some (.inr c)))) := by
      rw [← markerParity_filter (d := d) (insertCircle s first (C.zip p) (pre ++ post))
        (fun x => (x.closedInIndex.map Prod.fst) != some (.inr c)) fun x hx => ?_]
      · rw [insertCircle, insertCircle, List.filter_map]
        simp only [Function.comp_def, CellItem.closedInIndex_modifyWord]
      · cases x with
        | closedIn i a => simp [CellItem.word, CellItem.degree, cellDim, detCount]
        | _ => exact absurd hx Bool.noConfusion
    simp only [Function.comp_apply] at hitems ⊢
    rw [show ∀ e : ℤ, ((e.negOnePow : ℤ) : K) = sign K e from fun _ => rfl, hitems p hp,
      normalValue, smul_smul, ← paritySign_add, sign_eq_paritySign, hexp, hmp]
    congr 2
    ring
  · obtain ⟨x, B⟩ := b
    by_cases hx : hasRoom (pre ++ A :: post) x = true
    · obtain ⟨y, hy, hyx⟩ := List.any_eq_true.1 hx
      simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hyx
      obtain ⟨hst, z, hz, rfl⟩ := hyx
      have hzy : z.1 ∈ y.word.map Prod.fst := List.mem_map_of_mem hz
      refine .inr ⟨⟨y, ?_, hzy⟩, fun y' hy' hzy' => ?_⟩
      · simp only [List.mem_append, List.mem_cons] at hy ⊢
        rcases hy with hy | rfl | hy
        exacts [.inl hy, absurd hzy (hoff _ (List.of_mem_zip hb).1), .inr hy]
      · rw [eq_of_mem_word (by simpa [itemSlots, List.map_flatMap] using hn) (hsub.mem hy') hy
          hzy' hzy]
        exact hst
    · refine .inl (List.forall₂_zip hfit (a := hasRoom (pre ++ A :: post) x) ?_
        (by simpa using hx))
      rw [List.zip_map_left]
      exact List.mem_map.2 ⟨(x, B), hb, rfl⟩

/-- The items that stay when the boundary `c` is glued. -/
def offGlue (c : Fin β.numClosed) (y : PairItem α β γ) : Bool :=
  ((y.closedInIndex.map Prod.fst) != some (.inr c)) && (y.annulusIndex != some (.inr c))

/-- An item of another index stays if it is no closed boundary. -/
theorem offGlue_eq_true {y : PairItem α β γ} (h₁ : y.closedInIndex = none)
    (h₂ : y.annulusIndex ≠ some (.inr c)) : offGlue c y = true := by
  simp only [offGlue, h₁, Option.map_none, (bne_some_inr _ _).2 h₂, Bool.and_true]
  rfl

/-- Without the annulus only the closed boundary goes. -/
theorem filter_offGlue {pre post : List (PairItem α β γ)} {w : List (ℕ × Option L)}
    (h : ∀ y ∈ pre ++ post, y.annulusIndex ≠ some (.inr c)) :
    (pre ++ .annulus (.inr c) w :: post).filter (offGlue c) =
      (pre ++ post).filter fun x => (x.closedInIndex.map Prod.fst) != some (.inr c) := by
  have hA : offGlue c (.annulus (.inr c) w : PairItem α β γ) = false := by
    simp [offGlue, (bne_some_inr_false _ _).2 (rfl : (CellItem.annulus (.inr c) w :
      PairItem α β γ).annulusIndex = some (.inr c))]
  rw [List.filter_append, List.filter_cons, hA, if_neg Bool.false_ne_true, ← List.filter_append]
  exact List.filter_congr fun y hy => by simp [offGlue, (bne_some_inr _ _).2 (h y hy)]

/-- The parity of gluing depends on the markers and on the lines in front only. -/
theorem glueParity_congr {z pre' : List (PairItem α β γ)} {s : ℕ} (h2 : 2 ≤ s)
    (hp : (itemSlots z).Perm (0 :: 1 :: itemSlots g))
    (hpre : linesDegree (itemLetters d pre') = linesDegree (itemLetters d pre)) :
    glueParity d s pre' z = glueParity d s pre g := by
  have h0 : (0 : ℕ) < s ∧ 1 < s := ⟨by omega, by omega⟩
  rw [glueParity, glueParity, countBelow_perm hp, hp.length_eq, hpre]
  simp only [List.length_cons, countBelow, List.countP_cons, h0, decide_true, if_true]
  push_cast
  linear_combination (norm := (ring_nf; reduce_mod_char))

section Split

variable {R : List (PairItem α β γ)}
  (hg : g = pre ++ .annulus (.inr c) (first :: rest) :: post)
  (hs : (g.filterMap CellItem.closedInIndex).lookup (.inr c) = some s) (hr : IsGlueReady c g)
  (hR : R = (pre ++ post).filter fun x => (x.closedInIndex.map Prod.fst) != some (.inr c))
  (h : IsSplitGlue (.inr c) first rest (.inr c) s R C)

include hg hr in
theorem annulusIndex_ne_of_ready : ∀ y ∈ pre ++ post, y.annulusIndex ≠ some (.inr c) := by
  intro y hy e
  have hn := hr.nodup_annulus
  rw [hg, List.filterMap_append, List.filterMap_cons_some (show CellItem.annulusIndex
    (CellItem.annulus (.inr c) (first :: rest) : PairItem α β γ) = some (.inr c) from rfl),
    List.nodup_middle, List.nodup_cons] at hn
  exact hn.1 (by rw [← List.filterMap_append]; exact List.mem_filterMap.2 ⟨y, hy, e⟩)

include hg hs hr hR in
theorem perm_withCircle : g.Perm (withCircle (.inr c) first rest (.inr c) s R) := by
  subst hg hR
  have := lawfulBEq_sum (A := Fin α.numClosed) (B := Fin β.numClosed)
  refine List.perm_middle.trans (List.Perm.cons _ ?_)
  obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.1 hs
  obtain ⟨y, hy, hyv⟩ := List.mem_filterMap.1
    (show ((Sum.inr c : Fin α.numClosed ⊕ Fin β.numClosed), s) ∈ _ by rw [hl]; simp)
  cases y <;> simp [CellItem.closedInIndex] at hyv
  obtain ⟨rfl, rfl⟩ := hyv
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem (show _ ∈ pre ++ post by
    simpa only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] using hy)
  rw [hPQ, List.filter_append, List.filter_cons]
  have hn : (((pre ++ post).filterMap CellItem.closedInIndex).map Prod.fst).Nodup := by
    refine hr.nodup_closedIn.sublist ((List.Sublist.filterMap _ ?_).map _)
    exact (List.sublist_cons_self _ _).append_left pre
  rw [hPQ, List.filterMap_append, List.filterMap_cons_some (show CellItem.closedInIndex _ =
      some (Sum.inr c, _) from rfl), List.map_append, List.map_cons, List.nodup_middle,
    List.nodup_cons] at hn
  have hkeep : ∀ v ∈ P ++ Q, ((v.closedInIndex.map Prod.fst) != some (.inr c)) = true :=
    fun v hv => (bne_some_inr _ _).2 fun e => hn.1 (by
      rw [← List.map_append, ← List.filterMap_append, List.map_filterMap]
      exact List.mem_filterMap.2 ⟨v, hv, e⟩)
  rw [if_neg (by simp [CellItem.closedInIndex]),
    List.filter_eq_self.2 fun v hv => hkeep v (List.mem_append_left _ hv),
    List.filter_eq_self.2 fun v hv => hkeep v (List.mem_append_right _ hv)]
  exact List.perm_middle

include hg hs hr hR h in
/-- What the hypotheses say of the list itself. -/
theorem circle_facts : (∀ a ∈ itemSlots g, 2 ≤ a) ∧ IsWellFormed g ∧
    IsCircleList (boundaryStep g) s C ∧ (∀ x ∈ C, x ∈ itemSlots g ∧ hasRoom g x = hasRoom R x) := by
  have hp := perm_withCircle hg hs hr hR
  have hw : IsWellFormed g := h.wellFormed.perm hp.symm
  have he : boundaryStep g = boundaryStep (withCircle (.inr c) first rest (.inr c) s R) :=
    boundaryStep_eq_of_perm hp.symm h.wellFormed.nodup_slots h.wellFormed.nodup_ends
  have hperm : (itemSlots g).Perm (itemSlots (withCircle (.inr c) first rest (.inr c) s R)) :=
    (hp.flatMap_right _).map _
  have hC : IsCircleList (boundaryStep g) s C := by rw [he]; exact h.circle
  refine ⟨fun a ha => h.two_le a (hperm.mem_iff.1 ha), hw, hC, fun x hx => ⟨?_, ?_⟩⟩
  · exact hC.forall_mem (P := (· ∈ itemSlots g)) (hw.end_mem_slots
      (x := .closedIn (.inr c) s) (hp.mem_iff.2 (by simp)) (by simp [CellItem.ends]))
      (fun _ => hw.boundaryStep_mem) x hx
  · have hA : ((first :: rest).any fun z => decide (z.1 = x)) = false :=
      List.any_eq_false.2 fun z hz e => h.disjoint x hx (List.mem_map.2 ⟨z, hz, by simpa using e⟩)
    rw [hasRoom, hp.any_eq, hasRoom, List.any_cons, List.any_cons]
    rw [show (CellItem.annulus (.inr c) (first :: rest) : PairItem α β γ).word = first :: rest
      from rfl, hA]
    simp [CellItem.isStable]

include hg hs hr hR h in
/-- **A split list at the circle**: its slots, its circle and room there, and when it is ready. -/
theorem split_circle {x X Y : PairItem α β γ} {z Q : List (PairItem α β γ)} {a b : ℕ}
    {U V : List (ℕ × Option L)} {lb : Option L} (hab : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0)
    (hx : g.Perm (x :: Q)) (hz : z.Perm (X :: Y :: .edge 0 1 :: Q))
    (hitems : ∀ y ∈ [x, X, Y], y.closedInIndex = none ∧ y.ends = [] ∧ y.isStable = true)
    (hidx : ([X, Y].filterMap CellItem.annulusIndex).Perm ([x].filterMap CellItem.annulusIndex))
    (hU : U ≠ []) (hxw : x.word.map Prod.fst ~r (U ++ V).map Prod.fst)
    (hXw : X.word.map Prod.fst ~r U.map Prod.fst ++ [a])
    (hYw : Y.word.map Prod.fst ~r V.map Prod.fst ++ [b]) :
    (itemSlots z).Perm (0 :: 1 :: itemSlots g) ∧
      (z.filterMap CellItem.closedInIndex).lookup (.inr c) = some s ∧
      IsCircleList (boundaryStep z) s
        (refineAfter (lastSlot ((b, lb) :: V)) a (refineAfter (lastSlot U) b C)) ∧
      (∀ y, (y ∈ C → hasRoom z y = hasRoom R y) ∧
        (y ∈ (U ++ V).map Prod.fst ∨ y = a ∨ y = b → hasRoom z y = true)) ∧
      ((∀ w, CellItem.annulus (.inr c) w ∈ z →
          ∀ y ∈ refineAfter (lastSlot ((b, lb) :: V)) a (refineAfter (lastSlot U) b C),
            y ∉ w.map Prod.fst) → IsGlueReady c z) := by
  have := lawfulBEq_sum (A := Fin α.numClosed) (B := Fin β.numClosed)
  obtain ⟨h2, hw, hC, hroom⟩ := circle_facts hg hs hr hR h
  obtain ⟨hxc, hxe, hxs⟩ := hitems x (by simp)
  obtain ⟨hXc, hXe, hXs⟩ := hitems X (by simp)
  obtain ⟨hYc, hYe, hYs⟩ := hitems Y (by simp)
  have hslots : (itemSlots z).Perm (0 :: 1 :: itemSlots g) := by
    refine ((hz.flatMap_right _).map _).trans ?_
    refine List.Perm.trans ?_ ((((hx.flatMap_right _).map _).symm.cons 1).cons 0)
    simp only [List.flatMap_cons, List.map_append, CellItem.word, List.nil_append,
      ← List.cons_append]
    rw [← List.append_assoc]
    refine List.Perm.append_right _ ?_
    refine (hXw.perm.append hYw.perm).trans ((List.Perm.trans ?_ ((hxw.perm.symm.cons 1).cons 0)))
    rw [List.perm_iff_count]
    intro n
    simp only [List.map_append, List.count_append, List.count_cons, List.count_nil]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h01 : 0 ∉ itemSlots g ∧ 1 ∉ itemSlots g :=
    ⟨fun h => by simpa using h2 0 h, fun h => by simpa using h2 1 h⟩
  have hn : (itemSlots z).Nodup := by
    rw [hslots.nodup_iff]
    simp [h01, hr.nodup_slots]
  have hends : (z.flatMap CellItem.ends).Perm (itemSlots z) := by
    refine ((hz.flatMap_right _).trans ?_).trans hslots.symm
    simp only [List.flatMap_cons, hXe, hYe, List.nil_append, List.cons_append,
      show (CellItem.edge 0 1 : PairItem α β γ).ends = [0, 1] from rfl]
    refine ((List.Perm.cons 1 ?_).cons 0)
    simpa [hxe] using (hx.flatMap_right CellItem.ends).symm.trans hr.ends_perm
  have hnends := hends.nodup_iff.2 hn
  have hci : (z.filterMap CellItem.closedInIndex).Perm (g.filterMap CellItem.closedInIndex) := by
    refine (hz.filterMap _).trans (List.Perm.trans ?_ (hx.filterMap _).symm)
    simp [hxc, hXc, hYc, show (CellItem.edge 0 1 :
      PairItem α β γ).closedInIndex = none from rfl]
  have hlook : (z.filterMap CellItem.closedInIndex).lookup (.inr c) = some s := by
    rw [lookup_eq_of_perm hci ((hci.map _).nodup_iff.2 hr.nodup_closedIn), hs]
  have hai : (z.filterMap CellItem.annulusIndex).Perm (g.filterMap CellItem.annulusIndex) := by
    refine (hz.filterMap _).trans (List.Perm.trans ?_ (hx.filterMap _).symm)
    rw [show X :: Y :: CellItem.edge 0 1 :: Q = [X, Y] ++ CellItem.edge 0 1 :: Q from rfl,
      show x :: Q = [x] ++ Q from rfl, List.filterMap_append, List.filterMap_append,
      List.filterMap_cons_none (rfl : (CellItem.edge 0 1 : PairItem α β γ).annulusIndex = none)]
    exact hidx.append_right _
  have hstep : boundaryStep z = boundaryStep g * Equiv.swap (lastSlot U) b *
      Equiv.swap (lastSlot ((b, lb) :: V)) a := by
    have hU' : U.map Prod.fst ≠ [] := by simpa using hU
    have hflip : boundaryStep (X :: Y :: .edge 0 1 :: Q) =
        boundaryStep (X :: Y :: .edge a b :: Q) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · simp [boundaryStep, CellItem.nextSlot, CellItem.oppositeEnd, CellItem.word, CellItem.flip,
          Equiv.swap_comm]
    rw [← boundaryStep_eq_of_perm hz hn hnends, hflip]
    have hp : (X :: Y :: CellItem.edge 0 1 :: Q).flatMap CellItem.ends |>.Perm
        ((X :: Y :: CellItem.edge a b :: Q).flatMap CellItem.ends) := by
      simp only [List.flatMap_cons, hXe, hYe, List.nil_append, List.cons_append,
        show ∀ p q, (CellItem.edge p q : PairItem α β γ).ends = [p, q] from fun _ _ => rfl]
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [List.Perm.refl _, List.Perm.swap _ _ _]
    have e := boundaryStep_split (g := g) (z := X :: Y :: .edge a b :: Q) (rest := Q) (y := x)
      hx (List.Perm.refl _) hxe hXe hYe hU' (by simpa using hxw) hXw hYw
      (by
        have := ((hz.flatMap_right CellItem.word).map Prod.fst).nodup_iff.1 hn
        simpa [itemSlots, CellItem.word] using this)
      (hp.nodup_iff.1 ((hz.flatMap_right CellItem.ends).nodup_iff.1 hnends))
    rw [e, getLast_map_fst hU']
    congr 2
    exact (getLast_map_fst (P := (b, lb) :: V) (by simp)).trans rfl
  have ha2 : a ∉ itemSlots g ∧ b ∉ itemSlots g ∧ a ≠ b := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h01]
  have hb' : b ∉ C := fun hm => ha2.2.1 (hroom b hm).1
  have hkU : lastSlot U ∈ itemSlots g :=
    mem_itemSlots.2 ⟨x, hx.mem_iff.2 List.mem_cons_self, hxw.mem_iff.2 (by
      rw [List.map_append]; exact List.mem_append_left _ (lastSlot_mem hU))⟩
  have hcirc : IsCircleList (boundaryStep z) s
      (refineAfter (lastSlot ((b, lb) :: V)) a (refineAfter (lastSlot U) b C)) := by
    rw [hstep]
    refine (hC.refineAfter hb' (hw.boundaryStep_of_notMem ha2.2.1)).refineAfter ?_ ?_
    · rw [mem_refineAfter]
      rintro (hm | ⟨e, -⟩)
      exacts [ha2.1 (hroom a hm).1, ha2.2.2 e]
    · rw [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (fun e : a = lastSlot U => ha2.1 (e ▸ hkU)) ha2.2.2,
        hw.boundaryStep_of_notMem ha2.1]
  have hany : ∀ (w : List (ℕ × Option L)) (y : ℕ),
      (w.any fun z => decide (z.1 = y)) = decide (y ∈ w.map Prod.fst) := fun w y => by
    induction w with
    | nil => simp
    | cons v w ih =>
      rw [List.any_cons, ih]
      by_cases e : v.1 = y <;> simp [e, Ne.symm]
  have hsplit : ∀ y, hasRoom z y = (decide (y ∈ X.word.map Prod.fst ∨ y ∈ Y.word.map Prod.fst) ||
      hasRoom Q y) ∧ hasRoom g y = (decide (y ∈ x.word.map Prod.fst) || hasRoom Q y) := fun y => by
    simp only [hasRoom, hz.any_eq, hx.any_eq, List.any_cons, hxs, hXs, hYs, hany, Bool.true_and,
      show (CellItem.edge 0 1 : PairItem α β γ).isStable = false from rfl, Bool.false_and,
      Bool.false_or, Bool.decide_or, Bool.or_assoc, and_self]
  have hmem : ∀ y, y ∈ (U ++ V).map Prod.fst ∨ y = a ∨ y = b ↔
      (y ∈ X.word.map Prod.fst ∨ y ∈ Y.word.map Prod.fst) := fun y => by
    simp only [hXw.mem_iff, hYw.mem_iff, List.map_append, List.mem_append, List.mem_singleton,
      or_assoc, or_left_comm, or_comm]
  refine ⟨hslots, hlook, hcirc, fun y => ⟨fun hy => ?_, fun hy => ?_⟩, fun hdis => ?_⟩
  · rw [← (hroom y hy).2, (hsplit y).1, (hsplit y).2, decide_eq_decide.2 ((hmem y).symm.trans ?_)]
    rw [hxw.mem_iff]
    exact ⟨fun hh => hh.resolve_right fun e => by
      rcases e with rfl | rfl
      exacts [ha2.1 (hroom _ hy).1, ha2.2.1 (hroom _ hy).1], Or.inl⟩
  · rw [(hsplit y).1, decide_eq_true ((hmem y).1 hy), Bool.true_or]
  · refine ⟨hn, hends, hai.nodup_iff.2 hr.nodup_annulus, (hci.map _).nodup_iff.2 hr.nodup_closedIn,
      fun s' w hs' hw' y hy => hdis w hw' y ?_⟩
    obtain rfl := Option.some.inj (hlook.symm.trans hs')
    have hsz : s ∈ itemSlots z := hslots.mem_iff.2 (by simp [(hroom s hC.self_mem).1])
    have hcc := isCircleList_takeWhile (f := boundaryStep z) hsz
      fun a ha => boundaryStep_mem_of_ends_perm hends ha
    rw [show (itemSlots z).length = (z.flatMap CellItem.word).length by simp [itemSlots]] at hcc
    rwa [← IsCircleList.eq hcc hcirc]

end Split

/-- Gluing a ready list, in normalised values on both sides. -/
theorem normalValue_selfGlue {z pre' post' : List (PairItem α β γ)}
    (hz : z = pre' ++ .annulus (.inr c) (first :: rest) :: post') (hr : IsGlueReady c z)
    (hs : (z.filterMap CellItem.closedInIndex).lookup (.inr c) = some s)
    (hC : IsCircleList (boundaryStep z) s C) :
    normalValue K d (fun z => signedSum K F (selfGlue d c z)) z =
      paritySign K (glueParity d s pre' z) • fillSum (hasRoom z) C rest
        (fun bl => normalValue K d F (insertCircle s first bl (z.filter (offGlue c)))) := by
  have hf : z.filter (offGlue c) = (pre' ++ post').filter
      fun x => (x.closedInIndex.map Prod.fst) != some (.inr c) := by
    conv_lhs => rw [hz]
    exact filter_offGlue (annulusIndex_ne_of_ready hz hr)
  rw [normalValue, signedSum_selfGlue_eq hz hs hr hC, hf, smul_smul, ← paritySign_add, ← add_assoc,
    CharTwo.add_self_eq_zero, zero_add]

section Steps

variable {R : List (PairItem α β γ)}
  (hg : g = pre ++ .annulus (.inr c) (first :: rest) :: post)
  (hs : (g.filterMap CellItem.closedInIndex).lookup (.inr c) = some s) (hr : IsGlueReady c g)
  (hR : R = (pre ++ post).filter fun x => (x.closedInIndex.map Prod.fst) != some (.inr c))
  (h : IsSplitGlue (.inr c) first rest (.inr c) s R C)
  {A B : List (PairItem α β γ)} {x X Y stay D : PairItem α β γ} {a b : ℕ}
  {U V : List (ℕ × Option L)} {lb : Option L}

include hg hs hr hR h in
/-- **Splitting an item off the glued annulus, then gluing.** -/
theorem normalValue_split_regular (hab : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0)
    (hx : g = A ++ x :: B) (hxc : x.annulusIndex ≠ some (.inr c))
    (hXY : [X, Y].Perm [stay, D]) (hstay : stay.annulusIndex = x.annulusIndex)
    (hD : D.annulusIndex = none)
    (hitems : ∀ y ∈ [x, stay, D], y.closedInIndex = none ∧ y.ends = [] ∧ y.isStable = true)
    (hline : linesDegree (stay.letters d) = linesDegree (x.letters d))
    (hU : U ≠ []) (hxw : x.word.map Prod.fst ~r (U ++ V).map Prod.fst)
    (hXw : X.word.map Prod.fst ~r U.map Prod.fst ++ [a])
    (hYw : Y.word.map Prod.fst ~r V.map Prod.fst ++ [b]) :
    normalValue K d (fun z => signedSum K F (selfGlue d c z))
        (splitAtEnd A B [stay, D, .edge 0 1]) =
      paritySign K (glueParity d s pre g) • fillSum (hasRoom R) C rest
        (openSum (lastSlot U) b (openSum (lastSlot ((b, lb) :: V)) a fun bl =>
          normalValue K d F (insertCircle s first bl
            (splitAtEnd (A.filter (offGlue c)) (B.filter (offGlue c))
              [stay, D, .edge 0 1])))) := by
  obtain ⟨h2, hw, hC, hroom⟩ := circle_facts hg hs hr hR h
  have hgp : g.Perm (x :: (A ++ B)) := hx ▸ List.perm_middle
  have hzp : (splitAtEnd A B [stay, D, .edge 0 1]).Perm (X :: Y :: .edge 0 1 :: (A ++ B)) := by
    refine List.Perm.trans ?_ (hXY.symm.append_right (CellItem.edge 0 1 :: (A ++ B)))
    simp only [splitAtEnd, List.cons_append, List.nil_append, List.append_assoc]
    refine List.perm_middle.trans (List.Perm.cons _ ?_)
    rw [← List.append_assoc]
    exact List.perm_append_comm
  have hsub : ∀ y ∈ [x, X, Y], y ∈ [x, stay, D] := fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hXY.mem_iff.1 hy)
  obtain ⟨hslots, hlook, hcirc, hroomz, hready⟩ := split_circle hg hs hr hR h (lb := lb) hab hgp
    hzp (fun y hy => hitems y (hsub y hy)) ((hXY.filterMap _).trans (.of_eq (by
      cases e : x.annulusIndex <;> simp [hstay, hD, e]))) hU hxw hXw hYw
  have hab2 : a < 2 ∧ b < 2 := by omega
  have hnC : a ∉ C ∧ b ∉ C ∧ a ≠ b :=
    ⟨fun hm => absurd (h2 a (hroom a hm).1) (by omega),
      fun hm => absurd (h2 b (hroom b hm).1) (by omega), by omega⟩
  have hk₁ : lastSlot U ∈ (U ++ V).map Prod.fst := by
    rw [List.map_append]
    exact List.mem_append_left _ (lastSlot_mem hU)
  have hk₂ : lastSlot ((b, lb) :: V) ∈ (U ++ V).map Prod.fst ∨
      lastSlot ((b, lb) :: V) = a ∨ lastSlot ((b, lb) :: V) = b := by
    rcases List.mem_cons.1 (by simpa using lastSlot_mem (List.cons_ne_nil (b, lb) V) :
      lastSlot ((b, lb) :: V) ∈ b :: V.map Prod.fst) with e | e
    · exact .inr (.inr e)
    · exact .inl (by rw [List.map_append]; exact List.mem_append_right _ e)
  -- the split list is ready
  have hready' : IsGlueReady c (splitAtEnd A B [stay, D, .edge 0 1]) := hready fun w hw' y hy => by
    have hwg : CellItem.annulus (.inr c) w ∈ g := by
      have hmem : (CellItem.annulus (.inr c) w : PairItem α β γ) ∈ A ++ B ∨
          CellItem.annulus (.inr c) w = stay ∨ CellItem.annulus (.inr c) w = D := by
        simp only [splitAtEnd, List.mem_append, List.mem_cons, List.not_mem_nil, reduceCtorEq,
          or_false] at hw' ⊢
        rcases hw' with (hm | hm | hm) | hm
        exacts [.inl (.inl hm), .inr (.inl hm), .inl (.inr hm), .inr (.inr hm)]
      rcases hmem with hm | hm | hm
      · exact hgp.mem_iff.2 (List.mem_cons_of_mem _ hm)
      · exact absurd (hstay.symm.trans (congrArg CellItem.annulusIndex hm.symm)) hxc
      · exact absurd (hD.symm.trans (congrArg CellItem.annulusIndex hm.symm)) (by simp
          [CellItem.annulusIndex])
    obtain rfl : w = first :: rest := by
      rw [hg, List.mem_append, List.mem_cons] at hwg
      rcases hwg with hm | hm | hm
      · exact absurd rfl (annulusIndex_ne_of_ready hg hr _ (List.mem_append_left _ hm))
      · simpa using hm
      · exact absurd rfl (annulusIndex_ne_of_ready hg hr _ (List.mem_append_right _ hm))
    intro hm
    have hyg : y ∈ itemSlots g := mem_itemSlots.2 ⟨_, hwg, hm⟩
    simp only [mem_refineAfter] at hy
    rcases hy with (hy | ⟨rfl, -⟩) | ⟨rfl, -⟩
    exacts [h.disjoint y hy hm, absurd (h2 _ hyg) (by omega), absurd (h2 _ hyg) (by omega)]
  -- where the glued annulus stands
  obtain ⟨pre', post', hz, hpre⟩ : ∃ pre' post', splitAtEnd A B [stay, D, .edge 0 1] =
      pre' ++ .annulus (.inr c) (first :: rest) :: post' ∧
        linesDegree (itemLetters d pre') = linesDegree (itemLetters d pre) := by
    rcases exists_split_of_append_eq (hx.symm.trans hg) with ⟨Q, rfl, -⟩ | ⟨Q, rfl, hQ⟩
    · exact ⟨pre, Q ++ stay :: B ++ [D, .edge 0 1], by simp [splitAtEnd], rfl⟩
    · cases Q with
      | nil =>
        obtain ⟨rfl, -⟩ := List.cons.inj hQ
        exact absurd rfl hxc
      | cons x' Q =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hQ
        refine ⟨A ++ stay :: Q, post ++ [D, .edge 0 1], by simp [splitAtEnd], ?_⟩
        simp only [itemLetters_append, itemLetters_cons, linesDegree_append, hline]
  have hfilter : (splitAtEnd A B [stay, D, .edge 0 1]).filter (offGlue c) =
      splitAtEnd (A.filter (offGlue c)) (B.filter (offGlue c)) [stay, D, .edge 0 1] := by
    simp only [splitAtEnd, List.filter_append, List.filter_cons, List.filter_nil,
      offGlue_eq_true (c := c) (hitems stay (by simp)).1 (hstay ▸ hxc),
      offGlue_eq_true (c := c) (hitems D (by simp)).1 (by rw [hD]; simp),
      offGlue_eq_true (c := c) (y := CellItem.edge 0 1) rfl (by simp [CellItem.annulusIndex]),
      if_true]
  have hnd₁ : (refineAfter (lastSlot U) b C).Nodup := nodup_refineAfter hC.nodup hnC.2.1
  rw [normalValue_selfGlue hz hready' hlook hcirc, hfilter,
    glueParity_congr (h2 s (hroom s hC.self_mem).1) hslots hpre,
    fillSum_refineAfter hnd₁ (fun _ => (hroomz _).2 hk₂) ((hroomz a).2 (.inr (.inl rfl))),
    fillSum_refineAfter hC.nodup (fun _ => (hroomz _).2 (.inl hk₁))
      ((hroomz b).2 (.inr (.inr rfl))),
    fillSum_room_congr (fun y hy => (hroomz y).1 hy)]

include hg hs hr hR h in
/-- **Splitting the glued annulus, then gluing.** -/
theorem normalValue_split_annulus {first' : ℕ × Option L} {rest' : List (ℕ × Option L)}
    (hab : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0)
    (hXY : [X, Y].Perm [.annulus (.inr c) (first' :: rest'), D]) (hD : D.annulusIndex = none)
    (hitems : D.closedInIndex = none ∧ D.ends = [] ∧ D.isStable = true)
    (hU : U ≠ []) (hxw : (first :: rest).map Prod.fst ~r (U ++ V).map Prod.fst)
    (hXw : X.word.map Prod.fst ~r U.map Prod.fst ++ [a])
    (hYw : Y.word.map Prod.fst ~r V.map Prod.fst ++ [b]) :
    normalValue K d (fun z => signedSum K F (selfGlue d c z))
        (splitAtEnd pre post [.annulus (.inr c) (first' :: rest'), D, .edge 0 1]) =
      paritySign K (glueParity d s pre g) • fillSum (hasRoom R) C rest'
        (fun bl => normalValue K d F (insertCircle s first' bl (R ++ [D, .edge 0 1]))) := by
  obtain ⟨h2, hw, hC, hroom⟩ := circle_facts hg hs hr hR h
  set stay : PairItem α β γ := .annulus (.inr c) (first' :: rest') with hstay
  set x : PairItem α β γ := .annulus (.inr c) (first :: rest) with hx
  have hgp : g.Perm (x :: (pre ++ post)) := hg ▸ List.perm_middle
  have hzp : (splitAtEnd pre post [stay, D, .edge 0 1]).Perm
      (X :: Y :: .edge 0 1 :: (pre ++ post)) := by
    refine List.Perm.trans ?_ (hXY.symm.append_right (CellItem.edge 0 1 :: (pre ++ post)))
    simp only [splitAtEnd, List.cons_append, List.nil_append, List.append_assoc]
    refine List.perm_middle.trans (List.Perm.cons _ ?_)
    rw [← List.append_assoc]
    exact List.perm_append_comm
  have hall : ∀ y ∈ [x, X, Y], y.closedInIndex = none ∧ y.ends = [] ∧ y.isStable = true := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨rfl, rfl, rfl⟩
    · rcases List.mem_cons.1 (hXY.mem_iff.1 hy) with rfl | hy
      · exact ⟨rfl, rfl, rfl⟩
      · rwa [List.mem_singleton.1 hy]
  obtain ⟨hslots, hlook, hcirc, hroomz, hready⟩ := split_circle hg hs hr hR h (lb := none)
    (U := U) (V := V) hab hgp hzp hall ((hXY.filterMap _).trans (.of_eq (by
      rw [hstay, hx, List.filterMap_cons, List.filterMap_cons_none hD]; rfl))) hU hxw hXw hYw
  -- the circle keeps away from the cuts
  have hoff : ∀ n, n ∈ (U ++ V).map Prod.fst ∨ n = a ∨ n = b → n ∉ C := fun n hn hm => by
    rcases hn with hn | rfl | rfl
    exacts [h.disjoint n hm (hxw.mem_iff.2 hn), absurd (h2 _ (hroom _ hm).1) (by omega),
      absurd (h2 _ (hroom _ hm).1) (by omega)]
  have hk₁ : lastSlot U ∉ C := hoff _ (.inl (by
    rw [List.map_append]; exact List.mem_append_left _ (lastSlot_mem hU)))
  have hk₂ : lastSlot ((b, none) :: V) ∉ C := hoff _ (by
    rcases List.mem_cons.1 (by simpa using lastSlot_mem (List.cons_ne_nil (b, none) V) :
      lastSlot ((b, (none : Option L)) :: V) ∈ b :: V.map Prod.fst) with e | e
    · exact .inr (.inr e)
    · exact .inl (by rw [List.map_append]; exact List.mem_append_right _ e))
  rw [refineAfter_of_notMem hk₁, refineAfter_of_notMem hk₂] at hcirc hready
  have hne := annulusIndex_ne_of_ready hg hr
  have hready' : IsGlueReady c (splitAtEnd pre post [stay, D, .edge 0 1]) :=
    hready fun w hw' y hy hm => hoff y (by
      have he : (CellItem.annulus (.inr c) w : PairItem α β γ) = stay := by
        simp only [splitAtEnd, List.mem_append, List.mem_cons, List.not_mem_nil, reduceCtorEq,
          or_false] at hw'
        rcases hw' with (hm | hm | hm) | hm
        · exact absurd rfl (hne _ (List.mem_append_left _ hm))
        · exact hm
        · exact absurd rfl (hne _ (List.mem_append_right _ hm))
        · rw [← hm] at hD
          simp [CellItem.annulusIndex] at hD
      obtain rfl : w = first' :: rest' := by simpa [hstay] using he
      rcases List.mem_cons.1 (hXY.mem_iff.2 List.mem_cons_self : stay ∈ [X, Y]) with e | e
      · have := hXw.mem_iff.1 (show y ∈ X.word.map Prod.fst by rw [← e]; exact hm)
        simp only [List.map_append, List.mem_append, List.mem_singleton] at this ⊢
        tauto
      · have := hYw.mem_iff.1 (show y ∈ Y.word.map Prod.fst by
          rw [← List.mem_singleton.1 e]; exact hm)
        simp only [List.map_append, List.mem_append, List.mem_singleton] at this ⊢
        tauto) hy
  have hz : splitAtEnd pre post [stay, D, .edge 0 1] =
      pre ++ .annulus (.inr c) (first' :: rest') :: (post ++ [D, .edge 0 1]) := by
    simp [splitAtEnd, hstay]
  have hfilter : (splitAtEnd pre post [stay, D, .edge 0 1]).filter (offGlue c) =
      R ++ [D, .edge 0 1] := by
    have hD' : offGlue c D = true := offGlue_eq_true hitems.1 (by rw [hD]; simp)
    have he : offGlue c (CellItem.edge 0 1 : PairItem α β γ) = true :=
      offGlue_eq_true rfl (by simp [CellItem.annulusIndex])
    rw [splitAtEnd, List.filter_append, filter_offGlue hne, ← hR]
    simp [hD', he]
  rw [normalValue_selfGlue hz hready' hlook hcirc, hfilter,
    glueParity_congr (h2 s (hroom s hC.self_mem).1) hslots rfl,
    fillSum_room_congr (fun y hy => (hroomz y).1 hy)]

include hg hs hr hR h in
/-- The splittings of an item off the glued annulus. -/
theorem splitValue_selfGlue {A B : List (PairItem α β γ)} {x : PairItem α β γ}
    (hx : g = A ++ x :: B) (hxc : x.annulusIndex ≠ some (.inr c)) :
    splitValue K d (fun z => signedSum K F (selfGlue d c z)) A x B =
      if offGlue c x then paritySign K (glueParity d s pre g) • fillSum (hasRoom R) C rest
        (fun bl => regularTerm K d F s first bl (A.filter (offGlue c)) x (B.filter (offGlue c)))
      else 0 := by
  have hrot : ∀ P Bk Q : List (ℕ × Option L),
      (P ++ (Bk ++ Q)).map Prod.fst ~r (Q ++ P ++ Bk).map Prod.fst := fun P Bk Q => by
    rw [← List.append_assoc, List.append_assoc Q]
    exact (List.isRotated_append (l := P ++ Bk) (l' := Q)).map _
  cases x with
  | disc w =>
    rw [if_pos (offGlue_eq_true rfl hxc), splitValue]
    simp only [regularTerm, fillSum_cutSum, smul_cutSum]
    refine cutSum_congr fun P Bk Q hw => ?_
    subst hw
    by_cases hc : CutCond (2 ≤ ·) P Bk Q
    · simp only [if_pos hc]
      have hl := hc.2.2
      have hb := hc.2.1
      rw [← lastSlot_append (P := Q) hc.1]
      refine normalValue_split_regular hg hs hr hR h (.inl ⟨rfl, rfl⟩) hx hxc (List.Perm.refl _)
        rfl rfl ?_ ?_ (by simp [hc.1]) (hrot P Bk Q) ?_ ?_
      · simp [CellItem.closedInIndex, CellItem.ends, CellItem.isStable]
        omega
      · rw [linesDegree_letters, linesDegree_letters]
        simp only [CellItem.degree, cellDim, detCount, CellItem.word]
        rw [Nat.cast_sub (by simp; omega), Nat.cast_sub (by simp; omega)]
        simp only [List.length_append, List.length_cons]
        push_cast
        ring
      · simp only [CellItem.word, List.map_append, List.map_cons]
        rw [List.append_cons, List.append_assoc (Q.map Prod.fst)]
        exact List.isRotated_append
      · simp [CellItem.word, List.IsRotated.refl]
    · simp only [if_neg hc]
      rw [fillSum_eq_zero fun _ _ => rfl, smul_zero]
  | annulus i w =>
    rw [if_pos (offGlue_eq_true rfl hxc), splitValue]
    simp only [regularTerm, fillSum_add, fillSum_cutSum, smul_add, smul_cutSum]
    refine congrArg₂ (· + ·) (cutSum_congr fun P Bk Q hw => ?_) (cutSum_congr fun P Bk Q hw => ?_)
    · subst hw
      by_cases hc : CutCond (fun _ => True) P Bk Q
      · simp only [if_pos hc]
        have hb := hc.2.1
        rw [← lastSlot_append (P := Q) hc.1]
        refine normalValue_split_regular hg hs hr hR h (.inl ⟨rfl, rfl⟩) hx hxc (List.Perm.refl _)
          rfl rfl ?_ ?_ (by simp [hc.1]) (hrot P Bk Q) ?_ ?_
        · simp [CellItem.closedInIndex, CellItem.ends, CellItem.isStable]
          omega
        · rw [linesDegree_letters, linesDegree_letters]
          simp [CellItem.degree, cellDim, detCount, CellItem.word]
        · simp only [CellItem.word, List.map_append, List.map_cons]
          rw [List.append_cons, List.append_assoc (Q.map Prod.fst)]
          exact List.isRotated_append
        · simp [CellItem.word, List.IsRotated.refl]
      · simp only [if_neg hc]
        rw [fillSum_eq_zero fun _ _ => rfl, smul_zero]
    · subst hw
      by_cases hc : WrapCond P Bk Q
      · simp only [if_pos hc]
        have hl := hc.2
        rw [← lastSlot_append (P := Q) hc.1]
        refine normalValue_split_regular hg hs hr hR h (.inr ⟨rfl, rfl⟩) hx hxc
          (List.Perm.swap _ _ _) rfl rfl ?_ ?_ (by simp [hc.1]) (hrot P Bk Q) ?_ ?_
        · simp [CellItem.closedInIndex, CellItem.ends, CellItem.isStable]
          omega
        · rw [linesDegree_letters, linesDegree_letters]
          simp [CellItem.degree, cellDim, detCount, CellItem.word]
        · simp [CellItem.word, List.IsRotated.refl]
        · simpa [CellItem.word, List.append_assoc] using
            List.isRotated_append (l := [0]) (l' := Bk.map Prod.fst)
      · simp only [if_neg hc]
        rw [fillSum_eq_zero fun _ _ => rfl, smul_zero]
  | _ =>
    simp only [splitValue, regularTerm]
    rw [fillSum_eq_zero fun _ _ => rfl, smul_zero, ite_self]

end Steps

open Classical in
/-- **Splitting, then gluing, in normalised values.** -/
theorem signedSum_splitList_selfGlue (hF : IsGlueInvariant (K := K) d F)
    (hg : g = pre ++ .annulus (.inr c) (first :: rest) :: post)
    (hs : (g.filterMap CellItem.closedInIndex).lookup (.inr c) = some s) (hr : IsGlueReady c g)
    {R : List (PairItem α β γ)}
    (hR : R = (pre ++ post).filter fun x => (x.closedInIndex.map Prod.fst) != some (.inr c))
    (h : IsSplitGlue (.inr c) first rest (.inr c) s R C) :
    signedSum K (fun z => signedSum K F (selfGlue d c z)) (splitList d g) =
      paritySign K ((itemsDegree d g : ZMod 2) + markerParity (itemLetters d g) +
          glueParity d s pre g) •
        (fillSum (hasRoom R) C rest (fun bl => itemSum (regularTerm K d F s first bl) [] R) +
          cutSum (fun P B Q => if CutCond (fun _ => True) P B Q then
            fillSum (hasRoom R) C (P ++ (0, lastBrane B) :: Q).tail (fun bl =>
              normalValue K d F (insertCircle s first bl
                (R ++ [.disc (B ++ [(1, lastBrane P)]), .edge 0 1]))) else 0) (first :: rest) +
          cutSum (fun P B Q => if WrapCond P B Q then
            fillSum (hasRoom R) C B (fun bl =>
              normalValue K d F (insertCircle s (0, lastBrane P) bl
                (R ++ [.disc (Q ++ P ++ [(1, lastBrane (P ++ B))]), .edge 0 1]))) else 0)
            (first :: rest)) := by
  obtain ⟨h2, -, -, -⟩ := circle_facts hg hs hr hR h
  rw [signedSum_splitList_eq (hF.signedSum_selfGlue c).toIsLocalInvariant g hr.nodup_slots h2,
    paritySign_add (K := K) (_ + _) (glueParity d s pre g), mul_smul]
  congr 1
  have hne := annulusIndex_ne_of_ready hg hr
  have hsplit := fun (A B : List (PairItem α β γ)) x => splitValue_selfGlue (K := K) (d := d)
    (F := F) hg hs hr hR h (A := A) (B := B) (x := x)
  have hRf : R = pre.filter (offGlue c) ++ post.filter (offGlue c) := by
    rw [← List.filter_append, hR]
    exact List.filter_congr fun y hy => by simp [offGlue, (bne_some_inr _ _).2 (hne y hy)]
  have hA : offGlue c (.annulus (.inr c) (first :: rest) : PairItem α β γ) = false := by
    simp [offGlue, (bne_some_inr_false _ _).2 (rfl : (CellItem.annulus (.inr c) (first :: rest) :
      PairItem α β γ).annulusIndex = some (.inr c))]
  rw [fillSum_itemSum, smul_add, smul_add, smul_itemSum, hRf, itemSum_append]
  conv_lhs => rw [hg, itemSum_append]
  rw [itemSum, ← hRf]
  have hpre : itemSum (fun a x b => splitValue K d (fun z => signedSum K F (selfGlue d c z)) a x
        (b ++ .annulus (.inr c) (first :: rest) :: post)) [] pre =
      itemSum (fun a x b => paritySign K (glueParity d s pre g) • fillSum (hasRoom R) C rest
        fun bl => regularTerm K d F s first bl a x (b ++ post.filter (offGlue c))) []
        (pre.filter (offGlue c)) :=
    itemSum_filter _ (P := []) fun A x B hl => by
      rw [List.nil_append, hsplit A (B ++ .annulus (.inr c) (first :: rest) :: post) x
        (by simp [hg, hl]) (hne x (by simp [hl]))]
      simp [List.filter_append, hA]
  have hpost : itemSum (splitValue K d fun z => signedSum K F (selfGlue d c z))
        (pre ++ [.annulus (.inr c) (first :: rest)]) post =
      itemSum (fun a x b => paritySign K (glueParity d s pre g) • fillSum (hasRoom R) C rest
        fun bl => regularTerm K d F s first bl a x b) (pre.filter (offGlue c))
        (post.filter (offGlue c)) := by
    refine (itemSum_filter (offGlue c) (P := pre ++ [.annulus (.inr c) (first :: rest)])
      (h := fun a x b => paritySign K (glueParity d s pre g) • fillSum (hasRoom R) C rest
        fun bl => regularTerm K d F s first bl a x b) fun A x B hl => ?_).trans ?_
    swap
    · simp [List.filter_append, hA]
    · refine (hsplit _ B x (by simp [hg, hl]) (hne x (by simp [hl]))).trans ?_
      simp only [List.filter_append]
  have hann : splitValue K d (fun z => signedSum K F (selfGlue d c z)) pre
        (.annulus (.inr c) (first :: rest)) post =
      paritySign K (glueParity d s pre g) •
          cutSum (fun P B Q => if CutCond (fun _ => True) P B Q then
            fillSum (hasRoom R) C (P ++ (0, lastBrane B) :: Q).tail (fun bl =>
              normalValue K d F (insertCircle s first bl
                (R ++ [.disc (B ++ [(1, lastBrane P)]), .edge 0 1]))) else 0) (first :: rest) +
        paritySign K (glueParity d s pre g) •
          cutSum (fun P B Q => if WrapCond P B Q then
            fillSum (hasRoom R) C B (fun bl =>
              normalValue K d F (insertCircle s (0, lastBrane P) bl
                (R ++ [.disc (Q ++ P ++ [(1, lastBrane (P ++ B))]), .edge 0 1]))) else 0)
            (first :: rest) := by
    have hrot : ∀ P Bk Q : List (ℕ × Option L), P ++ (Bk ++ Q) = first :: rest →
        (first :: rest).map Prod.fst ~r (Q ++ P ++ Bk).map Prod.fst := fun P Bk Q hw => by
      rw [← hw, ← List.append_assoc, List.append_assoc Q]
      exact (List.isRotated_append (l := P ++ Bk) (l' := Q)).map _
    simp only [splitValue, smul_cutSum]
    refine congrArg₂ (· + ·) (cutSum_congr fun P Bk Q hw => ?_) (cutSum_congr fun P Bk Q hw => ?_)
    · by_cases hc : CutCond (fun _ => True) P Bk Q
      · simp only [if_pos hc]
        obtain ⟨P', rfl⟩ : ∃ P', P = first :: P' := by
          obtain ⟨p, P', rfl⟩ := List.exists_cons_of_ne_nil hc.1
          exact ⟨P', by rw [(List.cons.inj hw).1]⟩
        have hb := hc.2.1
        refine normalValue_split_annulus hg hs hr hR h (X := .annulus (.inr c)
          (first :: (P' ++ (0, lastBrane Bk) :: Q))) (U := Q ++ first :: P') (V := Bk)
          (.inl ⟨rfl, rfl⟩) (List.Perm.refl _) rfl ?_ (by simp) (hrot _ _ _ hw) ?_ ?_
        · simp [CellItem.closedInIndex, CellItem.ends, CellItem.isStable]
          omega
        · simp only [CellItem.word, List.map_append, List.map_cons]
          rw [← List.cons_append, List.append_cons, List.append_assoc (Q.map Prod.fst)]
          exact List.isRotated_append
        · simp [CellItem.word, List.IsRotated.refl]
      · simp only [if_neg hc, smul_zero]
    · by_cases hc : WrapCond P Bk Q
      · simp only [if_pos hc]
        have hl := hc.2
        exact normalValue_split_annulus hg hs hr hR h (.inr ⟨rfl, rfl⟩) (List.Perm.swap _ _ _) rfl
          (by simp [CellItem.closedInIndex, CellItem.ends, CellItem.isStable]; omega)
          (by simp [hc.1] : Q ++ P ≠ []) (hrot _ _ _ hw)
          (by simp [CellItem.word, List.IsRotated.refl])
          (by simpa [CellItem.word] using List.isRotated_append (l := [0]) (l' := Bk.map Prod.fst))
      · simp only [if_neg hc, smul_zero]
  simp only [List.nil_append]
  rw [hpre, hpost, hann]
  abel

end CellList

end ChainFactorization
