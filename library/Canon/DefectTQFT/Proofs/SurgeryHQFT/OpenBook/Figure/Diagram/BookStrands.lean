/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookColours
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterGerms
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterPage

/-!
# The objects of the strands of a letter of an open book

A strand of a triangle has the colour of the triangle and runs up exactly when the increasing
order of its corners is anticlockwise.  In a letter of a labelled open book the strands so have
the objects of the window of the crossing of the letter and of the rest of its page, and the nine
tetrahedra have the coupons of the crossing.

## Main definitions

* `DefectTQFT.BookPage.triangleLetter`: the colour and direction of a triangle.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.strandFactor`: those of a strand in a letter.
* `Presentation.windowFactors`: those of the entries of the window of a letter.

## Main results

* `DefectTQFT.BookPage.IsEdgeDegree.windowAt_rowOf`: the window of a crossing of the row.
* `Presentation.map_strandFactor`: an entry has the same factors in all steps in which it occurs.
* `Presentation.windowFactors_old`, `windowFactors_new`, with `_back`: those of the triangles are
  the letters of the window of the crossing.
* `Presentation.signedObj_windowFactors`, `signedObj_windowFactors_back`: they are the objects of
  the window of the crossing.
* `Presentation.coupon_letter`, `coupon_letter_back`: the coupons.
-/

open Set CategoryTheory MonoidalCategory TensorCat
open DefectTQFT.BookPicture (Strand)
open TangleB.RibbonCat (signedObj)
open scoped Manifold ContDiff

universe w'' w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Model (Vertex rename)

/-- The flips after which an entry of a window first stands in it. -/
def nameStep : Strand → Fin 10
  | .new m _ => m.succ
  | _ => 0

/-- A step of a letter at which an entry of its window stands in it. -/
def occurStep (b : Bool) (y : Strand) : Fin 10 :=
  windowStep b (nameStep y)

theorem windowName_pair : ∀ (m : Fin 9) (b : Bool),
    windowName m.succ.val ((lowFlip m).pair b) = .new m b := by
  decide +kernel

theorem windowName_keep : ∀ (m : Fin 9) (j : Fin 10), (lowFlip m).pair false ≠ j →
    (lowFlip m).pair true ≠ j → windowName m.succ.val j = windowName m.castSucc.val j := by
  decide +kernel

/-- A name keeps its place and the direction of its triangle. -/
theorem laneName_stable : ∀ (b : Bool) (k j k' j' : Fin 10), laneName b k j = laneName b k' j' →
    j = j' ∧ (windowTable b k j).2 = (windowTable b k' j').2 := by
  decide +kernel

/-- Run backwards, a window has the directions of the one run forwards. -/
theorem windowTable_clockwise : ∀ k j : Fin 10,
    (windowTable true k j).2 = (windowTable false k.rev.val (turnPlace true j)).2 := by
  decide +kernel

theorem turnPlace_turnPlace : ∀ j : Fin 10, turnPlace false (turnPlace true j) = j := by
  decide +kernel

theorem filter_laneName : ∀ (b : Bool) (k j : Fin 10),
    ((List.finRange 10).filter fun j' => laneName b k j' == laneName b k j) = [j] := by
  decide +kernel

theorem laneName_ne : ∀ (b : Bool) (k j : Fin 10), (∀ blk r, laneName b k j ≠ .rest blk r) ∧
    ∀ c, laneName b k j ≠ .slot c := by
  decide +kernel

theorem exists_laneName_old : ∀ (b : Bool) (i : Fin 10),
    ∃ j, laneName b (occurStep b (.old i)) j = .old i := by
  decide +kernel

theorem exists_laneName_new : ∀ (b : Bool) (m : Fin 9) (c : Bool),
    ∃ j, laneName b (occurStep b (.new m c)) j = .new m c := by
  decide +kernel

variable {n : ℕ}

/-- An entry of a window that is one of its ten triangles lists that one. -/
theorem expandStrand_laneName (a : Fin (n - 1) × Bool) (k j : Fin 10) :
    expandStrand a k (laneName a.2 k j) = [.inl (place a.1 j)] := by
  have h := laneName_ne a.2 k j
  have e := filter_laneName a.2 k j
  rcases hy : laneName a.2 k j with ⟨blk, r⟩ | c | o | ⟨m, c⟩
  · exact absurd hy (h.1 blk r)
  · exact absurd hy (h.2 c)
  all_goals
    rw [hy] at e
    simp [expandStrand, e]

/-- The entries of a row are the rests, the slots and the ten triangles of its step. -/
theorem cases_of_mem_pictureRow {b : Bool} {k : Fin 10} {y : Strand}
    (hy : y ∈ pictureRow (windowStep b k)) :
    (∃ blk r, y = .rest blk r) ∨ (∃ c, y = .slot c) ∨ ∃ j, y = laneName b k j := by
  cases hi : inside y with
  | false => cases y <;> simp_all [inside]
  | true =>
    have h := (perm_laneName b k).mem_iff.1 (List.mem_filter.2 ⟨hy, hi⟩)
    simp only [List.mem_cons, List.mem_ofFn] at h
    rcases h with h | h | ⟨j, rfl⟩
    exacts [Or.inr (Or.inl ⟨_, h⟩), Or.inr (Or.inl ⟨_, h⟩), Or.inr (Or.inr ⟨j, rfl⟩)]

variable {w : List (Fin (n - 1) × Bool)}

/-- The steps of a letter are among the flips of the book. -/
theorem letterStart_add_le {j : ℕ} (hj : j < (bookWord w).length) (m : Fin 10) :
    letterStart n j + m ≤ (bookFlips w).length := by
  have := letterStart_le (n := n) (w := w) (Nat.succ_le_of_lt hj)
  simp only [letterStart] at this ⊢
  omega

/-- **The table after some flips of a letter** is that of the letter, renamed and renumbered by
the letters before it. -/
theorem after_letterStart_add {j : ℕ} (hj : j < (bookWord w).length) {k : ℕ} (hk : k ≤ 9)
    (x : Fin (4 * (n + 1))) :
    after (rowTable n) ((bookFlips w).take (letterStart n j + k))
        ((wordIndex ((bookWord w).take j)).symm x) =
      renameTri (rename (Braid.strandPerm ((bookWord w).take j))⁻¹)
        (after (rowTable n) ((letterFlips (bookWord w)[j]).take k) x) := by
  set a := (bookWord w)[j]
  have hs : letterStart n j + 9 ≤ (bookFlips w).length := by
    have := letterStart_le (n := n) (w := w) (Nat.succ_le_of_lt hj)
    simp only [letterStart] at this ⊢
    omega
  have hd : ((bookFlips w).drop (letterStart n j)).take k =
      ((letterFlips a).take k).map (Flip.map (rename (Braid.strandPerm ((bookWord w).take j))⁻¹)
        (wordIndex ((bookWord w).take j)).symm) := by
    refine List.ext_getElem ?_ fun i hi hi' => ?_
    · simp [length_letterFlips]
      omega
    · simp only [List.length_take, List.length_map] at hi hi'
      simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
      exact getElem_bookFlips hj (by rw [length_letterFlips] at hi'; omega) (by omega)
  rw [List.take_add, after_append, hd]
  exact (after_map (Equiv.injective _) _ (fun f hf => pair_ne_of_mem_letterFlips
    (List.mem_of_mem_take hf)) _ _ fun y => after_letterStart hj.le y).1 x

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

namespace DefectTQFT.BookPage

open SurgeryHQFT (triangleColour triangleColour_congr faceColour tetraCoupon)
open SurgeryHQFT.OpenBook.Stages

attribute [local instance] TensorCat.Grading.componentRigid

variable {k : Type w''} [Field k] {G : Type w'} [Group G] {ι : Type}
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)

/-- **The colour and the direction of a triangle**: up when the order of its corners is
anticlockwise. -/
def triangleLetter (D : Fin 3 → Fin 3 → G) (h : D 0 2 = D 0 1 * D 1 2) (clockwise : Bool) :
    (S.grading.component 1).FullSubcategory × Bool :=
  (triangleColour c (D 0 1) (D 1 2) (D 0 2) h, !clockwise)

variable {S c}

omit [PivotalCategoryB C] in
/-- Equal degrees and directions give equal letters. -/
theorem triangleLetter_congr {D D' : Fin 3 → Fin 3 → G} {b b' : Bool}
    (hD : ∀ p l, p < l → D p l = D' p l) (h : D 0 2 = D 0 1 * D 1 2)
    (h' : D' 0 2 = D' 0 1 * D' 1 2) (hb : b = b') :
    triangleLetter S c D h b = triangleLetter S c D' h' b' := by
  rw [triangleLetter, triangleLetter, hb, triangleColour_congr c (hD 0 1 (by decide))
    (hD 1 2 (by decide)) (hD 0 2 (by decide)) h h']

/-- A falling triangle is a strand that runs up. -/
theorem fallColour_eq_signedObj {u m g : G} (e : u = m * g) {D : Fin 3 → Fin 3 → G}
    (h : D 0 2 = D 0 1 * D 1 2) {b : Bool} (hb : b = false) (h₁ : m = D 0 1) (h₂ : g = D 1 2)
    (h₃ : u = D 0 2) : fallColour S c e = signedObj (triangleLetter S c D h b) := by
  subst hb h₁ h₂ h₃
  rfl

/-- A rising triangle is a strand that runs down. -/
theorem riseColour_eq_signedObj {u m g : G} (e : u = m * g) {D : Fin 3 → Fin 3 → G}
    (h : D 0 2 = D 0 1 * D 1 2) {b : Bool} (hb : b = true) (h₁ : m = D 0 1) (h₂ : g = D 1 2)
    (h₃ : u = D 0 2) : riseColour S c e = signedObj (triangleLetter S c D h b) := by
  subst hb h₁ h₂ h₃
  rfl

/-! ### A window -/

section Window

variable {W : Fin 10 → Fin 10 → Fin 3 → Fin 3 → G} {T : Fin 9 → Fin 4 → Fin 4 → G}

/-- A triangle of a window has the degrees with which it was made. -/
theorem IsLetterDegree.degree_nameStep (h : IsLetterDegree W T) (k j : Fin 10) (p l : Fin 3) :
    W k j p l = W (nameStep (windowName k j)) j p l := by
  induction k using Fin.induction with
  | zero => rfl
  | succ m ih =>
    by_cases hm : ∃ b, (lowFlip m).pair b = j
    · obtain ⟨b, rfl⟩ := hm
      rw [windowName_pair]
      rfl
    · rw [not_exists] at hm
      rw [windowName_keep m j (hm false) (hm true), h.keep m j (hm false) (hm true) p l]
      exact ih

variable {d : ι → G} {V : PageWindow (ι := ι) S d}

omit [PivotalCategoryB C] in
/-- **A triangle of a window that is not yet changed** has its letter. -/
theorem IsLetterDegree.triangleLetter_old (h : IsLetterDegree W T)
    (h₀ : ∀ i p l, p < l →
      W 0 i p l = windowDegree d V.u V.ut V.left V.right V.gap V.leg V.top i p l)
    {r j i : Fin 10} (hn : windowName r j = .old i)
    (ht : W r j 0 2 = W r j 0 1 * W r j 1 2) :
    triangleLetter S c (W r j) ht (windowTable false r j).2 = V.oldLetter c i := by
  obtain ⟨rfl, hb⟩ := laneName_stable false r j 0 i (hn.trans rfl)
  have hk : ∀ p l, p < l →
      W r j p l = windowDegree d V.u V.ut V.left V.right V.gap V.leg V.top j p l :=
    fun p l hpl => by
      rw [h.degree_nameStep r j p l, hn]
      exact h₀ j p l hpl
  refine (triangleLetter_congr hk ht ((hk 0 2 (by decide)).symm.trans (ht.trans
    (congrArg₂ (· * ·) (hk 0 1 (by decide)) (hk 1 2 (by decide))))) hb).trans ?_
  clear hb hn
  fin_cases j <;> rfl

omit [PivotalCategoryB C] in
/-- **A triangle that a flip has made** has the letter of that flip. -/
theorem IsLetterDegree.triangleLetter_new (h : IsLetterDegree W T)
    (h₀ : ∀ i p l, p < l →
      W 0 i p l = windowDegree d V.u V.ut V.left V.right V.gap V.leg V.top i p l)
    {r j : Fin 10} {m : Fin 9} {b : Bool} (hn : windowName r j = .new m b)
    (ht : W r j 0 2 = W r j 0 1 * W r j 1 2) :
    triangleLetter S c (W r j) ht (windowTable false r j).2 = V.newLetter c m b := by
  obtain ⟨rfl, hb⟩ := laneName_stable false r j m.succ ((lowFlip m).pair b)
    (hn.trans (windowName_pair m b).symm)
  have hk : ∀ p l, p < l → W r ((lowFlip m).pair b) p l =
      (crossTetra d V.u V.ut V.left V.right V.gap V.leg V.top m).deg
        ((SurgeryHQFT.OpenBook.upperFace (lowFlip m).order b).succAbove p)
        ((SurgeryHQFT.OpenBook.upperFace (lowFlip m).order b).succAbove l) := fun p l hpl => by
    rw [h.degree_nameStep r _ p l, hn]
    exact (h.upper m b p l hpl).trans
      (h.tetra_eq V.isWindow h₀ m _ _ (Fin.strictMono_succAbove _ hpl))
  refine (triangleLetter_congr hk ht ((hk 0 2 (by decide)).symm.trans (ht.trans
    (congrArg₂ (· * ·) (hk 0 1 (by decide)) (hk 1 2 (by decide))))) hb).trans ?_
  clear hb hn
  fin_cases m <;> cases b <;> rfl

end Window

/-! ### The rest of the page -/

section Row

variable {n : ℕ} {d : ι → G} {lab : Fin n → ι} {D : Index n → Fin 3 → Fin 3 → G}
  {obj : ι → C} {hobj : ∀ a, S.grading.component 1 (obj a)}

/-- The block of a strand of a page. -/
def pageBlock : PageStrand n → Fin 3
  | .inl x => bif isUpperIndex ((number n).symm x) then 2 else 0
  | .inr _ => 1

variable (S c hobj) in
/-- The object of a strand of a row: of its triangle or of its slot. -/
def rowObject (h : IsEdgeDegree d lab D) :
    PageStrand n → (S.grading.component 1).FullSubcategory
  | .inl x => signedObj (triangleLetter S c (D ((number n).symm x)) (h.trans _)
      (rowClockwise ((number n).symm x)))
  | .inr m => ⟨obj (lab m), hobj (lab m)⟩

variable (S c hobj) in
/-- A strand of a row as a label. -/
abbrev rowLabel (h : IsEdgeDegree d lab D) (x : PageStrand n) : PageLabel S :=
  (pageBlock x, rowObject S c hobj h x)

/-- The strands of a gap and of the slot behind it. -/
def frontStrands (m : Fin n) : List (PageStrand n) :=
  [.inl (number n (.inr (.inl (m.castSucc, false)))),
    .inl (number n (.inr (.inl (m.castSucc, true)))),
    .inl (number n (.inl (m, true))), .inr m, .inl (number n (.inl (m, false)))]

/-- The strands of a slot and of the gap behind it. -/
def backStrands (m : Fin n) : List (PageStrand n) :=
  [.inl (number n (.inl (m, true))), .inr m, .inl (number n (.inl (m, false))),
    .inl (number n (.inr (.inl (m.succ, false)))),
    .inl (number n (.inr (.inl (m.succ, true))))]

theorem IsEdgeDegree.slotLabels_eq (h : IsEdgeDegree d lab D) (m : Fin n)
    (e : (blockOf lab D m).top = d (blockOf lab D m).lab * (blockOf lab D m).behindTop) :
    slotLabels S c d obj hobj (blockOf lab D m) e =
      [rowLabel S c hobj h (.inl (number n (.inl (m, true)))),
        rowLabel S c hobj h (.inr m),
        rowLabel S c hobj h (.inl (number n (.inl (m, false))))] := by
  simp only [slotLabels, rowLabel, pageBlock, rowObject, Equiv.symm_apply_apply,
    isUpperIndex, cond_true, cond_false]
  rw [fallColour_eq_signedObj e (h.trans (.inl (m, true))) (b := rowClockwise (.inl (m, true)))
      rfl (h.upper m).symm rfl rfl,
    riseColour_eq_signedObj (mul_one (blockOf lab D m).leg).symm (h.trans (.inl (m, false)))
      (b := rowClockwise (.inl (m, false)))
      rfl rfl (h.lower m).symm (h.slot_leg m).symm]
  rfl

theorem IsEdgeDegree.gapLabels_eq (h : IsEdgeDegree d lab D) (g₀ : Fin (n + 1))
    {u g m ut mt : G} (e : u = m * g) (e' : mt = g * ut)
    (hm : m = D (.inr (.inl (g₀, false))) 0 1) (hg : g = D (.inr (.inl (g₀, false))) 1 2)
    (hu : u = D (.inr (.inl (g₀, false))) 0 2) (hut : ut = D (.inr (.inl (g₀, true))) 1 2)
    (hmt : mt = D (.inr (.inl (g₀, true))) 0 2) :
    gapLabels S c e e' =
      [rowLabel S c hobj h (.inl (number n (.inr (.inl (g₀, false))))),
        rowLabel S c hobj h (.inl (number n (.inr (.inl (g₀, true)))))] := by
  simp only [gapLabels, rowLabel, pageBlock, rowObject, Equiv.symm_apply_apply,
    isUpperIndex, cond_true, cond_false]
  rw [fallColour_eq_signedObj e (h.trans (.inr (.inl (g₀, false))))
      (b := rowClockwise (.inr (.inl (g₀, false)))) rfl hm hg hu,
    riseColour_eq_signedObj e' (h.trans (.inr (.inl (g₀, true))))
      (b := rowClockwise (.inr (.inl (g₀, true)))) rfl (hg.trans (h.gap_mid g₀).symm) hut hmt]

/-- What follows the first slots of a row. -/
theorem IsEdgeDegree.next_drop (h : IsEdgeDegree d lab D) {q : ℕ} (hq : q ≤ n) :
    let g₀ : Fin (n + 1) := ⟨q, Nat.lt_succ_of_le hq⟩
    let l := (List.ofFn (blockOf lab D)).drop q
    nextGap (rowOf lab D).last l = D (.inr (.inl (g₀, false))) 1 2 ∧
      nextLeg (rimOf D) l = D (.inr (.inl (g₀, false))) 0 1 ∧
      nextTop (rimOf D) l = D (.inr (.inl (g₀, true))) 0 2 := by
  intro g₀ l
  rcases hq.lt_or_eq with hlt | rfl
  · have e : l = blockOf lab D ⟨q, hlt⟩ :: (List.ofFn (blockOf lab D)).drop (q + 1) := by
      refine (List.drop_eq_getElem_cons (by simpa using hlt)).trans ?_
      simp
    rw [e]
    exact ⟨rfl, (h.gap_leg ⟨q, hlt⟩).symm, (h.gap_top ⟨q, hlt⟩).symm⟩
  · have e : l = [] := by simp [l]
    rw [e]
    exact ⟨rfl, rfl, h.gap_last.symm⟩

/-- The labels after a gap are those of the strands behind it. -/
theorem IsEdgeDegree.tailLabels_eq (h : IsEdgeDegree d lab D) :
    ∀ (l : List (Block G ι)) (q : ℕ), q ≤ n → l = (List.ofFn (blockOf lab D)).drop q →
      ∀ (u ut : G) (hl : IsRowFrom d (rimOf D) (rowOf lab D).last u ut l),
        tailLabels S c obj hobj u ut l hl =
          (((List.finRange n).drop q).flatMap backStrands ++
            [(Sum.inl (number n (.inr (.inr true))) : PageStrand n)]).map (rowLabel S c hobj h)
  | [], q, hq, hl', u, ut, hl => by
    have e : q = n := by
      have := congrArg List.length hl'
      simp at this
      omega
    subst e
    rw [List.drop_of_length_le (by simp), tailLabels]
    simp only [List.flatMap_nil, List.nil_append, List.map_cons, List.map_nil, rowLabel,
      pageBlock, rowObject, Equiv.symm_apply_apply, isUpperIndex, cond_true]
    exact congrArg (fun z => [((2 : Fin 3), z)]) (fallColour_eq_signedObj hl.2.2
      (h.trans (.inr (.inr true))) (b := rowClockwise (.inr (.inr true))) rfl rfl rfl rfl)
  | s :: l, q, hq, hl', u, ut, hl => by
    have hlt : q < n := by
      have := congrArg List.length hl'
      simp at this
      omega
    rw [List.drop_eq_getElem_cons (by simpa using hlt), List.getElem_ofFn] at hl'
    obtain ⟨rfl, rfl⟩ := List.cons.injEq .. ▸ hl'
    obtain ⟨hg, hm, hmt⟩ := h.next_drop (q := q + 1) hlt
    rw [tailLabels, h.tailLabels_eq _ (q + 1) hlt rfl _ _ hl.2.2.2, h.slotLabels_eq _ hl.2.2.1,
      h.gapLabels_eq (hobj := hobj) (⟨q, hlt⟩ : Fin n).succ hl.2.2.2.gap_eq hl.2.2.2.top_eq hm hg
        (h.gap_succ ⟨q, hlt⟩).symm (h.gap_behind ⟨q, hlt⟩).symm hmt,
      List.drop_eq_getElem_cons (i := q) (by simpa using hlt)]
    simp [backStrands, rowLabel]

omit [PivotalCategoryB C] in
/-- The window at the first two slots of a rest. -/
theorem windowAtRest_zero {r : Rim G} {last u ut : G} {a b : Block G ι} {l : List (Block G ι)}
    (pre : List (PageLabel S)) (h : IsRowFrom d r last u ut (a :: b :: l))
    (hi : 0 + 1 < (a :: b :: l).length) :
    windowAtRest c obj hobj 0 pre u ut last (a :: b :: l) h hi =
      ⟨u, ut, a, b, nextGap last l, nextLeg r l, nextTop r l, h.isWindow, pre,
        tailLabels S c obj hobj b.leg b.behindTop l h.2.2.2.2.2.2⟩ := by
  cases l <;> rfl

/-- The window of the crossing at `i` in the rest of a row behind `p` slots. -/
theorem IsEdgeDegree.windowAtRest_eq (h : IsEdgeDegree d lab D) (i₀ : Fin (n - 1)) :
    ∀ (i p : ℕ) (hp : p + i = i₀.val) (pre : List (PageLabel S)) (u ut : G)
      (l : List (Block G ι)) (_ : l = (List.ofFn (blockOf lab D)).drop p)
      (_ : u = D (.inr (.inl (⟨p, by omega⟩, false))) 0 2)
      (_ : ut = D (.inr (.inl (⟨p, by omega⟩, true))) 1 2)
      (hl : IsRowFrom d (rimOf D) (rowOf lab D).last u ut l) (hi : i + 1 < l.length),
      windowAtRest c obj hobj i pre u ut _ l hl hi =
        ⟨_, _, _, _, _, _, _, h.isWindow i₀,
          pre ++ ((((List.finRange n).drop p).take i).flatMap frontStrands).map
            (rowLabel S c hobj h),
          (((List.finRange n).drop (i₀.val + 2)).flatMap backStrands ++
            [(Sum.inl (number n (.inr (.inr true))) : PageStrand n)]).map (rowLabel S c hobj h)⟩
  | 0, p, hp, pre, u, ut, l, e, hu, hut, hl, hi => by
    obtain rfl : p = i₀.val := by omega
    have e' : l = blockOf lab D (slotBefore i₀) :: blockOf lab D (slotAfter i₀) ::
        (List.ofFn (blockOf lab D)).drop (i₀.val + 2) := by
      rw [e, List.drop_eq_getElem_cons (by simp; omega),
        List.drop_eq_getElem_cons (i := i₀.val + 1) (by simp; omega)]
      simp
    subst e'
    obtain ⟨hg, hm, hmt⟩ := h.next_drop (q := i₀.val + 2) (by omega)
    rw [windowAtRest_zero, h.tailLabels_eq _ _ (by omega) rfl]
    simp only [PageWindow.mk.injEq, List.take_zero, List.flatMap_nil, List.map_nil,
      List.append_nil, and_true, true_and]
    exact ⟨hu, hut, hg, hm, hmt⟩
  | i + 1, p, hp, pre, u, ut, l, e, hu, hut, hl, hi => by
    have hpn : p < n := by omega
    rw [List.drop_eq_getElem_cons (by simpa using hpn), List.getElem_ofFn] at e
    subst e
    refine (h.windowAtRest_eq i₀ i (p + 1) (by omega) _ _ _ _ rfl
      (h.gap_succ ⟨p, hpn⟩).symm (h.gap_behind ⟨p, hpn⟩).symm hl.2.2.2
      (by simpa using hi)).trans ?_
    simp only [PageWindow.mk.injEq, true_and, and_true]
    rw [frontLabels, h.gapLabels_eq (hobj := hobj) (⟨p, hpn⟩ : Fin n).castSucc hl.1 hl.2.1
      (h.gap_leg ⟨p, hpn⟩).symm rfl hu hut (h.gap_top ⟨p, hpn⟩).symm, h.slotLabels_eq _ hl.2.2.1,
      List.drop_eq_getElem_cons (i := p) (by simpa using hpn)]
    simp [frontStrands, rowLabel]

/-- **The window of a crossing of the row of the degrees.** -/
theorem IsEdgeDegree.windowAt_rowOf (h : IsEdgeDegree d lab D) {r : Rim G} {R : Row G ι}
    (hr : r = rimOf D) (hR : R = rowOf lab D) (hrow : IsRow d r R) (i : Fin (n - 1))
    (hi : i.val + 1 < R.blocks.length) :
    windowAt c obj hobj i R hrow hi =
      ⟨_, _, _, _, _, _, _, h.isWindow i,
        ((Sum.inl (number n (.inr (.inr false))) : PageStrand n) ::
          ((List.finRange n).take i).flatMap frontStrands).map (rowLabel S c hobj h),
        (((List.finRange n).drop (i.val + 2)).flatMap backStrands ++
          [(Sum.inl (number n (.inr (.inr true))) : PageStrand n)]).map (rowLabel S c hobj h)⟩ := by
  subst hr hR
  refine (h.windowAtRest_eq i i.val 0 (Nat.zero_add _) _ _ _ _ (List.drop_zero).symm
    h.gap_zero.symm rfl hrow.2 hi).trans ?_
  simp only [PageWindow.mk.injEq, true_and, and_true, List.drop_zero, List.map_cons, rowLabel,
    pageBlock, rowObject, Equiv.symm_apply_apply, isUpperIndex, cond_false, List.singleton_append]
  rw [riseColour_eq_signedObj hrow.1 (h.trans (.inr (.inr false)))
    (b := rowClockwise (.inr (.inr false))) rfl rfl rfl rfl]

theorem finRange_take (i : ℕ) (hi : i ≤ n) :
    (List.finRange n).take i = (List.finRange i).map fun k : Fin i => (⟨k, by omega⟩ : Fin n) :=
  List.ext_getElem (by simp; omega) fun m _ _ => by simp

theorem finRange_drop (q : ℕ) :
    (List.finRange n).drop q =
      (List.finRange (n - q)).map fun k : Fin (n - q) => (⟨q + k, by omega⟩ : Fin n) :=
  List.ext_getElem (by simp) fun m _ _ => by simp

/-- **The strands of a block beside a window are the labels of its rest.** -/
theorem IsEdgeDegree.map_restStrands (h : IsEdgeDegree d lab D) (i : Fin (n - 1)) (blk : Fin 3)
    (right : Bool) :
    (restStrands i blk right).map (rowLabel S c hobj h) =
      BookPicture.segment (labelDepth S)
        (((Sum.inl (number n (.inr (.inr false))) : PageStrand n) ::
          ((List.finRange n).take i).flatMap frontStrands).map (rowLabel S c hobj h))
        ((((List.finRange n).drop (i.val + 2)).flatMap backStrands ++
          [(Sum.inl (number n (.inr (.inr true))) : PageStrand n)]).map (rowLabel S c hobj h)) blk
        right := by
  rw [finRange_take i.val (by omega), finRange_drop]
  fin_cases blk <;> cases right <;>
    simp [restStrands, fanLeft, fanRight, BookPicture.segment, frontStrands, backStrands,
      rowLabel, labelDepth, pageBlock, isUpperIndex, List.filter_flatMap, List.map_flatMap,
      List.filter_append, List.flatMap_map, Function.comp_def, Fin.succ, Fin.castSucc,
      Fin.castAdd, Fin.castLE, ← List.map_eq_flatMap,
      Nat.add_comm, Nat.add_left_comm]

end Row

/-! ### A tetrahedron -/

/-- The sign of a flip of a letter is that of its coupon. -/
theorem flipPositive_eq : ∀ m : Fin 9, flipPositive m false = (lowFlip m).positive ∧
    flipPositive m true = !(lowFlip m).positive := by
  decide +kernel

/-- **The colours and the coupons of a tetrahedron** are those of the tetrahedron of the page with
its degrees. -/
theorem faceColour_tetra (g : Fin 4 → Fin 4 → G)
    (hg : ∀ a b e, a < b → b < e → g a e = g a b * g b e) {T : Tetra G} (hT : Tetra.ofDeg g = T)
    (h : T.g02 = T.g01 * T.g12) (h' : T.g03 = T.g02 * T.g23 ∧ T.g13 = T.g12 * T.g23) :
    (∀ i, faceColour c g hg i =
        ![face₀ S c T h', face₁ S c T h', face₂ S c T h h', face₃ S c T h] i) ∧
      Arrow.mk (tetraCoupon c (NeutralBraiding.ofCrossed S) (fun h => h) g hg true) =
        Arrow.mk (positiveHom S c T h h') ∧
      Arrow.mk (tetraCoupon c (NeutralBraiding.ofCrossed S) (fun h => h) g hg false) =
        Arrow.mk (negativeHom S c T h h') := by
  subst hT
  refine ⟨fun i => ?_, rfl, rfl⟩
  fin_cases i <;> rfl

end DefectTQFT.BookPage

namespace DefectTQFT.SurgeryHQFT.OpenBook.Presentation

open BookPage TetraSystem Stages
open ReshetikhinTuraev (Component)

attribute [local instance] TensorCat.Grading.componentRigid

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} (P : Presentation φ w t d o g)
  {Cs : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs h) {ρ : PathDegree M G}
  {B B' : Set M} (hB : B = ∅) {e : M ≃ₜ M} (he : e '' B = B')
variable {k : Type w''} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  {j : ℕ} (hj : j < (bookWord w).length)
  (sl : Fin n → (S.grading.component 1).FullSubcategory × Bool)

variable (ρ) in
/-- **The colour and direction of a strand after `m` flips of a letter**, triangles by their
numbers in the letter, the slits with the factors `sl`. -/
def strandFactor (m : Fin 10) : PageStrand n → (S.grading.component 1).FullSubcategory × Bool
  | .inl x => (((bookLayering w).withHeights hh).colour
      ((ρ.labelling ((P.system hh hB).map e he)).data c (NeutralBraiding.ofCrossed S)
        fun h => h).obj (letterStart n j + m) ((wordIndex ((bookWord w).take j)).symm x),
      !(after (rowTable n) ((letterFlips (bookWord w)[j]).take m) x).2)
  | .inr i => sl i

variable (ρ) in
/-- **The factors of an entry of the window of a letter**, at a step in which it occurs. -/
def windowFactors (y : Strand) : List ((S.grading.component 1).FullSubcategory × Bool) :=
  (expandStrand (bookWord w)[j] (occurStep (bookWord w)[j].2 y) y).map
    (P.strandFactor hh ρ hB he S c hj sl (occurStep (bookWord w)[j].2 y))

variable (ρ) in
/-- Outside its window a letter keeps the degrees of the row. -/
theorem bookDegree_of_notMem (m : Fin 10) {y : Index n}
    (hy : ∀ i, windowIndex (bookWord w)[j].1 i ≠ y) :
    P.bookDegree hh ρ (letterStart n j + m)
      ((wordIndex ((bookWord w).take j)).symm (number n y)) = P.stageEdge hh ρ j y := by
  induction m using Fin.induction with
  | zero => rfl
  | succ m ih =>
    refine Eq.trans ?_ ih
    refine (P.isFlipDegree_bookDegree hh ρ ⟨_, letterFlip_lt hj m⟩).keep _ fun b e => ?_
    simp only [getElem_bookFlips hj m.isLt, letterFlips, List.getElem_map, Flip.map,
      EmbeddingLike.apply_eq_iff_eq, place_apply] at e
    exact hy _ e

variable (hfix : ∀ l y, (∃ i, (y : stdSimplex ℝ (Fin 4)) i = 0) →
  e (((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y) =
    ((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y)

include hfix

/-- The factor of a triangle in a letter is the letter of the triangle of its degrees. -/
theorem strandFactor_inl (m : Fin 10) (x : Fin (4 * (n + 1))) :
    P.strandFactor hh ρ hB he S c hj sl m (.inl x) =
      triangleLetter S c (P.bookDegree hh ρ (letterStart n j + m)
          ((wordIndex ((bookWord w).take j)).symm x))
        (Layering.stageDegree_trans ((bookLayering w).withHeights hh) P.isBookMap_bookMap ρ
          (letterStart_add_le hj m) _ 0 1 2)
        (after (rowTable n) ((letterFlips (bookWord w)[j]).take m) x).2 :=
  Prod.ext (P.colour_labelling hh ρ hB c (NeutralBraiding.ofCrossed S) (fun h => h) e he hfix
    (letterStart_add_le hj m) _) rfl

/-- Outside its window a strand of a letter is that of the row. -/
theorem strandFactor_of_notMem (hρ : P.IsRowLabelled ρ t d) (m : Fin 10) {y : Index n}
    (hy : ∀ i, windowIndex (bookWord w)[j].1 i ≠ y) :
    P.strandFactor hh ρ hB he S c hj sl m (.inl (number n y)) =
      triangleLetter S c (P.stageEdge hh ρ j y) ((P.isEdgeDegree_stageEdge hh hρ hj.le).trans y)
        (rowClockwise y) := by
  rw [P.strandFactor_inl hh hB he S c hj sl hfix]
  refine triangleLetter_congr (fun p l _ => ?_) _ _ ?_
  · rw [P.bookDegree_of_notMem hh ρ hj m hy]
  · rw [(after_take_letterFlips _ _).2 _ fun i e => hy i ((number n).injective e), rowTable,
      Equiv.symm_apply_apply]

variable (hρ : P.IsRowLabelled ρ t d)

include hρ

omit hρ in
/-- In the window a triangle has the factor with which it was made. -/
theorem strandFactor_laneName {m m' i i' : Fin 10}
    (h : laneName (bookWord w)[j].2 m i = laneName (bookWord w)[j].2 m' i') :
    P.strandFactor hh ρ hB he S c hj sl m (.inl (place (bookWord w)[j].1 i)) =
      P.strandFactor hh ρ hB he S c hj sl m' (.inl (place (bookWord w)[j].1 i')) := by
  obtain ⟨rfl, hb'⟩ := laneName_stable _ _ _ _ _ h
  rw [P.strandFactor_inl hh hB he S c hj sl hfix, P.strandFactor_inl hh hB he S c hj sl hfix]
  refine triangleLetter_congr (fun p l _ => ?_) _ _ ?_
  · show P.letterWindow hh ρ hj m i p l = P.letterWindow hh ρ hj m' i p l
    cases hb : (bookWord w)[j].2 with
    | false =>
      have hW := P.isLetterDegree_low hh hj hb (ρ := ρ)
      rw [hb] at h
      rw [hW.degree_nameStep m, hW.degree_nameStep m']
      exact congrArg (fun s => P.letterWindow hh ρ hj (nameStep s) i p l) h
    | true =>
      have hW := P.isLetterDegree_high hh hj hb (ρ := ρ)
      rw [hb] at h
      have key : ∀ m, P.letterWindow hh ρ hj m i p l =
          P.letterWindow hh ρ hj (nameStep (laneName true m i)).rev i p l := fun m => by
        have := hW.degree_nameStep m.rev (turnPlace true i) p l
        simp only [Fin.rev_rev, turnPlace_turnPlace] at this
        exact this
      rw [key m, key m', h]
  · simp only [(after_take_letterFlips _ _).1, renameTri]
    exact hb'

/-- **An entry has its factors at every step of the letter in which it occurs.** -/
theorem map_strandFactor (m : Fin 10) {y : Strand}
    (hy : y ∈ pictureRow (windowStep (bookWord w)[j].2 m)) :
    (expandStrand (bookWord w)[j] m y).map (P.strandFactor hh ρ hB he S c hj sl m) =
      P.windowFactors hh ρ hB he S c hj sl y := by
  rcases cases_of_mem_pictureRow hy with ⟨blk, r, rfl⟩ | ⟨cs, rfl⟩ | ⟨i, rfl⟩
  · refine List.map_congr_left fun x hx => ?_
    rcases mem_expandStrand hx with ⟨c', e₁, -⟩ | ⟨i, e₁, -⟩ | ⟨r', i, -, rfl, -⟩ |
      ⟨z, r', -, rfl, hz, -⟩
    · simp at e₁
    · exact absurd e₁.symm ((laneName_ne _ _ i).1 blk r)
    · rfl
    · rw [P.strandFactor_of_notMem hh hB he S c hj sl hfix hρ _ hz,
        P.strandFactor_of_notMem hh hB he S c hj sl hfix hρ _ hz]
  · rfl
  · obtain ⟨i', hi'⟩ : ∃ i', laneName (bookWord w)[j].2
        (occurStep (bookWord w)[j].2 (laneName (bookWord w)[j].2 m i)) i' =
          laneName (bookWord w)[j].2 m i := by
      rcases hn : laneName (bookWord w)[j].2 m i with ⟨blk, r⟩ | cs | o | ⟨f, cs⟩
      · exact absurd hn ((laneName_ne _ _ _).1 blk r)
      · exact absurd hn ((laneName_ne _ _ _).2 cs)
      · exact exists_laneName_old _ o
      · exact exists_laneName_new _ f cs
    rw [windowFactors, expandStrand_laneName]
    generalize hy' : laneName (bookWord w)[j].2 m i = y' at hi' ⊢
    generalize occurStep (bookWord w)[j].2 y' = m' at hi' ⊢
    subst hi'
    rw [expandStrand_laneName, List.map_singleton, List.map_singleton,
      P.strandFactor_laneName hh hB he S c hj sl hfix hy']

variable {obj : Component w → C} {hobj : ∀ a, S.grading.component 1 (obj a)}

/-- The triangles before a crossing in a letter with the left slot below have their letters. -/
theorem windowFactors_old (hb : (bookWord w)[j].2 = false)
    (hi : (bookWord w)[j].1.val + 1 < (P.stageRow hh ρ j).blocks.length) (i : Fin 10) :
    P.windowFactors hh ρ hB he S c hj sl (.old i) =
      [PageWindow.oldLetter c (windowAt c obj hobj (bookWord w)[j].1 (P.stageRow hh ρ j)
        (P.isRow_stageRow hh hρ j) hi) i] := by
  have hD := P.isEdgeDegree_stageEdge hh hρ hj.le
  have hR : P.stageRow hh ρ j = rowOf (stageLab w j) (P.stageEdge hh ρ j) := by
    rw [stageRow, min_eq_left hj.le]
  rw [hD.windowAt_rowOf (P.rimOf_stageEdge hh hρ hj.le).symm hR, windowFactors]
  obtain ⟨i', hi'⟩ := exists_laneName_old _ i
  generalize occurStep (bookWord w)[j].2 _ = m' at hi' ⊢
  rw [← hi', expandStrand_laneName, List.map_singleton,
    P.strandFactor_inl hh hB he S c hj sl hfix]
  rw [hb] at hi'
  refine congrArg (fun z => [z]) ((triangleLetter_congr (fun _ _ _ => rfl) _ _ ?_).trans
    ((P.isLetterDegree_low hh hj hb (ρ := ρ)).triangleLetter_old (S := S) (c := c)
      (fun i p l hpl => by exact hD.windowIndex_eq _ i p l hpl) hi'
      (Layering.stageDegree_trans ((bookLayering w).withHeights hh) P.isBookMap_bookMap ρ
        (letterStart_add_le hj m') _ 0 1 2)))
  rw [(after_take_letterFlips _ _).1, renameTri, hb]
  rfl

/-- The triangles made by a letter with the left slot below have their letters. -/
theorem windowFactors_new (hb : (bookWord w)[j].2 = false)
    (hi : (bookWord w)[j].1.val + 1 < (P.stageRow hh ρ j).blocks.length)
    (m : Fin 9) (b : Bool) :
    P.windowFactors hh ρ hB he S c hj sl (.new m b) =
      [PageWindow.newLetter c (windowAt c obj hobj (bookWord w)[j].1 (P.stageRow hh ρ j)
        (P.isRow_stageRow hh hρ j) hi) m b] := by
  have hD := P.isEdgeDegree_stageEdge hh hρ hj.le
  have hR : P.stageRow hh ρ j = rowOf (stageLab w j) (P.stageEdge hh ρ j) := by
    rw [stageRow, min_eq_left hj.le]
  rw [hD.windowAt_rowOf (P.rimOf_stageEdge hh hρ hj.le).symm hR, windowFactors]
  obtain ⟨i', hi'⟩ := exists_laneName_new _ m b
  generalize occurStep (bookWord w)[j].2 _ = m' at hi' ⊢
  rw [← hi', expandStrand_laneName, List.map_singleton,
    P.strandFactor_inl hh hB he S c hj sl hfix]
  rw [hb] at hi'
  refine congrArg (fun z => [z]) ((triangleLetter_congr (fun _ _ _ => rfl) _ _ ?_).trans
    ((P.isLetterDegree_low hh hj hb (ρ := ρ)).triangleLetter_new (S := S) (c := c)
      (fun i p l hpl => by exact hD.windowIndex_eq _ i p l hpl) hi'
      (Layering.stageDegree_trans ((bookLayering w).withHeights hh) P.isBookMap_bookMap ρ
        (letterStart_add_le hj m') _ 0 1 2)))
  rw [(after_take_letterFlips _ _).1, renameTri, hb]
  rfl

/-- The triangles before a crossing in a letter with the left slot above have their letters. -/
theorem windowFactors_old_back (hb : (bookWord w)[j].2 = true)
    (hi : (bookWord w)[j].1.val + 1 < (P.stageRow hh ρ (j + 1)).blocks.length) (i : Fin 10) :
    P.windowFactors hh ρ hB he S c hj sl (.old i) =
      [PageWindow.oldLetter c (windowAt c obj hobj (bookWord w)[j].1 (P.stageRow hh ρ (j + 1))
        (P.isRow_stageRow hh hρ (j + 1)) hi) i] := by
  have hD := P.isEdgeDegree_stageEdge hh hρ (Nat.succ_le_of_lt hj)
  have hR : P.stageRow hh ρ (j + 1) = rowOf (stageLab w (j + 1)) (P.stageEdge hh ρ (j + 1)) := by
    rw [stageRow, min_eq_left (Nat.succ_le_of_lt hj)]
  rw [hD.windowAt_rowOf (P.rimOf_stageEdge hh hρ (Nat.succ_le_of_lt hj)).symm hR, windowFactors]
  obtain ⟨i', hi'⟩ := exists_laneName_old _ i
  generalize occurStep (bookWord w)[j].2 _ = m' at hi' ⊢
  rw [← hi', expandStrand_laneName, List.map_singleton,
    P.strandFactor_inl hh hB he S c hj sl hfix]
  rw [hb] at hi'
  refine congrArg (fun z => [z]) ((triangleLetter_congr (fun p l _ => ?_) _ _ ?_).trans
    ((P.isLetterDegree_high hh hj hb (ρ := ρ)).triangleLetter_old (S := S) (c := c)
      (r := m'.rev) (j := turnPlace true i') (fun i p l hpl => by
        rw [← hD.windowIndex_eq _ i p l hpl, P.stageEdge_succ_window hh ρ hj, hb]
        rfl) hi'
      (Layering.stageDegree_trans ((bookLayering w).withHeights hh) P.isBookMap_bookMap ρ
        (letterStart_add_le hj _) _ 0 1 2)))
  · simp only [Fin.rev_rev, turnPlace_turnPlace]
    rfl
  · rw [(after_take_letterFlips _ _).1, renameTri, hb, windowTable_clockwise]

/-- The triangles made by a letter with the left slot above have their letters. -/
theorem windowFactors_new_back (hb : (bookWord w)[j].2 = true)
    (hi : (bookWord w)[j].1.val + 1 < (P.stageRow hh ρ (j + 1)).blocks.length)
    (m : Fin 9) (b : Bool) :
    P.windowFactors hh ρ hB he S c hj sl (.new m b) =
      [PageWindow.newLetter c (windowAt c obj hobj (bookWord w)[j].1 (P.stageRow hh ρ (j + 1))
        (P.isRow_stageRow hh hρ (j + 1)) hi) m b] := by
  have hD := P.isEdgeDegree_stageEdge hh hρ (Nat.succ_le_of_lt hj)
  have hR : P.stageRow hh ρ (j + 1) = rowOf (stageLab w (j + 1)) (P.stageEdge hh ρ (j + 1)) := by
    rw [stageRow, min_eq_left (Nat.succ_le_of_lt hj)]
  rw [hD.windowAt_rowOf (P.rimOf_stageEdge hh hρ (Nat.succ_le_of_lt hj)).symm hR, windowFactors]
  obtain ⟨i', hi'⟩ := exists_laneName_new _ m b
  generalize occurStep (bookWord w)[j].2 _ = m' at hi' ⊢
  rw [← hi', expandStrand_laneName, List.map_singleton,
    P.strandFactor_inl hh hB he S c hj sl hfix]
  rw [hb] at hi'
  refine congrArg (fun z => [z]) ((triangleLetter_congr (fun p l _ => ?_) _ _ ?_).trans
    ((P.isLetterDegree_high hh hj hb (ρ := ρ)).triangleLetter_new (S := S) (c := c)
      (r := m'.rev) (j := turnPlace true i') (fun i p l hpl => by
        rw [← hD.windowIndex_eq _ i p l hpl, P.stageEdge_succ_window hh ρ hj, hb]
        rfl) hi'
      (Layering.stageDegree_trans ((bookLayering w).withHeights hh) P.isBookMap_bookMap ρ
        (letterStart_add_le hj _) _ 0 1 2)))
  · simp only [Fin.rev_rev, turnPlace_turnPlace]
    rfl
  · rw [(after_take_letterFlips _ _).1, renameTri, hb, windowTable_clockwise]

variable (hsl : ∀ i, signedObj (sl i) = ⟨obj (stageLab w j i), hobj _⟩)

include hsl

omit hρ hfix in
/-- A slot has the object of its component. -/
theorem signedObj_slot {b : Bool} {m : Fin 10} (cs : Bool) :
    ((expandStrand ((bookWord w)[j].1, b) m (.slot cs)).map
      (P.strandFactor hh ρ hB he S c hj sl m)).map signedObj =
      [⟨obj (stageLab w j (slotSlit ((bookWord w)[j].1, b) cs)), hobj _⟩] := by
  simp [expandStrand, strandFactor, hsl]

/-- Outside a window the factors are the objects of a row with the same degrees there. -/
theorem signedObj_restStrands {lab : Fin n → Component w} {D : Index n → Fin 3 → Fin 3 → G}
    (hD : IsEdgeDegree d lab D) (m : Fin 10) (blk : Fin 3) (right : Bool)
    (hout : ∀ z, (∀ i, windowIndex (bookWord w)[j].1 i ≠ z) → D z = P.stageEdge hh ρ j z)
    (hlab : ∀ i : Fin n, i.val ≠ (bookWord w)[j].1.val → i.val ≠ (bookWord w)[j].1.val + 1 →
      lab i = stageLab w j i) :
    ((restStrands (bookWord w)[j].1 blk right).map
        (P.strandFactor hh ρ hB he S c hj sl m)).map signedObj =
      ((restStrands (bookWord w)[j].1 blk right).map (rowLabel S c hobj hD)).map
        (BookPage.labelObj S) := by
  simp only [List.map_map]
  refine List.map_congr_left fun x hx => ?_
  rcases mem_expandStrand (a := (bookWord w)[j]) (k := m) (y := .rest blk right) hx with
    ⟨c', e₁, -⟩ | ⟨i, e₁, -⟩ | ⟨r', i, -, rfl, h₁, h₂, -⟩ | ⟨z, r', -, rfl, hz, -⟩
  · simp at e₁
  · exact absurd e₁.symm ((laneName_ne _ _ i).1 blk right)
  · simp only [Function.comp_apply, strandFactor, hsl]
    exact ObjectProperty.FullSubcategory.ext (congrArg obj (hlab i h₁ h₂).symm)
  · simp only [Function.comp_apply, P.strandFactor_of_notMem hh hB he S c hj sl hfix hρ m hz]
    exact congrArg signedObj
      (triangleLetter_congr (fun p l _ => by rw [Equiv.symm_apply_apply, hout z hz]) _ _
        (by rw [Equiv.symm_apply_apply]))

/-- **The factors of the window of a letter with the left slot below are the objects of the window
of the crossing of its stage.** -/
theorem signedObj_windowFactors (hb : (bookWord w)[j].2 = false)
    (hi : (bookWord w)[j].1.val + 1 < (P.stageRow hh ρ j).blocks.length) (y : Strand) :
    (P.windowFactors hh ρ hB he S c hj sl y).map signedObj =
      ((windowAt c obj hobj (bookWord w)[j].1 (P.stageRow hh ρ j) (P.isRow_stageRow hh hρ j)
        hi).labels c obj hobj y).map (BookPage.labelObj S) := by
  have hD := P.isEdgeDegree_stageEdge hh hρ hj.le
  have hR : P.stageRow hh ρ j = rowOf (stageLab w j) (P.stageEdge hh ρ j) := by
    rw [stageRow, min_eq_left hj.le]
  rcases y with ⟨blk, r⟩ | cs | i | ⟨m, b⟩
  case old =>
    rw [P.windowFactors_old hh hB he S c hj sl hfix hρ (obj := obj) (hobj := hobj) hb hi]
    exact congrArg (fun z => [z]) (PageWindow.signedObj_oldLetter c obj hobj _ i)
  case new =>
    rw [P.windowFactors_new hh hB he S c hj sl hfix hρ (obj := obj) (hobj := hobj) hb hi]
    exact congrArg (fun z => [z]) (PageWindow.signedObj_newLetter c obj hobj _ m b)
  all_goals rw [hD.windowAt_rowOf (P.rimOf_stageEdge hh hρ hj.le).symm hR, windowFactors]
  · exact (P.signedObj_restStrands hh hB he S c hj sl hfix hρ hsl hD _ blk r (fun _ _ => rfl)
      fun _ _ _ => rfl).trans (congrArg _ (hD.map_restStrands _ blk r))
  · rw [show (bookWord w)[j] = ((bookWord w)[j].1, false) from Prod.ext rfl hb]
    refine (P.signedObj_slot hh hB he S c hj sl hsl cs).trans ?_
    cases cs <;> rfl

/-- **The factors of the window of a letter with the left slot above are the objects of the window
of the crossing of the stage after it.** -/
theorem signedObj_windowFactors_back (hb : (bookWord w)[j].2 = true)
    (hi : (bookWord w)[j].1.val + 1 < (P.stageRow hh ρ (j + 1)).blocks.length) (y : Strand) :
    (P.windowFactors hh ρ hB he S c hj sl y).map signedObj =
      ((windowAt c obj hobj (bookWord w)[j].1 (P.stageRow hh ρ (j + 1))
        (P.isRow_stageRow hh hρ (j + 1)) hi).labels c obj hobj y).map (BookPage.labelObj S) := by
  have hD := P.isEdgeDegree_stageEdge hh hρ (Nat.succ_le_of_lt hj)
  have hR : P.stageRow hh ρ (j + 1) = rowOf (stageLab w (j + 1)) (P.stageEdge hh ρ (j + 1)) := by
    rw [stageRow, min_eq_left (Nat.succ_le_of_lt hj)]
  rcases y with ⟨blk, r⟩ | cs | i | ⟨m, b⟩
  case old =>
    rw [P.windowFactors_old_back hh hB he S c hj sl hfix hρ (obj := obj) (hobj := hobj) hb hi]
    exact congrArg (fun z => [z]) (PageWindow.signedObj_oldLetter c obj hobj _ i)
  case new =>
    rw [P.windowFactors_new_back hh hB he S c hj sl hfix hρ (obj := obj) (hobj := hobj) hb hi]
    exact congrArg (fun z => [z]) (PageWindow.signedObj_newLetter c obj hobj _ m b)
  all_goals rw [hD.windowAt_rowOf (P.rimOf_stageEdge hh hρ (Nat.succ_le_of_lt hj)).symm hR,
    windowFactors]
  · refine (P.signedObj_restStrands hh hB he S c hj sl hfix hρ hsl hD _ blk r
      (fun z hz => P.stageEdge_succ_of_notMem hh ρ hj hz) fun i h₁ h₂ => ?_).trans
      (congrArg _ (hD.map_restStrands _ blk r))
    rw [stageLab_succ hj]
    exact congrArg _ (Fin.ext (Braid.adjSwap_val_other _ h₁ h₂))
  · rw [show (bookWord w)[j] = ((bookWord w)[j].1, true) from Prod.ext rfl hb]
    refine (P.signedObj_slot hh hB he S c hj sl hsl cs).trans ?_
    have e := stageLab_succ hj
    cases cs
    · refine congrArg (fun z => [z]) (ObjectProperty.FullSubcategory.ext (congrArg obj ?_))
      rw [show ((blockOf (stageLab w (j + 1)) (P.stageEdge hh ρ (j + 1))
        (slotBefore (bookWord w)[j].1)).lab) = stageLab w (j + 1) _ from rfl, e]
      exact congrArg _ (Fin.ext (Braid.adjSwap_val_left _ rfl).symm)
    · refine congrArg (fun z => [z]) (ObjectProperty.FullSubcategory.ext (congrArg obj ?_))
      rw [show ((blockOf (stageLab w (j + 1)) (P.stageEdge hh ρ (j + 1))
        (slotAfter (bookWord w)[j].1)).lab) = stageLab w (j + 1) _ from rfl, e]
      exact congrArg _ (Fin.ext (Braid.adjSwap_val_right _ rfl).symm)

omit hsl

/-! ### The coupons -/

/-- **The flips of a letter with the left slot below** have the faces and the coupons of the
tetrahedra of the crossing of its stage. -/
theorem coupon_letter (hb : (bookWord w)[j].2 = false) (m : Fin 9)
    (hi : (bookWord w)[j].1.val + 1 < (P.stageRow hh ρ j).blocks.length) :
    let V := windowAt c obj hobj (bookWord w)[j].1 (P.stageRow hh ρ j)
      (P.isRow_stageRow hh hρ j) hi
    let T := crossTetra d V.u V.ut V.left V.right V.gap V.leg V.top m
    let D := (ρ.labelling ((P.system hh hB).map e he)).data c (NeutralBraiding.ofCrossed S)
      fun h => h
    let flip : Fin (bookFlips w).length := ⟨letterStart n j + m, letterFlip_lt hj m⟩
    (∀ i, D.obj (flip, i) = PageWindow.faces c V m i) ∧
      if flipPositive m false then Arrow.mk (D.coupon flip) = Arrow.mk (positiveHom S c T
          (crossTetra_face V.isWindow m) (crossTetra_faces V.isWindow m))
      else Arrow.mk (D.coupon flip) = Arrow.mk (negativeHom S c T
          (crossTetra_face V.isWindow m) (crossTetra_faces V.isWindow m)) := by
  intro V T D flip
  have hV := (P.isEdgeDegree_stageEdge hh hρ hj.le).windowAt_rowOf (S := S) (c := c)
    (obj := obj) (hobj := hobj) (P.rimOf_stageEdge hh hρ hj.le).symm
    (show P.stageRow hh ρ j = _ by rw [stageRow, min_eq_left hj.le])
    (P.isRow_stageRow hh hρ j) _ hi
  have hT : Tetra.ofDeg ((ρ.labelling ((P.system hh hB).map e he)).deg flip) = T :=
    (P.ofDeg_labelling hh hB he hfix hρ hj hb m).trans (by simp only [T, V, hV]; rfl)
  obtain ⟨hf, hp, hn⟩ := faceColour_tetra (S := S) (c := c) _
    ((ρ.labelling ((P.system hh hB).map e he)).trans flip) hT (crossTetra_face V.isWindow m)
    (crossTetra_faces V.isWindow m)
  have hpos : ((P.system hh hB).map e he).positive flip = (lowFlip m).positive := by
    show ((bookFlips w)[letterStart n j + m.val]'(letterFlip_lt hj m)).positive = _
    simp only [getElem_bookFlips hj m.isLt, letterFlips, hb, windowFlips, List.getElem_map,
      List.getElem_ofFn, Flip.map, Fin.eta]
  have key : ∀ b, flipPositive m false = b → Arrow.mk (D.coupon flip) =
      Arrow.mk (tetraCoupon c (NeutralBraiding.ofCrossed S) (fun h => h)
        _ ((ρ.labelling ((P.system hh hB).map e he)).trans flip) b) := fun b hq =>
    congrArg (fun b => Arrow.mk (tetraCoupon c (NeutralBraiding.ofCrossed S) (fun h => h)
      _ ((ρ.labelling ((P.system hh hB).map e he)).trans flip) b))
      (hpos.trans ((flipPositive_eq m).1.symm.trans hq))
  refine ⟨hf, ?_⟩
  split_ifs with hq
  exacts [(key _ hq).trans hp, (key _ (Bool.eq_false_iff.2 hq)).trans hn]

/-- **The flips of a letter with the left slot above**, the last first, have the faces and the
coupons of the tetrahedra of the crossing of the stage after it, of the opposite sign. -/
theorem coupon_letter_back (hb : (bookWord w)[j].2 = true) (m : Fin 9)
    (hi : (bookWord w)[j].1.val + 1 < (P.stageRow hh ρ (j + 1)).blocks.length) :
    let V := windowAt c obj hobj (bookWord w)[j].1 (P.stageRow hh ρ (j + 1))
      (P.isRow_stageRow hh hρ (j + 1)) hi
    let T := crossTetra d V.u V.ut V.left V.right V.gap V.leg V.top m
    let D := (ρ.labelling ((P.system hh hB).map e he)).data c (NeutralBraiding.ofCrossed S)
      fun h => h
    let flip : Fin (bookFlips w).length := ⟨letterStart n j + m.rev, letterFlip_lt hj m.rev⟩
    (∀ i, D.obj (flip, i) = PageWindow.faces c V m i) ∧
      if flipPositive m true then Arrow.mk (D.coupon flip) = Arrow.mk (positiveHom S c T
          (crossTetra_face V.isWindow m) (crossTetra_faces V.isWindow m))
      else Arrow.mk (D.coupon flip) = Arrow.mk (negativeHom S c T
          (crossTetra_face V.isWindow m) (crossTetra_faces V.isWindow m)) := by
  intro V T D flip
  have hV := (P.isEdgeDegree_stageEdge hh hρ (Nat.succ_le_of_lt hj)).windowAt_rowOf (S := S)
    (c := c) (obj := obj) (hobj := hobj) (P.rimOf_stageEdge hh hρ (Nat.succ_le_of_lt hj)).symm
    (show P.stageRow hh ρ (j + 1) = _ by rw [stageRow, min_eq_left (Nat.succ_le_of_lt hj)])
    (P.isRow_stageRow hh hρ (j + 1)) _ hi
  have hT : Tetra.ofDeg ((ρ.labelling ((P.system hh hB).map e he)).deg flip) = T :=
    (P.ofDeg_labelling_back hh hB he hfix hρ hj hb m).trans (by simp only [T, V, hV]; rfl)
  obtain ⟨hf, hp, hn⟩ := faceColour_tetra (S := S) (c := c) _
    ((ρ.labelling ((P.system hh hB).map e he)).trans flip) hT (crossTetra_face V.isWindow m)
    (crossTetra_faces V.isWindow m)
  have hpos : ((P.system hh hB).map e he).positive flip = !(lowFlip m).positive := by
    show ((bookFlips w)[letterStart n j + m.rev.val]'(letterFlip_lt hj m.rev)).positive = _
    simp only [getElem_bookFlips hj m.rev.isLt, letterFlips, hb, windowFlips, List.getElem_map,
      List.getElem_ofFn, Flip.map, Flip.back, Fin.eta, Fin.rev_rev]
  have key : ∀ b, flipPositive m true = b → Arrow.mk (D.coupon flip) =
      Arrow.mk (tetraCoupon c (NeutralBraiding.ofCrossed S) (fun h => h)
        _ ((ρ.labelling ((P.system hh hB).map e he)).trans flip) b) := fun b hq =>
    congrArg (fun b => Arrow.mk (tetraCoupon c (NeutralBraiding.ofCrossed S) (fun h => h)
      _ ((ρ.labelling ((P.system hh hB).map e he)).trans flip) b))
      (hpos.trans ((flipPositive_eq m).2.symm.trans hq))
  refine ⟨hf, ?_⟩
  split_ifs with hq
  exacts [(key _ hq).trans hp, (key _ (Bool.eq_false_iff.2 hq)).trans hn]

end DefectTQFT.SurgeryHQFT.OpenBook.Presentation

end
