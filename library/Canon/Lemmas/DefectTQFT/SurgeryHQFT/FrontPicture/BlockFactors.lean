/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BlockBand
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.CouponBlocks
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.SignedSlabs

/-!
# The factors of the blocks of a picture

A braid of blocks only reads the factors of the blocks of its row, so it keeps its value when
factors of other blocks change.  A row through a germ reads the words of the spectators on the two
sides of the place where it meets the germ.

## Main results

* `RibbonGraphB.Diagram.HasBlockValue.congr_factors`: other factors off the row.
* `RibbonGraphB.Diagram.Germ.IsRow.words_eq`: the words beside a germ from any row through it.
* `RibbonGraphB.Diagram.HasBlockValue.trans_signed`, `HasSignedValue.trans_block`: a band without
  crossings does nothing to a value on factors.
-/

open CategoryTheory MonoidalCategory Autonomous Set
open TangleB.RibbonCat (signedObj)

universe v u

noncomputable section

namespace Autonomous

theorem expandCross_congr {L₁ L : Type*} {E E' : L₁ → List L} (p : Bool) :
    ∀ (i : ℕ) (l : List L₁), (∀ y ∈ l, E' y = E y) → expandCross E' p i l = expandCross E p i l
  | 0, [], _ => rfl
  | 0, [_], _ => rfl
  | 0, x :: y :: _, h => by simp [expandCross, h x, h y]
  | _ + 1, [], _ => rfl
  | i + 1, x :: l, h => by
    simp [expandCross, h x, expandCross_congr p i l fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- The expanded word only reads the numbers of factors in the row. -/
theorem expandWord_congr {L₁ L : Type*} {E E' : L₁ → List L} :
    ∀ (w : List (ℕ × Bool)) (l : List L₁), (∀ y ∈ l, E' y = E y) →
      expandWord E' w l = expandWord E w l
  | [], _, _ => rfl
  | s :: w, l, h => by
    simp only [expandWord, expandCross_congr s.2 s.1 l h,
      expandWord_congr w _ fun y hy => h y ((perm_swapAt s.1 l).mem_iff.1 hy)]

end Autonomous

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- Two places of a row with the same passage are one. -/
theorem Row.index_eq {P Q : D.Row} (e : P = Q) (a : Fin P.card) (b : Fin Q.card)
    (hr : P.ribbon a = Q.ribbon b) (ht : P.time a = Q.time b) : a.val = b.val := by
  subst e
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := P.isRow.ordered (show a < b from h)
    dsimp only at this
    rw [hr, ht] at this
    exact lt_irrefl _ this
  · have := P.isRow.ordered (show b < a from h)
    dsimp only at this
    rw [hr, ht] at this
    exact lt_irrefl _ this

/-- **The words beside a germ**: a row through the first branch of a row of the germ at the place
`q` has them before and after this place. -/
theorem Germ.IsRow.words_eq {a b z : ℝ} {ι : Type*} {G : Germ D a b ι} {i : ι} {es : List ι}
    (h : G.IsRow z (i :: es)) {N : ℕ} {γ : Fin N → Branch D} (hP : D.IsRowOf z γ) (q : Fin N)
    (hr : (γ q).ribbon = (G.branch i).ribbon) {s : ℝ} (hs : s ∈ Icc (γ q).start (γ q).stop)
    (hs' : s ∈ Icc (G.branch i).start (G.branch i).stop) (hz : (γ q).height s = z) :
    G.leftWord = hP.row.word.take q ∧ G.rightWord = hP.row.word.drop (q + (es.length + 1)) := by
  have e : hP.row = h.isRowOf.row := Row.eq_of_height rfl
  have hlt : G.left.length < (G.rowList (i :: es)).length := by simp [Germ.rowList]
  have hget : (G.rowList (i :: es)).get ⟨G.left.length, hlt⟩ = G.branch i := by
    simp [Germ.rowList]
  have hq : q.val = G.left.length := by
    refine Row.index_eq e q ⟨G.left.length, hlt⟩ ?_ ?_
    · show (γ q).ribbon = ((G.rowList (i :: es)).get ⟨G.left.length, hlt⟩).ribbon
      rw [hget, hr]
    · have hs₁ : hP.row.time q = s :=
        (γ q).injOn (hP.time_mem q) hs ((hP.height_time q).trans hz.symm)
      refine hs₁.trans (Eq.symm ?_)
      have h₁ := h.isRowOf.time_mem ⟨G.left.length, hlt⟩
      have h₂ := h.isRowOf.height_time ⟨G.left.length, hlt⟩
      rw [hget] at h₁ h₂
      refine (G.branch i).injOn h₁ hs' (h₂.trans ?_)
      show z = (D.strand (G.branch i).ribbon s).2.2
      rw [← hr]
      exact hz.symm
  have hword : hP.row.word =
      G.leftWord ++ ((i :: es).map G.letter ++ G.rightWord) := by
    rw [e, h.row_word]
  have hl : G.leftWord.length = q.val := by simp [Germ.leftWord, hq]
  rw [hword, ← hl, List.take_left, ← List.append_assoc,
    show G.leftWord.length + (es.length + 1) = (G.leftWord ++ (i :: es).map G.letter).length by
      simp, List.drop_left]
  exact ⟨rfl, rfl⟩

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ} {L₁ : Type*}

/-- **A braid of blocks has its value with any factors that agree on its row.** -/
theorem HasBlockValue.congr_factors {E E' : L₁ → List (C × Bool)} {P Q : D.Row}
    {w : List (ℕ × Bool)} {l m : List L₁} {h : braidList w l = m}
    (hv : HasBlockValue hθ D W L E P Q (braidTo (fun x => listObj signedObj (E x)) w h))
    (he : ∀ y ∈ l, E' y = E y) :
    HasBlockValue hθ D W L E' P Q (braidTo (fun x => listObj signedObj (E' x)) w h) := by
  obtain ⟨hp, hq, hv⟩ := hv
  have hl : flatMap' E' l = flatMap' E l :=
    congrArg List.flatten (List.map_congr_left he)
  have hm : flatMap' E' m = flatMap' E m :=
    congrArg List.flatten (List.map_congr_left fun y hy =>
      he y ((h ▸ perm_braidList w l).mem_iff.1 hy))
  have h' : braidList (expandWord E w l) (flatMap' E l) = flatMap' E m :=
    (braidList_expandWord E w l).trans (congrArg _ h)
  have h'' : braidList (expandWord E' w l) (flatMap' E' l) = flatMap' E' m :=
    (braidList_expandWord E' w l).trans (congrArg _ h)
  refine ⟨hp.trans hl.symm, hq.trans hm.symm, ?_⟩
  rw [factorMap_braidTo signedObj E h h'] at hv
  rw [factorMap_braidTo signedObj E' h h'']
  have key : ∀ {u u' v v' : List (C × Bool)} (_ : u = u') (_ : v = v') (hu : P.word = u)
      (hu' : P.word = u') (hv : Q.word = v) (hv' : Q.word = v') {W₁ W₂ : List (ℕ × Bool)}
      (_ : W₁ = W₂) (h₁ : braidList W₁ u = v) (h₂ : braidList W₂ u' = v'),
      (castIso signedObj hu).hom ≫ braidTo signedObj W₁ h₁ ≫ (castIso signedObj hv).inv =
        (castIso signedObj hu').hom ≫ braidTo signedObj W₂ h₂ ≫ (castIso signedObj hv').inv := by
    rintro u _ v _ rfl rfl hu hu' hv hv' W₁ _ rfl h₁ h₂
    rfl
  rw [key hl hm (hp.trans hl.symm) hp (hq.trans hm.symm) hq (expandWord_congr w l he) h'' h']
  exact hv

section Empty

variable {E : L₁ → List (C × Bool)} {P Q R : D.Row} {M : Type*} {o : M → C} {u v : List M}
  {l m : List L₁} {h₀ : braidList [] l = m}

/-- A band without crossings between rows of factors does nothing. -/
private theorem HasBlockValue.signed_id {x : List M}
    (hb : HasBlockValue hθ D W L E P Q (braidTo (fun y => listObj signedObj (E y)) [] h₀))
    (hx : P.word.map signedObj = x.map o ∨ Q.word.map signedObj = x.map o) :
    HasSignedValue hθ D W L o P Q (𝟙 (listObj o x)) := by
  obtain ⟨hP, hQ, hv⟩ := hb
  have he : braidList (expandWord E [] l) (flatMap' E l) = flatMap' E m :=
    (braidList_expandWord E [] l).trans (congrArg _ h₀)
  rw [factorMap_braidTo signedObj E h₀ he] at hv
  obtain rfl : l = m := h₀
  have hy : braidList [] P.word = Q.word := hP.trans hQ.symm
  have key : ∀ {U u v : List (C × Bool)} (a : u = U) (b : v = U) (c : braidList [] U = U)
      (e : braidList [] u = v),
      (castIso signedObj a).hom ≫ braidTo signedObj [] c ≫ (castIso signedObj b).inv =
        braidTo signedObj [] e := by
    rintro U u v rfl rfl c e
    simp
  have hv' : HasSlabValue hθ D W L P Q (braidTo signedObj [] hy) := key hP hQ he hy ▸ hv
  have hP' : P.word.map signedObj = x.map o :=
    hx.elim id fun h => (congrArg (List.map signedObj) hy).trans h
  have h := (hasSignedValue_braidTo_iff hP' (m := x) rfl hy).2 hv'
  exact (Category.comp_id (𝟙 (listObj o x))) ▸ h

/-- **A band without crossings below a value.** -/
theorem HasBlockValue.trans_signed
    (hb : HasBlockValue hθ D W L E P Q (braidTo (fun y => listObj signedObj (E y)) [] h₀))
    {f : listObj o u ⟶ listObj o v} (hf : HasSignedValue hθ D W L o Q R f) (hQ : Q.height ∈ L)
    (hP : P.height ∈ insert 0 L) (hR : R.height ∈ insert 1 L) (hL : L ⊆ Set.Ioo 0 1)
    (hPQ : P.height < Q.height) (hQR : Q.height < R.height) :
    HasSignedValue hθ D W L o P R f := by
  simpa using (hb.signed_id (Or.inr hf.1)).trans hf hQ hP hR hL hPQ hQR

/-- **A band without crossings above a value.** -/
theorem HasSignedValue.trans_block {f : listObj o u ⟶ listObj o v}
    (hf : HasSignedValue hθ D W L o P Q f)
    (hb : HasBlockValue hθ D W L E Q R (braidTo (fun y => listObj signedObj (E y)) [] h₀))
    (hQ : Q.height ∈ L) (hP : P.height ∈ insert 0 L) (hR : R.height ∈ insert 1 L)
    (hL : L ⊆ Set.Ioo 0 1) (hPQ : P.height < Q.height) (hQR : Q.height < R.height) :
    HasSignedValue hθ D W L o P R f := by
  obtain ⟨_, hq, -⟩ := id hf
  simpa using hf.trans (hb.signed_id (Or.inl hq)) hQ hP hR hL hPQ hQR

end Empty

end RibbonGraphB.Diagram

end
