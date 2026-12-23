/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Weights.LetterLegs
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookWindows.Value

/-!
# Endomorphisms at the triangles of the row at rest are absorbed by the book

Every triangle of the row at rest is replaced by a flip of the book.  So endomorphisms behind the
operator of a book are endomorphisms at the legs of the coupons that replace them first.

## Main definitions

* `FieldTheoryResults.Orbifold.bookAbsorb`: the coupons of a book with these endomorphisms.

## Main results

* `FieldTheoryResults.Orbifold.bookOp_rowLines`: the book absorbs the endomorphisms of its row.
-/

open CategoryTheory MonoidalCategory Autonomous
open Braid.BraidGroup (adjSwap)
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (letterPlace)
open DefectTQFT.BookPage (pictureStrands)
open TangleB.RibbonCat (signedObj)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-! ### Kept values along a list of flips -/

section Kept

variable {V V' : Type*} {N : ℕ} {α : Type*} [One α] (g : Fin N → α)

/-- Before the flips all values are kept. -/
theorem keptValue_zero (L : List (Flip V N)) : keptValue g L 0 = g :=
  funext fun x => if_pos (isKept_zero L x)

/-- Values at renamed triangles. -/
theorem keptValue_map {M : ℕ} (g : Fin M → α) (e : V → V') (ι : Fin N ↪ Fin M)
    (L : List (Flip V N)) (m : ℕ) (j : Fin N) :
    keptValue g (L.map (Flip.map e ι)) m (ι j) = keptValue (g ∘ ι) L m j := by
  simp only [keptValue, isKept_map, Function.comp_apply]

/-- **Values kept along a part of a list read in renamed triangles.** -/
theorem keptValue_add {L : List (Flip V N)} {L' : List (Flip V' N)} (σ : Equiv.Perm (Fin N))
    {e : V' → V} {s m : ℕ} (h : (L.drop s).take L'.length = L'.map (Flip.map e σ.symm))
    (hm : m ≤ L'.length) (y : Fin N) :
    keptValue g L (s + m) (σ.symm y) = keptValue (fun x => keptValue g L s (σ.symm x)) L' m y := by
  have hk : IsKept L (s + m) (σ.symm y) ↔ IsKept L s (σ.symm y) ∧ IsKept L' m y := by
    have e' : L.take (s + m) = L.take s ++ (L'.take m).map (Flip.map e σ.symm) := by
      rw [List.take_add, List.map_take, ← h, List.take_take, min_eq_left hm]
    simp only [IsKept, e', List.mem_append, or_imp, forall_and, List.forall_mem_map, Flip.map,
      σ.symm.injective.eq_iff, ne_eq]
  simp only [keptValue]
  by_cases h₁ : IsKept L' m y <;> by_cases h₀ : IsKept L s (σ.symm y) <;> simp [hk, h₁, h₀]

/-- Flips beyond the last change nothing. -/
theorem keptValue_eq_one {L : List (Flip V N)} (x : Fin N) (h : ∃ f ∈ L, ∃ b, f.pair b = x) :
    keptValue g L L.length x = 1 := by
  refine if_neg fun hk => ?_
  obtain ⟨f, hf, b, hb⟩ := h
  exact hk f (by rwa [List.take_length]) b hb

/-- A triangle a flip has replaced has the value one. -/
theorem keptValue_pair {L : List (Flip V N)} {i m : ℕ} (hi : i < L.length) (him : i < m)
    (c : Bool) : keptValue g L m (L[i].pair c) = 1 :=
  if_neg fun hk => hk _ (List.mem_take_iff_getElem.2 ⟨i, by omega, rfl⟩) c rfl

end Kept

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {X : C}
  {n : ℕ}

/-! ### Rows -/

/-- The endomorphisms of a row, read on other objects at the slots. -/
theorem castIso_rowLines (g : Fin (4 * (n + 1)) → End X) {sl sl' : Fin n → C} (h : sl = sl') :
    (castIso signedObj (congrArg (rowWord X) h)).hom ≫ rowLines g sl' =
      rowLines g sl ≫ (castIso signedObj (congrArg (rowWord X) h)).hom := by
  subst h
  simp

/-- Without endomorphisms the row has the identity. -/
theorem rowLines_one (sl : Fin n → C) :
    rowLines (fun _ => (1 : End X)) sl = 𝟙 _ := by
  rw [rowLines, lineMap_eq_id ?_]
  · simp
  · intro d hd
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hd
    rcases z with x | i
    · exact signedEnd_id _
    · rfl

variable [BraidedCategory C]

omit [RightRigidCategory C] in
/-- The renamed factors about a pair. -/
theorem flatMap'_pairE_map {A B : Type*} (p : A → B) (a b : A) : ∀ l : List (Option A),
    flatMap' (pairE (p a) (p b)) (l.map (Option.map p)) = (flatMap' (pairE a b) l).map p
  | [] => rfl
  | some x :: l => congrArg (p x :: ·) (flatMap'_pairE_map p a b l)
  | none :: l => congrArg (fun m => p a :: p b :: m) (flatMap'_pairE_map p a b l)

omit [BraidedCategory C] in
/-- **A coupon of two neighbours that absorbs their endomorphisms**, in a row of decorated
letters. -/
theorem pairAct_decor {d₀ d₁ e₀ e₁ : Decor C}
    {f f' : signedObj d₀.1 ⊗ signedObj d₁.1 ⟶ signedObj e₀.1 ⊗ signedObj e₁.1}
    (h : (d₀.2 ⊗ₘ d₁.2) ≫ f' = f ≫ (e₀.2 ⊗ₘ e₁.2)) :
    ∀ (l : List (Option (Decor C))) {l' : List (Option (C × Bool))}
      (_ : l' = l.map (Option.map Sigma.fst))
      (ee : flatMap' (pairE e₀.1 e₁.1) l' = (flatMap' (pairE e₀ e₁) l).map Sigma.fst)
      (de : flatMap' (pairE d₀.1 d₁.1) l' = (flatMap' (pairE d₀ d₁) l).map Sigma.fst),
      pairAct signedObj f l' ≫ ((castIso signedObj ee).hom ≫
          lineMap (flatMap' (pairE e₀ e₁) l) ≫ (castIso signedObj ee).inv) =
        ((castIso signedObj de).hom ≫ lineMap (flatMap' (pairE d₀ d₁) l) ≫
          (castIso signedObj de).inv) ≫ pairAct signedObj f' l'
  | [], _, rfl, _, _ => by
    show 𝟙 _ ≫ ((castIso signedObj (rfl : ([] : List (C × Bool)) = [])).hom ≫ 𝟙 _ ≫
        (castIso signedObj (rfl : ([] : List (C × Bool)) = [])).inv) =
      ((castIso signedObj (rfl : ([] : List (C × Bool)) = [])).hom ≫ 𝟙 _ ≫
        (castIso signedObj (rfl : ([] : List (C × Bool)) = [])).inv) ≫ 𝟙 _
    simp
  | some x :: l, _, rfl, ee, de => by
    have conj : ∀ {A B : List (C × Bool)} (e : A = B) (e' : x.1 :: A = x.1 :: B)
        (α : signedObj x.1 ⟶ signedObj x.1) (β : listObj signedObj B ⟶ listObj signedObj B),
        (castIso signedObj e').hom ≫
            (show listObj signedObj (x.1 :: B) ⟶ listObj signedObj (x.1 :: B) from α ⊗ₘ β) ≫
            (castIso signedObj e').inv =
          α ⊗ₘ ((castIso signedObj e).hom ≫ β ≫ (castIso signedObj e).inv) := by
      rintro _ _ rfl e' α β; simp
    have ih := pairAct_decor h l rfl (List.tail_eq_of_cons_eq ee) (List.tail_eq_of_cons_eq de)
    have aux : ∀ {S T : C} {P P' : S ⟶ T} {F : S ⟶ S} {G : T ⟶ T}, P ≫ G = F ≫ P' →
        signedObj x.1 ◁ P ≫ (x.2 ⊗ₘ G) = (x.2 ⊗ₘ F) ≫ signedObj x.1 ◁ P' := by
      intro S T P P' F G hh
      simp only [← id_tensorHom, tensorHom_comp_tensorHom, hh, Category.id_comp, Category.comp_id]
    exact (congrArg (_ ≫ ·) (conj _ ee x.2 _)).trans
      ((aux ih).trans (congrArg (· ≫ _) (conj _ de x.2 _).symm))
  | none :: l, _, rfl, ee, de => by
    have conj : ∀ {a b : C × Bool} {A B : List (C × Bool)} (e : A = B)
        (e' : a :: b :: A = a :: b :: B) (α : signedObj a ⟶ signedObj a)
        (α' : signedObj b ⟶ signedObj b) (β : listObj signedObj B ⟶ listObj signedObj B),
        (castIso signedObj e').hom ≫
            (show listObj signedObj (a :: b :: B) ⟶ listObj signedObj (a :: b :: B) from
              α ⊗ₘ α' ⊗ₘ β) ≫
            (castIso signedObj e').inv =
          α ⊗ₘ α' ⊗ₘ ((castIso signedObj e).hom ≫ β ≫ (castIso signedObj e).inv) := by
      rintro a b _ _ rfl e' α α' β; simp
    have ih := pairAct_decor h l rfl
      (List.tail_eq_of_cons_eq (List.tail_eq_of_cons_eq ee))
      (List.tail_eq_of_cons_eq (List.tail_eq_of_cons_eq de))
    have aux : ∀ {A B A' B' S T : C} {φ φ' : A ⊗ B ⟶ A' ⊗ B'} {α : A ⟶ A} {β : B ⟶ B}
        {α' : A' ⟶ A'} {β' : B' ⟶ B'} {P P' : S ⟶ T} {F : S ⟶ S} {G : T ⟶ T},
        (α ⊗ₘ β) ≫ φ' = φ ≫ (α' ⊗ₘ β') → P ≫ G = F ≫ P' →
        (A ◁ B ◁ P ≫ (α_ A B T).inv ≫ φ ▷ T ≫ (α_ A' B' T).hom) ≫ (α' ⊗ₘ β' ⊗ₘ G) =
          (α ⊗ₘ β ⊗ₘ F) ≫ A ◁ B ◁ P' ≫ (α_ A B T).inv ≫ φ' ▷ T ≫ (α_ A' B' T).hom := by
      intro A B A' B' S T φ φ' α β α' β' P P' F G h₁ h₂
      have e₁ : ∀ {R : C} (Q : S ⟶ R) (ψ : A ⊗ B ⟶ A' ⊗ B'),
          A ◁ B ◁ Q ≫ (α_ A B R).inv ≫ ψ ▷ R ≫ (α_ A' B' R).hom =
            (α_ A B S).inv ≫ (ψ ⊗ₘ Q) ≫ (α_ A' B' R).hom := by
        intro R Q ψ
        rw [MonoidalCategory.tensorHom_def', Category.assoc,
          ← associator_inv_naturality_right_assoc]
      rw [e₁, e₁, Category.assoc, Category.assoc, ← associator_naturality,
        tensorHom_comp_tensorHom_assoc, ← h₁, h₂, ← tensorHom_comp_tensorHom_assoc,
        ← associator_inv_naturality_assoc]
    exact (congrArg (_ ≫ ·) (conj _ ee e₀.2 e₁.2 _)).trans
      ((aux h ih).trans (congrArg (· ≫ _) (conj _ de d₀.2 d₁.2 _).symm))

variable (θ : 𝟭 C ≅ 𝟭 C)

/-- The row at rest has every strand once. -/
theorem nodup_pictureStrands : (pictureStrands n).Nodup := by
  rw [pictureStrands_eq_seamRow, List.nodup_iff_pairwise_ne]
  refine (pairwise_seamRow n).imp fun {u v} huv e => ?_
  subst e
  exact lt_irrefl _ huv

omit [BraidedCategory C] in
/-- The letter of a decorated strand. -/
theorem map_pageDecor_fst (g : Fin (4 * (n + 1)) → End X) (sl : Fin n → C)
    (l : List (PageStrand n)) :
    (l.map (pageDecor g sl)).map Sigma.fst = l.map (pageFactor X sl) := by
  rw [List.map_map]
  exact List.map_congr_left fun z _ => by rcases z with x | i <;> rfl

/-- The coupon at a corner with the endomorphisms of its two triangles. -/
def cornerAbsorb (f : Flip (Model.Vertex n) (4 * (n + 1))) (g : Fin (4 * (n + 1)) → End X)
    (t : X ⊗ X ⟶ X ⊗ X) : X ⊗ X ⟶ X ⊗ X :=
  absorbCoupon f.order f.positive (fun c => g (f.pair c)) t

/-- **An excursion of two neighbours absorbs their endomorphisms by its coupon on the way out**:
the row is `pre`, the triangles `c` and `d` of the flip `F` and `post`. -/
theorem excursion_rowLines (g : Fin (4 * (n + 1)) → End X) (sl : Fin n → C)
    (t t' : X ⊗ X ⟶ X ⊗ X) {F : Flip (Model.Vertex n) (4 * (n + 1))} {c d : Bool}
    {pre post : List (PageStrand n)} (hcd : c ≠ d)
    (hs : pictureStrands n = pre ++ Sum.inl (F.pair c) :: Sum.inl (F.pair d) :: post)
    (hc : (rowTable n (F.pair c)).2 = true) (hd : (rowTable n (F.pair d)).2 = false)
    (e : [lineLeg F.order F.positive false 0, lineLeg F.order F.positive false 1,
        lineLeg F.order F.positive true 0, lineLeg F.order F.positive true 1] =
      [some c, none, some d, none])
    (hu : rowWord X sl = flatMap' (pairE (X, false) (X, true))
      ((pre.map (pageFactor X sl)).map some ++
        none :: (post.map (pageFactor X sl)).map some)) :
    ((castIso signedObj hu).hom ≫ pairAct signedObj (cornerTurns X θ t t')
        ((pre.map (pageFactor X sl)).map some ++ none :: (post.map (pageFactor X sl)).map some) ≫
        (castIso signedObj hu).inv) ≫ rowLines g sl =
      rowLines (keptValue (α := End X) g [F] 1) sl ≫
        ((castIso signedObj hu).hom ≫ pairAct signedObj (cornerTurns X θ (cornerAbsorb F g t) t')
          ((pre.map (pageFactor X sl)).map some ++ none :: (post.map (pageFactor X sl)).map some) ≫
          (castIso signedObj hu).inv) := by
  set g' := keptValue (α := End X) g [F] 1
  have hpair : ∀ b, b = c ∨ b = d := fun b => by
    cases b <;> cases c <;> cases d <;> simp at hcd ⊢
  have hout : ∀ z ∈ pre ++ post, pageDecor g' sl z = pageDecor g sl z := by
    intro z hz
    rcases z with x | i
    · have hnd := hs ▸ nodup_pictureStrands (n := n)
      have hk : IsKept [F] 1 x := fun f hf b he => by
        obtain rfl : f = F := by simpa using hf
        have hz' : Sum.inl x ∈ pre ++ post := hz
        rw [List.nodup_append] at hnd
        simp only [List.mem_append] at hz'
        subst he
        rw [List.nodup_cons, List.nodup_cons, List.mem_cons] at hnd
        obtain ⟨-, ⟨hc', hd', -⟩, hne⟩ := hnd
        rcases hpair b with rfl | rfl <;> rcases hz' with h | h
        · exact hne _ h _ List.mem_cons_self rfl
        · exact hc' (Or.inr h)
        · exact hne _ h _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
        · exact hd' h
      exact congrArg lineDecor (Prod.ext (if_pos hk : keptValue g [F] 1 x = g x) rfl)
    · rfl
  let L : List (Option (Decor C)) := (pre.map (pageDecor g sl)).map some ++
    none :: (post.map (pageDecor g sl)).map some
  have hL : ((pre.map (pageFactor X sl)).map some ++
      none :: (post.map (pageFactor X sl)).map some) = L.map (Option.map Sigma.fst) := by
    rw [← map_pageDecor_fst g sl pre, ← map_pageDecor_fst g sl post]
    simp [L, Function.comp_def]
  have key : (signedEnd (X := X) (g' (F.pair c)) false ⊗ₘ signedEnd (X := X) (g' (F.pair d)) true) ≫
      cornerTurns X θ (cornerAbsorb F g t) t' =
      cornerTurns X θ t t' ≫
        (signedEnd (X := X) (g (F.pair c)) false ⊗ₘ signedEnd (X := X) (g (F.pair d)) true) := by
    have hp : ∀ b, g' (F.pair b) = 1 := fun b =>
      keptValue_pair g (L := [F]) (i := 0) Nat.one_pos Nat.one_pos b
    have k := leftTurn_absorb θ (u := 1) (v := 1) (h := fun b => g (F.pair b)) (t := t)
      (l := g (F.pair c)) (r := g (F.pair d)) e rfl rfl rfl rfl
    rw [signedEnd_pair_one _ _ rfl rfl, Category.id_comp] at k
    rw [signedEnd_pair_one _ _ (hp c) (hp d), Category.id_comp]
    show rightTurn θ X t' ≫ leftTurn θ X _ = (rightTurn θ X t' ≫ leftTurn θ X t) ≫ _
    rw [Category.assoc]
    exact congrArg (_ ≫ ·) k
  have fst : ∀ a b : End X, flatMap' (pairE (X, false) (X, true))
      ((pre.map (pageFactor X sl)).map some ++ none :: (post.map (pageFactor X sl)).map some) =
      (flatMap' (pairE (lineDecor (a, false)) (lineDecor (b, true))) L).map Sigma.fst := fun a b =>
    hL ▸ flatMap'_pairE_map Sigma.fst (lineDecor (a, false)) (lineDecor (b, true)) L
  have row : ∀ G : Fin (4 * (n + 1)) → End X, (∀ z ∈ pre ++ post,
      pageDecor G sl z = pageDecor g sl z) →
      flatMap' (pairE (lineDecor (G (F.pair c), false)) (lineDecor (G (F.pair d), true))) L =
        (pictureStrands n).map (pageDecor G sl) := fun G hG => by
    rw [flatMap'_pairE, hs]
    simp only [List.map_append, List.map_cons, pageDecor, Sum.elim_inl, hc, hd, Bool.not_true,
      Bool.not_false]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun z hz => (hG z ?_).symm)
      (congrArg₂ List.cons rfl (congrArg₂ List.cons rfl
        (List.map_congr_left fun z hz => (hG z ?_).symm))) <;> simp [hz]
  exact castIso_passes (row g' hout) (row g fun _ _ => rfl) (fst _ _) _ (fst _ _) _ hu.symm hu.symm
    (pairAct_decor (d₀ := lineDecor (g' (F.pair c), false))
      (d₁ := lineDecor (g' (F.pair d), true)) (e₀ := lineDecor (g (F.pair c), false))
      (e₁ := lineDecor (g (F.pair d), true)) key L hL (fst _ _) (fst _ _))

/-- **The excursion at the left corner absorbs the endomorphisms of its two triangles.** -/
theorem leftCornerOp_rowLines (g : Fin (4 * (n + 1)) → End X) (sl : Fin n → C)
    (t t' : X ⊗ X ⟶ X ⊗ X) :
    leftCornerOp X θ sl t t' ≫ rowLines g sl =
      rowLines (keptValue (α := End X) g [cornerLeft n] 1) sl ≫
        leftCornerOp X θ sl (cornerAbsorb (cornerLeft n) g t) t' := by
  have hf : fanList n false = (.inr (.inl (0, false)) : Index n) :: (fanList n false).tail := by
    rw [fanList, List.finRange_succ, List.flatMap_cons, List.cons_append, List.tail_cons]
  refine excursion_rowLines θ g sl t t' (F := cornerLeft n) (c := false) (d := true) (pre := [])
    (post := (pictureStrands n).drop 2) Bool.false_ne_true ?_ ?_ ?_
    (by simp only [cornerLeft, quadFlip]; decide) _
  · simp only [pictureStrands, List.map_cons, List.cons_append]
    rw [hf]
    simp [cornerLeft, quadFlip]
  all_goals simp [cornerLeft, quadFlip, rowTable, rowClockwise]

/-- **The excursion at the right corner absorbs the endomorphisms of its two triangles.** -/
theorem rightCornerOp_rowLines (g : Fin (4 * (n + 1)) → End X) (sl : Fin n → C)
    (t t' : X ⊗ X ⟶ X ⊗ X) :
    rightCornerOp X θ sl t t' ≫ rowLines g sl =
      rowLines (keptValue (α := End X) g [cornerRight n] 1) sl ≫
        rightCornerOp X θ sl (cornerAbsorb (cornerRight n) g t) t' := by
  obtain ⟨T, hf⟩ : ∃ T, fanList n true = T ++ [(.inr (.inl (Fin.last n, true)) : Index n)] :=
    ⟨_, by rw [fanList, List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton,
      dif_neg (by simp)]⟩
  obtain ⟨Y, hY⟩ : ∃ Y, pictureStrands n = Y ++
      [Sum.inl (number n (.inr (.inl (Fin.last n, true)))),
        Sum.inl (number n (.inr (.inr true)))] :=
    ⟨((.inr (.inr false) : Index n) :: fanList n false).map (Sum.inl ∘ number n) ++
      ((List.finRange n).map Sum.inr ++ T.map (Sum.inl ∘ number n)),
      by simp [pictureStrands, hf]⟩
  refine excursion_rowLines θ g sl t t' (F := cornerRight n) (c := true) (d := false)
    (pre := (pictureStrands n).dropLast.dropLast) (post := []) (Bool.false_ne_true ·.symm) ?_ ?_ ?_
    (by simp only [cornerRight, quadFlip]; decide) _
  · simp [hY, cornerRight, quadFlip, List.dropLast_append_of_ne_nil]
  all_goals simp [cornerRight, quadFlip, rowTable, rowClockwise]

/-! ### The book -/

variable {w : List (Fin (n - 1) × Bool)}

/-- **The coupons of a book with endomorphisms of the row at rest**: at a triangle at the leg of
the flip that replaces it first. -/
def bookAbsorb (g : Fin (4 * (n + 1)) → End X) (f : Fin (bookFlips w).length → (X ⊗ X ⟶ X ⊗ X))
    (k : Fin (bookFlips w).length) : X ⊗ X ⟶ X ⊗ X :=
  absorbCoupon (bookFlips w)[k].order (bookFlips w)[k].positive
    (fun c => keptValue g (bookFlips w) k ((bookFlips w)[k].pair c)) (f k)

omit [RightRigidCategory C] [BraidedCategory C] in
/-- The flips of a letter of a book, together. -/
theorem drop_take_letterFlips {j : ℕ} (hj : j < (bookWord w).length) :
    ((bookFlips w).drop (letterStart n j)).take (letterFlips (bookWord w)[j]).length =
      (letterFlips (bookWord w)[j]).map (Flip.map
        (Model.rename (Braid.strandPerm ((bookWord w).take j))⁻¹)
        (wordIndex ((bookWord w).take j)).symm) := by
  have hle : letterStart n j + 9 ≤ (bookFlips w).length := by
    have := letterStart_le (w := w) (Nat.succ_le_of_lt hj)
    simp only [letterStart] at this ⊢
    omega
  refine List.ext_getElem ?_ fun m h₁ h₂ => ?_
  · simp [length_letterFlips]
    omega
  · rw [List.length_map, length_letterFlips] at h₂
    rw [List.getElem_take, List.getElem_drop, List.getElem_map]
    exact getElem_bookFlips hj h₂ (by omega)

/-- The values that are kept at the row before the letter `j`, by its numbers. -/
def stageKept (w : List (Fin (n - 1) × Bool)) (g : Fin (4 * (n + 1)) → End X) (j : ℕ)
    (x : Fin (4 * (n + 1))) : End X :=
  keptValue g (bookFlips w) (letterStart n j) ((wordIndex ((bookWord w).take j)).symm x)

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] in
/-- A letter keeps what is kept after it. -/
theorem letterKept_stageKept (g : Fin (4 * (n + 1)) → End X) {j : ℕ}
    (hj : j < (bookWord w).length) :
    letterKept (stageKept w g j) (bookWord w)[j] = stageKept w g (j + 1) := by
  funext x
  have hs : letterStart n (j + 1) = letterStart n j + 9 := by simp [letterStart]; omega
  have he : (wordIndex ((bookWord w).take (j + 1))).symm x =
      (wordIndex ((bookWord w).take j)).symm ((closeIndex (bookWord w)[j]).symm x) := by
    rw [List.take_succ_eq_append_getElem hj, wordIndex_concat]
    rfl
  rw [letterKept, stageKept, he, hs]
  exact (keptValue_add g (wordIndex ((bookWord w).take j)) (drop_take_letterFlips hj)
    (length_letterFlips _).ge _).symm

omit [RightRigidCategory C] [BraidedCategory C] in
/-- The coupons of a letter of the book with the endomorphisms that reach it. -/
theorem letterCoupons_bookAbsorb (g : Fin (4 * (n + 1)) → End X)
    (f : Fin (bookFlips w).length → (X ⊗ X ⟶ X ⊗ X)) {j : ℕ} (hj : j < (bookWord w).length) :
    letterCoupons (bookAbsorb g f) hj =
      windowAbsorb (bookWord w)[j].2 (stageKept w g j ∘ place (bookWord w)[j].1)
        (letterCoupons f hj) := by
  funext q
  obtain ⟨m, hm⟩ : ∃ m, letterPlace (bookWord w)[j].2 q = m := ⟨_, rfl⟩
  have hlt := Presentation.letterFlip_lt hj m
  have hL : (letterFlips (bookWord w)[j])[m.val]'(by rw [length_letterFlips]; exact m.isLt) =
      Flip.map (embed (bookWord w)[j].1) (place (bookWord w)[j].1)
        ((windowFlips (bookWord w)[j].2)[m.val]'(by rw [length_windowFlips]; exact m.isLt)) := by
    simp [letterFlips]
  have hget := getElem_bookFlips hj m.isLt hlt
  rw [hL] at hget
  subst hm
  simp only [letterCoupons, bookAbsorb, windowAbsorb, Fin.getElem_fin, hget, Flip.map]
  refine congrArg (fun h => absorbCoupon _ _ h _) (funext fun c => ?_)
  rw [keptValue_add g (wordIndex ((bookWord w).take j)) (drop_take_letterFlips hj)
    ((letterPlace _ q).isLt.le.trans (length_letterFlips _).ge)]
  exact keptValue_map (stageKept w g j) (embed (bookWord w)[j].1) (place (bookWord w)[j].1) _ _ _

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] in
/-- **Every triangle is taken**: nothing is kept at the end. -/
theorem stageKept_length (g : Fin (4 * (n + 1)) → End X) :
    stageKept w g (bookWord w).length = fun _ => 1 := by
  funext x
  rw [stageKept, letterStart_length]
  exact keptValue_eq_one g _ (exists_pair w _)

/-- The letters pass what they do not absorb. -/
theorem lettersOp_rowLines (g : Fin (4 * (n + 1)) → End X)
    (f : Fin (bookFlips w).length → (X ⊗ X ⟶ X ⊗ X)) (sl : Fin n → C) :
    ∀ (j : ℕ) (hj : j ≤ (bookWord w).length),
      lettersOp θ X sl f j hj ≫ rowLines (stageKept w g 0) sl =
        rowLines (stageKept w g j) (stageSlots w sl j) ≫ lettersOp θ X sl (bookAbsorb g f) j hj
  | 0, _ => castIso_rowLines _ (stageSlots_zero sl)
  | j + 1, hj => by
    rw [lettersOp, lettersOp, Category.assoc, lettersOp_rowLines g f sl j (Nat.le_of_succ_le hj),
      Category.assoc, ← Category.assoc (letterOp θ X _ _ _), letterOp_rowLines,
      ← letterCoupons_bookAbsorb g f hj, letterKept_stageKept g hj, Category.assoc,
      ← Category.assoc, castIso_rowLines _ (stageSlots_succ sl hj)]
    simp only [Category.assoc]

omit w in
/-- The excursions at rest absorb what the corners take. -/
theorem restOp_rowLines {w : List (Fin (n + 2 - 1) × Bool)}
    (g : Fin (4 * (n + 2 + 1)) → End X) (f : Fin (bookFlips w).length → (X ⊗ X ⟶ X ⊗ X))
    (sl : Fin (n + 2) → C) :
    restOp X θ sl (restCoupons f) ≫ rowLines g sl =
      rowLines (stageKept w g 0) sl ≫ restOp X θ sl (restCoupons (bookAbsorb g f)) := by
  have hS : staticFlips (n + 2) = [cornerLeft (n + 2), (cornerLeft (n + 2)).back,
      cornerRight (n + 2), (cornerRight (n + 2)).back] := rfl
  have hL : (bookFlips w) = [cornerLeft (n + 2), (cornerLeft (n + 2)).back,
      cornerRight (n + 2), (cornerRight (n + 2)).back] ++ wordFlips (bookWord w) :=
    congrArg (· ++ _) hS
  have hlen : 4 ≤ (bookFlips w).length := by simp [hL]
  have h₀ : stageKept w g 0 = keptValue (α := End X)
      (keptValue (α := End X) g [cornerLeft (n + 2)] 1) [cornerRight (n + 2)] 1 := by
    funext x
    simp only [stageKept, letterStart, hS]
    show keptValue g (bookFlips w) 4 x = _
    simp [keptValue, IsKept, hL, Flip.back]
    split_ifs <;> simp_all
  have e : ∀ (m : ℕ) (hm : m < 4), restCoupons (bookAbsorb g f) m = absorbCoupon
      ((staticFlips (n + 2))[m]'(by simp [hS, hm])).order
      ((staticFlips (n + 2))[m]'(by simp [hS, hm])).positive
      (fun c => keptValue g (bookFlips w) m (((staticFlips (n + 2))[m]'(by simp [hS, hm])).pair c))
      (restCoupons f m) := fun m hm => by
    have hm' : m < (bookFlips w).length := by omega
    have hget : (bookFlips w)[m] = (staticFlips (n + 2))[m]'(by simp [hS, hm]) :=
      List.getElem_append_left _
    simp only [restCoupons, dif_pos hm', bookAbsorb, Fin.getElem_fin, hget]
  have e1 : restCoupons (bookAbsorb g f) 1 = restCoupons f 1 := by
    rw [e 1 (by omega)]
    refine (congrArg (fun h => absorbCoupon _ _ h _) (funext fun c => ?_)).trans
      (absorbCoupon_one _ _ _)
    cases c <;> simp [keptValue, IsKept, hL, hS, Flip.back]
  have e3 : restCoupons (bookAbsorb g f) 3 = restCoupons f 3 := by
    rw [e 3 (by omega)]
    refine (congrArg (fun h => absorbCoupon _ _ h _) (funext fun c => ?_)).trans
      (absorbCoupon_one _ _ _)
    cases c <;> simp [keptValue, IsKept, hL, hS, Flip.back]
  have e0 : restCoupons (bookAbsorb g f) 0 =
      cornerAbsorb (cornerLeft (n + 2)) g (restCoupons f 0) := by
    rw [e 0 (by omega)]
    simp only [hS, keptValue_zero]
    rfl
  have e2 : restCoupons (bookAbsorb g f) 2 = cornerAbsorb (cornerRight (n + 2))
      (keptValue (α := End X) g [cornerLeft (n + 2)] 1) (restCoupons f 2) := by
    rw [e 2 (by omega)]
    refine congrArg (fun h => absorbCoupon _ _ h _) (funext fun c => ?_)
    simp [keptValue, IsKept, hL, hS, Flip.back]
  simp only [restOp, e0, e1, e2, e3, h₀]
  rw [Category.assoc, leftCornerOp_rowLines, ← Category.assoc, rightCornerOp_rowLines,
    Category.assoc]

/-- **A book absorbs the endomorphisms at the triangles behind it.** -/
theorem bookOp_rowLines (hn : 2 ≤ n) (g : Fin (4 * (n + 1)) → End X) (sl : Fin n → C)
    (h : ∀ k, sl (Braid.strandPerm w k) = sl k)
    (f : Fin (bookFlips w).length → (X ⊗ X ⟶ X ⊗ X)) :
    bookOp θ X sl h f ≫ rowLines g sl = bookOp θ X sl h (bookAbsorb g f) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [bookOp, bookOp, Category.assoc, Category.assoc, restOp_rowLines,
    ← Category.assoc (lettersOp θ X sl f _ _), lettersOp_rowLines, stageKept_length, rowLines_one,
    Category.id_comp]

end FieldTheoryResults.Orbifold

end
