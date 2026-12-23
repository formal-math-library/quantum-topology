/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Weights.Absorb

/-!
# Endomorphisms of the row before a letter

Endomorphisms of the triangles of the row before a letter pass its operator: those of triangles
that one of its flips replaces are absorbed by the coupon of the first one, the others come out
at the row after it.

## Main definitions

* `FieldTheoryResults.Orbifold.windowLines`: the endomorphisms at the lower faces of the flips of a window.
* `FieldTheoryResults.Orbifold.letterKept`: those that come out after a letter.

## Main results

* `FieldTheoryResults.Orbifold.letterOp_rowLines`: the letter.
-/

open CategoryTheory MonoidalCategory Autonomous
open Braid.BraidGroup (adjSwap)
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (letterPlace)
open DefectTQFT.BookPicture (Strand startRow letterRow letterPicture letterPictureBack pairAt)
open DefectTQFT.BookPage (pictureStrands)
open RibbonGraphB RibbonGraphB.Diagram
open TangleB.RibbonCat (signedObj)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {X : C}
  {n : ℕ}

/-! ### The names of a window -/

/-- **Kept triangles of a window keep their names**, the others have names that none has at the
first step. -/
theorem laneName_kept : ∀ (b : Bool) (m j : Fin 10),
    (IsKept (windowFlips b) m j → laneName b m j = laneName b 0 j) ∧
      (¬ IsKept (windowFlips b) m j → ∀ i, laneName b 0 i ≠ laneName b m j) := by
  decide +kernel

/-- The value at the triangle of a name at the first step of a window, and one without one. -/
def nameValue (b : Bool) (g : Fin 10 → End X) (y : Strand) : End X :=
  ((List.finRange 10).find? fun j => laneName b 0 j == y).elim 1 g

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **The value of a name is that of its triangle while it is kept.** -/
theorem nameValue_laneName (b : Bool) (g : Fin 10 → End X) (m j : Fin 10) :
    nameValue b g (laneName b m j) = keptValue g (windowFlips b) m j := by
  by_cases h : IsKept (windowFlips b) m j
  · rw [keptValue, if_pos h, (laneName_kept b m j).1 h, nameValue]
    have : (List.finRange 10).find? (fun i => laneName b 0 i == laneName b 0 j) = some j := by
      cases hf : (List.finRange 10).find? (fun i => laneName b 0 i == laneName b 0 j) with
      | none => exact absurd (List.find?_eq_none.1 hf j (List.mem_finRange j)) (by simp)
      | some i => exact congrArg some (laneName_injective b 0 i j
          (beq_iff_eq.1 (List.find?_some hf :)))
    rw [this]
    rfl
  · rw [keptValue, if_neg h, nameValue, List.find?_eq_none.2 fun i _ =>
      by simpa using (laneName_kept b m j).2 h i]
    rfl

/-- The steps of the window before the flips of its picture. -/
theorem letterPlace_lt (b : Bool) (q : Fin 9) :
    (letterPlace b q).val < (windowFlips b).length := by
  rw [length_windowFlips]
  exact (letterPlace b q).isLt

/-- **The endomorphisms at the lower faces** of the flip with the number `q` in the picture. -/
def windowLines (b : Bool) (g : Fin 10 → End X) (q : Fin 9) (c : Bool) : End X :=
  keptValue g (windowFlips b) (letterPlace b q)
    (((windowFlips b)[(letterPlace b q).val]'(letterPlace_lt b q)).pair c)

/-- The coupons of a window with those endomorphisms. -/
def windowAbsorb (b : Bool) (g : Fin 10 → End X) (F : Fin 9 → (X ⊗ X ⟶ X ⊗ X)) (q : Fin 9) :
    X ⊗ X ⟶ X ⊗ X :=
  let f := (windowFlips b)[(letterPlace b q).val]'(letterPlace_lt b q)
  absorbCoupon f.order f.positive (windowLines b g q) (F q)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The value of the name of a lower face. -/
theorem nameValue_lower (b : Bool) (g : Fin 10 → End X) (q : Fin 9) (c : Bool) {y : Strand}
    (h : laneName b (letterPlace b q).castSucc
      (((windowFlips b)[(letterPlace b q).val]'(letterPlace_lt b q)).pair c) = y) :
    nameValue b g y = windowLines b g q c := by
  rw [← h, nameValue_laneName]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A name that none has at the first step has the value one. -/
theorem nameValue_eq_one (b : Bool) (g : Fin 10 → End X) {y : Strand}
    (h : ∀ i, laneName b 0 i ≠ y) : nameValue b g y = 1 := by
  rw [nameValue, List.find?_eq_none.2 fun i _ => by simpa using h i]
  rfl

/-! ### The decorated entries -/

/-- The entries of a window with the values of their names and the endomorphisms of the rests. -/
def entryDecor (g : Fin (4 * (n + 1)) → End X) (a : Fin (n - 1) × Bool) (sl : Fin n → C) :
    Strand → List (Decor C)
  | .rest blk r => (restStrands a.1 blk r).map (pageDecor g sl)
  | .slot c => [⟨(sl (slotSlit a c), false), 𝟙 _⟩]
  | .old i => [lineDecor (nameValue a.2 (g ∘ place a.1) (.old i), oldUp i)]
  | .new m c => [lineDecor (nameValue a.2 (g ∘ place a.1) (.new m c), newUp m c)]

/-- The letters of the decorated entries. -/
theorem letterFactors_eq_decor (g : Fin (4 * (n + 1)) → End X) (a : Fin (n - 1) × Bool)
    (sl : Fin n → C) : ∀ y, letterFactors X a sl y = (entryDecor g a sl y).map Sigma.fst
  | .rest blk r => by
    show (restStrands a.1 blk r).map (pageFactor X sl) =
      ((restStrands a.1 blk r).map (pageDecor g sl)).map Sigma.fst
    rw [List.map_map]
    refine List.map_congr_left fun z _ => ?_
    rcases z with x | i <;> rfl
  | .slot _ => rfl
  | .old _ => rfl
  | .new _ _ => rfl

/-- A strand after `m` flips of a letter with its endomorphism. -/
def stepDecor (g : Fin (4 * (n + 1)) → End X) (a : Fin (n - 1) × Bool) (m : Fin 10)
    (sl : Fin n → C) : PageStrand n → Decor C :=
  Sum.elim (fun x => lineDecor (keptValue (α := End X) g (letterFlips a) m x,
      !(after (rowTable n) ((letterFlips a).take m) x).2))
    fun i => ⟨(sl i, false), 𝟙 _⟩

/-- **The decorated entries of a row of a window are its decorated strands.** -/
theorem map_stepDecor (g : Fin (4 * (n + 1)) → End X) (a : Fin (n - 1) × Bool) (m : Fin 10)
    (sl : Fin n → C) {y : Strand} (hy : y ∈ pictureRow (windowStep a.2 m)) :
    (expandStrand a m y).map (stepDecor g a m sl) = entryDecor g a sl y := by
  rcases cases_of_mem_pictureRow hy with ⟨blk, r, rfl⟩ | ⟨c, rfl⟩ | ⟨i, rfl⟩
  · refine List.map_congr_left fun x hx => ?_
    rcases mem_expandStrand hx with ⟨c, e, -⟩ | ⟨i, e, -⟩ | ⟨r', i, -, rfl, -⟩ |
      ⟨z, r', -, rfl, hz, -⟩
    · simp at e
    · exact absurd e.symm ((laneName_ne _ _ i).1 blk r)
    · rfl
    · have hx : ∀ j, place a.1 j ≠ number n z := fun j e => by
        rw [place_apply] at e
        exact hz j ((number n).injective e)
      have hk : IsKept (letterFlips a) m (number n z) := fun f hf c e => by
        obtain ⟨f₀, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hf)
        exact hx _ e
      show lineDecor _ = lineDecor _
      simp only [keptValue, if_pos hk, (after_take_letterFlips a m).2 _ hx]
  · rfl
  · rw [expandStrand_laneName]
    have hup := windowTable_up a.2 m i
    have hne := laneName_ne a.2 m i
    have hk : keptValue g (letterFlips a) m (place a.1 i) =
        keptValue (g ∘ place a.1) (windowFlips a.2) m i := by
      simp only [keptValue, letterFlips, isKept_map, Function.comp_apply]
    have e : stepDecor g a m sl (Sum.inl (place a.1 i)) =
        lineDecor (nameValue a.2 (g ∘ place a.1) (laneName a.2 m i),
          !(windowTable a.2 m i).2) := by
      show lineDecor _ = _
      rw [hk, nameValue_laneName, (after_take_letterFlips a m).1 i]
      rfl
    rw [List.map_singleton, e]
    generalize laneName a.2 m i = y at hup hne ⊢
    cases y with
    | rest blk r => exact absurd rfl (hne.1 blk r)
    | slot c => exact absurd rfl (hne.2 c)
    | old o => simp only at hup; simp only [entryDecor, hup]
    | new f c => simp only at hup; simp only [entryDecor, hup]

/-- The decorated strands of a row of a window. -/
theorem flatMap_entryDecor (g : Fin (4 * (n + 1)) → End X) (a : Fin (n - 1) × Bool) (m : Fin 10)
    (sl : Fin n → C) :
    flatMap' (entryDecor g a sl) (pictureRow (windowStep a.2 m)) =
      (pageRow a m (pictureRow (windowStep a.2 m))).map (stepDecor g a m sl) := by
  simp only [flatMap', List.map_flatMap]
  exact (List.flatMap_congr fun y hy => map_stepDecor g a m sl hy).symm

/-- **The endomorphisms that come out after a letter.** -/
def letterKept (g : Fin (4 * (n + 1)) → End X) (a : Fin (n - 1) × Bool)
    (x : Fin (4 * (n + 1))) : End X :=
  keptValue g (letterFlips a) 9 ((closeIndex a).symm x)

/-- Before a letter the decorated entries are the decorated row. -/
theorem flatMap_entryDecor_start (g : Fin (4 * (n + 1)) → End X) (a : Fin (n - 1) × Bool)
    (sl : Fin n → C) :
    flatMap' (entryDecor g a sl) (pictureRow (windowStep a.2 0)) =
      (pictureStrands n).map (pageDecor g sl) := by
  rw [flatMap_entryDecor, pageRow_zero, pictureStrands_eq_seamRow]
  refine List.map_congr_left fun z _ => ?_
  rcases z with x | i
  · exact congrArg lineDecor (Prod.ext (if_pos (isKept_zero (letterFlips a) x) :
      keptValue g (letterFlips a) (0 : Fin 10).val x = g x) rfl)
  · rfl

/-- After a letter they are the row with the kept endomorphisms. -/
theorem flatMap_entryDecor_end (g : Fin (4 * (n + 1)) → End X) (a : Fin (n - 1) × Bool)
    (sl : Fin n → C) :
    flatMap' (entryDecor g a sl) (pictureRow (windowStep a.2 9)) =
      (pictureStrands n).map (pageDecor (letterKept g a) (sl ∘ adjSwap n a.1)) := by
  rw [flatMap_entryDecor, pictureStrands_eq_seamRow, ← pageRow_zero a, ← pageRow_join a a,
    List.map_map]
  refine List.map_congr_left fun z _ => ?_
  rcases z with x | i
  · have e : (letterFlips a).take (9 : Fin 10).val = letterFlips a :=
      List.take_of_length_le (length_letterFlips a).le
    refine congrArg lineDecor (Prod.ext ?_ ?_)
    · show _ = keptValue g (letterFlips a) 9 ((closeIndex a).symm (closeIndex a x))
      rw [Equiv.symm_apply_apply]
      rfl
    · show (!(after (rowTable n) ((letterFlips a).take (9 : Fin 10).val) x).2) =
        !(rowTable n (closeIndex a x)).2
      rw [e, ← after_letterFlips a x]
      rfl
  · show (⟨(sl i, false), 𝟙 _⟩ : Decor C) =
      ⟨(sl (adjSwap n a.1 (adjSwap n a.1 i)), false), 𝟙 _⟩
    rw [show adjSwap n a.1 (adjSwap n a.1 i) = i by simp [adjSwap]]

/-! ### The letter -/

/-- **A coupon of two single entries that absorbs their endomorphisms.** -/
theorem blockPair_absorb {L₁ : Type*} {E : L₁ → List (C × Bool)} {G : L₁ → List (Decor C)}
    {hG : ∀ x, E x = (G x).map Sigma.fst} {a b a' b' : L₁}
    {x y x' y' : C × Bool} {φa : signedObj x ⟶ signedObj x} {φb : signedObj y ⟶ signedObj y}
    {φa' : signedObj x' ⟶ signedObj x'} {φb' : signedObj y' ⟶ signedObj y'}
    (ha : G a = [⟨x, φa⟩]) (hb : G b = [⟨y, φb⟩]) (ha' : G a' = [⟨x', φa'⟩])
    (hb' : G b' = [⟨y', φb'⟩])
    (hA : E a = [x]) (hB : E b = [y]) (hA' : E a' = [x']) (hB' : E b' = [y'])
    {f f' : signedObj x ⊗ signedObj y ⟶ signedObj x' ⊗ signedObj y'}
    (h : (φa ⊗ₘ φb) ≫ f' = f ≫ (φa' ⊗ₘ φb')) :
    (blockEnd G hG a ⊗ₘ blockEnd G hG b) ≫ blockPair signedObj hA hB hA' hB' f' =
      blockPair signedObj hA hB hA' hB' f ≫ (blockEnd G hG a' ⊗ₘ blockEnd G hG b') := by
  have key : ∀ {s : L₁} {z : C × Bool} {φ : signedObj z ⟶ signedObj z} (_ : G s = [⟨z, φ⟩])
      (hz : E s = [z]), blockEnd G hG s =
        (singleBlock signedObj hz).hom ≫ φ ≫ (singleBlock signedObj hz).inv := by
    intro s z φ hs hz
    have := lineMap_congr hs (hG s)
    rw [blockEnd, this]
    simp only [lineMap, singleBlock, Iso.trans_hom, Iso.trans_inv, Category.assoc]
    rw [MonoidalCategory.tensorHom_def]
    simp
    show φ ▷ 𝟙_ C ≫ _ = _
    rw [← rightUnitor_naturality_assoc]
    simp
  rw [key ha hA, key hb hB, key ha' hA', key hb' hB', blockPair, blockPair]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Category.comp_id,
    tensorHom_comp_tensorHom, Iso.inv_hom_id_assoc]
  rw [← tensorHom_comp_tensorHom_assoc, reassoc_of% h, tensorHom_comp_tensorHom]

/-- A morphism between decorated rows, read on other names of the rows. -/
theorem castIso_passes {D₁ D₁' D₀ D₀' : List (Decor C)} (h₁ : D₁ = D₁') (h₀ : D₀ = D₀')
    {u₁ u₁' u₀ u₀' : List (C × Bool)} (e₁ : u₁ = D₁.map Sigma.fst) (e₁' : u₁' = D₁'.map Sigma.fst)
    (e₀ : u₀ = D₀.map Sigma.fst) (e₀' : u₀' = D₀'.map Sigma.fst) (f₁ : u₁ = u₁') (f₀ : u₀ = u₀')
    {F F' : listObj signedObj u₁ ⟶ listObj signedObj u₀}
    (h : F ≫ (castIso signedObj e₀).hom ≫ lineMap D₀ ≫ (castIso signedObj e₀).inv =
      ((castIso signedObj e₁).hom ≫ lineMap D₁ ≫ (castIso signedObj e₁).inv) ≫ F') :
    ((castIso signedObj f₁.symm).hom ≫ F ≫ (castIso signedObj f₀).hom) ≫
        ((castIso signedObj e₀').hom ≫ lineMap D₀' ≫ (castIso signedObj e₀').inv) =
      ((castIso signedObj e₁').hom ≫ lineMap D₁' ≫ (castIso signedObj e₁').inv) ≫
        ((castIso signedObj f₁.symm).hom ≫ F' ≫ (castIso signedObj f₀).hom) := by
  subst h₁ h₀ f₁ f₀
  simpa using h

variable [BraidedCategory C]

variable (θ : 𝟭 C ≅ 𝟭 C)

/-- The picture of a letter with the left slit below passes the endomorphisms of its entries. -/
theorem letterPictureOf_passes (g : Fin (4 * (n + 1)) → End X) (i : Fin (n - 1))
    (sl : Fin n → C) (F : Fin 9 → (X ⊗ X ⟶ X ⊗ X)) :
    mapList (blockObj (letterFactors X (i, false) sl))
        (blockEnd (entryDecor g (i, false) sl) (letterFactors_eq_decor g (i, false) sl))
        (letterRow 8) ≫
      letterPictureOf θ X (i, false) sl (windowAbsorb false (g ∘ place i) F) =
    letterPictureOf θ X (i, false) sl F ≫
      mapList (blockObj (letterFactors X (i, false) sl))
        (blockEnd (entryDecor g (i, false) sl) (letterFactors_eq_decor g (i, false) sl))
        startRow := by
  have hG := letterFactors_eq_decor g (i, false) sl
  unfold letterPictureOf letterPicture
  refine DefectTQFT.BookPicture.comp_square (pairAct_naturality (blockEnd _ hG) ?_
    (pairAt 2 (letterRow 8))) ?_
  · apply blockPair_absorb
    case ha | hb | ha' | hb' => rfl
    refine rightTurn_absorb θ (c := false) (d := true) ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only
    exacts [by decide, nameValue_eq_one _ _ (by decide), nameValue_eq_one _ _ (by decide),
      nameValue_lower false _ 8 _ (by decide), nameValue_lower false _ 8 _ (by decide)]
  refine DefectTQFT.BookPicture.comp_square (braidTo_naturality (blockEnd _ hG) _) ?_
  refine DefectTQFT.BookPicture.comp_square (pairAct_naturality (blockEnd _ hG) ?_
    (pairAt 1 (letterRow 7))) ?_
  · apply blockPair_absorb
    case ha | hb | ha' | hb' => rfl
    refine plain_absorb (c := false) (d := true) ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only
    exacts [by decide, nameValue_eq_one _ _ (by decide), nameValue_eq_one _ _ (by decide),
      nameValue_lower false _ 7 _ (by decide), nameValue_lower false _ 7 _ (by decide)]
  refine DefectTQFT.BookPicture.comp_square (braidTo_naturality (blockEnd _ hG) _) ?_
  refine DefectTQFT.BookPicture.comp_square (pairAct_naturality (blockEnd _ hG) ?_
    (pairAt 14 (letterRow 6))) ?_
  · apply blockPair_absorb
    case ha | hb | ha' | hb' => rfl
    refine rightTurn_absorb θ (c := false) (d := true) ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only
    exacts [by decide, nameValue_eq_one _ _ (by decide), nameValue_eq_one _ _ (by decide),
      nameValue_lower false _ 6 _ (by decide), nameValue_lower false _ 6 _ (by decide)]
  refine DefectTQFT.BookPicture.comp_square (braidTo_naturality (blockEnd _ hG) _) ?_
  refine DefectTQFT.BookPicture.comp_square (pairAct_naturality (blockEnd _ hG) ?_
    (pairAt 15 (letterRow 5))) ?_
  · apply blockPair_absorb
    case ha | hb | ha' | hb' => rfl
    refine halfTurn_absorb θ (c := false) (d := true) ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only
    exacts [by decide, nameValue_eq_one _ _ (by decide), nameValue_eq_one _ _ (by decide),
      nameValue_lower false _ 5 _ (by decide), nameValue_lower false _ 5 _ (by decide)]
  refine DefectTQFT.BookPicture.comp_square (braidTo_naturality (blockEnd _ hG) _) ?_
  refine DefectTQFT.BookPicture.comp_square (pairAct_naturality (blockEnd _ hG) ?_
    (pairAt 8 (letterRow 4))) ?_
  · apply blockPair_absorb
    case ha | hb | ha' | hb' => rfl
    refine rightTurn_absorb θ (c := false) (d := true) ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only
    exacts [by decide, nameValue_eq_one _ _ (by decide), nameValue_eq_one _ _ (by decide),
      nameValue_lower false _ 4 _ (by decide), nameValue_lower false _ 4 _ (by decide)]
  refine DefectTQFT.BookPicture.comp_square (braidTo_naturality (blockEnd _ hG) _) ?_
  refine DefectTQFT.BookPicture.comp_square (pairAct_naturality (blockEnd _ hG) ?_
    (pairAt 3 (letterRow 3))) ?_
  · apply blockPair_absorb
    case ha | hb | ha' | hb' => rfl
    refine leftTurn_absorb θ (c := true) (d := false) ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only
    exacts [by decide, nameValue_eq_one _ _ (by decide), nameValue_eq_one _ _ (by decide),
      nameValue_lower false _ 3 _ (by decide), nameValue_lower false _ 3 _ (by decide)]
  refine DefectTQFT.BookPicture.comp_square (braidTo_naturality (blockEnd _ hG) _) ?_
  refine DefectTQFT.BookPicture.comp_square (pairAct_naturality (blockEnd _ hG) ?_
    (pairAt 13 (letterRow 2))) ?_
  · apply blockPair_absorb
    case ha | hb | ha' | hb' => rfl
    refine leftTurn_absorb θ (c := false) (d := true) ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only
    exacts [by decide, nameValue_eq_one _ _ (by decide), nameValue_eq_one _ _ (by decide),
      nameValue_lower false _ 2 _ (by decide), nameValue_lower false _ 2 _ (by decide)]
  refine DefectTQFT.BookPicture.comp_square (braidTo_naturality (blockEnd _ hG) _) ?_
  refine DefectTQFT.BookPicture.comp_square (pairAct_naturality (blockEnd _ hG) ?_
    (pairAt 13 (letterRow 1))) ?_
  · apply blockPair_absorb
    case ha | hb | ha' | hb' => rfl
    refine saddleTurn_absorb θ (c := false) (d := true) ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only
    exacts [by decide, nameValue_eq_one _ _ (by decide), nameValue_eq_one _ _ (by decide),
      nameValue_lower false _ 1 _ (by decide), nameValue_lower false _ 1 _ (by decide)]
  refine DefectTQFT.BookPicture.comp_square (braidTo_naturality (blockEnd _ hG) _) ?_
  refine pairAct_naturality (blockEnd _ hG) ?_
    (pairAt 3 (letterRow 0))
  · apply blockPair_absorb
    case ha | hb | ha' | hb' => rfl
    refine crossTurn_absorb θ (c := true) (d := false) ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only
    exacts [by decide, nameValue_eq_one _ _ (by decide), nameValue_eq_one _ _ (by decide),
      nameValue_lower false _ 0 _ (by decide), nameValue_lower false _ 0 _ (by decide)]

/-- The picture of a letter with the left slit above passes the endomorphisms of its entries. -/
theorem letterPictureBackOf_passes (g : Fin (4 * (n + 1)) → End X) (i : Fin (n - 1))
    (sl : Fin n → C) (F : Fin 9 → (X ⊗ X ⟶ X ⊗ X)) :
    mapList (blockObj (letterFactors X (i, true) sl))
        (blockEnd (entryDecor g (i, true) sl) (letterFactors_eq_decor g (i, true) sl))
        startRow ≫
      letterPictureBackOf θ X (i, true) sl (windowAbsorb true (g ∘ place i) F) =
    letterPictureBackOf θ X (i, true) sl F ≫
      mapList (blockObj (letterFactors X (i, true) sl))
        (blockEnd (entryDecor g (i, true) sl) (letterFactors_eq_decor g (i, true) sl))
        (letterRow 8) := by
  have hG := letterFactors_eq_decor g (i, true) sl
  unfold letterPictureBackOf letterPictureBack
  refine DefectTQFT.BookPicture.comp_square (pairAct_naturality (blockEnd _ hG) ?_
    (pairAt 3 (letterRow 0))) ?_
  · apply blockPair_absorb
    case ha | hb | ha' | hb' => rfl
    refine crossTurnBack_absorb θ (c := false) (d := true) ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only
    exacts [by decide, nameValue_eq_one _ _ (by decide), nameValue_eq_one _ _ (by decide),
      nameValue_lower true _ 0 _ (by decide), nameValue_lower true _ 0 _ (by decide)]
  refine DefectTQFT.BookPicture.comp_square (braidTo_naturality (blockEnd _ hG) _) ?_
  refine DefectTQFT.BookPicture.comp_square (pairAct_naturality (blockEnd _ hG) ?_
    (pairAt 13 (letterRow 1))) ?_
  · apply blockPair_absorb
    case ha | hb | ha' | hb' => rfl
    refine saddleTurnBack_absorb θ (c := true) (d := false) ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only
    exacts [by decide, nameValue_eq_one _ _ (by decide), nameValue_eq_one _ _ (by decide),
      nameValue_lower true _ 1 _ (by decide), nameValue_lower true _ 1 _ (by decide)]
  refine DefectTQFT.BookPicture.comp_square (braidTo_naturality (blockEnd _ hG) _) ?_
  refine DefectTQFT.BookPicture.comp_square (pairAct_naturality (blockEnd _ hG) ?_
    (pairAt 13 (letterRow 2))) ?_
  · apply blockPair_absorb
    case ha | hb | ha' | hb' => rfl
    refine rightTurn_absorb θ (c := true) (d := false) ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only
    exacts [by decide, nameValue_eq_one _ _ (by decide), nameValue_eq_one _ _ (by decide),
      nameValue_lower true _ 2 _ (by decide), nameValue_lower true _ 2 _ (by decide)]
  refine DefectTQFT.BookPicture.comp_square (braidTo_naturality (blockEnd _ hG) _) ?_
  refine DefectTQFT.BookPicture.comp_square (pairAct_naturality (blockEnd _ hG) ?_
    (pairAt 3 (letterRow 3))) ?_
  · apply blockPair_absorb
    case ha | hb | ha' | hb' => rfl
    refine rightTurn_absorb θ (c := false) (d := true) ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only
    exacts [by decide, nameValue_eq_one _ _ (by decide), nameValue_eq_one _ _ (by decide),
      nameValue_lower true _ 3 _ (by decide), nameValue_lower true _ 3 _ (by decide)]
  refine DefectTQFT.BookPicture.comp_square (braidTo_naturality (blockEnd _ hG) _) ?_
  refine DefectTQFT.BookPicture.comp_square (pairAct_naturality (blockEnd _ hG) ?_
    (pairAt 8 (letterRow 4))) ?_
  · apply blockPair_absorb
    case ha | hb | ha' | hb' => rfl
    refine leftTurn_absorb θ (c := true) (d := false) ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only
    exacts [by decide, nameValue_eq_one _ _ (by decide), nameValue_eq_one _ _ (by decide),
      nameValue_lower true _ 4 _ (by decide), nameValue_lower true _ 4 _ (by decide)]
  refine DefectTQFT.BookPicture.comp_square (braidTo_naturality (blockEnd _ hG) _) ?_
  refine DefectTQFT.BookPicture.comp_square (pairAct_naturality (blockEnd _ hG) ?_
    (pairAt 15 (letterRow 5))) ?_
  · apply blockPair_absorb
    case ha | hb | ha' | hb' => rfl
    refine halfTurn_absorb θ (c := false) (d := true) ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only
    exacts [by decide, nameValue_eq_one _ _ (by decide), nameValue_eq_one _ _ (by decide),
      nameValue_lower true _ 5 _ (by decide), nameValue_lower true _ 5 _ (by decide)]
  refine DefectTQFT.BookPicture.comp_square (braidTo_naturality (blockEnd _ hG) _) ?_
  refine DefectTQFT.BookPicture.comp_square (pairAct_naturality (blockEnd _ hG) ?_
    (pairAt 14 (letterRow 6))) ?_
  · apply blockPair_absorb
    case ha | hb | ha' | hb' => rfl
    refine leftTurn_absorb θ (c := true) (d := false) ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only
    exacts [by decide, nameValue_eq_one _ _ (by decide), nameValue_eq_one _ _ (by decide),
      nameValue_lower true _ 6 _ (by decide), nameValue_lower true _ 6 _ (by decide)]
  refine DefectTQFT.BookPicture.comp_square (braidTo_naturality (blockEnd _ hG) _) ?_
  refine DefectTQFT.BookPicture.comp_square (pairAct_naturality (blockEnd _ hG) ?_
    (pairAt 1 (letterRow 7))) ?_
  · apply blockPair_absorb
    case ha | hb | ha' | hb' => rfl
    refine plain_absorb (c := true) (d := false) ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only
    exacts [by decide, nameValue_eq_one _ _ (by decide), nameValue_eq_one _ _ (by decide),
      nameValue_lower true _ 7 _ (by decide), nameValue_lower true _ 7 _ (by decide)]
  refine DefectTQFT.BookPicture.comp_square (braidTo_naturality (blockEnd _ hG) _) ?_
  refine pairAct_naturality (blockEnd _ hG) ?_
    (pairAt 2 (letterRow 8))
  · apply blockPair_absorb
    case ha | hb | ha' | hb' => rfl
    refine leftTurn_absorb θ (c := false) (d := true) ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only
    exacts [by decide, nameValue_eq_one _ _ (by decide), nameValue_eq_one _ _ (by decide),
      nameValue_lower true _ 8 _ (by decide), nameValue_lower true _ 8 _ (by decide)]

/-- **Endomorphisms of the row before a letter pass it.** -/
theorem letterOp_rowLines (g : Fin (4 * (n + 1)) → End X) (a : Fin (n - 1) × Bool)
    (sl : Fin n → C) (F : Fin 9 → (X ⊗ X ⟶ X ⊗ X)) :
    letterOp θ X a sl F ≫ rowLines g sl =
      rowLines (letterKept g a) (sl ∘ adjSwap n a.1) ≫
        letterOp θ X a sl (windowAbsorb a.2 (g ∘ place a.1) F) := by
  obtain ⟨i, b⟩ := a
  cases b
  · exact castIso_passes (flatMap_entryDecor_end g (i, false) sl)
      (flatMap_entryDecor_start g (i, false) sl) _ _ _ _
      (flatMap_letterFactors_end (X := X) (i, false) sl) (flatMap_letterFactors_start (X := X) (i, false) sl)
      (factorMap_naturality (entryDecor g (i, false) sl) (letterFactors_eq_decor g (i, false) sl)
        (letterPictureOf_passes θ g i sl F))
  · exact castIso_passes (flatMap_entryDecor_end g (i, true) sl)
      (flatMap_entryDecor_start g (i, true) sl) _ _ _ _
      (flatMap_letterFactors_end (X := X) (i, true) sl) (flatMap_letterFactors_start (X := X) (i, true) sl)
      (factorMap_naturality (entryDecor g (i, true) sl) (letterFactors_eq_decor g (i, true) sl)
        (letterPictureBackOf_passes θ g i sl F))

end FieldTheoryResults.Orbifold

end
