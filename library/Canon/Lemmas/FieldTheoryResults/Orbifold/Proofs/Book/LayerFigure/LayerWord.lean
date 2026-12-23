/-
A layer across the word of a block at rest.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerLoop
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.WordCrossing

/-!
# A layer across the word of a block

Read letter by letter in the order of the sweep, a block at rest consists of the two lines of a
gap, and of the line, the object and the dual line of a slot with the gap after it.  A line that
crosses these letters one by one by the coupons of a layer is the layer across the block.

## Main definitions

* `FieldTheoryResults.Orbifold.LineLetter`: a letter with its two crossings by a line.
* `FieldTheoryResults.Orbifold.blockLetters`: the letters of a block with the crossings of a layer.
* `FieldTheoryResults.Orbifold.blockWordIso`: the product of the word of a block is the block.

## Main results

* `FieldTheoryResults.Orbifold.lineCrossing_map`, `lineCrossingBar_map`: renamed letters.
* `FieldTheoryResults.Orbifold.loop_lineCrossing_eq_layerLoop`: the loop across the word is that of the layer.
-/

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open Autonomous
open TangleB.RibbonCat (signedObj)

universe z z' w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Rename

variable {ι : Type z} {κ : Type z'} {L : Type w} {E : Type u} [Category.{v} E] [MonoidalCategory E]
  {o : L → E} (g : ι → κ) (a : κ → L) (t : L)

/-- **A line across renamed letters.** -/
theorem lineCrossing_map (c : ∀ i, o (a i) ⊗ o t ⟶ o t ⊗ o (a i)) : ∀ l : List ι,
    lineCrossing o (fun i => a (g i)) t (fun i => c (g i)) l ≫
        o t ◁ (castIso o (List.map_map (g := a) (f := g) (l := l)).symm).hom =
      (castIso o (List.map_map (g := a) (f := g) (l := l)).symm).hom ▷ o t ≫
        lineCrossing o a t c (l.map g)
  | [] => by
    change ((λ_ (o t)).hom ≫ (ρ_ (o t)).inv) ≫ o t ◁ 𝟙 (𝟙_ E) =
      𝟙 (𝟙_ E) ▷ o t ≫ (λ_ (o t)).hom ≫ (ρ_ (o t)).inv
    simp
  | i :: l => by
    have h := crossPair_natural (f := 𝟙 (o (a (g i)))) (a := c (g i)) (a' := c (g i)) (by simp)
      (lineCrossing_map c l).symm
    rw [id_tensorHom] at h
    have e : (castIso o (List.map_map (g := a) (f := g) (l := i :: l)).symm).hom =
        o (a (g i)) ◁ (castIso o (List.map_map (g := a) (f := g) (l := l)).symm).hom :=
      castIso_cons o (a (g i)) (List.map_map (g := a) (f := g) (l := l)).symm
    rw [e]
    exact h.symm

/-- **A line back across renamed letters.** -/
theorem lineCrossingBar_map (c : ∀ i, o t ⊗ o (a i) ⟶ o (a i) ⊗ o t) : ∀ l : List ι,
    lineCrossingBar o (fun i => a (g i)) t (fun i => c (g i)) l ≫
        (castIso o (List.map_map (g := a) (f := g) (l := l)).symm).hom ▷ o t =
      o t ◁ (castIso o (List.map_map (g := a) (f := g) (l := l)).symm).hom ≫
        lineCrossingBar o a t c (l.map g)
  | [] => by
    change ((ρ_ (o t)).hom ≫ (λ_ (o t)).inv) ≫ 𝟙 (𝟙_ E) ▷ o t =
      o t ◁ 𝟙 (𝟙_ E) ≫ (ρ_ (o t)).hom ≫ (λ_ (o t)).inv
    simp
  | i :: l => by
    have h := crossPairBar_natural (f := 𝟙 (o (a (g i)))) (a := c (g i)) (a' := c (g i)) (by simp)
      (lineCrossingBar_map c l).symm
    rw [id_tensorHom] at h
    have e : (castIso o (List.map_map (g := a) (f := g) (l := i :: l)).symm).hom =
        o (a (g i)) ◁ (castIso o (List.map_map (g := a) (f := g) (l := l)).symm).hom :=
      castIso_cons o (a (g i)) (List.map_map (g := a) (f := g) (l := l)).symm
    rw [e]
    exact h.symm

end Rename

section Bracket

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] {X Y A M B R R' T : E}

/-- The brackets of a gap and a slot before the rest of a block. -/
def gapSlotIso (e : R ≅ R') :
    X ⊗ (Y ⊗ (A ⊗ (M ⊗ (B ⊗ R)))) ≅ (X ⊗ Y) ⊗ (((A ⊗ M) ⊗ B) ⊗ R') :=
  (α_ X Y _).symm ≪≫ whiskerLeftIso (X ⊗ Y)
    ((α_ A M _).symm ≪≫ (α_ (A ⊗ M) B R).symm ≪≫ whiskerLeftIso ((A ⊗ M) ⊗ B) e)

/-- The brackets pass a line. -/
theorem gapSlotIso_cross (e : R ≅ R') (x : X ⊗ T ⟶ T ⊗ X) (y : Y ⊗ T ⟶ T ⊗ Y)
    (a : A ⊗ T ⟶ T ⊗ A) (m : M ⊗ T ⟶ T ⊗ M) (b : B ⊗ T ⟶ T ⊗ B) {r : R ⊗ T ⟶ T ⊗ R}
    {r' : R' ⊗ T ⟶ T ⊗ R'} (h : r ≫ T ◁ e.hom = e.hom ▷ T ≫ r') :
    crossPair x (crossPair y (crossPair a (crossPair m (crossPair b r)))) ≫
        T ◁ (gapSlotIso e).hom =
      (gapSlotIso e).hom ▷ T ≫
        crossPair (crossPair x y) (crossPair (crossPair (crossPair a m) b) r') := by
  have n := crossPair_natural (f := 𝟙 ((A ⊗ M) ⊗ B)) (a := crossPair (crossPair a m) b)
    (a' := crossPair (crossPair a m) b) (by simp) h.symm
  have n' := crossPair_natural (f := 𝟙 (X ⊗ Y)) (a := crossPair x y) (a' := crossPair x y)
    (by simp) n
  rw [id_tensorHom, id_tensorHom] at n'
  simp only [gapSlotIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [n']
  simp only [crossPair]
  monoidal

/-- The brackets pass a line back. -/
theorem gapSlotIso_crossBar (e : R ≅ R') (x : T ⊗ X ⟶ X ⊗ T) (y : T ⊗ Y ⟶ Y ⊗ T)
    (a : T ⊗ A ⟶ A ⊗ T) (m : T ⊗ M ⟶ M ⊗ T) (b : T ⊗ B ⟶ B ⊗ T) {r : T ⊗ R ⟶ R ⊗ T}
    {r' : T ⊗ R' ⟶ R' ⊗ T} (h : r ≫ e.hom ▷ T = T ◁ e.hom ≫ r') :
    crossPairBar x (crossPairBar y (crossPairBar a (crossPairBar m (crossPairBar b r)))) ≫
        (gapSlotIso e).hom ▷ T =
      T ◁ (gapSlotIso e).hom ≫
        crossPairBar (crossPairBar x y) (crossPairBar (crossPairBar (crossPairBar a m) b) r') := by
  have n := crossPairBar_natural (f := 𝟙 ((A ⊗ M) ⊗ B)) (a := crossPairBar (crossPairBar a m) b)
    (a' := crossPairBar (crossPairBar a m) b) (by simp) h.symm
  have n' := crossPairBar_natural (f := 𝟙 (X ⊗ Y)) (a := crossPairBar x y)
    (a' := crossPairBar x y) (by simp) n
  rw [id_tensorHom, id_tensorHom] at n'
  simp only [gapSlotIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [n']
  simp only [crossPairBar]
  monoidal

end Bracket

variable {ι : Type z} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A loop is carried along an isomorphism that passes its crossings. -/
theorem loop_conj {θ : 𝟭 C ≅ 𝟭 C} {T B B' : C} (e : B ≅ B') {P : B ⊗ T ⟶ T ⊗ B}
    {P' : B' ⊗ T ⟶ T ⊗ B'} {Q : T ⊗ B ⟶ B ⊗ T} {Q' : T ⊗ B' ⟶ B' ⊗ T}
    (h₁ : P ≫ T ◁ e.hom = e.hom ▷ T ≫ P') (h₂ : Q ≫ e.hom ▷ T = T ◁ e.hom ≫ Q') (f : B ⟶ B) :
    loop θ (P ≫ T ◁ f ≫ Q) =
      e.hom ≫ loop θ (P' ≫ T ◁ (e.inv ≫ f ≫ e.hom) ≫ Q') ≫ e.inv := by
  rw [← loop_comp_whiskerRight, ← loop_whiskerRight_comp]
  refine congrArg (loop θ) ?_
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← reassoc_of% h₁, ← reassoc_of% h₂]
  simp

/-- A letter with its crossing by the line `T` and its crossing back. -/
abbrev LineLetter (T : C) : Type (max u v) :=
  Σ a : C × Bool, (signedObj a ⊗ T ⟶ T ⊗ signedObj a) × (T ⊗ signedObj a ⟶ signedObj a ⊗ T)

/-- The letters of a gap with the crossings of a layer. -/
def gapLetters (i : Fin 2) (first last : Bool) : List (LineLetter (C := C) D.T) :=
  [⟨(D.T, true), layerGapLine D i last, layerGapLineBar D i first⟩,
    ⟨(D.T, false), layerGapDual D i first last, layerGapDualBar D i last⟩]

/-- The letters of a slot with the crossings of a layer. -/
def slotLetters (i : Fin 2) (s : C) : List (LineLetter (C := C) D.T) :=
  [⟨(D.T, true), layerSlotLine D i, layerSlotLineBar D i⟩,
    ⟨(s, false), layerSlotObject D (sᘁ : C) i, layerSlotObjectBar D (sᘁ : C) i⟩,
    ⟨(D.T, false), layerSlotDual D i, layerSlotDualBar D i⟩]

/-- **The letters of a block in the order of the sweep, with the crossings of a layer.** -/
def blockLetters : ∀ {n : ℕ}, (Fin n → C) → Fin 2 → Bool → List (LineLetter (C := C) D.T)
  | 0, _, i, first => gapLetters D i first true
  | _ + 1, sl, i, first => gapLetters D i first false ++
      (slotLetters D i (sl 0) ++ blockLetters (fun s => sl s.succ) i false)

/-- **The word of a block in the order of the sweep.** -/
def blockWord : ∀ {n : ℕ}, (Fin n → C) → List (C × Bool)
  | 0, _ => [(D.T, true), (D.T, false)]
  | _ + 1, sl => [(D.T, true), (D.T, false), (D.T, true), (sl 0, false), (D.T, false)] ++
      blockWord fun s => sl s.succ

/-- The letters of a block form its word. -/
theorem blockLetters_fst : ∀ {n : ℕ} (sl : Fin n → C) (i : Fin 2) (first : Bool),
    (blockLetters D sl i first).map Sigma.fst = blockWord D sl
  | 0, _, _, _ => rfl
  | _ + 1, sl, i, first => by
    simp [blockLetters, blockWord, gapLetters, slotLetters,
      blockLetters_fst (fun s => sl s.succ) i false]

/-- **The product of the word of a block is the block.** -/
def blockWordIso : ∀ {n : ℕ} (sl : Fin n → C),
    listObj signedObj (blockWord D sl) ≅ restBlock D fun s => ((sl s)ᘁ : C)
  | 0, _ => whiskerLeftIso D.T (ρ_ (D.Tᘁ : C))
  | _ + 1, sl => gapSlotIso (blockWordIso fun s => sl s.succ)

/-- The letters of a block onto the block. -/
def blockLettersIso {n : ℕ} (sl : Fin n → C) (i : Fin 2) (first : Bool) :
    listObj signedObj ((blockLetters D sl i first).map Sigma.fst) ≅
      restBlock D fun s => ((sl s)ᘁ : C) :=
  castIso signedObj (blockLetters_fst D sl i first) ≪≫ blockWordIso D sl

/-- The letters of a block, one slot more. -/
theorem blockLettersIso_succ {n : ℕ} (sl : Fin (n + 1) → C) (i : Fin 2) (first : Bool) :
    blockLettersIso D sl i first = gapSlotIso (blockLettersIso D (fun s => sl s.succ) i false) := by
  have key : ∀ {l l' : List (C × Bool)} (h : l = l') {R : C} (e : listObj signedObj l' ≅ R)
      (p q a b c : C × Bool) (h' : p :: q :: a :: b :: c :: l = p :: q :: a :: b :: c :: l'),
      (castIso signedObj h' ≪≫ gapSlotIso e : listObj signedObj (p :: q :: a :: b :: c :: l) ≅ _) =
        gapSlotIso (castIso signedObj h ≪≫ e) := by
    intro l l' h R e p q a b c h'
    subst h
    ext
    simp [gapSlotIso]
  exact key (blockLetters_fst D (fun s => sl s.succ) i false)
    (blockWordIso D fun s => sl s.succ) _ _ _ _ _ _

/-- **The line across the letters is the layer across the block.** -/
theorem lineCrossing_blockLetters : ∀ {n : ℕ} (sl : Fin n → C) (i : Fin 2) (first : Bool),
    lineCrossing signedObj Sigma.fst (D.T, true) (fun q : LineLetter (C := C) D.T => q.2.1)
          (blockLetters D sl i first) ≫ D.T ◁ (blockLettersIso D sl i first).hom =
        (blockLettersIso D sl i first).hom ▷ D.T ≫ layerCross D (fun s => ((sl s)ᘁ : C)) i first
  | 0, sl, i, first => by
    have e : (blockLettersIso D sl i first).hom = D.T ◁ (ρ_ (D.Tᘁ : C)).hom := by
      exact Category.id_comp _
    rw [e]
    change crossPair (layerGapLine D i true) (crossPair (layerGapDual D i first true)
      ((λ_ D.T).hom ≫ (ρ_ D.T).inv)) ≫ _ = _ ≫ crossPair _ _
    simp only [crossPair]
    monoidal
  | n + 1, sl, i, first => by
    rw [blockLettersIso_succ]
    exact gapSlotIso_cross (blockLettersIso D (fun s => sl s.succ) i false) _ _ _ _ _
      (lineCrossing_blockLetters (fun s => sl s.succ) i false)

/-- **The line back across the letters is the layer back across the block.** -/
theorem lineCrossingBar_blockLetters : ∀ {n : ℕ} (sl : Fin n → C) (i : Fin 2) (first : Bool),
    lineCrossingBar signedObj Sigma.fst (D.T, true) (fun q : LineLetter (C := C) D.T => q.2.2)
          (blockLetters D sl i first) ≫ (blockLettersIso D sl i first).hom ▷ D.T =
        D.T ◁ (blockLettersIso D sl i first).hom ≫
          layerCrossBar D (fun s => ((sl s)ᘁ : C)) i first
  | 0, sl, i, first => by
    have e : (blockLettersIso D sl i first).hom = D.T ◁ (ρ_ (D.Tᘁ : C)).hom := by
      exact Category.id_comp _
    rw [e]
    change crossPairBar (layerGapLineBar D i first) (crossPairBar (layerGapDualBar D i true)
      ((ρ_ D.T).hom ≫ (λ_ D.T).inv)) ≫ _ = _ ≫ crossPairBar _ _
    simp only [crossPairBar]
    monoidal
  | n + 1, sl, i, first => by
    rw [blockLettersIso_succ]
    exact gapSlotIso_crossBar (blockLettersIso D (fun s => sl s.succ) i false) _ _ _ _ _
      (lineCrossingBar_blockLetters (fun s => sl s.succ) i false)

/-- Letters that are those of a block form its word. -/
theorem map_eq_blockWord {n : ℕ} {sl : Fin n → C} {i : Fin 2} {l : List ι} {a : ι → C × Bool}
    {c : ∀ x, signedObj (a x) ⊗ D.T ⟶ D.T ⊗ signedObj (a x)}
    {c' : ∀ x, D.T ⊗ signedObj (a x) ⟶ signedObj (a x) ⊗ D.T}
    (hl : (l.map fun x => (⟨a x, c x, c' x⟩ : LineLetter (C := C) D.T)) =
      blockLetters D sl i true) :
    l.map a = blockWord D sl := by
  rw [← blockLetters_fst D sl i true, ← hl, List.map_map]
  rfl

/-- **The loop of a line across the word of a block is the loop of the layer.** -/
theorem loop_lineCrossing_eq_layerLoop {n : ℕ} {sl : Fin n → C} {i : Fin 2} {l : List ι}
    {a : ι → C × Bool} {c : ∀ x, signedObj (a x) ⊗ D.T ⟶ D.T ⊗ signedObj (a x)}
    {c' : ∀ x, D.T ⊗ signedObj (a x) ⟶ signedObj (a x) ⊗ D.T}
    (hl : (l.map fun x => (⟨a x, c x, c' x⟩ : LineLetter (C := C) D.T)) =
      blockLetters D sl i true)
    (f : listObj signedObj (l.map a) ⟶ listObj signedObj (l.map a)) :
    loop θ (lineCrossing signedObj a (D.T, true) c l ≫ D.T ◁ f ≫
        lineCrossingBar signedObj a (D.T, true) c' l) =
      (castIso signedObj (map_eq_blockWord D hl) ≪≫ blockWordIso D sl).hom ≫
        layerLoop D (fun s => ((sl s)ᘁ : C)) i
          ((castIso signedObj (map_eq_blockWord D hl) ≪≫ blockWordIso D sl).inv ≫ f ≫
            (castIso signedObj (map_eq_blockWord D hl) ≪≫ blockWordIso D sl).hom) ≫
          (castIso signedObj (map_eq_blockWord D hl) ≪≫ blockWordIso D sl).inv := by
  let g : ι → LineLetter (C := C) D.T := fun x => ⟨a x, c x, c' x⟩
  let e := castIso signedObj (map_eq_blockWord D hl) ≪≫ blockWordIso D sl
  have key : ∀ (L : List (LineLetter (C := C) D.T)), L = blockLetters D sl i true →
      ∀ hw : L.map Sigma.fst = blockWord D sl,
      lineCrossing signedObj Sigma.fst (D.T, true) (fun q => q.2.1) L ≫
            D.T ◁ (castIso signedObj hw ≪≫ blockWordIso D sl).hom =
          (castIso signedObj hw ≪≫ blockWordIso D sl).hom ▷ D.T ≫
            layerCross D (fun s => ((sl s)ᘁ : C)) i true ∧
        lineCrossingBar signedObj Sigma.fst (D.T, true) (fun q => q.2.2) L ≫
            (castIso signedObj hw ≪≫ blockWordIso D sl).hom ▷ D.T =
          D.T ◁ (castIso signedObj hw ≪≫ blockWordIso D sl).hom ≫
            layerCrossBar D (fun s => ((sl s)ᘁ : C)) i true := by
    rintro L rfl hw
    exact ⟨lineCrossing_blockLetters D sl i true, lineCrossingBar_blockLetters D sl i true⟩
  obtain ⟨k₁, k₂⟩ := key (l.map g) hl (by rw [hl, blockLetters_fst])
  have m₁ := lineCrossing_map (o := signedObj) g Sigma.fst (D.T, true)
    (fun q : LineLetter (C := C) D.T => q.2.1) l
  have m₂ := lineCrossingBar_map (o := signedObj) g Sigma.fst (D.T, true)
    (fun q : LineLetter (C := C) D.T => q.2.2) l
  have he : e.hom = (castIso signedObj (List.map_map (g := Sigma.fst) (f := g) (l := l)).symm).hom ≫
      (castIso signedObj (show (l.map g).map Sigma.fst = blockWord D sl by
        rw [hl, blockLetters_fst]) ≪≫ blockWordIso D sl).hom := by
    simp only [e, Iso.trans_hom, castIso_hom_trans_assoc]
  have h₁ : lineCrossing signedObj a (D.T, true) c l ≫ D.T ◁ e.hom =
      e.hom ▷ D.T ≫ layerCross D (fun s => ((sl s)ᘁ : C)) i true := by
    rw [he, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight_assoc, ← k₁]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) m₁).trans (Category.assoc _ _ _))
  have h₂ : lineCrossingBar signedObj a (D.T, true) c' l ≫ e.hom ▷ D.T =
      D.T ◁ e.hom ≫ layerCrossBar D (fun s => ((sl s)ᘁ : C)) i true := by
    rw [he, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← k₂]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) m₂).trans (Category.assoc _ _ _))
  exact loop_conj e h₁ h₂ f

end FieldTheoryResults.Orbifold

end
