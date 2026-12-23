/-
A line across the letters of a word.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Strands
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.BlocksJoined

/-!
# A line across the letters of a word

A line that crosses the letters of a word one by one gives, on the product of the word, the
composite of the crossings in the steps of a staircase.  The composite is the crossing of the line
with the product of the word.

## Main definitions

* `FieldTheoryResults.Orbifold.pairOp`: a morphism of two letters on their word.
* `FieldTheoryResults.Orbifold.wordCrossing`, `wordCrossingBar`: the two staircases.
* `FieldTheoryResults.Orbifold.lineCrossing`, `lineCrossingBar`: the line across the product of a word.

## Main results

* `FieldTheoryResults.Orbifold.blockOp_comp`, `blockOp_blockOp`: morphisms on nested blocks.
* `FieldTheoryResults.Orbifold.blockOp_wordCrossing_cons`, `blockOp_wordCrossingBar_cons`: one more step.
* `FieldTheoryResults.Orbifold.wordCrossing_eq`, `wordCrossingBar_eq`: the staircases are the crossings of
  the line with the products.
-/

open CategoryTheory MonoidalCategory Autonomous
open DefectTQFT (crossPair crossPairBar)

universe z w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {ι : Type z} {L : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D] (o : L → D)

/-! ### Nested blocks -/

/-- Morphisms on one block compose. -/
theorem blockOp_comp (pre : List L) {a b c : List L} (f : listObj o a ⟶ listObj o b)
    (g : listObj o b ⟶ listObj o c) (post : List L) :
    blockOp o pre (f ≫ g) post = blockOp o pre f post ≫ blockOp o pre g post := by
  simp [blockOp, ← listWhiskerLeft_comp]

/-- Equal letters on the two sides of a block. -/
theorem blockOp_congr {pre pre' : List L} {a b : List L} (f : listObj o a ⟶ listObj o b)
    {post post' : List L} (e : pre = pre') (e' : post = post') :
    blockOp o pre f post = (castIso o (by rw [e, e'])).hom ≫ blockOp o pre' f post' ≫
      (castIso o (by rw [e, e'])).hom := by
  subst e e'
  simp

/-- A block between transports, with equal letters on its two sides. -/
theorem castIso_blockOp_congr {W W' pre pre' : List L} {a b : List L}
    (f : listObj o a ⟶ listObj o b) {post post' : List L} (e : pre = pre') (e' : post = post')
    (h : W = pre ++ (a ++ post)) (h' : pre ++ (b ++ post) = W') (g : W = pre' ++ (a ++ post'))
    (g' : pre' ++ (b ++ post') = W') :
    (castIso o h).hom ≫ blockOp o pre f post ≫ (castIso o h').hom =
      (castIso o g).hom ≫ blockOp o pre' f post' ≫ (castIso o g').hom := by
  subst e e'
  rfl

/-- The identity on a block. -/
theorem blockOp_id (pre a post : List L) :
    blockOp o pre (𝟙 (listObj o a)) post = 𝟙 _ := by
  simp [blockOp]

/-- A morphism on a block without letters on the left. -/
theorem blockOp_nil {a b : List L} (f : listObj o a ⟶ listObj o b) (post : List L) :
    blockOp o [] f post = (appIso o a post).hom ≫ f ▷ listObj o post ≫ (appIso o b post).inv :=
  rfl

/-- A letter on the left of a block. -/
theorem blockOp_cons (x : L) (pre : List L) {a b : List L} (f : listObj o a ⟶ listObj o b)
    (post : List L) : blockOp o (x :: pre) f post = o x ◁ blockOp o pre f post :=
  rfl

/-- A transport of a block. -/
theorem blockOp_castIso (pre : List L) {a b : List L} (h : a = b) (post : List L) :
    blockOp o pre (castIso o h).hom post =
      (castIso o (congrArg (fun s => pre ++ (s ++ post)) h)).hom := by
  subst h
  simp [blockOp_id]

/-- A letter on the left is a block without letters on the right. -/
theorem whiskerLeft_eq_blockOp (x : L) {a b : List L} (f : listObj o a ⟶ listObj o b) :
    o x ◁ f = (castIso o (show x :: a = [x] ++ (a ++ []) by simp)).hom ≫ blockOp o [x] f [] ≫
      (castIso o (show [x] ++ (b ++ []) = x :: b by simp)).hom := by
  rw [blockOp_cons, blockOp_nil]
  erw [castIso_cons' o x (show x :: a = x :: (a ++ []) by simp),
    castIso_cons' o x (show x :: (b ++ []) = x :: b by simp)]
  rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    appIso_nil_right]
  congr 1
  simp only [Category.assoc, castIso_hom_trans_assoc]
  rw [appIso_nil_right_inv]
  simp

/-- A letter inside a block, on its left. -/
theorem blockOp_whiskerLeft (x : L) {a b : List L} (f : listObj o a ⟶ listObj o b)
    (post : List L) :
    blockOp o [] (a := x :: a) (b := x :: b) (o x ◁ f) post = o x ◁ blockOp o [] f post := by
  simp only [blockOp_nil, appIso_cons_hom, appIso_cons_inv]
  change (o x ◁ (appIso o a post).hom ≫ (α_ _ _ _).inv) ≫ (o x ◁ f) ▷ listObj o post ≫
    (α_ _ _ _).hom ≫ o x ◁ (appIso o b post).inv = _
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  monoidal

/-- Letters inside a block, on its left. -/
theorem blockOp_listWhiskerLeft : ∀ (pre : List L) {a b : List L}
    (f : listObj o a ⟶ listObj o b) (post : List L),
    blockOp o [] (listWhiskerLeft o pre f) post =
      (castIso o (List.append_assoc pre a post)).hom ≫ blockOp o pre f post ≫
        (castIso o (List.append_assoc pre b post).symm).hom
  | [], a, b, f, post => by simp [listWhiskerLeft]
  | x :: pre, a, b, f, post => by
    have h₁ : (castIso o (List.append_assoc (x :: pre) a post)).hom =
        o x ◁ (castIso o (List.append_assoc pre a post)).hom :=
      castIso_cons o x (List.append_assoc pre a post)
    have h₂ : (castIso o (List.append_assoc (x :: pre) b post).symm).hom =
        o x ◁ (castIso o (List.append_assoc pre b post).symm).hom :=
      castIso_cons o x (List.append_assoc pre b post).symm
    rw [h₁, h₂]
    refine (blockOp_whiskerLeft o x (listWhiskerLeft o pre f) post).trans ?_
    rw [blockOp_listWhiskerLeft pre f post, blockOp_cons, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp]

/-- A block inside a block. -/
theorem blockOp_blockOp (pre pre' : List L) {a b : List L} (f : listObj o a ⟶ listObj o b)
    (post' post : List L) :
    blockOp o pre (blockOp o pre' f post') post =
      (castIso o (by simp)).hom ≫
        blockOp o (pre ++ pre') f (post' ++ post) ≫
          (castIso o (by simp)).hom := by
  have hnil : blockOp o [] ((appIso o a post').hom ≫ f ▷ listObj o post' ≫
      (appIso o b post').inv) post = (castIso o (List.append_assoc a post' post)).hom ≫
        blockOp o [] f (post' ++ post) ≫ (castIso o (List.append_assoc b post' post).symm).hom := by
    simp only [blockOp_nil, appIso_eq o a post' post, appIso_eq o b post' post, Iso.trans_hom,
      Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, castIso_inv, castIso_hom_trans_assoc,
      castIso_refl, Iso.refl_hom, Category.id_comp, Category.assoc, castIso_hom_trans,
      Category.comp_id]
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id]
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, comp_whiskerRight,
      Category.assoc]
    monoidal
  have hin : blockOp o [] (blockOp o pre' f post') post =
      (castIso o (by simp)).hom ≫
        blockOp o pre' f (post' ++ post) ≫
          (castIso o (by simp)).hom := by
    refine (blockOp_listWhiskerLeft o pre' _ post).trans ?_
    change _ ≫ listWhiskerLeft o pre' (blockOp o [] _ post) ≫ _ = _
    rw [hnil]
    simp only [listWhiskerLeft_comp, listWhiskerLeft_castIso, Category.assoc,
      castIso_hom_trans, castIso_hom_trans_assoc]
    rfl
  change listWhiskerLeft o pre (blockOp o [] (blockOp o pre' f post') post) = _
  rw [hin]
  conv_rhs => rw [show blockOp o (pre ++ pre') f (post' ++ post) =
    listWhiskerLeft o (pre ++ pre') (blockOp o [] f (post' ++ post)) from rfl,
    listWhiskerLeft_append]
  simp only [listWhiskerLeft_comp, listWhiskerLeft_castIso, Category.assoc,
    castIso_hom_trans, castIso_hom_trans_assoc]
  rfl

/-! ### Pairs of letters -/

/-- **A morphism of two letters** on the word of the two. -/
def pairOp {x y x' y' : L} (g : o x ⊗ o y ⟶ o x' ⊗ o y') :
    listObj o [x, y] ⟶ listObj o [x', y'] :=
  o x ◁ (ρ_ (o y)).hom ≫ g ≫ o x' ◁ (ρ_ (o y')).inv

/-- A morphism of two letters before the letters of a word. -/
theorem blockOp_pairOp {x y x' y' : L} (g : o x ⊗ o y ⟶ o x' ⊗ o y') (r : List L) :
    blockOp o [] (pairOp o g) r =
      (α_ (o x) (o y) (listObj o r)).inv ≫ g ▷ listObj o r ≫
        (α_ (o x') (o y') (listObj o r)).hom := by
  change (o x ◁ (o y ◁ (λ_ (listObj o r)).inv ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫
      (o x ◁ (ρ_ (o y)).hom ≫ g ≫ o x' ◁ (ρ_ (o y')).inv) ▷ listObj o r ≫
        (α_ _ _ _).hom ≫ o x' ◁ ((α_ _ _ _).hom ≫ o y' ◁ (λ_ (listObj o r)).hom) = _
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-! ### Staircases -/

variable (a : ι → L) (t : L)

/-- **The staircase**: the line `t` goes from the right of a word to its left, crossing the
letters from the last to the first. -/
def wordCrossing (c : ∀ i, o (a i) ⊗ o t ⟶ o t ⊗ o (a i)) :
    ∀ l : List ι, listObj o (l.map a ++ [t]) ⟶ listObj o (t :: l.map a)
  | [] => 𝟙 (listObj o [t])
  | i :: l => o (a i) ◁ wordCrossing c l ≫ blockOp o [] (pairOp o (c i)) (l.map a)

/-- **The staircase back**: the line goes from the left of a word to its right. -/
def wordCrossingBar (c : ∀ i, o t ⊗ o (a i) ⟶ o (a i) ⊗ o t) :
    ∀ l : List ι, listObj o (t :: l.map a) ⟶ listObj o (l.map a ++ [t])
  | [] => 𝟙 (listObj o [t])
  | i :: l => blockOp o [] (pairOp o (c i)) (l.map a) ≫ o (a i) ◁ wordCrossingBar c l

/-- **A line across the product of a word.** -/
def lineCrossing (c : ∀ i, o (a i) ⊗ o t ⟶ o t ⊗ o (a i)) :
    ∀ l : List ι, listObj o (l.map a) ⊗ o t ⟶ o t ⊗ listObj o (l.map a)
  | [] => (λ_ (o t)).hom ≫ (ρ_ (o t)).inv
  | i :: l => crossPair (X := o (a i)) (Y := listObj o (l.map a)) (c i) (lineCrossing c l)

/-- **A line across the product of a word, back.** -/
def lineCrossingBar (c : ∀ i, o t ⊗ o (a i) ⟶ o (a i) ⊗ o t) :
    ∀ l : List ι, o t ⊗ listObj o (l.map a) ⟶ listObj o (l.map a) ⊗ o t
  | [] => (ρ_ (o t)).hom ≫ (λ_ (o t)).inv
  | i :: l => crossPairBar (X := o (a i)) (Y := listObj o (l.map a)) (c i) (lineCrossingBar c l)

variable {o a t}

/-- **One more step of the staircase**, with letters on both sides. -/
theorem blockOp_wordCrossing_cons (c : ∀ i, o (a i) ⊗ o t ⟶ o t ⊗ o (a i)) (pre post : List L)
    (i : ι) (l : List ι) :
    blockOp o pre (wordCrossing o a t c (i :: l)) post =
      (castIso o (by simp only [List.map_cons, List.cons_append, List.append_assoc,
        List.nil_append])).hom ≫
        blockOp o (pre ++ [a i]) (wordCrossing o a t c l) post ≫
        (castIso o (by simp only [List.cons_append, List.append_assoc, List.nil_append])).hom ≫
        blockOp o pre (pairOp o (c i)) (l.map a ++ post) ≫
        (castIso o (by simp only [List.map_cons, List.cons_append,
          List.nil_append])).hom := by
  have h₁ := blockOp_blockOp o pre [a i] (wordCrossing o a t c l) [] post
  have h₂ := (blockOp_blockOp o pre [] (pairOp o (c i)) (l.map a) post).trans
    (by rw [blockOp_congr o (pairOp o (c i)) (List.append_nil pre) rfl])
  change blockOp o pre (a := a i :: (l.map a ++ [t])) (b := t :: a i :: l.map a)
    (o (a i) ◁ wordCrossing o a t c l ≫ blockOp o [] (pairOp o (c i)) (l.map a)) post = _
  refine (blockOp_comp o pre (a := a i :: (l.map a ++ [t])) (b := a i :: t :: l.map a)
    (c := t :: a i :: l.map a) _ _ post).trans ?_
  rw [whiskerLeft_eq_blockOp o (a i) (wordCrossing o a t c l), blockOp_comp,
    blockOp_comp, h₁, h₂, blockOp_castIso, blockOp_castIso]
  simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]
  rfl

/-- **One more step of the staircase back**, with letters on both sides. -/
theorem blockOp_wordCrossingBar_cons (c : ∀ i, o t ⊗ o (a i) ⟶ o (a i) ⊗ o t)
    (pre post : List L) (i : ι) (l : List ι) :
    blockOp o pre (wordCrossingBar o a t c (i :: l)) post =
      (castIso o (by simp only [List.map_cons, List.cons_append,
          List.nil_append])).hom ≫
        blockOp o pre (pairOp o (c i)) (l.map a ++ post) ≫
        (castIso o (by simp only [List.cons_append, List.append_assoc, List.nil_append])).hom ≫
        blockOp o (pre ++ [a i]) (wordCrossingBar o a t c l) post ≫
        (castIso o (by simp only [List.map_cons, List.cons_append, List.append_assoc,
          List.nil_append])).hom := by
  have h₁ := blockOp_blockOp o pre [a i] (wordCrossingBar o a t c l) [] post
  have h₂ := (blockOp_blockOp o pre [] (pairOp o (c i)) (l.map a) post).trans
    (by rw [blockOp_congr o (pairOp o (c i)) (List.append_nil pre) rfl])
  change blockOp o pre (a := t :: a i :: l.map a) (b := a i :: (l.map a ++ [t]))
    (blockOp o [] (pairOp o (c i)) (l.map a) ≫ o (a i) ◁ wordCrossingBar o a t c l) post = _
  refine (blockOp_comp o pre (a := t :: a i :: l.map a) (b := a i :: t :: l.map a)
    (c := a i :: (l.map a ++ [t])) _ _ post).trans ?_
  rw [whiskerLeft_eq_blockOp o (a i) (wordCrossingBar o a t c l), blockOp_comp,
    blockOp_comp, h₁, h₂, blockOp_castIso, blockOp_castIso]
  simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]
  rfl

/-- A staircase of one step. -/
theorem blockOp_wordCrossing_singleton (c : ∀ i, o (a i) ⊗ o t ⟶ o t ⊗ o (a i))
    (pre post : List L) (i : ι) :
    blockOp o pre (wordCrossing o a t c [i]) post =
      (castIso o (show pre ++ (([i].map a ++ [t]) ++ post) = pre ++ ([a i, t] ++ post) by simp)).hom ≫
        blockOp o pre (pairOp o (c i)) post ≫
        (castIso o (show pre ++ ([t, a i] ++ post) = pre ++ ((t :: [i].map a) ++ post) by simp)).hom := by
  have h : wordCrossing o a t c [i] = pairOp o (c i) := by
    change o (a i) ◁ 𝟙 (o t ⊗ 𝟙_ D) ≫ blockOp o [] (pairOp o (c i)) [] = _
    rw [blockOp_pairOp, pairOp]
    monoidal
  rw [h]
  simp only [List.cons_append, List.nil_append, castIso_refl, Iso.refl_hom, Category.id_comp,
    Category.comp_id]

/-- A staircase back of one step. -/
theorem blockOp_wordCrossingBar_singleton (c : ∀ i, o t ⊗ o (a i) ⟶ o (a i) ⊗ o t)
    (pre post : List L) (i : ι) :
    blockOp o pre (wordCrossingBar o a t c [i]) post =
      (castIso o (show pre ++ ((t :: [i].map a) ++ post) = pre ++ ([t, a i] ++ post) by simp)).hom ≫
        blockOp o pre (pairOp o (c i)) post ≫
        (castIso o (show pre ++ ([a i, t] ++ post) = pre ++ (([i].map a ++ [t]) ++ post) by simp)).hom := by
  have h : wordCrossingBar o a t c [i] = pairOp o (c i) := by
    change blockOp o [] (pairOp o (c i)) [] ≫ o (a i) ◁ 𝟙 (o t ⊗ 𝟙_ D) = _
    rw [blockOp_pairOp, pairOp]
    monoidal
  rw [h]
  simp only [List.cons_append, List.nil_append, castIso_refl, Iso.refl_hom, Category.id_comp,
    Category.comp_id]

/-- **The staircase is the line across the product of the word.** -/
theorem wordCrossing_eq (c : ∀ i, o (a i) ⊗ o t ⟶ o t ⊗ o (a i)) : ∀ l : List ι,
    wordCrossing o a t c l =
      (appIso o (l.map a) [t]).hom ≫ listObj o (l.map a) ◁ (ρ_ (o t)).hom ≫
        lineCrossing o a t c l
  | [] => by
    change 𝟙 (o t ⊗ 𝟙_ D) = (λ_ (o t ⊗ 𝟙_ D)).inv ≫ 𝟙_ D ◁ (ρ_ (o t)).hom ≫
      (λ_ (o t)).hom ≫ (ρ_ (o t)).inv
    monoidal
  | i :: l => by
    change o (a i) ◁ wordCrossing o a t c l ≫ blockOp o [] (pairOp o (c i)) (l.map a) =
      (o (a i) ◁ (appIso o (l.map a) [t]).hom ≫ (α_ _ _ _).inv) ≫
        (o (a i) ⊗ listObj o (l.map a)) ◁ (ρ_ (o t)).hom ≫ crossPair (c i) (lineCrossing o a t c l)
    rw [wordCrossing_eq c l, blockOp_pairOp, crossPair]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    monoidal

/-- **The staircase back is the line back across the product of the word.** -/
theorem wordCrossingBar_eq (c : ∀ i, o t ⊗ o (a i) ⟶ o (a i) ⊗ o t) : ∀ l : List ι,
    wordCrossingBar o a t c l =
      lineCrossingBar o a t c l ≫ listObj o (l.map a) ◁ (ρ_ (o t)).inv ≫
        (appIso o (l.map a) [t]).inv
  | [] => by
    change 𝟙 (o t ⊗ 𝟙_ D) = ((ρ_ (o t)).hom ≫ (λ_ (o t)).inv) ≫ 𝟙_ D ◁ (ρ_ (o t)).inv ≫
      (λ_ (o t ⊗ 𝟙_ D)).hom
    monoidal
  | i :: l => by
    change blockOp o [] (pairOp o (c i)) (l.map a) ≫ o (a i) ◁ wordCrossingBar o a t c l =
      crossPairBar (c i) (lineCrossingBar o a t c l) ≫
        (o (a i) ⊗ listObj o (l.map a)) ◁ (ρ_ (o t)).inv ≫ (α_ _ _ _).hom ≫
          o (a i) ◁ (appIso o (l.map a) [t]).inv
    rw [wordCrossingBar_eq c l, blockOp_pairOp, crossPairBar]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    monoidal

end FieldTheoryResults.Orbifold
