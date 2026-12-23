/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.GermPatterns
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.LetterSlabs

/-!
# Coupons of blocks from germs

Words of crossings of blocks compose, and a crossing of two neighbours is the morphism of this
pair.  So the value of a germ with a coupon on two single blocks, or with a crossing of the two
below or above it, is a block value, when the spectators make up the other blocks of the row.

## Main results

* `RibbonGraphB.Diagram.Row.eq_of_height`: one height has one row.
* `RibbonGraphB.Diagram.HasBlockValue.trans_braid`: words of crossings compose.
* `RibbonGraphB.Diagram.Germ.HasSpanValue.hasBlockValue`: a coupon.
* `RibbonGraphB.Diagram.Germ.HasSpanValue.hasBlockValue_crossing_below`,
  `RibbonGraphB.Diagram.Germ.HasSpanValue.hasBlockValue_crossing_above`: a coupon with a crossing.
-/

open CategoryTheory MonoidalCategory Autonomous

universe w v u

noncomputable section

namespace Autonomous

variable {L : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D] (o : L → D)
  {a b a' b' : L}

/-- The factors about a pair that stands at a place. -/
theorem flatMap'_pairE (a b : L) (pre post : List L) :
    flatMap' (pairE a b) (pre.map some ++ none :: post.map some) = pre ++ a :: b :: post := by
  simp [flatMap', pairE, List.flatMap_map]

/-- Morphisms of one pair compose. -/
theorem pairAct_comp {a'' b'' : L} (f : o a ⊗ o b ⟶ o a' ⊗ o b')
    (g : o a' ⊗ o b' ⟶ o a'' ⊗ o b'') : ∀ l : List (Option L),
    pairAct o f l ≫ pairAct o g l = pairAct o (f ≫ g) l
  | [] => Category.comp_id _
  | some x :: l => (whiskerLeft_comp _ _ _).symm.trans
      (congrArg (o x ◁ ·) (pairAct_comp f g l))
  | none :: l => by
    have aux : ∀ {R R' R'' : D} (p : R ⟶ R') (q : R' ⟶ R'') (r : R ⟶ R''), p ≫ q = r →
        (o a ◁ o b ◁ p ≫ (α_ _ _ _).inv ≫ f ▷ R' ≫ (α_ _ _ _).hom) ≫
            (o a' ◁ o b' ◁ q ≫ (α_ _ _ _).inv ≫ g ▷ R'' ≫ (α_ _ _ _).hom) =
          o a ◁ o b ◁ r ≫ (α_ (o a) (o b) R'').inv ≫ (f ≫ g) ▷ R'' ≫
            (α_ (o a'') (o b'') R'').hom := by
      rintro R R' R'' p q _ rfl
      simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      rw [← associator_naturality_right_assoc (o a') (o b') q, Iso.hom_inv_id_assoc,
        ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]
    exact aux _ _ _ (pairAct_comp f g l)

variable [BraidedCategory D]

/-- **A crossing of two neighbours is the morphism of this pair.** -/
theorem braidTo_singleton_eq_pairAct (p : Bool) (a b : L) (pre post : List L) {l m : List L}
    (hl : l = flatMap' (pairE a b) (pre.map some ++ none :: post.map some))
    (hm : flatMap' (pairE b a) (pre.map some ++ none :: post.map some) = m)
    (h : braidList [(pre.length, p)] l = m) :
    braidTo o [(pre.length, p)] h = (castIso o hl).hom ≫
      pairAct o (crossMap p (o a) (o b)) (pre.map some ++ none :: post.map some) ≫
        (castIso o hm).hom := by
  obtain rfl : l = pre ++ a :: b :: post := hl.trans (flatMap'_pairE a b pre post)
  obtain rfl : m = pre ++ b :: a :: post := hm.symm.trans (flatMap'_pairE b a pre post)
  rw [braidTo_singleton, pairAct_map o _ pre post (flatMap'_pairE a b pre post)
    (flatMap'_pairE b a pre post).symm]
  simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom,
    Category.id_comp, Category.comp_id]
  refine congrArg (listWhiskerLeft o pre) ?_
  dsimp [passMap, Autonomous.appIso, Autonomous.listObj]
  rw [crossMap_tensor_right, crossMap_unit_right]
  simp only [whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
  monoidal

variable {A B A' B' A'' B'' : List L} {x y x' y' x'' y'' : L}

/-- A crossing of two blocks of one factor each is that of the factors. -/
theorem crossMap_singleBlock (p : Bool) (hA : A = [x]) (hB : B = [y]) :
    crossMap p (listObj o A) (listObj o B) =
      blockPair o hA hB hB hA (crossMap p (o x) (o y)) := by
  subst hA hB
  simp only [blockPair, singleBlock, castIso_refl, Iso.refl_trans]
  rw [← cancel_mono ((ρ_ (o y)).hom ⊗ₘ (ρ_ (o x)).hom)]
  have nat : crossMap p (o x ⊗ 𝟙_ D) (o y ⊗ 𝟙_ D) ≫ ((ρ_ (o y)).hom ⊗ₘ (ρ_ (o x)).hom) =
      ((ρ_ (o x)).hom ⊗ₘ (ρ_ (o y)).hom) ≫ crossMap p (o x) (o y) := by
    cases p
    · exact (BraidedCategory.braiding_inv_naturality _ _).symm
    · exact (BraidedCategory.braiding_naturality _ _).symm
  refine nat.trans ?_
  simp

omit [BraidedCategory D] in
/-- Morphisms of two single blocks compose. -/
theorem blockPair_comp (hA : A = [x]) (hB : B = [y]) (hA' : A' = [x']) (hB' : B' = [y'])
    (hA'' : A'' = [x'']) (hB'' : B'' = [y'']) (f : o x ⊗ o y ⟶ o x' ⊗ o y')
    (g : o x' ⊗ o y' ⟶ o x'' ⊗ o y'') :
    blockPair o hA hB hA' hB' f ≫ blockPair o hA' hB' hA'' hB'' g =
      blockPair o hA hB hA'' hB'' (f ≫ g) := by
  simp [blockPair]

end Autonomous

namespace RibbonGraphB.Diagram

open TangleB.RibbonCat
open DefectTQFT DefectTQFT.SurgeryHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- **One height has one row.** -/
theorem Row.eq_of_height {P Q : D.Row} (h : P.height = Q.height) : P = Q := by
  obtain ⟨z, n, r, t, hP⟩ := P
  obtain ⟨z', n', r', t', hQ⟩ := Q
  obtain rfl : z = z' := h
  have key : ∀ {n n' : ℕ} {r : Fin n → Fin D.graph.ribbons} {t : Fin n → ℝ}
      {r' : Fin n' → Fin D.graph.ribbons} {t' : Fin n' → ℝ},
      D.IsRowAt z r t → D.IsRowAt z r' t' →
      ∃ f : Fin n → Fin n', StrictMono f ∧ ∀ i, r' (f i) = r i ∧ t' (f i) = t i := by
    intro n n' r t r' t' h h'
    choose f hf using fun i => h'.all (r i) (t i) (h.mem i) (h.height i)
    refine ⟨f, fun i j hij => lt_of_not_ge fun hle => ?_, fun i => ⟨(hf i).1.symm, (hf i).2.symm⟩⟩
    have hlt := h.ordered hij
    rcases hle.lt_or_eq with hle | hle
    · have := h'.ordered hle
      dsimp only at this hlt
      rw [← (hf i).1, ← (hf i).2, ← (hf j).1, ← (hf j).2] at this
      exact hlt.not_gt this
    · dsimp only at hlt
      rw [(hf i).1, (hf i).2, (hf j).1, (hf j).2, hle] at hlt
      exact lt_irrefl _ hlt
  obtain ⟨f, hf, hrt⟩ := key hP hQ
  obtain ⟨g, hg, -⟩ := key hQ hP
  obtain rfl : n = n' := le_antisymm (by simpa using Fintype.card_le_of_injective f hf.injective)
    (by simpa using Fintype.card_le_of_injective g hg.injective)
  obtain rfl : f = id := hf.eq_id
  obtain rfl : r' = r := funext fun i => (hrt i).1
  obtain rfl : t' = t := funext fun i => (hrt i).2
  rfl

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ} {L₁ : Type*}
  {E : L₁ → List (C × Bool)}

/-- **Words of crossings of blocks compose.** -/
theorem HasBlockValue.trans_braid {P Q R : D.Row} {w w' : List (ℕ × Bool)} {l m n : List L₁}
    {h : braidList w l = m} {h' : braidList w' m = n}
    (hf : HasBlockValue hθ D W L E P Q (braidTo (fun x => listObj signedObj (E x)) w h))
    (hg : HasBlockValue hθ D W L E Q R (braidTo (fun x => listObj signedObj (E x)) w' h'))
    (hQ : Q.height ∈ L) (hP : P.height ∈ insert 0 L) (hR : R.height ∈ insert 1 L)
    (hL : L ⊆ Set.Ioo 0 1) (hPQ : P.height < Q.height) (hQR : Q.height < R.height)
    (e : braidList (w ++ w') l = n) :
    HasBlockValue hθ D W L E P R (braidTo (fun x => listObj signedObj (E x)) (w ++ w') e) := by
  rw [← braidTo_comp (fun x => listObj signedObj (E x)) h h' e]
  exact hf.trans hg hQ hP hR hL hPQ hQR

namespace Germ.HasSpanValue

variable {lo up : ℝ} {ι : Type*} {G : Germ D lo up ι} {z z' : ℝ} {l es es' r : List ι}
  {a b a' b' : L₁} {x y x' y' : C × Bool} {pre post : List L₁}

/-- **A coupon on two single blocks.** -/
theorem hasBlockValue {g : signedObj x ⊗ signedObj y ⟶ signedObj x' ⊗ signedObj y'}
    (h : G.HasSpanValue hθ W L z z' l es es' r (Mc := [x, y]) (Mc' := [x', y']) g)
    {P Q : D.Row} (hP : P.height = z) (hQ : Q.height = z') (ha : E a = [x]) (hb : E b = [y])
    (ha' : E a' = [x']) (hb' : E b' = [y'])
    (eL : G.leftWord ++ l.map G.letter = flatMap' E pre)
    (eR : r.map G.letter ++ G.rightWord = flatMap' E post) :
    HasBlockValue hθ D W L E P Q (pairAct (fun c => listObj signedObj (E c))
      (blockPair signedObj ha hb ha' hb' g) (pre.map some ++ none :: post.map some)) := by
  obtain ⟨hP', hQ', he, he', hv⟩ := h
  obtain rfl : P = hP'.isRowOf.row := Row.eq_of_height hP
  obtain rfl : Q = hQ'.isRowOf.row := Row.eq_of_height hQ
  have key : ∀ {Lc Rc : List (C × Bool)} (el : G.leftWord ++ l.map G.letter = Lc)
      (er : r.map G.letter ++ G.rightWord = Rc)
      (p : hP'.isRowOf.row.word = Lc ++ ([x, y] ++ Rc))
      (q : hQ'.isRowOf.row.word = Lc ++ ([x', y'] ++ Rc)),
      HasSlabValue hθ D W L hP'.isRowOf.row hQ'.isRowOf.row ((castIso signedObj p).hom ≫
        couponSlab Lc [x, y] [x', y'] Rc g ≫ (castIso signedObj q).inv) := by
    rintro _ _ rfl rfl p q
    exact hv
  refine HasBlockValue.of_coupon ha hb ha' hb' pre post
    (hp := (hP'.word_split he).trans (by rw [eL, eR]))
    (hq := (hQ'.word_split he').trans (by rw [eL, eR])) (key eL eR _ _)

/-- **A coupon with a crossing of its two blocks below it.** -/
theorem hasBlockValue_crossing_below {p : Bool}
    {g : signedObj y ⊗ signedObj x ⟶ signedObj x' ⊗ signedObj y'}
    (h : G.HasSpanValue hθ W L z z' l es es' r (Mc := [x, y]) (Mc' := [x', y'])
      (crossMap p (signedObj x) (signedObj y) ≫ g))
    {P Q : D.Row} (hP : P.height = z) (hQ : Q.height = z') (ha : E a = [x]) (hb : E b = [y])
    (ha' : E a' = [x']) (hb' : E b' = [y'])
    (eL : G.leftWord ++ l.map G.letter = flatMap' E pre)
    (eR : r.map G.letter ++ G.rightWord = flatMap' E post) {n : ℕ} {m : List L₁}
    (hn : n = pre.length) (hm : m = flatMap' (pairE a b) (pre.map some ++ none :: post.map some))
    (hw : braidList [(n, p)] m = flatMap' (pairE b a) (pre.map some ++ none :: post.map some)) :
    HasBlockValue hθ D W L E P Q (braidTo (fun c => listObj signedObj (E c)) [(n, p)] hw ≫
      pairAct (fun c => listObj signedObj (E c)) (blockPair signedObj hb ha ha' hb' g)
        (pre.map some ++ none :: post.map some)) := by
  subst hn hm
  rw [braidTo_singleton_eq_pairAct _ p a b pre post rfl rfl, castIso_refl, castIso_refl]
  simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  rw [pairAct_comp, crossMap_singleBlock signedObj p ha hb, blockPair_comp]
  exact h.hasBlockValue hP hQ ha hb ha' hb' eL eR

/-- **A coupon with a crossing of its two blocks above it.** -/
theorem hasBlockValue_crossing_above {p : Bool}
    {g : signedObj x ⊗ signedObj y ⟶ signedObj y' ⊗ signedObj x'}
    (h : G.HasSpanValue hθ W L z z' l es es' r (Mc := [x, y]) (Mc' := [x', y'])
      (g ≫ crossMap p (signedObj y') (signedObj x')))
    {P Q : D.Row} (hP : P.height = z) (hQ : Q.height = z') (ha : E a = [x]) (hb : E b = [y])
    (ha' : E a' = [x']) (hb' : E b' = [y'])
    (eL : G.leftWord ++ l.map G.letter = flatMap' E pre)
    (eR : r.map G.letter ++ G.rightWord = flatMap' E post) {n : ℕ} {m : List L₁}
    (hn : n = pre.length)
    (hm : flatMap' (pairE a' b') (pre.map some ++ none :: post.map some) = m)
    (hw : braidList [(n, p)]
      (flatMap' (pairE b' a') (pre.map some ++ none :: post.map some)) = m) :
    HasBlockValue hθ D W L E P Q (pairAct (fun c => listObj signedObj (E c))
        (blockPair signedObj ha hb hb' ha' g) (pre.map some ++ none :: post.map some) ≫
      braidTo (fun c => listObj signedObj (E c)) [(n, p)] hw) := by
  subst hn hm
  rw [braidTo_singleton_eq_pairAct _ p b' a' pre post rfl rfl, castIso_refl, castIso_refl]
  simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  rw [pairAct_comp, crossMap_singleBlock signedObj p hb' ha', blockPair_comp]
  exact h.hasBlockValue hP hQ ha hb ha' hb' eL eR

end Germ.HasSpanValue

end RibbonGraphB.Diagram

end
