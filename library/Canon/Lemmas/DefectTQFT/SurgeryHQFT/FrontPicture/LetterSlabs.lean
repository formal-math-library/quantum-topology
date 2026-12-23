/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.LayeredExpand
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.TurnPatterns

/-!
# The slabs of the letters of a book

Each entry of a row of a window stands for the strands of a front picture it is made of: one
strand, or the strands of a rest.  A morphism of the products of these blocks is a block value
between two rows when its transport to the words of the rows is their slab value.  Words of
crossings of blocks and coupons on two single strands are of this kind and block values compose,
so the coupons and crossings between the levels of a letter give the picture of the letter.

## Main definitions

* `Autonomous.factorMap`: a morphism of blocks on their factors.
* `Autonomous.blockPair`: a morphism of two factors on two single blocks.
* `RibbonGraphB.Diagram.HasBlockValue`: slab values on blocks.

## Main results

* `RibbonGraphB.Diagram.HasBlockValue.of_braid`, `of_coupon`: the two kinds of slabs.
* `RibbonGraphB.Diagram.hasBlockValue_letterPicture`,
  `RibbonGraphB.Diagram.hasBlockValue_letterPictureBack`: the letters.
-/

open CategoryTheory MonoidalCategory Autonomous

universe w v u

noncomputable section

namespace Autonomous

variable {L : Type w} {L₁ : Type*} {D : Type u} [Category.{v} D] [MonoidalCategory D]
  (o : L → D) (E : L₁ → List L)

/-- A morphism of the products of blocks, on the products of their factors. -/
def factorMap {l m : List L₁}
    (f : listObj (fun x => listObj o (E x)) l ⟶ listObj (fun x => listObj o (E x)) m) :
    listObj o (flatMap' E l) ⟶ listObj o (flatMap' E m) :=
  (flatIso o E l).inv ≫ f ≫ (flatIso o E m).hom

theorem factorMap_comp {l m n : List L₁}
    (f : listObj (fun x => listObj o (E x)) l ⟶ listObj (fun x => listObj o (E x)) m)
    (g : listObj (fun x => listObj o (E x)) m ⟶ listObj (fun x => listObj o (E x)) n) :
    factorMap o E (f ≫ g) = factorMap o E f ≫ factorMap o E g := by
  simp [factorMap]

/-- The product of a block of one factor. -/
def singleBlock {A : List L} {x : L} (h : A = [x]) : listObj o A ≅ o x :=
  castIso o h ≪≫ ρ_ (o x)

/-- A morphism of two factors, on two blocks of one factor each. -/
def blockPair {A B A' B' : List L} {x y x' y' : L} (hA : A = [x]) (hB : B = [y]) (hA' : A' = [x'])
    (hB' : B' = [y']) (g : o x ⊗ o y ⟶ o x' ⊗ o y') :
    listObj o A ⊗ listObj o B ⟶ listObj o A' ⊗ listObj o B' :=
  ((singleBlock o hA).hom ⊗ₘ (singleBlock o hB).hom) ≫ g ≫
    ((singleBlock o hA').inv ⊗ₘ (singleBlock o hB').inv)

/-- The rows of blocks of a concatenation. -/
theorem flatMap'_append (l m : List L₁) : flatMap' E (l ++ m) = flatMap' E l ++ flatMap' E m :=
  List.flatMap_append

/-- Blocks on the left of a morphism of blocks are their factors on the left of it. -/
theorem flatIso_listWhiskerLeft {l m : List L₁}
    (φ : listObj (fun x => listObj o (E x)) l ⟶ listObj (fun x => listObj o (E x)) m)
    (ψ : listObj o (flatMap' E l) ⟶ listObj o (flatMap' E m))
    (h : (flatIso o E l).hom ≫ ψ = φ ≫ (flatIso o E m).hom) : ∀ pre : List L₁,
      (flatIso o E (pre ++ l)).hom ≫ (castIso o (flatMap'_append E pre l)).hom ≫
          listWhiskerLeft o (flatMap' E pre) ψ ≫ (castIso o (flatMap'_append E pre m).symm).hom =
        listWhiskerLeft (fun x => listObj o (E x)) pre φ ≫ (flatIso o E (pre ++ m)).hom
  | [] => by
    show (flatIso o E l).hom ≫ 𝟙 _ ≫ ψ ≫ 𝟙 _ = φ ≫ _
    simpa using h
  | x :: pre => by
    have ih := flatIso_listWhiskerLeft φ ψ h pre
    have key : ∀ (A B S T : List L) (h₀ : A ++ S = (A ++ B) ++ flatMap' E l)
        (h₀' : (A ++ B) ++ flatMap' E m = A ++ T) (h₁ : S = B ++ flatMap' E l)
        (h₁' : B ++ flatMap' E m = T),
        (castIso o h₀).hom ≫ listWhiskerLeft o (A ++ B) ψ ≫ (castIso o h₀').hom =
          listWhiskerLeft o A
            ((castIso o h₁).hom ≫ listWhiskerLeft o B ψ ≫ (castIso o h₁').hom) := by
      intro A B S T h₀ h₀' h₁ h₁'
      subst h₁ h₁'
      rw [listWhiskerLeft_append]
      simp
    have e : (castIso o (flatMap'_append E (x :: pre) l)).hom ≫
        listWhiskerLeft o (flatMap' E (x :: pre)) ψ ≫
          (castIso o (flatMap'_append E (x :: pre) m).symm).hom =
        listWhiskerLeft o (E x) ((castIso o (flatMap'_append E pre l)).hom ≫
          listWhiskerLeft o (flatMap' E pre) ψ ≫
            (castIso o (flatMap'_append E pre m).symm).hom) := key _ _ _ _ _ _ _ _
    rw [e]
    show (listObj o (E x) ◁ (flatIso o E (pre ++ l)).hom ≫ (appIso o (E x) _).inv) ≫ _ =
      listObj o (E x) ◁ listWhiskerLeft _ pre φ ≫
        listObj o (E x) ◁ (flatIso o E (pre ++ m)).hom ≫ (appIso o (E x) _).inv
    rw [listWhiskerLeft_eq, Category.assoc, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ih, MonoidalCategory.whiskerLeft_comp_assoc]

/-- A morphism of two single blocks at the head of a row. -/
theorem flatIso_blockPair {a b a' b' : L₁} {x y x' y' : L} (ha : E a = [x]) (hb : E b = [y])
    (ha' : E a' = [x']) (hb' : E b' = [y']) (g : o x ⊗ o y ⟶ o x' ⊗ o y') (post : List L₁)
    (h : flatMap' E (a :: b :: post) = x :: y :: flatMap' E post)
    (h' : x' :: y' :: flatMap' E post = flatMap' E (a' :: b' :: post)) :
    (flatIso o E (a :: b :: post)).hom ≫ (castIso o h).hom ≫
        ((α_ (o x) (o y) _).inv ≫ g ▷ listObj o (flatMap' E post) ≫ (α_ (o x') (o y') _).hom) ≫
          (castIso o h').hom =
      ((α_ (listObj o (E a)) (listObj o (E b)) _).inv ≫
          blockPair o ha hb ha' hb' g ▷ listObj (fun z => listObj o (E z)) post ≫
        (α_ (listObj o (E a')) (listObj o (E b')) _).hom) ≫
        (flatIso o E (a' :: b' :: post)).hom := by
  have key : ∀ {A B A' B' : List L} (hA : A = [x]) (hB : B = [y]) (hA' : A' = [x'])
      (hB' : B' = [y']) {R : D} (F : R ⟶ listObj o (flatMap' E post))
      (e : A ++ (B ++ flatMap' E post) = x :: y :: flatMap' E post)
      (e' : x' :: y' :: flatMap' E post = A' ++ (B' ++ flatMap' E post)),
      (listObj o A ◁ (listObj o B ◁ F ≫ (appIso o B _).inv) ≫ (appIso o A _).inv) ≫
          (castIso o e).hom ≫
            ((α_ (o x) (o y) _).inv ≫ g ▷ listObj o (flatMap' E post) ≫
              (α_ (o x') (o y') _).hom) ≫ (castIso o e').hom =
        ((α_ (listObj o A) (listObj o B) R).inv ≫ blockPair o hA hB hA' hB' g ▷ R ≫
            (α_ (listObj o A') (listObj o B') R).hom) ≫
          listObj o A' ◁ (listObj o B' ◁ F ≫ (appIso o B' _).inv) ≫ (appIso o A' _).inv := by
    rintro _ _ _ _ rfl rfl rfl rfl R F e e'
    dsimp only [List.cons_append, List.nil_append, Autonomous.listObj, appIso_cons_inv,
      appIso_nil_inv] at e e' ⊢
    simp only [castIso_refl, Iso.refl_hom]
    calc _ = 𝟙 _ ⊗≫ (o x ⊗ o y) ◁ F ⊗≫ g ▷ listObj o (flatMap' E post) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((o x ⊗ o y) ◁ F ≫ g ▷ listObj o (flatMap' E post)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (g ▷ R ≫ (o x' ⊗ o y') ◁ F) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = _ := by
          simp only [blockPair, singleBlock, castIso_refl, Iso.refl_trans,
            MonoidalCategory.tensorHom_def]
          monoidal
  exact key ha hb ha' hb' (flatIso o E post).hom h h'

variable [BraidedCategory D]

/-- A word of crossings of blocks, on their factors. -/
theorem factorMap_braidTo {w : List (ℕ × Bool)} {l m : List L₁} (h : braidList w l = m)
    (h' : braidList (expandWord E w l) (flatMap' E l) = flatMap' E m) :
    factorMap o E (braidTo (fun x => listObj o (E x)) w h) = braidTo o (expandWord E w l) h' := by
  rw [factorMap, ← flatIso_braidTo o E h h', Iso.inv_hom_id_assoc]

omit [BraidedCategory D] in
/-- **A morphism of a pair of single blocks, on their factors.** -/
theorem factorMap_pairAct {a b a' b' : L₁} {x y x' y' : L} (ha : E a = [x]) (hb : E b = [y])
    (ha' : E a' = [x']) (hb' : E b' = [y']) (g : o x ⊗ o y ⟶ o x' ⊗ o y') (pre post : List L₁)
    (h : flatMap' E (flatMap' (pairE a b) (pre.map some ++ none :: post.map some)) =
      flatMap' E pre ++ x :: y :: flatMap' E post)
    (h' : flatMap' E pre ++ x' :: y' :: flatMap' E post =
      flatMap' E (flatMap' (pairE a' b') (pre.map some ++ none :: post.map some))) :
    factorMap o E (pairAct (fun z => listObj o (E z)) (blockPair o ha hb ha' hb' g)
        (pre.map some ++ none :: post.map some)) =
      (castIso o h).hom ≫ listWhiskerLeft o (flatMap' E pre)
          (a := x :: y :: flatMap' E post) (b := x' :: y' :: flatMap' E post)
          ((α_ (o x) (o y) _).inv ≫ g ▷ listObj o (flatMap' E post) ≫ (α_ (o x') (o y') _).hom) ≫
        (castIso o h').hom := by
  have flat : ∀ (c c' : L₁) (l : List L₁), flatMap' (pairE c c') (l.map some) = l := fun c c' l =>
    by induction l with
      | nil => rfl
      | cons z l ih => exact congrArg (z :: ·) ih
  have pair : ∀ c c', flatMap' (pairE c c') (pre.map some ++ none :: post.map some) =
      pre ++ c :: c' :: post := fun c c' =>
    (flatMap'_append _ _ _).trans
      (congrArg₂ (· ++ ·) (flat c c' pre) (congrArg ([c, c'] ++ ·) (flat c c' post)))
  have e₀ : flatMap' E (a :: b :: post) = x :: y :: flatMap' E post := by
    show E a ++ (E b ++ flatMap' E post) = _
    rw [ha, hb]
    rfl
  have e₁ : x' :: y' :: flatMap' E post = flatMap' E (a' :: b' :: post) := by
    show _ = E a' ++ (E b' ++ flatMap' E post)
    rw [ha', hb']
    rfl
  have sq := flatIso_listWhiskerLeft o E _ _
    (flatIso_blockPair o E ha hb ha' hb' g post e₀ e₁) pre
  have expand : ∀ (mid : listObj o (x :: y :: flatMap' E post) ⟶
      listObj o (x' :: y' :: flatMap' E post)),
      listWhiskerLeft o (flatMap' E pre)
          ((castIso o e₀).hom ≫ mid ≫ (castIso o e₁).hom) =
        (castIso o (congrArg (flatMap' E pre ++ ·) e₀)).hom ≫
          listWhiskerLeft o (flatMap' E pre) mid ≫
            (castIso o (congrArg (flatMap' E pre ++ ·) e₁)).hom := fun mid => by
    rw [listWhiskerLeft_comp, listWhiskerLeft_comp, listWhiskerLeft_castIso,
      listWhiskerLeft_castIso]
  erw [expand] at sq
  have key : ∀ {l l' : List L₁} (e : l = l'),
      (flatIso o E l).hom ≫ (castIso o (congrArg (flatMap' E) e)).hom =
        (castIso (fun z => listObj o (E z)) e).hom ≫ (flatIso o E l').hom := by
    rintro l _ rfl
    simp
  rw [factorMap, pairAct_map _ _ pre post (pair a b) (pair a' b').symm, Category.assoc,
    Category.assoc, ← key (pair a' b').symm, ← reassoc_of% sq, ← reassoc_of% key (pair a b)]
  simp only [Iso.inv_hom_id_assoc, castIso_hom_trans, castIso_hom_trans_assoc]

end Autonomous

namespace RibbonGraphB.Diagram

open TangleB.RibbonCat
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.BookPicture

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The morphism `f` of blocks is, on their strands, the value between the rows `P` and `Q`. -/
def HasBlockValue (hθ : TensorCat.IsRibbon θ) {A B : Boundary C} (D : Diagram A B)
    (W : Finset (ℝ × ℝ)) (L : Set ℝ) {L₁ : Type*} (E : L₁ → List (C × Bool)) (P Q : D.Row)
    {l m : List L₁}
    (f : listObj (fun x => listObj signedObj (E x)) l ⟶
      listObj (fun x => listObj signedObj (E x)) m) : Prop :=
  ∃ (hP : P.word = flatMap' E l) (hQ : Q.word = flatMap' E m),
    HasSlabValue hθ D W L P Q
      ((castIso signedObj hP).hom ≫ factorMap signedObj E f ≫ (castIso signedObj hQ).inv)

variable {hθ : TensorCat.IsRibbon θ} {A B : Boundary C} {D : Diagram A B} {W : Finset (ℝ × ℝ)}
  {L : Set ℝ} {L₁ : Type*} {E : L₁ → List (C × Bool)} {P Q R : D.Row} {l m n : List L₁}

/-- A block value read between named words. -/
theorem HasBlockValue.hasSlabValue
    {f : listObj (fun x => listObj signedObj (E x)) l ⟶
      listObj (fun x => listObj signedObj (E x)) m}
    (h : HasBlockValue hθ D W L E P Q f) {u v : List (C × Bool)} (hu : P.word = u)
    (hv : Q.word = v) (eu : u = flatMap' E l) (ev : flatMap' E m = v) :
    HasSlabValue hθ D W L P Q ((castIso signedObj hu).hom ≫
      ((castIso signedObj eu).hom ≫ factorMap signedObj E f ≫ (castIso signedObj ev).hom) ≫
        (castIso signedObj hv).inv) := by
  obtain ⟨hP, hQ, h⟩ := h
  subst eu ev
  simpa using h

/-- **Block values compose.** -/
theorem HasBlockValue.trans
    {f : listObj (fun x => listObj signedObj (E x)) l ⟶
      listObj (fun x => listObj signedObj (E x)) m}
    {g : listObj (fun x => listObj signedObj (E x)) m ⟶
      listObj (fun x => listObj signedObj (E x)) n}
    (hf : HasBlockValue hθ D W L E P Q f) (hg : HasBlockValue hθ D W L E Q R g)
    (hQ : Q.height ∈ L) (hP : P.height ∈ insert 0 L) (hR : R.height ∈ insert 1 L)
    (hL : L ⊆ Set.Ioo 0 1) (hPQ : P.height < Q.height) (hQR : Q.height < R.height) :
    HasBlockValue hθ D W L E P R (f ≫ g) := by
  obtain ⟨hp, hq, hf⟩ := hf
  obtain ⟨hq', hr, hg⟩ := hg
  refine ⟨hp, hr, ?_⟩
  rw [factorMap_comp]
  exact hf.trans_of_words hg hQ hP hR hL hPQ hQR

/-- **Crossings of blocks**: a slab with the braid of the expanded word. -/
theorem HasBlockValue.of_braid {w : List (ℕ × Bool)} (hP : P.word = flatMap' E l)
    (h : braidList w l = m) (hy : braidList (expandWord E w l) P.word = Q.word)
    (hv : HasSlabValue hθ D W L P Q (braidTo signedObj (expandWord E w l) hy)) :
    HasBlockValue hθ D W L E P Q (braidTo (fun x => listObj signedObj (E x)) w h) := by
  have e : braidList (expandWord E w l) (flatMap' E l) = flatMap' E m :=
    (braidList_expandWord E w l).trans (congrArg _ h)
  have hQ : Q.word = flatMap' E m := by rw [← hy, hP, e]
  refine ⟨hP, hQ, ?_⟩
  rw [factorMap_braidTo signedObj E h e]
  have key : ∀ {u u' v v' : List (C × Bool)} (hu : u = u') (hv : v = v')
      {W' : List (ℕ × Bool)} (h₁ : braidList W' u = v) (h₂ : braidList W' u' = v'),
      (castIso signedObj hu).hom ≫ braidTo signedObj W' h₂ ≫ (castIso signedObj hv).inv =
        braidTo signedObj W' h₁ := by
    rintro u _ v _ rfl rfl W' h₁ h₂
    simp
  rw [key hP hQ hy e]
  exact hv

/-- **A coupon on two single strands.** -/
theorem HasBlockValue.of_coupon {a b a' b' : L₁} {x y x' y' : C × Bool} (ha : E a = [x])
    (hb : E b = [y]) (ha' : E a' = [x']) (hb' : E b' = [y']) (pre post : List L₁)
    {g : signedObj x ⊗ signedObj y ⟶ signedObj x' ⊗ signedObj y'}
    {hp : P.word = flatMap' E pre ++ ([x, y] ++ flatMap' E post)}
    {hq : Q.word = flatMap' E pre ++ ([x', y'] ++ flatMap' E post)}
    (hv : HasSlabValue hθ D W L P Q ((castIso signedObj hp).hom ≫
      couponSlab (flatMap' E pre) [x, y] [x', y'] (flatMap' E post) g ≫
        (castIso signedObj hq).inv)) :
    HasBlockValue hθ D W L E P Q (pairAct (fun z => listObj signedObj (E z))
      (blockPair signedObj ha hb ha' hb' g) (pre.map some ++ none :: post.map some)) := by
  have flat : ∀ {c c' : L₁} {z z' : C × Bool}, E c = [z] → E c' = [z'] →
      flatMap' E (flatMap' (pairE c c') (pre.map some ++ none :: post.map some)) =
        flatMap' E pre ++ z :: z' :: flatMap' E post := fun {c c' z z'} hc hc' => by
    simp [flatMap', pairE, List.flatMap_map, hc, hc']
  refine ⟨hp.trans (flat ha hb).symm, hq.trans (flat ha' hb').symm, ?_⟩
  rw [factorMap_pairAct signedObj E ha hb ha' hb' g pre post (flat ha hb) (flat ha' hb').symm]
  rw [couponSlab_pair] at hv
  simpa using hv

section Letters

variable {e : Strand → List (C × Bool)} {P : ℕ → D.Row}

/-- The objects of the strands of a window. -/
abbrev blockObj (e : Strand → List (C × Bool)) (x : Strand) : C :=
  listObj signedObj (e x)

/-- A step of a letter below the rest of it. -/
private theorem letter_chain {k : ℕ} (hlt : ∀ j < 17, (P j).height < (P (j + 1)).height)
    (hmid : ∀ j, 0 < j → j < 17 → (P j).height ∈ L) (htop : (P 17).height ∈ insert 1 L)
    (hk : k < 16) {l m n : List Strand} {f : listObj (blockObj e) l ⟶ listObj (blockObj e) m}
    {g : listObj (blockObj e) m ⟶ listObj (blockObj e) n}
    (hf : HasBlockValue hθ D W L e (P k) (P (k + 1)) f)
    (hg : HasBlockValue hθ D W L e (P (k + 1)) (P 17) g) (hL : L ⊆ Set.Ioo 0 1)
    (hbot : (P 0).height ∈ insert 0 L) :
    HasBlockValue hθ D W L e (P k) (P 17) (f ≫ g) := by
  have hup : ∀ j, k + 1 < j → j ≤ 17 → (P (k + 1)).height < (P j).height := fun j hj => by
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => hlt _ (by omega)
    | succ j _ ih => exact fun h => (ih (by omega)).trans (hlt j (by omega))
  refine hf.trans hg (hmid _ k.succ_pos (by omega)) ?_ htop hL (hlt k (by omega))
    (hup 17 (by omega) le_rfl)
  rcases Nat.eq_zero_or_pos k with rfl | h
  exacts [hbot, Or.inr (hmid k h (by omega))]

variable (hL : L ⊆ Set.Ioo 0 1) (hbot : (P 0).height ∈ insert 0 L)
  (htop : (P 17).height ∈ insert 1 L) (hmid : ∀ j, 0 < j → j < 17 → (P j).height ∈ L)
  (hlt : ∀ j < 17, (P j).height < (P (j + 1)).height)
include hL hbot htop hmid hlt

/-- **The slabs of a letter give its picture**: from below the nine coupons, the last flip first,
and between them the crossings. -/
theorem hasBlockValue_letterPicture
    {f₀ : blockObj e (.new 0 false) ⊗ blockObj e (.new 0 true) ⟶
      blockObj e (.old 4) ⊗ blockObj e (.old 6)}
    {f₁ : blockObj e (.new 1 true) ⊗ blockObj e (.new 1 false) ⟶
      blockObj e (.old 3) ⊗ blockObj e (.old 5)}
    {f₂ : blockObj e (.new 2 true) ⊗ blockObj e (.new 2 false) ⟶
      blockObj e (.old 1) ⊗ blockObj e (.new 1 true)}
    {f₃ : blockObj e (.new 3 false) ⊗ blockObj e (.new 3 true) ⟶
      blockObj e (.new 0 true) ⊗ blockObj e (.old 8)}
    {f₄ : blockObj e (.new 4 true) ⊗ blockObj e (.new 4 false) ⟶
      blockObj e (.new 0 false) ⊗ blockObj e (.new 1 false)}
    {f₅ : blockObj e (.new 5 false) ⊗ blockObj e (.new 5 true) ⟶
      blockObj e (.new 3 true) ⊗ blockObj e (.old 9)}
    {f₆ : blockObj e (.new 6 true) ⊗ blockObj e (.new 6 false) ⟶
      blockObj e (.new 4 false) ⊗ blockObj e (.new 5 false)}
    {f₇ : blockObj e (.new 7 true) ⊗ blockObj e (.new 7 false) ⟶
      blockObj e (.old 0) ⊗ blockObj e (.new 2 true)}
    {f₈ : blockObj e (.new 8 false) ⊗ blockObj e (.new 8 true) ⟶
      blockObj e (.new 7 false) ⊗ blockObj e (.new 4 true)}
    (c₈ : HasBlockValue hθ D W L e (P 0) (P 1) (pairAct (blockObj e) f₈ (pairAt 2 (letterRow 8))))
    (b₇ : HasBlockValue hθ D W L e (P 1) (P 2) (braidTo (blockObj e)
      [(3, false), (4, false), (5, false), (6, true), (7, true)] (m := letterRow 7)
      (l := replaced (.new 7 false) (.new 4 true) 2 (letterRow 8)) rfl))
    (c₇ : HasBlockValue hθ D W L e (P 2) (P 3) (pairAct (blockObj e) f₇ (pairAt 1 (letterRow 7))))
    (b₆ : HasBlockValue hθ D W L e (P 3) (P 4) (braidTo (blockObj e)
      [(2, false), (3, false), (4, false), (5, true)] (m := letterRow 6)
      (l := replaced (.old 0) (.new 2 true) 1 (letterRow 7)) rfl))
    (c₆ : HasBlockValue hθ D W L e (P 4) (P 5) (pairAct (blockObj e) f₆ (pairAt 14 (letterRow 6))))
    (b₅ : HasBlockValue hθ D W L e (P 5) (P 6) (braidTo (blockObj e)
      [(13, false), (12, false), (11, false), (10, true), (9, true)] (m := letterRow 5)
      (l := replaced (.new 4 false) (.new 5 false) 14 (letterRow 6)) rfl))
    (c₅ : HasBlockValue hθ D W L e (P 6) (P 7) (pairAct (blockObj e) f₅ (pairAt 15 (letterRow 5))))
    (b₄ : HasBlockValue hθ D W L e (P 7) (P 8) (braidTo (blockObj e)
      [(14, false), (13, false), (12, false), (11, true)] (m := letterRow 4)
      (l := replaced (.new 3 true) (.old 9) 15 (letterRow 5)) rfl))
    (c₄ : HasBlockValue hθ D W L e (P 8) (P 9) (pairAct (blockObj e) f₄ (pairAt 8 (letterRow 4))))
    (b₃ : HasBlockValue hθ D W L e (P 9) (P 10) (braidTo (blockObj e)
      [(7, false), (8, false), (9, false), (7, false), (8, false), (7, false), (10, false),
        (9, false), (8, false), (7, false), (6, false), (5, false), (4, true)]
      (m := letterRow 3) (l := replaced (.new 0 false) (.new 1 false) 8 (letterRow 4)) rfl))
    (c₃ : HasBlockValue hθ D W L e (P 10) (P 11)
      (pairAct (blockObj e) f₃ (pairAt 3 (letterRow 3))))
    (b₂ : HasBlockValue hθ D W L e (P 11) (P 12) (braidTo (blockObj e)
      [(7, false), (8, false), (9, false), (10, false), (11, false), (12, true)]
      (m := letterRow 2) (l := replaced (.new 0 true) (.old 8) 3 (letterRow 3)) rfl))
    (c₂ : HasBlockValue hθ D W L e (P 12) (P 13)
      (pairAct (blockObj e) f₂ (pairAt 13 (letterRow 2))))
    (b₁ : HasBlockValue hθ D W L e (P 13) (P 14) (braidTo (blockObj e)
      [(8, false), (9, false), (10, false), (11, true), (12, true), (13, true)]
      (m := letterRow 1) (l := replaced (.old 1) (.new 1 true) 13 (letterRow 2)) rfl))
    (c₁ : HasBlockValue hθ D W L e (P 14) (P 15)
      (pairAct (blockObj e) f₁ (pairAt 13 (letterRow 1))))
    (b₀ : HasBlockValue hθ D W L e (P 15) (P 16) (braidTo (blockObj e)
      [(7, false), (6, false), (5, true), (4, true), (3, true)] (m := letterRow 0)
      (l := replaced (.old 3) (.old 5) 13 (letterRow 1)) rfl))
    (c₀ : HasBlockValue hθ D W L e (P 16) (P 17)
      (pairAct (blockObj e) f₀ (pairAt 3 (letterRow 0)))) :
    HasBlockValue hθ D W L e (P 0) (P 17) (letterPicture (blockObj e) f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈)
      := by
  have t : ∀ {k : ℕ} {l m n : List Strand} {f : listObj (blockObj e) l ⟶ listObj (blockObj e) m}
      {g : listObj (blockObj e) m ⟶
        listObj (blockObj e) n}, k < 16 → HasBlockValue hθ D W L e (P k) (P (k + 1)) f →
        HasBlockValue hθ D W L e (P (k + 1)) (P 17) g →
          HasBlockValue hθ D W L e (P k) (P 17) (f ≫ g) :=
    fun hk hf hg => letter_chain hlt hmid htop hk hf hg hL hbot
  exact t (by omega) c₈ <| t (by omega) b₇ <| t (by omega) c₇ <| t (by omega) b₆ <|
    t (by omega) c₆ <| t (by omega) b₅ <| t (by omega) c₅ <| t (by omega) b₄ <|
    t (by omega) c₄ <| t (by omega) b₃ <| t (by omega) c₃ <| t (by omega) b₂ <|
    t (by omega) c₂ <| t (by omega) b₁ <| t (by omega) c₁ <| t (by omega) b₀ c₀

/-- **The slabs of a letter run backwards give its picture.** -/
theorem hasBlockValue_letterPictureBack
    {g₀ : blockObj e (.old 4) ⊗ blockObj e (.old 6) ⟶
      blockObj e (.new 0 false) ⊗ blockObj e (.new 0 true)}
    {g₁ : blockObj e (.old 3) ⊗ blockObj e (.old 5) ⟶
      blockObj e (.new 1 true) ⊗ blockObj e (.new 1 false)}
    {g₂ : blockObj e (.old 1) ⊗ blockObj e (.new 1 true) ⟶
      blockObj e (.new 2 true) ⊗ blockObj e (.new 2 false)}
    {g₃ : blockObj e (.new 0 true) ⊗ blockObj e (.old 8) ⟶
      blockObj e (.new 3 false) ⊗ blockObj e (.new 3 true)}
    {g₄ : blockObj e (.new 0 false) ⊗ blockObj e (.new 1 false) ⟶
      blockObj e (.new 4 true) ⊗ blockObj e (.new 4 false)}
    {g₅ : blockObj e (.new 3 true) ⊗ blockObj e (.old 9) ⟶
      blockObj e (.new 5 false) ⊗ blockObj e (.new 5 true)}
    {g₆ : blockObj e (.new 4 false) ⊗ blockObj e (.new 5 false) ⟶
      blockObj e (.new 6 true) ⊗ blockObj e (.new 6 false)}
    {g₇ : blockObj e (.old 0) ⊗ blockObj e (.new 2 true) ⟶
      blockObj e (.new 7 true) ⊗ blockObj e (.new 7 false)}
    {g₈ : blockObj e (.new 7 false) ⊗ blockObj e (.new 4 true) ⟶
      blockObj e (.new 8 false) ⊗ blockObj e (.new 8 true)}
    (c₀ : HasBlockValue hθ D W L e (P 0) (P 1) (pairAct (blockObj e) g₀ (pairAt 3 (letterRow 0))))
    (b₁ : HasBlockValue hθ D W L e (P 1) (P 2) (braidTo (blockObj e)
      [(3, false), (4, false), (5, false), (6, true), (7, true)]
      (m := replaced (.old 3) (.old 5) 13 (letterRow 1)) (l := letterRow 0) rfl))
    (c₁ : HasBlockValue hθ D W L e (P 2) (P 3) (pairAct (blockObj e) g₁ (pairAt 13 (letterRow 1))))
    (b₂ : HasBlockValue hθ D W L e (P 3) (P 4) (braidTo (blockObj e)
      [(13, false), (12, false), (11, false), (10, true), (9, true), (8, true)]
      (m := replaced (.old 1) (.new 1 true) 13 (letterRow 2)) (l := letterRow 1) rfl))
    (c₂ : HasBlockValue hθ D W L e (P 4) (P 5) (pairAct (blockObj e) g₂ (pairAt 13 (letterRow 2))))
    (b₃ : HasBlockValue hθ D W L e (P 5) (P 6) (braidTo (blockObj e)
      [(12, false), (11, true), (10, true), (9, true), (8, true), (7, true)]
      (m := replaced (.new 0 true) (.old 8) 3 (letterRow 3)) (l := letterRow 2) rfl))
    (c₃ : HasBlockValue hθ D W L e (P 6) (P 7) (pairAct (blockObj e) g₃ (pairAt 3 (letterRow 3))))
    (b₄ : HasBlockValue hθ D W L e (P 7) (P 8) (braidTo (blockObj e)
      [(4, false), (5, true), (6, true), (7, true), (8, true), (9, true), (10, true), (7, true),
        (8, true), (7, true), (9, true), (8, true), (7, true)]
      (m := replaced (.new 0 false) (.new 1 false) 8 (letterRow 4)) (l := letterRow 3) rfl))
    (c₄ : HasBlockValue hθ D W L e (P 8) (P 9) (pairAct (blockObj e) g₄ (pairAt 8 (letterRow 4))))
    (b₅ : HasBlockValue hθ D W L e (P 9) (P 10) (braidTo (blockObj e)
      [(11, false), (12, true), (13, true), (14, true)]
      (m := replaced (.new 3 true) (.old 9) 15 (letterRow 5)) (l := letterRow 4) rfl))
    (c₅ : HasBlockValue hθ D W L e (P 10) (P 11)
      (pairAct (blockObj e) g₅ (pairAt 15 (letterRow 5))))
    (b₆ : HasBlockValue hθ D W L e (P 11) (P 12) (braidTo (blockObj e)
      [(9, false), (10, false), (11, true), (12, true), (13, true)]
      (m := replaced (.new 4 false) (.new 5 false) 14 (letterRow 6)) (l := letterRow 5) rfl))
    (c₆ : HasBlockValue hθ D W L e (P 12) (P 13)
      (pairAct (blockObj e) g₆ (pairAt 14 (letterRow 6))))
    (b₇ : HasBlockValue hθ D W L e (P 13) (P 14) (braidTo (blockObj e)
      [(5, false), (4, true), (3, true), (2, true)]
      (m := replaced (.old 0) (.new 2 true) 1 (letterRow 7)) (l := letterRow 6) rfl))
    (c₇ : HasBlockValue hθ D W L e (P 14) (P 15)
      (pairAct (blockObj e) g₇ (pairAt 1 (letterRow 7))))
    (b₈ : HasBlockValue hθ D W L e (P 15) (P 16) (braidTo (blockObj e)
      [(7, false), (6, false), (5, true), (4, true), (3, true)]
      (m := replaced (.new 7 false) (.new 4 true) 2 (letterRow 8)) (l := letterRow 7) rfl))
    (c₈ : HasBlockValue hθ D W L e (P 16) (P 17)
      (pairAct (blockObj e) g₈ (pairAt 2 (letterRow 8)))) :
    HasBlockValue hθ D W L e (P 0) (P 17)
      (letterPictureBack (blockObj e) g₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈) := by
  have t : ∀ {k : ℕ} {l m n : List Strand} {f : listObj (blockObj e) l ⟶ listObj (blockObj e) m}
      {g : listObj (blockObj e) m ⟶
        listObj (blockObj e) n}, k < 16 → HasBlockValue hθ D W L e (P k) (P (k + 1)) f →
        HasBlockValue hθ D W L e (P (k + 1)) (P 17) g →
          HasBlockValue hθ D W L e (P k) (P 17) (f ≫ g) :=
    fun hk hf hg => letter_chain hlt hmid htop hk hf hg hL hbot
  exact t (by omega) c₀ <| t (by omega) b₁ <| t (by omega) c₁ <| t (by omega) b₂ <|
    t (by omega) c₂ <| t (by omega) b₃ <| t (by omega) c₃ <| t (by omega) b₄ <|
    t (by omega) c₄ <| t (by omega) b₅ <| t (by omega) c₅ <| t (by omega) b₆ <|
    t (by omega) c₆ <| t (by omega) b₇ <| t (by omega) c₇ <| t (by omega) b₈ c₈

end Letters

end RibbonGraphB.Diagram

end
