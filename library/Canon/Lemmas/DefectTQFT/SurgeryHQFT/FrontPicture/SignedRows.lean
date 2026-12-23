/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPictureRow
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.LetterSlabs

/-!
# The strands of a row of factors

A row of factors stands in a front picture as a row of letters with the same objects: a factor is
the colour of a strand running up or the dual of the colour of one running down.  Values between
such rows compose as the morphisms of their factors do.  In a window each rest stands for the
letters of its factors and every other entry for one letter; the coupons of a letter on these
single letters are the coupons of its factors, so a block value of the picture of a letter is the
picture between the two rows of factors.

## Main definitions

* `DefectTQFT.BookPicture.signedIso`: a word with the objects of a row of factors.
* `DefectTQFT.BookPicture.windowPair`: a coupon of factors on the entries of a window.
* `RibbonGraphB.Diagram.HasSignedValue`: slab values between rows of factors.

## Main results

* `DefectTQFT.BookPicture.windowPair_eq_blockPair`: the coupon on two single letters.
* `RibbonGraphB.Diagram.hasSignedValue_letterPicture`,
  `RibbonGraphB.Diagram.hasSignedValue_letterPictureBack`: the two letters in a row.
-/

open CategoryTheory MonoidalCategory Autonomous
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace Autonomous

variable {L : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D] {o o' o'' : L → D}

/-- Morphisms of the factors, side by side, compose factor by factor. -/
theorem mapList_comp (φ : ∀ x, o x ⟶ o' x) (ψ : ∀ x, o' x ⟶ o'' x) : ∀ l : List L,
    mapList o φ l ≫ mapList o' ψ l = mapList o (fun x => φ x ≫ ψ x) l
  | [] => Category.comp_id _
  | x :: l => by
    show (φ x ⊗ₘ mapList o φ l) ≫ (ψ x ⊗ₘ mapList o' ψ l) = _
    rw [tensorHom_comp_tensorHom, mapList_comp φ ψ l]
    rfl

/-- Morphisms of a pair that agree along morphisms of the factors agree on every row with it. -/
theorem pairAct_naturality (φ : ∀ x, o x ⟶ o' x) {a b a' b' : L} {f : o a ⊗ o b ⟶ o a' ⊗ o b'}
    {f' : o' a ⊗ o' b ⟶ o' a' ⊗ o' b'} (h : (φ a ⊗ₘ φ b) ≫ f' = f ≫ (φ a' ⊗ₘ φ b')) :
    ∀ l : List (Option L), mapList o φ (flatMap' (pairE a b) l) ≫ pairAct o' f' l =
      pairAct o f l ≫ mapList o φ (flatMap' (pairE a' b') l)
  | [] => (Category.comp_id _).trans (Category.id_comp _).symm
  | some x :: l => by
    have aux : ∀ {R R' S S' : D} (m : R ⟶ S) (P' : S ⟶ S') (P : R ⟶ R') (m' : R' ⟶ S'),
        m ≫ P' = P ≫ m' → (φ x ⊗ₘ m) ≫ o' x ◁ P' = o x ◁ P ≫ (φ x ⊗ₘ m') := by
      intro R R' S S' m P' P m' hm
      simp only [← id_tensorHom, tensorHom_comp_tensorHom, hm, Category.comp_id, Category.id_comp]
    exact aux _ _ _ _ (pairAct_naturality φ h l)
  | none :: l => by
    have aux : ∀ {R R' S S' : D} (m : R ⟶ S) (P' : S ⟶ S') (P : R ⟶ R') (m' : R' ⟶ S'),
        m ≫ P' = P ≫ m' →
        (φ a ⊗ₘ (φ b ⊗ₘ m)) ≫ o' a ◁ o' b ◁ P' ≫ (α_ (o' a) (o' b) S').inv ≫ f' ▷ S' ≫
            (α_ (o' a') (o' b') S').hom =
          (o a ◁ o b ◁ P ≫ (α_ (o a) (o b) R').inv ≫ f ▷ R' ≫ (α_ (o a') (o b') R').hom) ≫
            (φ a' ⊗ₘ (φ b' ⊗ₘ m')) := by
      intro R R' S S' m P' P m' hm
      have h₁ : (φ a ⊗ₘ (φ b ⊗ₘ m)) ≫ o' a ◁ o' b ◁ P' =
          o a ◁ o b ◁ P ≫ (φ a ⊗ₘ (φ b ⊗ₘ m')) := by
        simp only [← id_tensorHom, tensorHom_comp_tensorHom, hm, Category.comp_id,
          Category.id_comp]
      have h₂ : ((φ a ⊗ₘ φ b) ⊗ₘ m') ≫ f' ▷ S' = f ▷ R' ≫ ((φ a' ⊗ₘ φ b') ⊗ₘ m') := by
        simp only [← tensorHom_id, tensorHom_comp_tensorHom, h, Category.comp_id,
          Category.id_comp]
      rw [reassoc_of% h₁, ← Category.assoc (φ a ⊗ₘ (φ b ⊗ₘ m')), associator_inv_naturality,
        Category.assoc, reassoc_of% h₂, associator_naturality]
      simp only [Category.assoc]
    exact aux _ _ _ _ (pairAct_naturality φ h l)

/-- A word of crossings passes morphisms of the factors. -/
theorem braidTo_naturality [BraidedCategory D] (φ : ∀ x, o x ⟶ o' x) {w : List (ℕ × Bool)}
    {l m : List L} (h : braidList w l = m) :
    mapList o φ l ≫ braidTo o' w h = braidTo o w h ≫ mapList o φ m := by
  subst h
  simpa [braidTo] using braidMap_naturality o φ w l

end Autonomous

namespace DefectTQFT.BookPicture

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {M : Type w}
  (o : M → C)

/-- A word with the objects of a row of factors has their product. -/
def signedIso {u : List (C × Bool)} {l : List M} (h : u.map signedObj = l.map o) :
    listObj signedObj u ≅ listObj o l :=
  eqToIso (listObj_eq_of_map_eq h)

/-- A word and a row in two parts. -/
theorem signedIso_append : ∀ {u : List (C × Bool)} {A : List M} (hu : u.map signedObj = A.map o)
    {v : List (C × Bool)} {B : List M} (hv : v.map signedObj = B.map o)
    (h : (u ++ v).map signedObj = (A ++ B).map o),
    (appIso signedObj u v).inv ≫ (signedIso o h).hom =
      ((signedIso o hu).hom ⊗ₘ (signedIso o hv).hom) ≫ (appIso o A B).inv
  | [], [], hu, v, B, hv, h => by
    show (λ_ _).hom ≫ (signedIso o hv).hom = (𝟙 _ ⊗ₘ (signedIso o hv).hom) ≫ (λ_ _).hom
    simp [id_tensorHom]
  | q :: u, x :: A, hu, v, B, hv, h => by
    obtain ⟨ha, hu'⟩ : signedObj q = o x ∧ u.map signedObj = A.map o := by simpa using hu
    have h' : (u ++ v).map signedObj = (A ++ B).map o := by simp [hu', hv]
    have key : ∀ {a b X Y : C} (ha : a = b) (hX : X = Y) (e : a ⊗ X = b ⊗ Y),
        eqToHom e = eqToHom ha ⊗ₘ eqToHom hX := by
      rintro a _ X _ rfl rfl e
      simp
    have k₁ : (signedIso o h).hom = eqToHom ha ⊗ₘ (signedIso o h').hom :=
      key ha (listObj_eq_of_map_eq h') (listObj_eq_of_map_eq h)
    have k₂ : (signedIso o hu).hom = eqToHom ha ⊗ₘ (signedIso o hu').hom :=
      key ha (listObj_eq_of_map_eq hu') (listObj_eq_of_map_eq hu)
    refine (congrArg (_ ≫ ·) k₁).trans
      (Eq.trans ?_ (congrArg (fun f => (f ⊗ₘ (signedIso o hv).hom) ≫ _) k₂).symm)
    show ((α_ _ _ _).hom ≫ signedObj q ◁ (appIso signedObj u v).inv) ≫
        (eqToHom ha ⊗ₘ (signedIso o h').hom) =
      ((eqToHom ha ⊗ₘ (signedIso o hu').hom) ⊗ₘ (signedIso o hv).hom) ≫
        (α_ _ _ _).hom ≫ o x ◁ (appIso o A B).inv
    rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      signedIso_append hu' hv h', associator_naturality_assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id]
  | [], _ :: _, hu, _, _, _, _ => by simp at hu
  | _ :: _, [], hu, _, _, _, _ => by simp at hu

variable {L₁ : Type*} {E : L₁ → List (C × Bool)} {F : L₁ → List M}
  (hE : ∀ x, (E x).map signedObj = (F x).map o)

include hE in
/-- The words of blocks have the objects of the rows of their factors. -/
theorem map_flatMap' (row : List L₁) :
    (flatMap' E row).map signedObj = (flatMap' F row).map o := by
  simp [flatMap', List.map_flatMap, hE]

/-- The product of blocks of letters is the product of the blocks of their factors. -/
theorem signedIso_flatIso : ∀ row : List L₁,
    (flatIso signedObj E row).hom ≫ (signedIso o (map_flatMap' o hE row)).hom =
      mapList (fun x => listObj signedObj (E x)) (fun x => (signedIso o (hE x)).hom) row ≫
        (flatIso o F row).hom
  | [] => by
    show 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rfl
  | x :: row => by
    have ih := signedIso_flatIso row
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (signedIso_append o (hE x) (map_flatMap' o hE row)
        (map_flatMap' o hE (x :: row))))).trans ?_
    show listObj signedObj (E x) ◁ (flatIso signedObj E row).hom ≫
        ((signedIso o (hE x)).hom ⊗ₘ (signedIso o (map_flatMap' o hE row)).hom) ≫
          (appIso o (F x) _).inv =
      ((signedIso o (hE x)).hom ⊗ₘ mapList _ (fun z => (signedIso o (hE z)).hom) row) ≫
        listObj o (F x) ◁ (flatIso o F row).hom ≫ (appIso o (F x) _).inv
    simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, ih, Category.id_comp,
      Category.comp_id]

variable (d : M → ℕ) (pre post : List M) (lab : Strand → M) {E : Strand → List (C × Bool)}
  (hE : ∀ s, (E s).map signedObj = (rowLabels d pre post lab s).map o)

/-- An entry of a window is the product of its letters. -/
def windowIso (s : Strand) : listObj signedObj (E s) ≅ rowObj o d pre post lab s :=
  signedIso o (hE s) ≪≫ (strandIso o d pre post lab s).symm

/-- The letters of a row of a window. -/
theorem signedIso_spreadIso (row : List Strand) :
    (flatIso signedObj E row).hom ≫ (signedIso o (map_flatMap' o hE row)).hom =
      mapList _ (fun s => (windowIso o d pre post lab hE s).hom) row ≫
        (spreadIso o d pre post lab row).hom := by
  refine (signedIso_flatIso o hE row).trans ?_
  rw [spreadIso_hom_eq, ← Category.assoc, mapList_comp]
  simp [windowIso]

/-- The picture of a window on its letters. -/
theorem factorMap_window {l m : List Strand}
    {f : listObj (fun s => listObj signedObj (E s)) l ⟶
      listObj (fun s => listObj signedObj (E s)) m}
    {g : listObj (rowObj o d pre post lab) l ⟶ listObj (rowObj o d pre post lab) m}
    (h : mapList _ (fun s => (windowIso o d pre post lab hE s).hom) l ≫ g =
      f ≫ mapList _ (fun s => (windowIso o d pre post lab hE s).hom) m) :
    factorMap signedObj E f = (signedIso o (map_flatMap' o hE l)).hom ≫
      ((spreadIso o d pre post lab l).inv ≫ g ≫ (spreadIso o d pre post lab m).hom) ≫
        (signedIso o (map_flatMap' o hE m)).inv := by
  rw [factorMap, Iso.inv_comp_eq,
    reassoc_of% signedIso_spreadIso o d pre post lab hE l]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h, ← reassoc_of% signedIso_spreadIso o d pre post lab hE m, Iso.hom_inv_id,
    Category.comp_id]

/-- A coupon of factors on the entries of a window. -/
def windowPair {a b a' b' : Strand}
    (g : rowObj o d pre post lab a ⊗ rowObj o d pre post lab b ⟶
      rowObj o d pre post lab a' ⊗ rowObj o d pre post lab b') :
    listObj signedObj (E a) ⊗ listObj signedObj (E b) ⟶
      listObj signedObj (E a') ⊗ listObj signedObj (E b') :=
  ((windowIso o d pre post lab hE a).hom ⊗ₘ (windowIso o d pre post lab hE b).hom) ≫ g ≫
    ((windowIso o d pre post lab hE a').inv ⊗ₘ (windowIso o d pre post lab hE b').inv)

theorem windowIso_windowPair {a b a' b' : Strand}
    (g : rowObj o d pre post lab a ⊗ rowObj o d pre post lab b ⟶
      rowObj o d pre post lab a' ⊗ rowObj o d pre post lab b') :
    ((windowIso o d pre post lab hE a).hom ⊗ₘ (windowIso o d pre post lab hE b).hom) ≫ g =
      windowPair o d pre post lab hE g ≫
        ((windowIso o d pre post lab hE a').hom ⊗ₘ (windowIso o d pre post lab hE b').hom) := by
  simp [windowPair]

/-- An entry other than a rest is its single letter. -/
theorem windowIso_single {a : Strand} {x : C × Bool} (hr : ∀ blk r, a ≠ .rest blk r)
    (ha : E a = [x]) (pa : signedObj x = rowObj o d pre post lab a) :
    (windowIso o d pre post lab hE a).hom = (singleBlock signedObj ha).hom ≫ eqToHom pa := by
  have key : ∀ {X : C} {u : List (C × Bool)} (hu : u = [x]) (e : listObj signedObj u = X ⊗ 𝟙_ C)
      (p : signedObj x = X),
      eqToHom e ≫ (ρ_ X).hom = (singleBlock signedObj hu).hom ≫ eqToHom p := by
    rintro X _ rfl e p
    subst p
    simp [singleBlock]
  rcases a with ⟨blk, r⟩ | _ | _ | ⟨_, _⟩
  · exact absurd rfl (hr blk r)
  all_goals exact key ha (listObj_eq_of_map_eq (hE _)) pa

/-- **A coupon of factors on two single letters.** -/
theorem windowPair_eq_blockPair {a b a' b' : Strand} {x y x' y' : C × Bool}
    (hr : ∀ s ∈ [a, b, a', b'], ∀ blk r, s ≠ .rest blk r) (ha : E a = [x]) (hb : E b = [y])
    (ha' : E a' = [x']) (hb' : E b' = [y'])
    (pa : signedObj x = rowObj o d pre post lab a) (pb : signedObj y = rowObj o d pre post lab b)
    (pa' : signedObj x' = rowObj o d pre post lab a')
    (pb' : signedObj y' = rowObj o d pre post lab b')
    (g : rowObj o d pre post lab a ⊗ rowObj o d pre post lab b ⟶
      rowObj o d pre post lab a' ⊗ rowObj o d pre post lab b') :
    windowPair o d pre post lab hE g = blockPair signedObj ha hb ha' hb'
      ((eqToHom pa ⊗ₘ eqToHom pb) ≫ g ≫ (eqToHom pa'.symm ⊗ₘ eqToHom pb'.symm)) := by
  have hi : ∀ {s : Strand} {z : C × Bool} (hs : s ∈ [a, b, a', b']) (hz : E s = [z])
      (p : signedObj z = rowObj o d pre post lab s),
      windowIso o d pre post lab hE s = singleBlock signedObj hz ≪≫ eqToIso p := fun hs hz p =>
    Iso.ext (windowIso_single o d pre post lab hE (hr _ hs) hz p)
  rw [windowPair, hi (by simp) ha pa, hi (by simp) hb pb, hi (by simp) ha' pa',
    hi (by simp) hb' pb', blockPair]
  simp

end DefectTQFT.BookPicture

namespace RibbonGraphB.Diagram

open DefectTQFT.BookPicture

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {A B : Boundary C}

/-- The morphism `f` of factors is, read on the letters of the two rows, the value between
them. -/
def HasSignedValue (hθ : TensorCat.IsRibbon θ) (D : Diagram A B) (W : Finset (ℝ × ℝ)) (L : Set ℝ)
    {M : Type w} (o : M → C) (P Q : D.Row) {l m : List M} (f : listObj o l ⟶ listObj o m) :
    Prop :=
  ∃ (hP : P.word.map signedObj = l.map o) (hQ : Q.word.map signedObj = m.map o),
    HasSlabValue hθ D W L P Q ((signedIso o hP).hom ≫ f ≫ (signedIso o hQ).inv)

variable {hθ : TensorCat.IsRibbon θ} {D : Diagram A B} {W : Finset (ℝ × ℝ)} {L : Set ℝ}
  {M : Type w} {o : M → C} {P Q R : D.Row}

/-- **Values between rows of factors compose.** -/
theorem HasSignedValue.trans {l m n : List M} {f : listObj o l ⟶ listObj o m}
    {g : listObj o m ⟶ listObj o n} (hf : HasSignedValue hθ D W L o P Q f)
    (hg : HasSignedValue hθ D W L o Q R g) (hQ : Q.height ∈ L) (hP : P.height ∈ insert 0 L)
    (hR : R.height ∈ insert 1 L) (hL : L ⊆ Set.Ioo 0 1) (hPQ : P.height < Q.height)
    (hQR : Q.height < R.height) : HasSignedValue hθ D W L o P R (f ≫ g) := by
  obtain ⟨hp, hq, hf⟩ := hf
  obtain ⟨_, hr, hg⟩ := hg
  refine ⟨hp, hr, ?_⟩
  simpa using hf.trans hg hQ hP hR hL hPQ hQR

/-- Values between rows of factors along equal lists. -/
theorem HasSignedValue.cast {l l' m m' : List M} {f : listObj o l ⟶ listObj o m}
    (h : HasSignedValue hθ D W L o P Q f) (e : l' = l) (e' : m = m') :
    HasSignedValue hθ D W L o P Q ((castIso o e).hom ≫ f ≫ (castIso o e').hom) := by
  subst e e'
  simpa using h

section Letters

variable {d : M → ℕ} {pre post : List M} {lab : Strand → M} {E : Strand → List (C × Bool)}
  {hE : ∀ s, (E s).map signedObj = (rowLabels d pre post lab s).map o}

/-- A block value of a window is the morphism of its factors. -/
private theorem hasSignedValue_window {l m : List Strand}
    {f : listObj (blockObj E) l ⟶ listObj (blockObj E) m}
    {g : listObj (rowObj o d pre post lab) l ⟶ listObj (rowObj o d pre post lab) m}
    (hf : HasBlockValue hθ D W L E P Q f)
    (h : mapList _ (fun s => (windowIso o d pre post lab hE s).hom) l ≫ g =
      f ≫ mapList _ (fun s => (windowIso o d pre post lab hE s).hom) m) :
    HasSignedValue hθ D W L o P Q
      ((spreadIso o d pre post lab l).inv ≫ g ≫ (spreadIso o d pre post lab m).hom) := by
  obtain ⟨hP, hQ, hf'⟩ := hf
  refine ⟨(congrArg (List.map signedObj) hP).trans (map_flatMap' o hE l),
    (congrArg (List.map signedObj) hQ).trans (map_flatMap' o hE m), ?_⟩
  have key : ∀ {u u' v v' : List (C × Bool)} (eu : u = u') (ev : v = v') {r r' : List M}
      (hu' : u'.map signedObj = r.map o) (hv' : v'.map signedObj = r'.map o)
      (F : listObj o r ⟶ listObj o r'),
      (castIso signedObj eu).hom ≫ ((signedIso o hu').hom ≫ F ≫ (signedIso o hv').inv) ≫
          (castIso signedObj ev).inv =
        (signedIso o ((congrArg (List.map signedObj) eu).trans hu')).hom ≫ F ≫
          (signedIso o ((congrArg (List.map signedObj) ev).trans hv')).inv := by
    rintro u _ v _ rfl rfl r r' hu' hv' F
    simp
  rw [factorMap_window o d pre post lab hE h, key hP hQ] at hf'
  exact hf'

/-- **The picture of a letter in a row of factors.** -/
theorem hasSignedValue_letterPicture
    {g₀ : o (lab (.new 0 false)) ⊗ o (lab (.new 0 true)) ⟶ o (lab (.old 4)) ⊗ o (lab (.old 6))}
    {g₁ : o (lab (.new 1 true)) ⊗ o (lab (.new 1 false)) ⟶ o (lab (.old 3)) ⊗ o (lab (.old 5))}
    {g₂ : o (lab (.new 2 true)) ⊗ o (lab (.new 2 false)) ⟶
      o (lab (.old 1)) ⊗ o (lab (.new 1 true))}
    {g₃ : o (lab (.new 3 false)) ⊗ o (lab (.new 3 true)) ⟶
      o (lab (.new 0 true)) ⊗ o (lab (.old 8))}
    {g₄ : o (lab (.new 4 true)) ⊗ o (lab (.new 4 false)) ⟶
      o (lab (.new 0 false)) ⊗ o (lab (.new 1 false))}
    {g₅ : o (lab (.new 5 false)) ⊗ o (lab (.new 5 true)) ⟶
      o (lab (.new 3 true)) ⊗ o (lab (.old 9))}
    {g₆ : o (lab (.new 6 true)) ⊗ o (lab (.new 6 false)) ⟶
      o (lab (.new 4 false)) ⊗ o (lab (.new 5 false))}
    {g₇ : o (lab (.new 7 true)) ⊗ o (lab (.new 7 false)) ⟶
      o (lab (.old 0)) ⊗ o (lab (.new 2 true))}
    {g₈ : o (lab (.new 8 false)) ⊗ o (lab (.new 8 true)) ⟶
      o (lab (.new 7 false)) ⊗ o (lab (.new 4 true))}
    (h : HasBlockValue hθ D W L E P Q
      (letterPicture (blockObj E)
        (windowPair o d pre post lab hE g₀) (windowPair o d pre post lab hE g₁)
        (windowPair o d pre post lab hE g₂) (windowPair o d pre post lab hE g₃)
        (windowPair o d pre post lab hE g₄) (windowPair o d pre post lab hE g₅)
        (windowPair o d pre post lab hE g₆) (windowPair o d pre post lab hE g₇)
        (windowPair o d pre post lab hE g₈))) :
    HasSignedValue hθ D W L o P Q ((spreadIso o d pre post lab (letterRow 8)).inv ≫
      letterPicture (rowObj o d pre post lab) g₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ ≫
        (spreadIso o d pre post lab startRow).hom) := by
  refine hasSignedValue_window (hE := hE) h ?_
  unfold letterPicture
  refine comp_square (pairAct_naturality (fun s => (windowIso o d pre post lab hE s).hom)
    (windowIso_windowPair o d pre post lab hE _) (pairAt 2 (letterRow 8))) ?_
  refine comp_square (braidTo_naturality (fun s => (windowIso o d pre post lab hE s).hom) _) ?_
  refine comp_square (pairAct_naturality (fun s => (windowIso o d pre post lab hE s).hom)
    (windowIso_windowPair o d pre post lab hE _) (pairAt 1 (letterRow 7))) ?_
  refine comp_square (braidTo_naturality (fun s => (windowIso o d pre post lab hE s).hom) _) ?_
  refine comp_square (pairAct_naturality (fun s => (windowIso o d pre post lab hE s).hom)
    (windowIso_windowPair o d pre post lab hE _) (pairAt 14 (letterRow 6))) ?_
  refine comp_square (braidTo_naturality (fun s => (windowIso o d pre post lab hE s).hom) _) ?_
  refine comp_square (pairAct_naturality (fun s => (windowIso o d pre post lab hE s).hom)
    (windowIso_windowPair o d pre post lab hE _) (pairAt 15 (letterRow 5))) ?_
  refine comp_square (braidTo_naturality (fun s => (windowIso o d pre post lab hE s).hom) _) ?_
  refine comp_square (pairAct_naturality (fun s => (windowIso o d pre post lab hE s).hom)
    (windowIso_windowPair o d pre post lab hE _) (pairAt 8 (letterRow 4))) ?_
  refine comp_square (braidTo_naturality (fun s => (windowIso o d pre post lab hE s).hom) _) ?_
  refine comp_square (pairAct_naturality (fun s => (windowIso o d pre post lab hE s).hom)
    (windowIso_windowPair o d pre post lab hE _) (pairAt 3 (letterRow 3))) ?_
  refine comp_square (braidTo_naturality (fun s => (windowIso o d pre post lab hE s).hom) _) ?_
  refine comp_square (pairAct_naturality (fun s => (windowIso o d pre post lab hE s).hom)
    (windowIso_windowPair o d pre post lab hE _) (pairAt 13 (letterRow 2))) ?_
  refine comp_square (braidTo_naturality (fun s => (windowIso o d pre post lab hE s).hom) _) ?_
  refine comp_square (pairAct_naturality (fun s => (windowIso o d pre post lab hE s).hom)
    (windowIso_windowPair o d pre post lab hE _) (pairAt 13 (letterRow 1))) ?_
  refine comp_square (braidTo_naturality (fun s => (windowIso o d pre post lab hE s).hom) _) ?_
  exact pairAct_naturality (fun s => (windowIso o d pre post lab hE s).hom)
    (windowIso_windowPair o d pre post lab hE _) (pairAt 3 (letterRow 0))

/-- **The picture of a letter run backwards in a row of factors.** -/
theorem hasSignedValue_letterPictureBack
    {g₀ : o (lab (.old 4)) ⊗ o (lab (.old 6)) ⟶ o (lab (.new 0 false)) ⊗ o (lab (.new 0 true))}
    {g₁ : o (lab (.old 3)) ⊗ o (lab (.old 5)) ⟶ o (lab (.new 1 true)) ⊗ o (lab (.new 1 false))}
    {g₂ : o (lab (.old 1)) ⊗ o (lab (.new 1 true)) ⟶
      o (lab (.new 2 true)) ⊗ o (lab (.new 2 false))}
    {g₃ : o (lab (.new 0 true)) ⊗ o (lab (.old 8)) ⟶
      o (lab (.new 3 false)) ⊗ o (lab (.new 3 true))}
    {g₄ : o (lab (.new 0 false)) ⊗ o (lab (.new 1 false)) ⟶
      o (lab (.new 4 true)) ⊗ o (lab (.new 4 false))}
    {g₅ : o (lab (.new 3 true)) ⊗ o (lab (.old 9)) ⟶
      o (lab (.new 5 false)) ⊗ o (lab (.new 5 true))}
    {g₆ : o (lab (.new 4 false)) ⊗ o (lab (.new 5 false)) ⟶
      o (lab (.new 6 true)) ⊗ o (lab (.new 6 false))}
    {g₇ : o (lab (.old 0)) ⊗ o (lab (.new 2 true)) ⟶
      o (lab (.new 7 true)) ⊗ o (lab (.new 7 false))}
    {g₈ : o (lab (.new 7 false)) ⊗ o (lab (.new 4 true)) ⟶
      o (lab (.new 8 false)) ⊗ o (lab (.new 8 true))}
    (h : HasBlockValue hθ D W L E P Q
      (letterPictureBack (blockObj E)
        (windowPair o d pre post lab hE g₀) (windowPair o d pre post lab hE g₁)
        (windowPair o d pre post lab hE g₂) (windowPair o d pre post lab hE g₃)
        (windowPair o d pre post lab hE g₄) (windowPair o d pre post lab hE g₅)
        (windowPair o d pre post lab hE g₆) (windowPair o d pre post lab hE g₇)
        (windowPair o d pre post lab hE g₈))) :
    HasSignedValue hθ D W L o P Q ((spreadIso o d pre post lab startRow).inv ≫
      letterPictureBack (rowObj o d pre post lab) g₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ ≫
        (spreadIso o d pre post lab (letterRow 8)).hom) := by
  refine hasSignedValue_window (hE := hE) h ?_
  unfold letterPictureBack
  refine comp_square (pairAct_naturality (fun s => (windowIso o d pre post lab hE s).hom)
    (windowIso_windowPair o d pre post lab hE _) (pairAt 3 (letterRow 0))) ?_
  refine comp_square (braidTo_naturality (fun s => (windowIso o d pre post lab hE s).hom) _) ?_
  refine comp_square (pairAct_naturality (fun s => (windowIso o d pre post lab hE s).hom)
    (windowIso_windowPair o d pre post lab hE _) (pairAt 13 (letterRow 1))) ?_
  refine comp_square (braidTo_naturality (fun s => (windowIso o d pre post lab hE s).hom) _) ?_
  refine comp_square (pairAct_naturality (fun s => (windowIso o d pre post lab hE s).hom)
    (windowIso_windowPair o d pre post lab hE _) (pairAt 13 (letterRow 2))) ?_
  refine comp_square (braidTo_naturality (fun s => (windowIso o d pre post lab hE s).hom) _) ?_
  refine comp_square (pairAct_naturality (fun s => (windowIso o d pre post lab hE s).hom)
    (windowIso_windowPair o d pre post lab hE _) (pairAt 3 (letterRow 3))) ?_
  refine comp_square (braidTo_naturality (fun s => (windowIso o d pre post lab hE s).hom) _) ?_
  refine comp_square (pairAct_naturality (fun s => (windowIso o d pre post lab hE s).hom)
    (windowIso_windowPair o d pre post lab hE _) (pairAt 8 (letterRow 4))) ?_
  refine comp_square (braidTo_naturality (fun s => (windowIso o d pre post lab hE s).hom) _) ?_
  refine comp_square (pairAct_naturality (fun s => (windowIso o d pre post lab hE s).hom)
    (windowIso_windowPair o d pre post lab hE _) (pairAt 15 (letterRow 5))) ?_
  refine comp_square (braidTo_naturality (fun s => (windowIso o d pre post lab hE s).hom) _) ?_
  refine comp_square (pairAct_naturality (fun s => (windowIso o d pre post lab hE s).hom)
    (windowIso_windowPair o d pre post lab hE _) (pairAt 14 (letterRow 6))) ?_
  refine comp_square (braidTo_naturality (fun s => (windowIso o d pre post lab hE s).hom) _) ?_
  refine comp_square (pairAct_naturality (fun s => (windowIso o d pre post lab hE s).hom)
    (windowIso_windowPair o d pre post lab hE _) (pairAt 1 (letterRow 7))) ?_
  refine comp_square (braidTo_naturality (fun s => (windowIso o d pre post lab hE s).hom) _) ?_
  exact pairAct_naturality (fun s => (windowIso o d pre post lab hE s).hom)
    (windowIso_windowPair o d pre post lab hE _) (pairAt 2 (letterRow 8))

end Letters

end RibbonGraphB.Diagram

end
