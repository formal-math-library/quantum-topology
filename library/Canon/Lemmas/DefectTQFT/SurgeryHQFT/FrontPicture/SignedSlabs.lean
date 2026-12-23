/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.LayeredPlaces
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.CouponBlocks
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.SignedRows

/-!
# Bands and coupons between rows of factors

A slab with crossings only is the word of crossings of the factors, and a slab with a coupon on two
neighbouring strands is the coupon of the two factors.  Bands that follow each other are one
layered word, so two bands that undo each other leave their rows as they are, and two coupons with
such bands between them are one coupon.

## Main results

* `RibbonGraphB.Diagram.hasSignedValue_braidTo_iff`: bands.
* `RibbonGraphB.Diagram.HasSignedValue.of_coupon`: coupons.
* `RibbonGraphB.Diagram.Germ.HasSpanValue.hasSignedValue`: the coupon of a window.
* `RibbonGraphB.Diagram.HasSignedValue.braid_trans`: two bands are one layered word.
* `RibbonGraphB.Diagram.HasSignedValue.there_and_back`: two coupons with bands between them.
* `RibbonGraphB.Diagram.HasSignedValue.relabel_braid`: bands on labels of their own.
* `RibbonGraphB.Diagram.HasSignedValue.trans_five`: five slabs.
-/

open CategoryTheory MonoidalCategory Autonomous
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace DefectTQFT.BookPicture

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {M : Type w}
  {o : M → C}

/-- A word of crossings of the letters of a row is that of its factors. -/
theorem braidTo_signedIso [BraidedCategory C] {u u' : List (C × Bool)} {l m : List M}
    (hu : u.map signedObj = l.map o) (hu' : u'.map signedObj = m.map o) {w : List (ℕ × Bool)}
    (hy : braidList w u = u') (h : braidList w l = m) :
    braidTo signedObj w hy ≫ (signedIso o hu').hom = (signedIso o hu).hom ≫ braidTo o w h := by
  have hl : braidList w (l.map o) = m.map o := (braidList_map o w l).trans (congrArg _ h)
  have hw : braidList w (u.map signedObj) = u'.map signedObj :=
    (braidList_map signedObj w u).trans (congrArg _ hy)
  have key : ∀ {U U' X Y : List C} (eU : U = X) (eU' : U' = Y) (a : braidList w U = U')
      (b : braidList w X = Y) {A A' B B' : C} (iA : A = listObj id U)
      (iA' : listObj id U' = A') (iB : B = listObj id X) (iB' : listObj id Y = B')
      (p : A' = B') (q : A = B),
      (eqToHom iA ≫ braidTo id w a ≫ eqToHom iA') ≫ eqToHom p =
        eqToHom q ≫ eqToHom iB ≫ braidTo id w b ≫ eqToHom iB' := by
    rintro U U' _ _ rfl rfl a b A A' B B' rfl rfl rfl rfl p q
    simp
  have e₁ := braidTo_map (L := C × Bool) id signedObj hy hw
  have e₂ := braidTo_map (L := M) id o h hl
  exact (congrArg (· ≫ _) e₁).trans
    ((key hu hu' hw hl (listObj_map id signedObj u) (listObj_map id signedObj u').symm
      (listObj_map id o l) (listObj_map id o m).symm (listObj_eq_of_map_eq hu')
      (listObj_eq_of_map_eq hu)).trans (congrArg (_ ≫ ·) e₂.symm))

/-- Letters on the left of a morphism of letters are their factors on the left of it. -/
theorem listWhiskerLeft_signedIso {a b : List (C × Bool)} {a' b' : List M}
    (ha : a.map signedObj = a'.map o) (hb : b.map signedObj = b'.map o)
    {F : listObj signedObj a ⟶ listObj signedObj b} {f : listObj o a' ⟶ listObj o b'}
    (h : F ≫ (signedIso o hb).hom = (signedIso o ha).hom ≫ f) :
    ∀ {u : List (C × Bool)} {pre : List M}, u.map signedObj = pre.map o →
      ∀ (hua : (u ++ a).map signedObj = (pre ++ a').map o)
        (hub : (u ++ b).map signedObj = (pre ++ b').map o),
        listWhiskerLeft signedObj u F ≫ (signedIso o hub).hom =
          (signedIso o hua).hom ≫ listWhiskerLeft o pre f
  | [], [], _, _, _ => h
  | q :: u, x :: pre, hu, hua, hub => by
    obtain ⟨hq, hu'⟩ : signedObj q = o x ∧ u.map signedObj = pre.map o := by simpa using hu
    have hua' : (u ++ a).map signedObj = (pre ++ a').map o := by simp [hu', ha]
    have hub' : (u ++ b).map signedObj = (pre ++ b').map o := by simp [hu', hb]
    have key : ∀ {X X' A A' B B' : C} (_ : X = X') (eA : A = A') (eB : B = B') (G : A ⟶ B)
        (g : A' ⟶ B'), G ≫ eqToHom eB = eqToHom eA ≫ g → ∀ (i : X ⊗ A = X' ⊗ A')
        (j : X ⊗ B = X' ⊗ B'), X ◁ G ≫ eqToHom j = eqToHom i ≫ X' ◁ g := by
      rintro X _ A _ B _ rfl rfl rfl G g hG i j
      obtain rfl : G = g := by simpa using hG
      simp
    exact key hq (listObj_eq_of_map_eq hua') (listObj_eq_of_map_eq hub') _ _
      (listWhiskerLeft_signedIso ha hb h hu' hua' hub') (listObj_eq_of_map_eq hua)
      (listObj_eq_of_map_eq hub)
  | [], _ :: _, hu, _, _ => by simp at hu
  | _ :: _, [], hu, _, _ => by simp at hu

/-- A coupon on two letters in front of others is the coupon of their factors. -/
theorem coupon_signedIso {q₀ q₁ q₀' q₁' : C × Bool} {x y x' y' : M} (e₀ : signedObj q₀ = o x)
    (e₁ : signedObj q₁ = o y) (e₀' : signedObj q₀' = o x') (e₁' : signedObj q₁' = o y')
    {g : o x ⊗ o y ⟶ o x' ⊗ o y'}
    {g' : signedObj q₀ ⊗ signedObj q₁ ⟶ signedObj q₀' ⊗ signedObj q₁'}
    (hg : (eqToHom e₀ ⊗ₘ eqToHom e₁) ≫ g = g' ≫ (eqToHom e₀' ⊗ₘ eqToHom e₁'))
    {v : List (C × Bool)} {post : List M} (hv : v.map signedObj = post.map o)
    (h : (q₀ :: q₁ :: v).map signedObj = (x :: y :: post).map o)
    (h' : (q₀' :: q₁' :: v).map signedObj = (x' :: y' :: post).map o) :
    ((α_ _ _ _).inv ≫ g' ▷ listObj signedObj v ≫ (α_ _ _ _).hom) ≫ (signedIso o h').hom =
      (signedIso o h).hom ≫ (α_ _ _ _).inv ≫ g ▷ listObj o post ≫ (α_ _ _ _).hom := by
  have key : ∀ {a b a' b' X Y X' Y' R R' : C} (e₀ : a = X) (e₁ : b = Y) (e₀' : a' = X')
      (e₁' : b' = Y') (_ : R = R') (g : X ⊗ Y ⟶ X' ⊗ Y') (g' : a ⊗ b ⟶ a' ⊗ b'),
      (eqToHom e₀ ⊗ₘ eqToHom e₁) ≫ g = g' ≫ (eqToHom e₀' ⊗ₘ eqToHom e₁') →
      ∀ (i : a ⊗ b ⊗ R = X ⊗ Y ⊗ R') (j : a' ⊗ b' ⊗ R = X' ⊗ Y' ⊗ R'),
        ((α_ _ _ _).inv ≫ g' ▷ R ≫ (α_ _ _ _).hom) ≫ eqToHom j =
          eqToHom i ≫ (α_ _ _ _).inv ≫ g ▷ R' ≫ (α_ _ _ _).hom := by
    rintro a b a' b' _ _ _ _ R _ rfl rfl rfl rfl rfl g g' hg i j
    obtain rfl : g = g' := by simpa using hg
    simp
  exact key e₀ e₁ e₀' e₁' (listObj_eq_of_map_eq hv) g g' hg (listObj_eq_of_map_eq h)
    (listObj_eq_of_map_eq h')

end DefectTQFT.BookPicture

namespace RibbonGraphB.Diagram

open DefectTQFT.BookPicture DefectTQFT.SurgeryHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {A B : Boundary C} {D : Diagram A B} {W : Finset (ℝ × ℝ)}
  {L : Set ℝ} {M : Type w} {o : M → C} {P Q R : D.Row} {l m n : List M}

/-- **A slab with crossings only** between rows of factors. -/
theorem hasSignedValue_braidTo_iff {w : List (ℕ × Bool)} (hP : P.word.map signedObj = l.map o)
    (h : braidList w l = m) (hy : braidList w P.word = Q.word) :
    HasSignedValue hθ D W L o P Q (braidTo o w h) ↔
      HasSlabValue hθ D W L P Q (braidTo signedObj w hy) := by
  have hQ : Q.word.map signedObj = m.map o := by
    rw [← hy, ← braidList_map, hP, braidList_map, h]
  have e : (signedIso o hP).hom ≫ braidTo o w h ≫ (signedIso o hQ).inv =
      braidTo signedObj w hy := by
    rw [← reassoc_of% braidTo_signedIso hP hQ hy h, Iso.hom_inv_id, Category.comp_id]
  exact ⟨fun ⟨_, _, hv⟩ => e ▸ hv, fun hv => ⟨hP, hQ, e.symm ▸ hv⟩⟩

/-- **A slab with a coupon on two neighbouring letters** between rows of factors. -/
theorem HasSignedValue.of_coupon {x y x' y' : M} (pre post : List M)
    {q₀ q₁ q₀' q₁' : C × Bool} {u v : List (C × Bool)} (hu : u.map signedObj = pre.map o)
    (hv : v.map signedObj = post.map o) (e₀ : signedObj q₀ = o x) (e₁ : signedObj q₁ = o y)
    (e₀' : signedObj q₀' = o x') (e₁' : signedObj q₁' = o y')
    {g : o x ⊗ o y ⟶ o x' ⊗ o y'}
    {g' : signedObj q₀ ⊗ signedObj q₁ ⟶ signedObj q₀' ⊗ signedObj q₁'}
    (hg : (eqToHom e₀ ⊗ₘ eqToHom e₁) ≫ g = g' ≫ (eqToHom e₀' ⊗ₘ eqToHom e₁'))
    {hp : P.word = u ++ ([q₀, q₁] ++ v)} {hq : Q.word = u ++ ([q₀', q₁'] ++ v)}
    (hs : HasSlabValue hθ D W L P Q ((castIso signedObj hp).hom ≫
      couponSlab u [q₀, q₁] [q₀', q₁'] v g' ≫ (castIso signedObj hq).inv)) :
    HasSignedValue hθ D W L o P Q (pairAct o g (pre.map some ++ none :: post.map some)) := by
  have h₀ : (q₀ :: q₁ :: v).map signedObj = (x :: y :: post).map o := by simp [e₀, e₁, hv]
  have h₀' : (q₀' :: q₁' :: v).map signedObj = (x' :: y' :: post).map o := by
    simp [e₀', e₁', hv]
  have hP : P.word.map signedObj =
      (flatMap' (pairE x y) (pre.map some ++ none :: post.map some)).map o := by
    simp [hp, flatMap'_pairE, hu, hv, e₀, e₁]
  have hQ : Q.word.map signedObj =
      (flatMap' (pairE x' y') (pre.map some ++ none :: post.map some)).map o := by
    simp [hq, flatMap'_pairE, hu, hv, e₀', e₁']
  refine ⟨hP, hQ, ?_⟩
  have he := listWhiskerLeft_signedIso h₀ h₀' (coupon_signedIso e₀ e₁ e₀' e₁' hg hv h₀ h₀')
    hu (by simp [hu, hv, e₀, e₁]) (by simp [hu, hv, e₀', e₁'])
  have key : ∀ {Pw Qw : List (C × Bool)} {l₀ l₁ : List M} {U U' : List (C × Bool)}
      {X X' : List M} (eP : Pw = U) (eQ : Qw = U') (el : l₀ = X) (el' : X' = l₁)
      (a : Pw.map signedObj = l₀.map o) (b : Qw.map signedObj = l₁.map o)
      (a' : U.map signedObj = X.map o) (b' : U'.map signedObj = X'.map o)
      (F : listObj signedObj U ⟶ listObj signedObj U') (f : listObj o X ⟶ listObj o X'),
      F ≫ (signedIso o b').hom = (signedIso o a').hom ≫ f →
      (castIso signedObj eP).hom ≫ F ≫ (castIso signedObj eQ).inv =
        (signedIso o a).hom ≫ ((castIso o el).hom ≫ f ≫ (castIso o el').hom) ≫
          (signedIso o b).inv := by
    rintro U U' X _ _ _ _ _ rfl rfl rfl rfl a b a' b' F f hF
    simp [← reassoc_of% hF]
  rw [pairAct_map o g pre post (flatMap'_pairE x y pre post) (flatMap'_pairE x' y' pre post).symm,
    ← key hp hq (flatMap'_pairE x y pre post) (flatMap'_pairE x' y' pre post).symm hP hQ _ _ _ _ he]
  erw [couponSlab_pair] at hs
  exact hs

/-- **The coupon of a window** among spectators is the coupon of two factors. -/
theorem Germ.HasSpanValue.hasSignedValue {lo up z z' : ℝ} {ι : Type*} {G : Germ D lo up ι}
    {es es' bl br : List ι} {x y x' y' : M} {pre post : List M} {q₀ q₁ q₀' q₁' : C × Bool}
    {g : o x ⊗ o y ⟶ o x' ⊗ o y'}
    {g' : signedObj q₀ ⊗ signedObj q₁ ⟶ signedObj q₀' ⊗ signedObj q₁'}
    (h : G.HasSpanValue hθ W L z z' bl es es' br (Mc := [q₀, q₁]) (Mc' := [q₀', q₁']) g')
    (hP : P.height = z) (hQ : Q.height = z')
    (hl : (G.leftWord ++ bl.map G.letter).map signedObj = pre.map o)
    (hr : (br.map G.letter ++ G.rightWord).map signedObj = post.map o)
    (e₀ : signedObj q₀ = o x) (e₁ : signedObj q₁ = o y) (e₀' : signedObj q₀' = o x')
    (e₁' : signedObj q₁' = o y')
    (hg : (eqToHom e₀ ⊗ₘ eqToHom e₁) ≫ g = g' ≫ (eqToHom e₀' ⊗ₘ eqToHom e₁')) :
    HasSignedValue hθ D W L o P Q (pairAct o g (pre.map some ++ none :: post.map some)) := by
  obtain ⟨hP', hQ', he, he', hv⟩ := h
  obtain rfl : P = hP'.isRowOf.row := Row.eq_of_height hP
  obtain rfl : Q = hQ'.isRowOf.row := Row.eq_of_height hQ
  exact .of_coupon pre post hl hr e₀ e₁ e₀' e₁' hg hv

/-- **Two bands are one layered word.** -/
theorem HasSignedValue.braid_trans {u v w : List (ℕ × Bool)} {h₁ : braidList u l = m}
    {h₂ : braidList v m = n} (d : M → ℕ)
    (hd : IsLayered d u l = true ∧ IsLayered d v m = true ∧ IsLayered d w l = true)
    (h : braidList w l = n) (hf : HasSignedValue hθ D W L o P Q (braidTo o u h₁))
    (hg : HasSignedValue hθ D W L o Q R (braidTo o v h₂)) (hQ : Q.height ∈ L)
    (hP : P.height ∈ insert 0 L) (hR : R.height ∈ insert 1 L) (hL : L ⊆ Set.Ioo 0 1)
    (hPQ : P.height < Q.height) (hQR : Q.height < R.height) :
    HasSignedValue hθ D W L o P R (braidTo o w h) := by
  have e : braidList (u ++ v) l = n := by rw [braidList_append, h₁, h₂]
  have hl : IsLayered d (u ++ v) l = true := by
    rw [isLayered_append, h₁, hd.1, hd.2.1]
    rfl
  rw [← braidTo_congr o d hl hd.2.2 e h, ← braidTo_comp o h₁ h₂ e]
  exact hf.trans hg hQ hP hR hL hPQ hQR

/-- **A band on labels of its own**: crossings only depend on the strands. -/
theorem HasSignedValue.relabel_braid {K : Type*} (f : K → M) {lk mk : List K}
    {w : List (ℕ × Bool)} {h : braidList w lk = mk}
    (hv : HasSignedValue hθ D W L (fun x => o (f x)) P Q (braidTo (fun x => o (f x)) w h))
    (h' : braidList w (lk.map f) = mk.map f) (hy : braidList w P.word = Q.word) :
    HasSignedValue hθ D W L o P Q (braidTo o w h') := by
  obtain ⟨hP, -, -⟩ := id hv
  exact (hasSignedValue_braidTo_iff (hP.trans (List.map_map ..).symm) h' hy).2
    ((hasSignedValue_braidTo_iff hP h hy).1 hv)

/-- **Two coupons with bands between them that undo each other are one coupon**: the bands
together are the empty word. -/
theorem HasSignedValue.there_and_back {x y x' y' x'' y'' : M} {l : List (Option M)}
    {g₁ : o x ⊗ o y ⟶ o x' ⊗ o y'} {g₂ : o x' ⊗ o y' ⟶ o x'' ⊗ o y''} {P₀ P₁ P₂ P₃ : D.Row}
    (ha : HasSignedValue hθ D W L o P₀ P₁ (pairAct o g₁ l))
    (hm : HasSignedValue hθ D W L o P₁ P₂
      (braidTo o [] (rfl : braidList [] (flatMap' (pairE x' y') l) = _)))
    (hb : HasSignedValue hθ D W L o P₂ P₃ (pairAct o g₂ l)) (hL : L ⊆ Set.Ioo 0 1)
    (hbot : P₀.height ∈ insert 0 L) (h₁ : P₁.height ∈ L) (h₂ : P₂.height ∈ L)
    (htop : P₃.height ∈ insert 1 L) (l₀ : P₀.height < P₁.height) (l₁ : P₁.height < P₂.height)
    (l₂ : P₂.height < P₃.height) :
    HasSignedValue hθ D W L o P₀ P₃ (pairAct o (g₁ ≫ g₂) l) := by
  have e : braidTo o [] (rfl : braidList [] (flatMap' (pairE x' y') l) = _) = 𝟙 _ :=
    Category.comp_id _
  rw [e] at hm
  have first := (ha.trans hm h₁ hbot (Or.inr h₂) hL l₀ l₁).trans hb h₂ hbot htop hL
    (l₀.trans l₁) l₂
  rw [← pairAct_comp o g₁ g₂ l, ← Category.comp_id (pairAct o g₁ l)]
  exact first

/-- **Five slabs**, as a coupon, a band, a coupon, a band and a coupon are. -/
theorem HasSignedValue.trans_five {l₀ l₁ l₂ l₃ l₄ l₅ : List M}
    {f₀ : listObj o l₀ ⟶ listObj o l₁} {f₁ : listObj o l₁ ⟶ listObj o l₂}
    {f₂ : listObj o l₂ ⟶ listObj o l₃} {f₃ : listObj o l₃ ⟶ listObj o l₄}
    {f₄ : listObj o l₄ ⟶ listObj o l₅} {P : ℕ → D.Row}
    (h₀ : HasSignedValue hθ D W L o (P 0) (P 1) f₀) (h₁ : HasSignedValue hθ D W L o (P 1) (P 2) f₁)
    (h₂ : HasSignedValue hθ D W L o (P 2) (P 3) f₂) (h₃ : HasSignedValue hθ D W L o (P 3) (P 4) f₃)
    (h₄ : HasSignedValue hθ D W L o (P 4) (P 5) f₄) (hL : L ⊆ Set.Ioo 0 1)
    (hbot : (P 0).height ∈ insert 0 L) (htop : (P 5).height ∈ insert 1 L)
    (hmid : ∀ j, 0 < j → j < 5 → (P j).height ∈ L)
    (hlt : ∀ j < 5, (P j).height < (P (j + 1)).height) :
    HasSignedValue hθ D W L o (P 0) (P 5) (f₀ ≫ f₁ ≫ f₂ ≫ f₃ ≫ f₄) := by
  have m₁ := hmid 1 (by omega) (by omega)
  have m₂ := hmid 2 (by omega) (by omega)
  have m₃ := hmid 3 (by omega) (by omega)
  have m₄ := hmid 4 (by omega) (by omega)
  have l₃' := hlt 3 (by omega)
  have l₄' := hlt 4 (by omega)
  have l₂' := (hlt 2 (by omega)).trans (l₃'.trans l₄')
  have l₁' := (hlt 1 (by omega)).trans l₂'
  exact h₀.trans (h₁.trans (h₂.trans (h₃.trans h₄ m₄ (Or.inr m₃) htop hL l₃' l₄') m₃ (Or.inr m₂)
    htop hL (hlt 2 (by omega)) (l₃'.trans l₄')) m₂ (Or.inr m₁) htop hL (hlt 1 (by omega)) l₂')
    m₁ hbot htop hL (hlt 0 (by omega)) l₁'

end RibbonGraphB.Diagram

end
