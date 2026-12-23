/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BlockBand
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.SignedSlabs

/-!
# Slabs that show a word

A slab in which the front picture only crosses is the braid of the letters of its lower row along
a word.  This says nothing of what the letters stand for: such slabs follow each other whatever
the names of their strands, and a layered word may be replaced by any other between the same
places.  The labels come back from the rows at which the slab begins.

## Main definitions

* `RibbonGraphB.Diagram.HasBraidValue`: a slab shows a word.

## Main results

* `HasBraidValue.trans`, `HasBraidValue.congr`: the calculus.
* `HasBraidValue.undo`: two bands of blocks that undo each other, with a stretch between them.
* `HasBlockValue.hasBraidValue`, `HasBraidValue.hasSignedValue`: from blocks and to labels.
-/

open CategoryTheory MonoidalCategory Autonomous
open TangleB.RibbonCat (signedObj)
open DefectTQFT.BookPicture (signedIso)

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The slab between the rows `P` and `Q` shows the word `w`: it is the braid of the letters of
`P` along `w`. -/
def HasBraidValue (hθ : TensorCat.IsRibbon θ) {A B : Boundary C} (D : Diagram A B)
    (W : Finset (ℝ × ℝ)) (L : Set ℝ) (w : List (ℕ × Bool)) (P Q : D.Row) : Prop :=
  ∃ hy : braidList w P.word = Q.word, HasSlabValue hθ D W L P Q (braidTo signedObj w hy)

variable {hθ : TensorCat.IsRibbon θ} {A B : Boundary C} {D : Diagram A B} {W : Finset (ℝ × ℝ)}
  {L : Set ℝ} {P Q R T : D.Row} {u v : List (ℕ × Bool)}

/-- **Slabs of words one upon the other.** -/
theorem HasBraidValue.trans (hf : HasBraidValue hθ D W L u P Q)
    (hg : HasBraidValue hθ D W L v Q R) (hQ : Q.height ∈ L) (hP : P.height ∈ insert 0 L)
    (hR : R.height ∈ insert 1 L) (hL : L ⊆ Set.Ioo 0 1) (hPQ : P.height < Q.height)
    (hQR : Q.height < R.height) : HasBraidValue hθ D W L (u ++ v) P R := by
  obtain ⟨h₁, hf⟩ := hf
  obtain ⟨h₂, hg⟩ := hg
  have h : braidList (u ++ v) P.word = R.word := by rw [braidList_append, h₁, h₂]
  refine ⟨h, ?_⟩
  rw [← braidTo_comp signedObj h₁ h₂ h]
  exact hf.trans hg hQ hP hR hL hPQ hQR

/-- The word of the upper row. -/
theorem HasBraidValue.length_word (h : HasBraidValue hθ D W L u P Q) :
    Q.word.length = P.word.length := by
  obtain ⟨hy, -⟩ := h
  rw [← hy]
  exact (perm_braidList u P.word).length_eq

/-- **A layered word may be replaced** by another one between the same places. -/
theorem HasBraidValue.congr {K : Type*} {l : List K} (hnd : l.Nodup)
    (hlen : P.word.length = l.length) (d : K → ℕ) (hu : IsLayered d u l = true)
    (hv : IsLayered d v l = true) (e : braidList u l = braidList v l)
    (h : HasBraidValue hθ D W L u P Q) : HasBraidValue hθ D W L v P Q := by
  obtain ⟨hy, h⟩ := h
  let f : Fin l.length → C × Bool := fun i => P.word[i.val]'(i.isLt.trans_le hlen.ge)
  have hl : (List.finRange l.length).map l.get = l := List.map_get_finRange l
  have hP : P.word = (List.finRange l.length).map f :=
    List.ext_getElem (by simp [hlen]) fun i _ _ => by simp [f]
  have hd : ∀ {w}, IsLayered d w l = true →
      IsLayered (fun i => d (l.get i)) w (List.finRange l.length) = true := fun hw => by
    rwa [← isLayered_map d l.get, hl]
  have e' : braidList v (List.finRange l.length) = braidList u (List.finRange l.length) :=
    List.map_injective_iff.2 (List.nodup_iff_injective_get.1 hnd)
      (by rw [← braidList_map, ← braidList_map, hl, e])
  have hy' : braidList v P.word = Q.word := by
    rw [← hy, hP, braidList_map, braidList_map, e']
  refine ⟨hy', ?_⟩
  have hPo : P.word.map signedObj =
      (List.finRange l.length).map fun i => signedObj (f i) :=
    (congrArg (List.map signedObj) hP).trans (List.map_map ..)
  have hs := (hasSignedValue_braidTo_iff (o := fun i => signedObj (f i)) hPo rfl hy).2 h
  rw [braidTo_congr (fun i => signedObj (f i)) _ (hd hu) (hd hv) rfl e'] at hs
  exact (hasSignedValue_braidTo_iff hPo e' hy').1 hs

/-- A word of blocks only looks at their lengths. -/
theorem expandWord_congr {B K K' : Type*} (E : B → List K) (E' : B → List K')
    (h : ∀ b, (E b).length = (E' b).length) : ∀ (w : List (ℕ × Bool)) (l : List B),
    expandWord E w l = expandWord E' w l := by
  have hc : ∀ (p : Bool) (i : ℕ) (l : List B), expandCross E p i l = expandCross E' p i l := by
    intro p i
    induction i with
    | zero =>
      rintro (_ | ⟨x, _ | ⟨y, l⟩⟩)
      exacts [rfl, rfl, by simp only [expandCross, h]]
    | succ i ih =>
      rintro (_ | ⟨x, l⟩)
      exacts [rfl, by simp only [expandCross, h, ih]]
  intro w
  induction w with
  | nil => exact fun _ => rfl
  | cons s w ih => exact fun l => by simp only [expandWord, hc, ih]

/-- Words of blocks one after the other. -/
theorem expandWord_append {B K : Type*} (E : B → List K) : ∀ (w w' : List (ℕ × Bool)) (l : List B),
    expandWord E (w ++ w') l = expandWord E w l ++ expandWord E w' (braidList w l)
  | [], _, _ => rfl
  | s :: w, w', l => by
    simp only [List.cons_append, expandWord, expandWord_append E w w', List.append_assoc]
    rfl

/-- **Two bands of blocks that undo each other**, with a stretch between them, are the empty
word. -/
theorem HasBraidValue.undo {B K : Type*} (E : B → List K) {b : List B}
    (hnd : b.Nodup) (d : B → ℕ) {u₀ v₀ : List (ℕ × Bool)}
    (hd : IsLayered d (u₀ ++ v₀) b = true) (e : braidList (u₀ ++ v₀) b = b)
    (hlen : P.word.length = (flatMap' E b).length)
    (h : HasBraidValue hθ D W L (expandWord E u₀ b ++ expandWord E v₀ (braidList u₀ b)) P Q) :
    HasBraidValue hθ D W L [] P Q := by
  let E' : B → List (B × ℕ) := fun x => (List.range (E x).length).map (x, ·)
  have hE : ∀ x, (E x).length = (E' x).length := fun x => by simp [E']
  rw [← expandWord_append, expandWord_congr E E' hE] at h
  refine h.congr (l := flatMap' E' b) ?_ ?_ (fun p => d p.1)
    (isLayered_expandWord E' d _ _ hd fun x _ t ht => ?_) rfl
    ((braidList_expandWord E' _ _).trans (congrArg _ e))
  · refine List.nodup_flatMap.2 ⟨fun x _ => List.nodup_range.map fun i j hij => ?_,
      hnd.imp fun {x y} hne => ?_⟩
    · simpa using hij
    · intro p hp hp'
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
      obtain ⟨j, -, e'⟩ := List.mem_map.1 hp'
      exact hne (congrArg Prod.fst e').symm
  · rw [hlen]
    simp [flatMap', List.length_flatMap, E']
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht
    rfl

/-- **A crossing of neighbours** is the word of one letter. -/
theorem HasBraidValue.of_crossing {p : Bool} {Lc Lc' Rc : List (C × Bool)}
    {y t : C × Bool} {hp : P.word = Lc ++ y :: t :: Rc} {hq : Q.word = Lc ++ t :: y :: Rc}
    (e : Lc = Lc')
    (h : HasSlabValue hθ D W L P Q ((castIso signedObj hp).hom ≫
      listWhiskerLeft signedObj Lc (passMap signedObj p y [t] Rc) ≫
        (castIso signedObj hq).inv)) :
    HasBraidValue hθ D W L [(Lc'.length, p)] P Q := by
  subst e
  have hy : braidList [(Lc.length, p)] P.word = Q.word := by
    rw [hp, hq]
    exact swapAt_append Lc y t Rc
  have key : ∀ {u v : List (C × Bool)} (hu : u = Lc ++ y :: t :: Rc)
      (hv : v = Lc ++ t :: y :: Rc) (e : braidList [(Lc.length, p)] u = v),
      braidTo signedObj [(Lc.length, p)] e = (castIso signedObj hu).hom ≫
        listWhiskerLeft signedObj Lc (passMap signedObj p y [t] Rc) ≫
          (castIso signedObj hv).inv := by
    intro u v hu hv e
    subst hu hv
    simp [braidTo_singleton signedObj p e]
  exact ⟨hy, key hp hq hy ▸ h⟩

/-- **A band of crossings of blocks** shows the word of their factors. -/
theorem HasBlockValue.hasBraidValue {B : Type*} {E : B → List (C × Bool)} {l m : List B}
    {h : braidList u l = m}
    (hv : HasBlockValue hθ D W L E P Q (braidTo (fun x => listObj signedObj (E x)) u h)) :
    HasBraidValue hθ D W L (expandWord E u l) P Q := by
  obtain ⟨hP, hQ, hv⟩ := hv
  have e : braidList (expandWord E u l) (flatMap' E l) = flatMap' E m :=
    (braidList_expandWord E u l).trans (congrArg _ h)
  refine ⟨by rw [hP, hQ, e], ?_⟩
  rw [factorMap_braidTo signedObj E h e] at hv
  have key : ∀ {a a' b b' : List (C × Bool)} (ha : a = a') (hb : b = b')
      (h₁ : braidList (expandWord E u l) a = b) (h₂ : braidList (expandWord E u l) a' = b'),
      (castIso signedObj ha).hom ≫ braidTo signedObj _ h₂ ≫ (castIso signedObj hb).inv =
        braidTo signedObj _ h₁ := by
    rintro a _ b _ rfl rfl h₁ h₂
    simp
  rwa [key hP hQ _ e] at hv

/-- **The word of a slab on the labels of its lower row.** -/
theorem HasBraidValue.hasSignedValue {M : Type*} {o : M → C} {l m : List M}
    (hv : HasBraidValue hθ D W L u P Q) (hP : P.word.map signedObj = l.map o)
    (h : braidList u l = m) : HasSignedValue hθ D W L o P Q (braidTo o u h) :=
  (hasSignedValue_braidTo_iff hP h hv.fst).2 hv.snd

/-- **A stretch without crossings below a value** keeps it. -/
theorem HasBraidValue.nil_trans {M : Type*} {o : M → C} {l m : List M}
    {f : listObj o l ⟶ listObj o m} (hv : HasBraidValue hθ D W L [] P Q)
    (hf : HasSignedValue hθ D W L o Q R f) (hQ : Q.height ∈ L) (hP : P.height ∈ insert 0 L)
    (hR : R.height ∈ insert 1 L) (hL : L ⊆ Set.Ioo 0 1) (hPQ : P.height < Q.height)
    (hQR : Q.height < R.height) : HasSignedValue hθ D W L o P R f := by
  have h := (hv.hasSignedValue (o := o) ((congrArg (List.map signedObj) hv.fst).trans hf.fst)
    (rfl : braidList [] l = l)).trans hf hQ hP hR hL hPQ hQR
  have e : braidTo o [] (rfl : braidList [] l = l) = 𝟙 _ := Category.comp_id _
  rw [e] at h
  exact Category.id_comp f ▸ h

/-- **A stretch without crossings above a value** keeps it. -/
theorem HasBraidValue.trans_nil {M : Type*} {o : M → C} {l m : List M}
    {f : listObj o l ⟶ listObj o m} (hv : HasBraidValue hθ D W L [] Q R)
    (hf : HasSignedValue hθ D W L o P Q f) (hQ : Q.height ∈ L) (hP : P.height ∈ insert 0 L)
    (hR : R.height ∈ insert 1 L) (hL : L ⊆ Set.Ioo 0 1) (hPQ : P.height < Q.height)
    (hQR : Q.height < R.height) : HasSignedValue hθ D W L o P R f := by
  have h := hf.trans (hv.hasSignedValue hf.snd.fst (rfl : braidList [] m = m)) hQ hP hR hL hPQ hQR
  have e : braidTo o [] (rfl : braidList [] m = m) = 𝟙 _ := Category.comp_id _
  rw [e] at h
  exact Category.comp_id f ▸ h

end RibbonGraphB.Diagram

end
