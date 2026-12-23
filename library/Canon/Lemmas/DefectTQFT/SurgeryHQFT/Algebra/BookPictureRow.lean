/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.LayeredLists
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPictureBack

/-!
# The picture of a letter in a row

A row in the order of the sweep has factors of three depths; in its front picture those of each
depth stand together, in the order of the sweep.  When the rest of each block in the picture of a
letter is the list of the factors of that depth to the left or to the right of the window, the
layered reordering carries the picture to the programme of the window between the other factors.

## Main definitions

* `DefectTQFT.BookPicture.rowObj`, `rowLabels`: the strands as factors of a row.
* `DefectTQFT.BookPicture.spreadIso`: a row of strands as the row of its factors.

## Main results

* `DefectTQFT.BookPicture.letterPicture_layerMap`, `letterPictureBack_layerMap`: the two letters.
-/

open CategoryTheory MonoidalCategory Autonomous
open DefectTQFT.BookCells (couponFront swapFront swapFrontInv flipProgramme saddleProgramme
  flipProgrammeBack saddleProgrammeBack)

noncomputable section

universe v u w

namespace DefectTQFT.BookPicture

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-! ### The programmes and what stands to the right of them -/

/-- A coupon passes what happens behind it. -/
theorem couponFront_naturality {A B A' B' : D} (f : A' ⊗ B' ⟶ A ⊗ B) {R R' : D} (t : R ⟶ R') :
    A' ◁ B' ◁ t ≫ couponFront f R' = couponFront f R ≫ A ◁ B ◁ t := by
  simp only [couponFront, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

variable (N : NeutralBraiding D)

/-- An exchange passes what happens behind it. -/
theorem neutralSwap_naturality {A : D} (hA : N.mem A) (B : D) {R R' : D} (t : R ⟶ R') :
    A ◁ B ◁ t ≫ swapFront N hA B R' = swapFront N hA B R ≫ B ◁ A ◁ t := by
  simp only [swapFront, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

/-- An exchange back passes what happens behind it. -/
theorem neutralSwapInv_naturality {A : D} (hA : N.mem A) (B : D) {R R' : D} (t : R ⟶ R') :
    B ◁ A ◁ t ≫ swapFrontInv N hA B R' = swapFrontInv N hA B R ≫ A ◁ B ◁ t := by
  simp only [swapFrontInv, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

omit [MonoidalCategory D] in
/-- Two squares, one after the other. -/
theorem comp_square {A B X A' B' X' : D} {s : A ⟶ A'} {t : B ⟶ B'} {u : X ⟶ X'} {f : A ⟶ B}
    {f' : A' ⟶ B'} {g : B ⟶ X} {g' : B' ⟶ X'} (h : s ≫ f' = f ≫ t) (h' : t ≫ g' = g ≫ u) :
    s ≫ f' ≫ g' = (f ≫ g) ≫ u := by
  rw [reassoc_of% h, h', Category.assoc]

/-- A square behind one more object. -/
theorem whisker_square (Y : D) {A B A' B' : D} {s : A ⟶ A'} {t : B ⟶ B'} {f : A ⟶ B}
    {f' : A' ⟶ B'} (h : s ≫ f' = f ≫ t) : Y ◁ s ≫ Y ◁ f' = Y ◁ f ≫ Y ◁ t := by
  rw [← MonoidalCategory.whiskerLeft_comp, h, MonoidalCategory.whiskerLeft_comp]

section Programmes

variable {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ Aᵢ Aⱼ B₃ B₅ C₄ C₆ D₁ D₅ E₄ E₈ F₃ F₆ G₄ G₉ H₄ H₆ I₀ I₅
  J₀ J₃ R R' : D}

theorem flipProgramme_naturality (m₂ : D₅ ⊗ D₁ ⟶ A₁ ⊗ B₅) (m₃ : E₈ ⊗ E₄ ⟶ C₄ ⊗ A₈)
    (m₄ : F₃ ⊗ F₆ ⟶ C₆ ⊗ B₃) (m₅ : G₄ ⊗ G₉ ⟶ E₄ ⊗ A₉) (m₆ : H₄ ⊗ H₆ ⟶ F₆ ⊗ G₄)
    (m₇ : I₅ ⊗ I₀ ⟶ A₀ ⊗ D₅) (m₈ : J₀ ⊗ J₃ ⟶ I₀ ⊗ F₃)
    (hᵢ : N.mem Aᵢ) (h₂ : N.mem A₂) (hE₈ : N.mem E₈) (hI₀ : N.mem I₀) (t : R ⟶ R') :
    I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ J₀ ◁ J₃ ◁ H₄ ◁ H₆ ◁ Aᵢ ◁ A₂ ◁ E₈ ◁ G₉ ◁ t ≫
        flipProgramme N m₂ m₃ m₄ m₅ m₆ m₇ m₈ hᵢ h₂ hE₈ hI₀ R' =
      flipProgramme N m₂ m₃ m₄ m₅ m₆ m₇ m₈ hᵢ h₂ hE₈ hI₀ R ≫
        A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ C₄ ◁ A₈ ◁ A₉ ◁ t := by
  unfold flipProgramme
  repeat' (with_reducible first
    | exact couponFront_naturality _ _
    | exact neutralSwapInv_naturality N _ _ _
    | apply whisker_square
    | apply comp_square)

theorem saddleProgramme_naturality (m₀ : C₆ ⊗ C₄ ⟶ A₄ ⊗ A₆) (m₁ : B₅ ⊗ B₃ ⟶ A₃ ⊗ A₅)
    (hᵢ : N.mem Aᵢ) (h₂ : N.mem A₂) (h₄ : N.mem A₄) (hB₃ : N.mem B₃) (t : R ⟶ R') :
    A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ C₄ ◁ A₈ ◁ A₉ ◁ t ≫
        saddleProgramme N m₀ m₁ hᵢ h₂ h₄ hB₃ R' =
      saddleProgramme N m₀ m₁ hᵢ h₂ h₄ hB₃ R ≫
        A₀ ◁ A₁ ◁ A₃ ◁ Aᵢ ◁ A₂ ◁ A₄ ◁ A₅ ◁ A₇ ◁ Aⱼ ◁ A₆ ◁ A₈ ◁ A₉ ◁ t := by
  unfold saddleProgramme
  repeat' (with_reducible first
    | exact couponFront_naturality _ _
    | exact neutralSwapInv_naturality N _ _ _
    | apply whisker_square
    | apply comp_square)

theorem flipProgrammeBack_naturality (n₂ : A₁ ⊗ B₅ ⟶ D₅ ⊗ D₁) (n₃ : C₄ ⊗ A₈ ⟶ E₈ ⊗ E₄)
    (n₄ : C₆ ⊗ B₃ ⟶ F₃ ⊗ F₆) (n₅ : E₄ ⊗ A₉ ⟶ G₄ ⊗ G₉) (n₆ : F₆ ⊗ G₄ ⟶ H₄ ⊗ H₆)
    (n₇ : A₀ ⊗ D₅ ⟶ I₅ ⊗ I₀) (n₈ : I₀ ⊗ F₃ ⟶ J₀ ⊗ J₃)
    (hᵢ : N.mem Aᵢ) (h₂ : N.mem A₂) (hE₈ : N.mem E₈) (hI₀ : N.mem I₀) (t : R ⟶ R') :
    A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ C₄ ◁ A₈ ◁ A₉ ◁ t ≫
        flipProgrammeBack N n₂ n₃ n₄ n₅ n₆ n₇ n₈ hᵢ h₂ hE₈ hI₀ R' =
      flipProgrammeBack N n₂ n₃ n₄ n₅ n₆ n₇ n₈ hᵢ h₂ hE₈ hI₀ R ≫
        I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ J₀ ◁ J₃ ◁ H₄ ◁ H₆ ◁ Aᵢ ◁ A₂ ◁ E₈ ◁ G₉ ◁ t := by
  unfold flipProgrammeBack
  repeat' (with_reducible first
    | exact couponFront_naturality _ _
    | exact neutralSwap_naturality N _ _ _
    | apply whisker_square
    | apply comp_square)

theorem saddleProgrammeBack_naturality (n₀ : A₄ ⊗ A₆ ⟶ C₆ ⊗ C₄) (n₁ : A₃ ⊗ A₅ ⟶ B₅ ⊗ B₃)
    (hᵢ : N.mem Aᵢ) (h₂ : N.mem A₂) (h₄ : N.mem A₄) (hB₃ : N.mem B₃) (t : R ⟶ R') :
    A₀ ◁ A₁ ◁ A₃ ◁ Aᵢ ◁ A₂ ◁ A₄ ◁ A₅ ◁ A₇ ◁ Aⱼ ◁ A₆ ◁ A₈ ◁ A₉ ◁ t ≫
        saddleProgrammeBack N n₀ n₁ hᵢ h₂ h₄ hB₃ R' =
      saddleProgrammeBack N n₀ n₁ hᵢ h₂ h₄ hB₃ R ≫
        A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ C₄ ◁ A₈ ◁ A₉ ◁ t := by
  unfold saddleProgrammeBack
  repeat' (with_reducible first
    | exact couponFront_naturality _ _
    | exact neutralSwap_naturality N _ _ _
    | apply whisker_square
    | apply comp_square)

end Programmes

/-! ### The strands as factors of a row -/

/-- The block of a strand before and after a letter. -/
def blockDepth : Strand → ℕ
  | .rest b _ => b.val
  | .slot _ => 1
  | .old n => 2 * (n.val % 2)
  | .new m b => if (m = 7 ∧ b = true) ∨ m = 8 ∨ (m = 3 ∧ b = false) then 0 else 2

/-- The window before the letter in the order of the sweep. -/
def windowStart : List Strand :=
  [.old 0, .old 1, .old 3, .slot false, .old 2, .old 4, .old 5, .old 7, .slot true, .old 6,
    .old 8, .old 9]

/-- The window after the letter in the order of the sweep. -/
def windowEnd : List Strand :=
  [.new 7 true, .new 2 false, .old 7, .slot true, .new 8 false, .new 8 true, .new 6 true,
    .new 6 false, .slot false, .old 2, .new 3 false, .new 5 true]

variable {L : Type w} (o : L → D) (d : L → ℕ) (pre post : List L) (lab : Strand → L)

/-- The factors of one depth on one side of the window. -/
def segment (b : Fin 3) (right : Bool) : List L :=
  (bif right then post else pre).filter fun a => d a == b.val

/-- The factors of a strand. -/
def rowLabels : Strand → List L
  | .rest b r => segment d pre post b r
  | s => [lab s]

/-- The object of a strand. -/
def rowObj : Strand → D
  | .rest b r => listObj o (segment d pre post b r)
  | s => o (lab s)

/-- The object of a strand is the product of its factors. -/
def strandIso : ∀ s, rowObj o d pre post lab s ≅ listObj o (rowLabels d pre post lab s)
  | .rest _ _ => Iso.refl _
  | .slot _ => (ρ_ _).symm
  | .old _ => (ρ_ _).symm
  | .new _ _ => (ρ_ _).symm

/-- A row of strands as the row of its factors. -/
def spreadIso : (row : List Strand) → (listObj (rowObj o d pre post lab) row ≅
    listObj o (flatMap' (rowLabels d pre post lab) row))
  | [] => Iso.refl _
  | s :: row => (strandIso o d pre post lab s ⊗ᵢ spreadIso row) ≪≫ (appIso o _ _).symm

theorem spreadIso_hom_eq : ∀ row : List Strand, (spreadIso o d pre post lab row).hom =
    mapList (rowObj o d pre post lab) (fun s => (strandIso o d pre post lab s).hom) row ≫
      (flatIso o (rowLabels d pre post lab) row).hom
  | [] => (Category.id_comp _).symm
  | s :: row => by
    have ih := spreadIso_hom_eq row
    show (_ ⊗ₘ (spreadIso o d pre post lab row).hom) ≫ _ =
      ((strandIso o d pre post lab s).hom ⊗ₘ _) ≫ _ ◁ _ ≫ _
    rw [ih, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

theorem spreadIso_rest (b : Fin 3) (r : Bool) (row : List Strand) :
    (spreadIso o d pre post lab (.rest b r :: row)).hom =
      listObj o (segment d pre post b r) ◁ (spreadIso o d pre post lab row).hom ≫
        (appIso o (segment d pre post b r) _).inv :=
  congrArg (· ≫ _) (id_tensorHom _ _)

theorem spreadIso_old (n : Fin 10) (row : List Strand) :
    (spreadIso o d pre post lab (.old n :: row)).hom =
      o (lab (.old n)) ◁ (spreadIso o d pre post lab row).hom := by
  show ((ρ_ (o (lab (.old n)))).inv ⊗ₘ _) ≫ (α_ _ _ _).hom ≫ o (lab (.old n)) ◁ (λ_ _).hom = _
  monoidal

theorem spreadIso_slot (b : Bool) (row : List Strand) :
    (spreadIso o d pre post lab (.slot b :: row)).hom =
      o (lab (.slot b)) ◁ (spreadIso o d pre post lab row).hom := by
  show ((ρ_ (o (lab (.slot b)))).inv ⊗ₘ _) ≫ (α_ _ _ _).hom ≫ o (lab (.slot b)) ◁ (λ_ _).hom = _
  monoidal

theorem spreadIso_new (m : Fin 9) (b : Bool) (row : List Strand) :
    (spreadIso o d pre post lab (.new m b :: row)).hom =
      o (lab (.new m b)) ◁ (spreadIso o d pre post lab row).hom := by
  show ((ρ_ (o (lab (.new m b)))).inv ⊗ₘ _) ≫ (α_ _ _ _).hom ≫
    o (lab (.new m b)) ◁ (λ_ _).hom = _
  monoidal

variable {d} {pre post}

omit [Category.{v} D] [MonoidalCategory D] in
/-- The three lists of one side are that side reordered. -/
theorem layerPath_segments (r : Bool) (hd : ∀ a ∈ (bif r then post else pre), d a < 3) :
    LayerPath d (segment d pre post 0 r ++ (segment d pre post 1 r ++
      (segment d pre post 2 r ++ []))) (bif r then post else pre) := by
  refine LayerPath.of_filter_eq fun i => ?_
  simp only [List.filter_append, List.append_nil, segment]
  generalize (bif r then post else pre) = l at hd
  have key : ∀ b : ℕ, (l.filter fun a => d a == b).filter (fun a => d a == i) =
      if b = i then l.filter (fun a => d a == i) else [] := fun b => by
    split
    · subst_vars; simp [List.filter_filter]
    · exact List.filter_eq_nil_iff.2 fun a ha => by simp at ha ⊢; omega
  rw [key, key, key]
  rcases Nat.lt_or_ge i 3 with hi | hi
  · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals simp
  · have e : l.filter (fun a => d a == i) = [] :=
      List.filter_eq_nil_iff.2 fun a ha => by have := hd a ha; simp; omega
    simp [e]

/-- The reordering of the factors of the rests to the left of the window, in front of `X`. -/
theorem layerPath_lead (hd : ∀ a ∈ pre, d a < 3) (X : List L) :
    LayerPath d (segment d pre post 0 false ++ (segment d pre post 1 false ++
      (segment d pre post 2 false ++ X))) (pre ++ X) := by
  simpa using (layerPath_segments (post := post) false hd).append_right X

variable [BraidedCategory D]

/-- The factors to the left of the window, brought to the order of the sweep in front of `X`. -/
def leadMap (hd : ∀ a ∈ pre, d a < 3) (X : List L) :
    listObj o (segment d pre post 0 false) ⊗ (listObj o (segment d pre post 1 false) ⊗
        (listObj o (segment d pre post 2 false) ⊗ listObj o X)) ⟶ listObj o (pre ++ X) :=
  _ ◁ (_ ◁ (appIso o _ X).inv ≫ (appIso o _ _).inv) ≫ (appIso o _ _).inv ≫
    layerMap o (layerPath_lead hd X)

/-- It passes what happens to the window and the factors to its right. -/
theorem leadMap_naturality (hd : ∀ a ∈ pre, d a < 3) {X Y : List L}
    (g : listObj o X ⟶ listObj o Y) :
    listObj o (segment d pre post 0 false) ◁ listObj o (segment d pre post 1 false) ◁
        listObj o (segment d pre post 2 false) ◁ g ≫ leadMap o hd Y =
      leadMap o hd X ≫ listWhiskerLeft o pre g := by
  let P := fun b => segment d pre post b false
  have hP : LayerPath d (P 0 ++ (P 1 ++ P 2)) pre := by
    simpa [P] using layerPath_segments (post := post) false hd
  have h3 : ∀ X : List L, layerMap o (layerPath_lead (post := post) hd X) =
      (castIso o (show P 0 ++ (P 1 ++ (P 2 ++ X)) = (P 0 ++ (P 1 ++ P 2)) ++ X by simp)).hom ≫
        layerMap o (hP.append_right X) := fun X => by
    rw [← layerMap_of_eq o (h := LayerPath.of_filter_eq fun i => by simp [P]),
      layerMap_trans]
  have hx : layerMap o (hP.append_right X) ≫ listWhiskerLeft o pre g =
      listWhiskerLeft o (P 0 ++ (P 1 ++ P 2)) g ≫ layerMap o (hP.append_right Y) := by
    rw [layerMap_append_right o X hP, layerMap_append_right o Y hP, listWhiskerLeft_eq,
      listWhiskerLeft_eq]
    simp [whisker_exchange_assoc]
  have hl : ∀ (Q : List L) {U V : List L} (f : listObj o U ⟶ listObj o V),
      listObj o Q ◁ f ≫ (appIso o Q V).inv = (appIso o Q U).inv ≫ listWhiskerLeft o Q f :=
    fun Q U V f => by rw [listWhiskerLeft_eq, Iso.inv_hom_id_assoc]
  have hc : ∀ {U V U' V' : List L} (e : U = U') (e' : V = V') (f : listObj o U ⟶ listObj o V)
      (f' : listObj o U' ⟶ listObj o V'),
      f ≫ (castIso o e').hom = (castIso o e).hom ≫ f' →
      ∀ {Z} (z : listObj o V' ⟶ Z), f ≫ (castIso o e').hom ≫ z = (castIso o e).hom ≫ f' ≫ z :=
    fun e e' f f' h _ z => by rw [← Category.assoc, h, Category.assoc]
  simp only [leadMap, h3, Category.assoc, hx]
  simp only [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc, hl]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc, hl]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hl (segment d pre post 0 false)]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (hc _ _ _ _ ?_ _)))
  rw [listWhiskerLeft_append o (P 0) (P 1 ++ P 2), listWhiskerLeft_append o (P 1) (P 2)]
  simp [listWhiskerLeft_comp, listWhiskerLeft_castIso]
  rfl

/-- A layered reordering passes morphisms of the factors. -/
theorem mapList_layerMap {L₁ : Type*} {o₁ o₁' : L₁ → D} (φ : ∀ x, o₁ x ⟶ o₁' x) {d₁ : L₁ → ℕ}
    {l m : List L₁} (h : LayerPath d₁ l m) :
    mapList o₁ φ l ≫ layerMap o₁' h = layerMap o₁ h ≫ mapList o₁ φ m := by
  obtain ⟨w, hw, rfl⟩ := id h
  rw [layerMap_eq o₁' h hw rfl, layerMap_eq o₁ h hw rfl]
  simpa [braidTo] using braidMap_naturality o₁ φ w l

/-- The three rests to the right of a window. -/
abbrev rightRests : List Strand :=
  [.rest 0 true, .rest 1 true, .rest 2 true]

/-- The rests to the right of the window, brought to the order of the sweep. -/
def tailMap (hd : ∀ a ∈ post, d a < 3) :
    listObj (rowObj o d pre post lab) rightRests ⟶ listObj o post :=
  (spreadIso o d pre post lab rightRests).hom ≫
    layerMap o (layerPath_segments (pre := pre) (post := post) true hd)

/-- A rest in front of a row. -/
theorem spreadIso_rest_layerMap (b : Fin 3) (r : Bool) (row : List Strand) {m : List L}
    (hx : LayerPath d (flatMap' (rowLabels d pre post lab) row) m)
    (h : LayerPath d (flatMap' (rowLabels d pre post lab) (.rest b r :: row))
      (segment d pre post b r ++ m)) :
    (spreadIso o d pre post lab (.rest b r :: row)).hom ≫ layerMap o h =
      listObj o (segment d pre post b r) ◁
          ((spreadIso o d pre post lab row).hom ≫ layerMap o hx) ≫
        (appIso o (segment d pre post b r) m).inv := by
  refine (congrArg₂ (· ≫ ·) (spreadIso_rest o d pre post lab b r row)
    ((layerMap_append_left o (segment d pre post b r) hx h).trans
      (listWhiskerLeft_eq o _ _))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rfl

omit [BraidedCategory D] in
/-- Twelve objects in front of two morphisms in turn. -/
theorem whisker_twelve (A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ Aᵢ Aⱼ : D) {X Y Z : D} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    A₀ ◁ A₁ ◁ A₂ ◁ A₃ ◁ A₄ ◁ A₅ ◁ A₆ ◁ A₇ ◁ A₈ ◁ A₉ ◁ Aᵢ ◁ Aⱼ ◁ f ≫
        A₀ ◁ A₁ ◁ A₂ ◁ A₃ ◁ A₄ ◁ A₅ ◁ A₆ ◁ A₇ ◁ A₈ ◁ A₉ ◁ Aᵢ ◁ Aⱼ ◁ g =
      A₀ ◁ A₁ ◁ A₂ ◁ A₃ ◁ A₄ ◁ A₅ ◁ A₆ ◁ A₇ ◁ A₈ ◁ A₉ ◁ Aᵢ ◁ Aⱼ ◁ (f ≫ g) := by
  simp

omit [MonoidalCategory D] [BraidedCategory D] in
/-- A picture carried along two reorderings in turn. -/
theorem carried_square {A₀ A₁ A₂ B₀ B₁ B₂ : D} {P : A₀ ⟶ B₀} {σ : B₀ ⟶ B₁} {σ' : A₀ ⟶ A₁}
    {T : A₁ ⟶ B₁} {θ : B₁ ⟶ B₂} {θ' : A₁ ⟶ A₂} {W : A₂ ⟶ B₂} {p : B₀ ⟶ B₂} {q : A₀ ⟶ A₂}
    (hp : p = σ ≫ θ) (hq : q = σ' ≫ θ') (h : P ≫ σ = σ' ≫ T) (h' : T ≫ θ = θ' ≫ W) :
    P ≫ p = q ≫ W := by
  rw [hp, hq, reassoc_of% h, h', Category.assoc]

omit [BraidedCategory D] in
/-- A square behind three objects, then one beside it. -/
theorem square_behind (A B X : D) {S S' T T' U U' : D} {g : S ⟶ S'} {g' : T ⟶ T'} {t : S ⟶ T}
    {t' : S' ⟶ T'} {l : A ⊗ (B ⊗ (X ⊗ T)) ⟶ U} {l' : A ⊗ (B ⊗ (X ⊗ T')) ⟶ U'} {w : U ⟶ U'}
    (h : t ≫ g' = g ≫ t') (hn : A ◁ B ◁ X ◁ g' ≫ l' = l ≫ w) :
    A ◁ B ◁ X ◁ g ≫ A ◁ B ◁ X ◁ t' ≫ l' = (A ◁ B ◁ X ◁ t ≫ l) ≫ w := by
  rw [Category.assoc, ← hn]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp, h]

variable (hpre : ∀ a ∈ pre, d a < 3) (hpost : ∀ a ∈ post, d a < 3)

include hpre hpost

/-- A row in the order of the sweep, with its factors brought to the order of the row. -/
theorem spreadIso_layerMap (W : List Strand) (hW : ∀ s ∈ W, rowLabels d pre post lab s = [lab s])
    (h : LayerPath d (flatMap' (rowLabels d pre post lab) (runRow W)) (pre ++ (W.map lab ++ post)))
    (τ : listObj (rowObj o d pre post lab) (W ++ rightRests) ⟶
      listObj o (W.map lab ++ post))
    (hτ : ∀ h' : LayerPath d
        (flatMap' (rowLabels d pre post lab) (W ++ rightRests))
        (W.map lab ++ post),
      (spreadIso o d pre post lab (W ++ rightRests)).hom ≫
        layerMap o h' = τ) :
    (spreadIso o d pre post lab (runRow W)).hom ≫ layerMap o h =
      listObj o (segment d pre post 0 false) ◁ listObj o (segment d pre post 1 false) ◁
        listObj o (segment d pre post 2 false) ◁ τ ≫ leadMap o hpre (W.map lab ++ post) := by
  have e : flatMap' (rowLabels d pre post lab) (W ++ rightRests) =
      W.map lab ++ (segment d pre post 0 true ++ (segment d pre post 1 true ++
        (segment d pre post 2 true ++ []))) := by
    clear h τ hτ
    induction W with
    | nil => rfl
    | cons x W ih =>
      show rowLabels d pre post lab x ++ flatMap' _ (W ++ rightRests) = _
      rw [hW x (List.mem_cons_self ..), ih fun z hz => hW z (List.mem_cons_of_mem x hz)]
      rfl
  have h' : LayerPath d
      (flatMap' (rowLabels d pre post lab) (W ++ rightRests))
      (W.map lab ++ post) := by
    rw [e]; exact (layerPath_segments (pre := pre) (post := post) true hpost).append_left _
  let P := fun b => segment d pre post b false
  have hQ : LayerPath d (P 2 ++ flatMap' (rowLabels d pre post lab)
      (W ++ rightRests)) (P 2 ++ (W.map lab ++ post)) :=
    h'.append_left _
  have h₂ := spreadIso_rest_layerMap o lab 2 false (W ++ rightRests) h' hQ
  have h₁ := spreadIso_rest_layerMap o lab 1 false (.rest 2 false :: (W ++ rightRests)) hQ
    (hQ.append_left (P 1))
  have h₀ := spreadIso_rest_layerMap o lab 0 false
    (.rest 1 false :: .rest 2 false :: (W ++ rightRests)) (hQ.append_left (P 1))
    ((hQ.append_left (P 1)).append_left (P 0))
  refine Eq.trans (congrArg ((spreadIso o d pre post lab (runRow W)).hom ≫ ·)
    (layerMap_trans o ((hQ.append_left (P 1)).append_left (P 0))
      (layerPath_lead hpre _) h).symm) ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (h₀.trans (congrArg
    (fun z => _ ◁ z ≫ _) (h₁.trans (congrArg (fun z => _ ◁ z ≫ _) (h₂.trans (congrArg
      (fun z => _ ◁ z ≫ _) (hτ h'))))))))).trans ?_
  have key : ∀ {A B X₀ X₁ X₂ X₃ X₄ X₅ : D} (c : X₀ ⟶ X₁) (e₂ : X₁ ⟶ X₂)
      (e₁ : B ⊗ X₂ ⟶ X₃) (e₀ : A ⊗ X₃ ⟶ X₄) (q : X₄ ⟶ X₅),
      (A ◁ (B ◁ (c ≫ e₂) ≫ e₁) ≫ e₀) ≫ q = A ◁ B ◁ c ≫ A ◁ (B ◁ e₂ ≫ e₁) ≫ e₀ ≫ q := by
    simp
  exact key _ _ _ _ _

theorem spreadIso_windowStart
    (h : LayerPath d (flatMap' (rowLabels d pre post lab) runStartRow)
      (pre ++ (windowStart.map lab ++ post))) :
    (spreadIso o d pre post lab runStartRow).hom ≫ layerMap o h =
      listObj o (segment d pre post 0 false) ◁ listObj o (segment d pre post 1 false) ◁
        listObj o (segment d pre post 2 false) ◁
          (o (lab (.old 0)) ◁ o (lab (.old 1)) ◁ o (lab (.old 3)) ◁ o (lab (.slot false)) ◁
            o (lab (.old 2)) ◁ o (lab (.old 4)) ◁ o (lab (.old 5)) ◁ o (lab (.old 7)) ◁
            o (lab (.slot true)) ◁ o (lab (.old 6)) ◁ o (lab (.old 8)) ◁ o (lab (.old 9)) ◁
              tailMap o lab hpost) ≫
        leadMap o hpre (windowStart.map lab ++ post) := by
  refine spreadIso_layerMap o lab hpre hpost windowStart (by simp [windowStart, rowLabels]) h _
    fun h' => ?_
  refine (congrArg₂ (· ≫ ·) ?_ (layerMap_append_left o (windowStart.map lab)
    (layerPath_segments (pre := pre) (post := post) true hpost) h')).trans (whisker_twelve ..)
  simp only [windowStart, List.cons_append, List.nil_append, spreadIso_old, spreadIso_slot]
  rfl

theorem spreadIso_windowEnd
    (h : LayerPath d (flatMap' (rowLabels d pre post lab) (runLetterRow 8))
      (pre ++ (windowEnd.map lab ++ post))) :
    (spreadIso o d pre post lab (runLetterRow 8)).hom ≫ layerMap o h =
      listObj o (segment d pre post 0 false) ◁ listObj o (segment d pre post 1 false) ◁
        listObj o (segment d pre post 2 false) ◁
          (o (lab (.new 7 true)) ◁ o (lab (.new 2 false)) ◁ o (lab (.old 7)) ◁
            o (lab (.slot true)) ◁ o (lab (.new 8 false)) ◁ o (lab (.new 8 true)) ◁
            o (lab (.new 6 true)) ◁ o (lab (.new 6 false)) ◁ o (lab (.slot false)) ◁
            o (lab (.old 2)) ◁ o (lab (.new 3 false)) ◁ o (lab (.new 5 true)) ◁
              tailMap o lab hpost) ≫
        leadMap o hpre (windowEnd.map lab ++ post) := by
  refine spreadIso_layerMap o lab hpre hpost windowEnd (by simp [windowEnd, rowLabels]) h _
    fun h' => ?_
  refine (congrArg₂ (· ≫ ·) ?_ (layerMap_append_left o (windowEnd.map lab)
    (layerPath_segments (pre := pre) (post := post) true hpost) h')).trans (whisker_twelve ..)
  simp only [windowEnd, List.cons_append, List.nil_append, spreadIso_old, spreadIso_slot,
    spreadIso_new]
  rfl

omit hpre hpost in
/-- Between the picture order and the order of the sweep, strands and factors. -/
theorem spreadIso_braidTo {l m : List Strand} (key : Strand → ℕ)
    (e : braidList (sortWord key l m) l = m)
    (hw : IsLayered blockDepth (sortWord key l m) l = true)
    (hlab : ∀ s ∈ l, ∀ t ∈ rowLabels d pre post lab s, d t = blockDepth s) {n : List L}
    (hl : LayerPath d (flatMap' (rowLabels d pre post lab) l) n)
    (hm : LayerPath d (flatMap' (rowLabels d pre post lab) m) n) :
    (spreadIso o d pre post lab l).hom ≫ layerMap o hl =
      braidTo (rowObj o d pre post lab) (sortWord key l m) e ≫
        (spreadIso o d pre post lab m).hom ≫ layerMap o hm := by
  let E := rowLabels d pre post lab
  have hp : LayerPath blockDepth l m := ⟨_, hw, e⟩
  have hE : LayerPath d (flatMap' E l) (flatMap' E m) :=
    ⟨expandWord E (sortWord key l m) l, isLayered_expandWord E blockDepth _ l hw hlab,
      (congrArg Sigma.fst (braidMap_expandWord o E _ l)).trans (congrArg (flatMap' E) e)⟩
  rw [← layerMap_eq (rowObj o d pre post lab) hp hw e, ← layerMap_trans o hE hm hl,
    spreadIso_hom_eq, spreadIso_hom_eq]
  simp only [Category.assoc]
  rw [reassoc_of% flatIso_layerMap o E blockDepth hp hlab hE,
    reassoc_of% mapList_layerMap (fun s => (strandIso o d pre post lab s).hom) hp]

omit hpre hpost in
/-- The factors of the strands in the window have the depth of their block. -/
theorem depth_rowLabels {l : List Strand} (hlab : ∀ s ∈ windowStart ++ windowEnd,
      d (lab s) = blockDepth s)
    (hl : ∀ s ∈ l, s ∈ windowStart ++ windowEnd ∨ ∃ b r, s = .rest b r) :
    ∀ s ∈ l, ∀ t ∈ rowLabels d pre post lab s, d t = blockDepth s := by
  intro s hs t ht
  rcases s with ⟨b, r⟩ | b | n | ⟨m, b⟩
  · simp [rowLabels, segment, blockDepth] at ht ⊢; exact ht.2
  all_goals
    obtain h | ⟨b', r', h⟩ := hl _ hs
    · obtain rfl := List.mem_singleton.1 ht; exact hlab _ h
    · simp at h

/-- **The picture of a letter with segments as rests is the programme of the window** between the
other factors of the row. -/
theorem letterPicture_layerMap
    (hlab : ∀ s ∈ windowStart ++ windowEnd, d (lab s) = blockDepth s)
    (hS : LayerPath d (flatMap' (rowLabels d pre post lab) startRow)
      (pre ++ (windowStart.map lab ++ post)))
    (hE : LayerPath d (flatMap' (rowLabels d pre post lab) (letterRow 8))
      (pre ++ (windowEnd.map lab ++ post)))
    (f₀ : o (lab (.new 0 false)) ⊗ o (lab (.new 0 true)) ⟶ o (lab (.old 4)) ⊗ o (lab (.old 6)))
    (f₁ : o (lab (.new 1 true)) ⊗ o (lab (.new 1 false)) ⟶ o (lab (.old 3)) ⊗ o (lab (.old 5)))
    (f₂ : o (lab (.new 2 true)) ⊗ o (lab (.new 2 false)) ⟶
      o (lab (.old 1)) ⊗ o (lab (.new 1 true)))
    (f₃ : o (lab (.new 3 false)) ⊗ o (lab (.new 3 true)) ⟶
      o (lab (.new 0 true)) ⊗ o (lab (.old 8)))
    (f₄ : o (lab (.new 4 true)) ⊗ o (lab (.new 4 false)) ⟶
      o (lab (.new 0 false)) ⊗ o (lab (.new 1 false)))
    (f₅ : o (lab (.new 5 false)) ⊗ o (lab (.new 5 true)) ⟶
      o (lab (.new 3 true)) ⊗ o (lab (.old 9)))
    (f₆ : o (lab (.new 6 true)) ⊗ o (lab (.new 6 false)) ⟶
      o (lab (.new 4 false)) ⊗ o (lab (.new 5 false)))
    (f₇ : o (lab (.new 7 true)) ⊗ o (lab (.new 7 false)) ⟶
      o (lab (.old 0)) ⊗ o (lab (.new 2 true)))
    (f₈ : o (lab (.new 8 false)) ⊗ o (lab (.new 8 true)) ⟶
      o (lab (.new 7 false)) ⊗ o (lab (.new 4 true))) :
    letterPicture (rowObj o d pre post lab) f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ ≫
        (spreadIso o d pre post lab startRow).hom ≫ layerMap o hS =
      (spreadIso o d pre post lab (letterRow 8)).hom ≫ layerMap o hE ≫
        listWhiskerLeft o pre (a := windowEnd.map lab ++ post) (b := windowStart.map lab ++ post)
          (flipProgramme (NeutralBraiding.ofBraided D) f₂ f₃ f₄ f₅ f₆ f₇ f₈ trivial trivial trivial
              trivial (listObj o post) ≫
            saddleProgramme (NeutralBraiding.ofBraided D) f₀ f₁ trivial trivial trivial trivial
              (listObj o post)) := by
  have dS := depth_rowLabels (pre := pre) (post := post) lab hlab (l := startRow)
    (by decide +kernel)
  have dE := depth_rowLabels (pre := pre) (post := post) lab hlab (l := letterRow 8)
    (by decide +kernel)
  have hS' : LayerPath d (flatMap' (rowLabels d pre post lab) runStartRow)
      (pre ++ (windowStart.map lab ++ post)) :=
    ((((layerPath_segments (pre := pre) (post := post) true hpost).append_left
      (windowStart.map lab)).append_left _).append_left _).append_left _ |>.trans
        (layerPath_lead (post := post) hpre _)
  have hE' : LayerPath d (flatMap' (rowLabels d pre post lab) (runLetterRow 8))
      (pre ++ (windowEnd.map lab ++ post)) :=
    ((((layerPath_segments (pre := pre) (post := post) true hpost).append_left
      (windowEnd.map lab)).append_left _).append_left _).append_left _ |>.trans
        (layerPath_lead (post := post) hpre _)
  refine (carried_square (spreadIso_braidTo o lab (startRow.idxOf ·) (by decide +kernel)
      (by decide +kernel) dS hS hS')
    (spreadIso_braidTo o lab ((letterRow 8).idxOf ·) (by decide +kernel)
      (by decide +kernel) dE hE hE')
    (letterPicture_programme _ f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈) ?_).trans (Category.assoc _ _ _)
  refine ((congrArg (_ ≫ ·) (spreadIso_windowStart o lab hpre hpost _)).trans ?_).trans
    (congrArg (· ≫ _) (spreadIso_windowEnd o lab hpre hpost _).symm)
  exact square_behind _ _ _
    (comp_square (flipProgramme_naturality _ _ _ _ _ _ _ _ _ _ _ _ _)
      (saddleProgramme_naturality _ _ _ _ _ _ _ _))
    (leadMap_naturality o hpre (X := windowEnd.map lab ++ post)
      (Y := windowStart.map lab ++ post) _)

/-- **The picture of a letter run backwards with segments as rests is the programme of the window
run backwards** between the other factors of the row. -/
theorem letterPictureBack_layerMap
    (hlab : ∀ s ∈ windowStart ++ windowEnd, d (lab s) = blockDepth s)
    (hS : LayerPath d (flatMap' (rowLabels d pre post lab) startRow)
      (pre ++ (windowStart.map lab ++ post)))
    (hE : LayerPath d (flatMap' (rowLabels d pre post lab) (letterRow 8))
      (pre ++ (windowEnd.map lab ++ post)))
    (g₀ : o (lab (.old 4)) ⊗ o (lab (.old 6)) ⟶ o (lab (.new 0 false)) ⊗ o (lab (.new 0 true)))
    (g₁ : o (lab (.old 3)) ⊗ o (lab (.old 5)) ⟶ o (lab (.new 1 true)) ⊗ o (lab (.new 1 false)))
    (g₂ : o (lab (.old 1)) ⊗ o (lab (.new 1 true)) ⟶
      o (lab (.new 2 true)) ⊗ o (lab (.new 2 false)))
    (g₃ : o (lab (.new 0 true)) ⊗ o (lab (.old 8)) ⟶
      o (lab (.new 3 false)) ⊗ o (lab (.new 3 true)))
    (g₄ : o (lab (.new 0 false)) ⊗ o (lab (.new 1 false)) ⟶
      o (lab (.new 4 true)) ⊗ o (lab (.new 4 false)))
    (g₅ : o (lab (.new 3 true)) ⊗ o (lab (.old 9)) ⟶
      o (lab (.new 5 false)) ⊗ o (lab (.new 5 true)))
    (g₆ : o (lab (.new 4 false)) ⊗ o (lab (.new 5 false)) ⟶
      o (lab (.new 6 true)) ⊗ o (lab (.new 6 false)))
    (g₇ : o (lab (.old 0)) ⊗ o (lab (.new 2 true)) ⟶
      o (lab (.new 7 true)) ⊗ o (lab (.new 7 false)))
    (g₈ : o (lab (.new 7 false)) ⊗ o (lab (.new 4 true)) ⟶
      o (lab (.new 8 false)) ⊗ o (lab (.new 8 true))) :
    letterPictureBack (rowObj o d pre post lab) g₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ ≫
        (spreadIso o d pre post lab (letterRow 8)).hom ≫ layerMap o hE =
      (spreadIso o d pre post lab startRow).hom ≫ layerMap o hS ≫
        listWhiskerLeft o pre (a := windowStart.map lab ++ post) (b := windowEnd.map lab ++ post)
          (saddleProgrammeBack (NeutralBraiding.ofBraided D) g₀ g₁ trivial trivial trivial trivial
              (listObj o post) ≫
            flipProgrammeBack (NeutralBraiding.ofBraided D) g₂ g₃ g₄ g₅ g₆ g₇ g₈ trivial trivial
              trivial trivial (listObj o post)) := by
  have dS := depth_rowLabels (pre := pre) (post := post) lab hlab (l := startRow)
    (by decide +kernel)
  have dE := depth_rowLabels (pre := pre) (post := post) lab hlab (l := letterRow 8)
    (by decide +kernel)
  have hS' : LayerPath d (flatMap' (rowLabels d pre post lab) runStartRow)
      (pre ++ (windowStart.map lab ++ post)) :=
    ((((layerPath_segments (pre := pre) (post := post) true hpost).append_left
      (windowStart.map lab)).append_left _).append_left _).append_left _ |>.trans
        (layerPath_lead (post := post) hpre _)
  have hE' : LayerPath d (flatMap' (rowLabels d pre post lab) (runLetterRow 8))
      (pre ++ (windowEnd.map lab ++ post)) :=
    ((((layerPath_segments (pre := pre) (post := post) true hpost).append_left
      (windowEnd.map lab)).append_left _).append_left _).append_left _ |>.trans
        (layerPath_lead (post := post) hpre _)
  refine (carried_square (spreadIso_braidTo o lab ((letterRow 8).idxOf ·) (by decide +kernel)
      (by decide +kernel) dE hE hE')
    (spreadIso_braidTo o lab (startRow.idxOf ·) (by decide +kernel) (by decide +kernel) dS hS hS')
    (letterPictureBack_programme _ g₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈) ?_).trans (Category.assoc _ _ _)
  refine ((congrArg (_ ≫ ·) (spreadIso_windowEnd o lab hpre hpost _)).trans ?_).trans
    (congrArg (· ≫ _) (spreadIso_windowStart o lab hpre hpost _).symm)
  exact square_behind _ _ _
    (comp_square (saddleProgrammeBack_naturality _ _ _ _ _ _ _ _)
      (flipProgrammeBack_naturality _ _ _ _ _ _ _ _ _ _ _ _ _))
    (leadMap_naturality o hpre (X := windowStart.map lab ++ post)
      (Y := windowEnd.map lab ++ post) _)

end DefectTQFT.BookPicture

end
