/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.BookMap
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CrossInverse
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.StaticPage

/-!
# A crossing in the contraction of a page

The programme of a crossing acts on a window of a row, and the contraction of the row is that of
the window followed by that of what comes after it.  So the programme, applied before the
contraction, gives the contraction of the crossed row followed by the crossing of what the slots
leave behind, up to the loops of the nine flips.

## Main definitions

* `DefectTQFT.BookPage.restMap`: the contraction from a corner of a row on.
* `DefectTQFT.BookPage.crossLegs`: the crossing of what a row leaves behind.
* `DefectTQFT.BookPage.rowDims`, `rowDimsBack`: the loops of a crossing in a row.

## Main results

* `DefectTQFT.BookPage.crossPage_pageMap`, `DefectTQFT.BookPage.crossPageBack_pageMap`.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

section Coherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A contraction behind two objects that are left in front. -/
def frontTwo (Z W : C) {Q X P R' R : C} (T : Q ⊗ R' ⟶ (X ⊗ P) ⊗ R) :
    (Z ⊗ (W ⊗ Q)) ⊗ R' ⟶ ((Z ⊗ (W ⊗ X)) ⊗ P) ⊗ R :=
  (α_ Z (W ⊗ Q) R').hom ≫ Z ◁ (α_ W Q R').hom ≫
    Z ◁ (W ◁ T ≫ (α_ W (X ⊗ P) R).inv ≫ (α_ W X P).inv ▷ R) ≫
      (α_ Z ((W ⊗ X) ⊗ P) R).inv ≫ (α_ Z (W ⊗ X) P).inv ▷ R

/-- A composite of three contractions beside the two objects they leave is one contraction and
what follows behind them. -/
theorem comp_frontTwo {Z W Q X P R' R A₀ A₁ A₂ A₃ A₄ : C} (g₁ : A₀ ⟶ A₁) (s₁ : A₁ ⟶ Z ⊗ A₂)
    (g₂ : A₂ ⟶ A₃) (s₂ : A₃ ⟶ W ⊗ A₄) (g₃ : A₄ ⟶ Q ⊗ R') (T : Q ⊗ R' ⟶ (X ⊗ P) ⊗ R)
    {m : A₀ ⟶ (Z ⊗ (W ⊗ Q)) ⊗ R'}
    (e : g₁ ≫ s₁ ≫ Z ◁ (g₂ ≫ s₂ ≫ W ◁ g₃) =
      m ≫ (α_ Z (W ⊗ Q) R').hom ≫ Z ◁ (α_ W Q R').hom) :
    g₁ ≫ s₁ ≫
        Z ◁ (g₂ ≫ s₂ ≫ W ◁ (g₃ ≫ T) ≫ (α_ W (X ⊗ P) R).inv ≫ (α_ W X P).inv ▷ R) ≫
          (α_ Z ((W ⊗ X) ⊗ P) R).inv ≫ (α_ Z (W ⊗ X) P).inv ▷ R =
      m ≫ frontTwo Z W T := by
  have key := e =≫ (Z ◁ (W ◁ T ≫ (α_ W (X ⊗ P) R).inv ≫ (α_ W X P).inv ▷ R) ≫
    (α_ Z ((W ⊗ X) ⊗ P) R).inv ≫ (α_ Z (W ⊗ X) P).inv ▷ R)
  simp only [frontTwo, Category.assoc, MonoidalCategory.whiskerLeft_comp] at key ⊢
  exact key

/-- What exchanges the two objects in front may do it before or after. -/
theorem whiskerRight_frontTwo {Z W Z' W' : C} (h : Z ⊗ W ⟶ W' ⊗ Z') {Q X P R' R : C}
    (T : Q ⊗ R' ⟶ (X ⊗ P) ⊗ R) :
    ((α_ Z W Q).inv ≫ h ▷ Q ≫ (α_ W' Z' Q).hom) ▷ R' ≫ frontTwo W' Z' T =
      frontTwo Z W T ≫ ((α_ Z W X).inv ≫ h ▷ X ≫ (α_ W' Z' X).hom) ▷ P ▷ R := by
  calc _ = 𝟙 _ ⊗≫ (h ▷ (Q ⊗ R') ≫ (W' ⊗ Z') ◁ T) ⊗≫ 𝟙 _ := by
        simp only [frontTwo]; monoidal
    _ = 𝟙 _ ⊗≫ ((Z ⊗ W) ◁ T ≫ h ▷ ((X ⊗ P) ⊗ R)) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by simp only [frontTwo]; monoidal

/-- One step in front of a contraction of a row. -/
theorem whiskerLeft_slotStep {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {Z U V A A' A₁ A₁' B B' X X' P R : C}
    {dd : k} {F : U ⊗ A' ⟶ U ⊗ A} {g : U ⊗ A ⟶ A₁} {g' : U ⊗ A' ⟶ A₁'} {F₁ : A₁' ⟶ A₁}
    (hg : F ≫ g = g' ≫ F₁) {cm : B' ⟶ B} {s : A₁ ⟶ Z ⊗ (V ⊗ B)} {s' : A₁' ⟶ Z ⊗ (V ⊗ B')}
    (hs : F₁ ≫ s = s' ≫ Z ◁ (V ◁ cm))
    {T : V ⊗ B ⟶ (X ⊗ P) ⊗ R} {T' : V ⊗ B' ⟶ (X' ⊗ P) ⊗ R} {x : X ⟶ X'}
    (ih : V ◁ cm ≫ T ≫ x ▷ P ▷ R = dd • T') :
    F ≫ (g ≫ s ≫ Z ◁ T ≫ (α_ Z (X ⊗ P) R).inv ≫ (α_ Z X P).inv ▷ R) ≫
        (Z ◁ x) ▷ P ▷ R =
      dd • (g' ≫ s' ≫ Z ◁ T' ≫ (α_ Z (X' ⊗ P) R).inv ≫ (α_ Z X' P).inv ▷ R) := by
  have nat : (α_ Z (X ⊗ P) R).inv ≫ (α_ Z X P).inv ▷ R ≫ (Z ◁ x) ▷ P ▷ R =
      Z ◁ (x ▷ P ▷ R) ≫ (α_ Z (X' ⊗ P) R).inv ≫ (α_ Z X' P).inv ▷ R := by monoidal
  simp only [Category.assoc, nat]
  rw [reassoc_of% hg, reassoc_of% hs, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc (V ◁ cm), ih]
  simp

/-- One step in front of a contraction of a row, run backwards. -/
theorem whiskerLeft_slotStepBack {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {Z U V A A' A₁ A₁' B B' X X' P R : C}
    {dd : k} {F : U ⊗ A ⟶ U ⊗ A'} {g' : U ⊗ A' ⟶ A₁'} {g : U ⊗ A ⟶ A₁} {F₁ : A₁ ⟶ A₁'}
    (hg : F ≫ g' = g ≫ F₁) {cm : B ⟶ B'} {s : A₁ ⟶ Z ⊗ (V ⊗ B)} {s' : A₁' ⟶ Z ⊗ (V ⊗ B')}
    (hs : F₁ ≫ s' = s ≫ Z ◁ (V ◁ cm))
    {T : V ⊗ B ⟶ (X ⊗ P) ⊗ R} {T' : V ⊗ B' ⟶ (X' ⊗ P) ⊗ R} {x : X ⟶ X'}
    (ih : V ◁ cm ≫ T' = dd • (T ≫ x ▷ P ▷ R)) :
    F ≫ g' ≫ s' ≫ Z ◁ T' ≫ (α_ Z (X' ⊗ P) R).inv ≫ (α_ Z X' P).inv ▷ R =
      dd • ((g ≫ s ≫ Z ◁ T ≫ (α_ Z (X ⊗ P) R).inv ≫ (α_ Z X P).inv ▷ R) ≫
        (Z ◁ x) ▷ P ▷ R) := by
  have nat : (α_ Z (X ⊗ P) R).inv ≫ (α_ Z X P).inv ▷ R ≫ (Z ◁ x) ▷ P ▷ R =
      Z ◁ (x ▷ P ▷ R) ≫ (α_ Z (X' ⊗ P) R).inv ≫ (α_ Z X' P).inv ▷ R := by monoidal
  simp only [Category.assoc, nat]
  rw [reassoc_of% hg, reassoc_of% hs, ← MonoidalCategory.whiskerLeft_comp_assoc, ih]
  simp

/-- A cell in front of a contraction of a row. -/
theorem whiskerLeft_cornerStep {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {U V A B B' Y Y' : C} {dd : k}
    {φ : U ⊗ A ⟶ V} {cm : B' ⟶ B} {T : V ⊗ B ⟶ Y} {T' : V ⊗ B' ⟶ Y'} {x : Y ⟶ Y'}
    (ih : V ◁ cm ≫ T ≫ x = dd • T') :
    U ◁ (A ◁ cm) ≫ (sweep φ B ≫ T) ≫ x = dd • (sweep φ B' ≫ T') := by
  rw [Category.assoc, whiskerLeft_sweep_assoc, ih, Linear.comp_smul]

/-- The same run backwards. -/
theorem whiskerLeft_cornerStepBack {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {U V A B B' Y Y' : C} {dd : k}
    {φ : U ⊗ A ⟶ V} {cm : B ⟶ B'} {T : V ⊗ B ⟶ Y} {T' : V ⊗ B' ⟶ Y'} {x : Y ⟶ Y'}
    (ih : V ◁ cm ≫ T' = dd • (T ≫ x)) :
    U ◁ (A ◁ cm) ≫ sweep φ B' ≫ T' = dd • ((sweep φ B ≫ T) ≫ x) := by
  rw [whiskerLeft_sweep_assoc, ih, Linear.comp_smul, Category.assoc]

/-- Nothing happens before or after a contraction. -/
theorem whiskerLeft_id_step {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    {V B X P R : C} (T : V ⊗ B ⟶ (X ⊗ P) ⊗ R) :
    V ◁ 𝟙 B ≫ T ≫ 𝟙 X ▷ P ▷ R = (1 : k) • T := by
  simp

/-- The same run backwards. -/
theorem whiskerLeft_id_stepBack {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    {V B X P R : C} (T : V ⊗ B ⟶ (X ⊗ P) ⊗ R) :
    V ◁ 𝟙 B ≫ T = (1 : k) • (T ≫ 𝟙 X ▷ P ▷ R) := by
  simp

end Coherence

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (d : ι → G) (r : Rim G) (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a))

/-- The moved object of a slot. -/
abbrev slotLeft (s : Block G ι) : C := (S.action.F s.leg).obj (leftObj S c d obj s.lab)

/-- The other side of the rim. -/
abbrev farSide : C := path [col S c r.bg, col S c r.gf, col S c r.ft]

/-- **The contraction from a corner of a row on.** -/
def restMap {last : G} (u ut : G) (l : List (Block G ι)) (h : IsRowFrom d r last u ut l) (R : C) :
    path [col S c u, col S c ut] ⊗ (restRun S c d obj hobj r u ut l h).obj R ⟶
      (rowObj S (leftObj S c d obj) (legs l) ⊗ farSide S c r) ⊗ R :=
  gapMap S c u (nextGap last l) (nextLeg r l) ut (nextTop r l) h.gap_eq _ ≫
    tailMap S c d r obj hobj u ut l h R

variable {last u ut : G}

/-- One gap and one slot, then the rest. -/
theorem restMap_cons (s : Block G ι) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut (s :: l)) (R : C) :
    restMap S c d r obj hobj u ut (s :: l) h R =
      gapMap S c u s.gap s.leg ut s.top h.gap_eq _ ≫
        slotMap S c d obj hobj s.lab s.leg s.top s.behindTop _ ≫
          slotLeft S c d obj s ◁ restMap S c d r obj hobj s.leg s.behindTop l h.2.2.2 R ≫
            (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ R :=
  congrArg (_ ≫ ·) (tailMap_cons S c d r obj hobj u ut s l h R)

/-- **A window, then the rest.** -/
theorem restMap_window (a b : Block G ι) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut (a :: b :: l)) (R : C) :
    restMap S c d r obj hobj u ut (a :: b :: l) h R =
      windowMap S c d obj hobj u ut a b (nextGap last l) (nextLeg r l) (nextTop r l)
          h.isWindow.left_leg h.isWindow.middle_leg h.isWindow.right_leg _ ≫
        frontTwo (slotLeft S c d obj a) (slotLeft S c d obj b)
          (tailMap S c d r obj hobj b.leg b.behindTop l h.2.2.2.2.2.2 R) := by
  rw [restMap_cons, restMap_cons]
  exact comp_frontTwo _ _ _ _ _ _ (windowMap_eq S c d obj hobj u ut a b _ _ _ h.isWindow.left_leg
    h.isWindow.middle_leg h.isWindow.right_leg _)

/-! ### The crossing in the rest of a row -/

/-- **The crossing of what a row leaves behind.** -/
def crossLegs (hV : ∀ a, S.grading.component (d a) (leftObj S c d obj a)) (i : ℕ) (last bg : G)
    (l : List (Block G ι)) :
    rowObj S (leftObj S c d obj) (legs l) ⟶
      rowObj S (leftObj S c d obj) (legs (crossBlocks d i l last bg).1) :=
  crossHom S d (leftObj S c d obj) hV i true (legs l) ≫
    eqToHom (congrArg (rowObj S (leftObj S c d obj)) (legs_crossBlocks (d := d) last bg i l).symm)

omit [MonoidalPreadditive C] [PivotalCategoryB C] in
theorem crossLegs_cons (hV : ∀ a, S.grading.component (d a) (leftObj S c d obj a)) (i : ℕ)
    (last bg : G) (s : Block G ι) (l : List (Block G ι)) :
    crossLegs S c d obj hV (i + 1) last bg (s :: l) =
      slotLeft S c d obj s ◁ crossLegs S c d obj hV i last bg l := by
  simp only [crossLegs, MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom]
  rfl

omit [MonoidalPreadditive C] [PivotalCategoryB C] in
/-- The crossing of what a row leaves behind, then the crossing back. -/
theorem crossLegs_cancel (hV : ∀ a, S.grading.component (d a) (leftObj S c d obj a)) (i : ℕ)
    (last bg : G) (l : List (Block G ι))
    (e : crossRow d i false (legs (crossBlocks d i l last bg).1) = legs l) :
    crossLegs S c d obj hV i last bg l ≫
        crossHom S d (leftObj S c d obj) hV i false (legs (crossBlocks d i l last bg).1) ≫
          eqToHom (congrArg (rowObj S (leftObj S c d obj)) e) = 𝟙 _ := by
  have key : ∀ {r₂ : List (G × ι)} (p : crossRow d i true (legs l) = r₂)
      (q : crossRow d i false r₂ = legs l),
      eqToHom (congrArg (rowObj S (leftObj S c d obj)) p) ≫
          crossHom S d (leftObj S c d obj) hV i false r₂ ≫
            eqToHom (congrArg (rowObj S (leftObj S c d obj)) q) =
        crossHom S d (leftObj S c d obj) hV i false (crossRow d i true (legs l)) ≫
          eqToHom (congrArg (rowObj S (leftObj S c d obj))
            (crossRow_crossRow_not d i true (legs l))) := by
    rintro _ rfl _
    simp
  simp only [crossLegs, Category.assoc]
  rw [key (legs_crossBlocks (d := d) last bg i l).symm e,
    reassoc_of% crossHom_true_false d S (leftObj S c d obj) hV i (legs l)]
  simp

variable [MonoidalLinear k C] [IsSpherical C]

/-- The loops of the crossing at `i`, `i + 1` in a row, from the objects after it. -/
def rowDims : ℕ → G → G → G → List (Block G ι) → k
  | 0, u, ut, last, a :: b :: l =>
    crossDims S c (crossTetra d u ut a b (nextGap last l) (nextLeg r l) (nextTop r l))
  | i + 1, _, _, last, s :: l => rowDims i s.leg s.behindTop last l
  | _, _, _, _, _ => 1

/-- The same for the crossing run backwards. -/
def rowDimsBack : ℕ → G → G → G → List (Block G ι) → k
  | 0, u, ut, last, a :: b :: l =>
    crossDimsBack S c (crossTetra d u ut a b (nextGap last l) (nextLeg r l) (nextTop r l))
  | i + 1, _, _, last, s :: l => rowDimsBack i s.leg s.behindTop last l
  | _, _, _, _, _ => 1

variable (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (hnd : IsNonDegenerate C)
  (hV : ∀ a, S.grading.component (d a) (leftObj S c d obj a))

include hunit hnd

/-- The crossing of a window, then the rest of the row. -/
theorem crossing_window {a b : Block G ι} {u ut g q qt : G} (h : IsWindow d u ut a b g q qt)
    {R R' X : C}
    (T : path [col S c q, col S c qt] ⊗ R' ⟶ (X ⊗ farSide S c r) ⊗ R) :
    path [col S c u, col S c ut] ◁ windowProgramme S c d obj hobj h R' ≫
        (windowMap S c d obj hobj u ut a b g q qt h.left_leg h.middle_leg h.right_leg R' ≫
            frontTwo (slotLeft S c d obj a) (slotLeft S c d obj b) T) ≫
          ((α_ _ _ X).inv ≫
              holeCrossing S (S.map_component a.leg (d a.lab) _ (hV a.lab))
                  (leftObj S c d obj b.lab) b.leg ▷ X ≫
                (α_ _ _ X).hom) ▷ farSide S c r ▷ R =
      crossDims S c (crossTetra d u ut a b g q qt) •
        (windowMap S c d obj hobj u ut (crossLeft d a b) (crossRight d a b) (crossNext a q) q qt
            h.cross.left_leg h.cross.middle_leg h.cross.right_leg R' ≫
          frontTwo _ _ T) := by
  rw [Category.assoc, ← whiskerRight_frontTwo]
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ frontTwo _ _ T)
      (windowProgramme_windowMap S c d obj hobj hunit hnd h R')).trans
        (Linear.smul_comp _ _ _ _ _ _)))

/-- **The crossing in the rest of a row.** -/
theorem crossMap_restMap (R : C) : ∀ (i : ℕ) (u ut last : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l),
    path [col S c u, col S c ut] ◁ crossMap S c d obj hobj r R i u ut last l h ≫
        restMap S c d r obj hobj u ut l h R ≫
          crossLegs S c d obj hV i last r.bg l ▷ farSide S c r ▷ R =
      rowDims S c d r i u ut last l •
        restMap S c d r obj hobj u ut (crossBlocks d i l last r.bg).1 h.crossBlocks R
  | 0, u, ut, last, [a, b], h => by
    rw [restMap_window]
    refine Eq.trans ?_ ((crossing_window S c d r obj hobj hunit hnd hV h.isWindow
      (tailMap S c d r obj hobj b.leg b.behindTop [] h.2.2.2.2.2.2 R)).trans
      (congrArg (_ • ·) (restMap_window S c d r obj hobj (crossLeft d a b) (crossRight d a b) []
        (h.crossBlocks (i := 0)) R).symm))
    rw [show crossLegs S c d obj hV 0 last r.bg _ = _ from Category.comp_id _]
    rfl
  | 0, u, ut, last, a :: b :: s :: l, h => by
    rw [restMap_window]
    refine Eq.trans ?_ ((crossing_window S c d r obj hobj hunit hnd hV h.isWindow
      (tailMap S c d r obj hobj b.leg b.behindTop (s :: l) h.2.2.2.2.2.2 R)).trans
      (congrArg (_ • ·) (restMap_window S c d r obj hobj (crossLeft d a b) (crossRight d a b)
        ({ s with gap := crossNext a s.leg } :: l) (h.crossBlocks (i := 0)) R).symm))
    rw [show crossLegs S c d obj hV 0 last r.bg _ = _ from Category.comp_id _]
    rfl
  | i + 1, u, ut, last, s :: l, h => by
    rw [restMap_cons, crossLegs_cons]
    refine Eq.trans ?_ (congrArg (_ • ·) (restMap_cons S c d r obj hobj s
      (crossBlocks d i l last r.bg).1 h.crossBlocks R).symm)
    exact whiskerLeft_slotStep (whiskerLeft_gapMap S c _ _ _ _ _ _ _)
      (whiskerLeft_slotMap S c d obj hobj _ _ _ _ _)
      (crossMap_restMap R i s.leg s.behindTop last l h.2.2.2)
  | 0, u, ut, last, [], h => by
    rw [show crossLegs S c d obj hV _ last r.bg _ = 𝟙 _ from Category.id_comp _]
    exact whiskerLeft_id_step _
  | 0, u, ut, last, [_], h => by
    rw [show crossLegs S c d obj hV _ last r.bg _ = 𝟙 _ from Category.id_comp _]
    exact whiskerLeft_id_step _
  | i + 1, u, ut, last, [], h => by
    rw [show crossLegs S c d obj hV _ last r.bg _ = 𝟙 _ from Category.id_comp _]
    exact whiskerLeft_id_step _

/-- The crossing of a window run backwards, then the rest of the row. -/
theorem crossingBack_window {a b : Block G ι} {u ut g q qt : G} (h : IsWindow d u ut a b g q qt)
    {R R' X : C}
    (T : path [col S c q, col S c qt] ⊗ R' ⟶ (X ⊗ farSide S c r) ⊗ R) :
    path [col S c u, col S c ut] ◁ windowProgrammeBack S c d obj hobj h R' ≫
        windowMap S c d obj hobj u ut (crossLeft d a b) (crossRight d a b) (crossNext a q) q qt
            h.cross.left_leg h.cross.middle_leg h.cross.right_leg R' ≫
          frontTwo _ _ T =
      crossDimsBack S c (crossTetra d u ut a b g q qt) •
        ((windowMap S c d obj hobj u ut a b g q qt h.left_leg h.middle_leg h.right_leg R' ≫
            frontTwo (slotLeft S c d obj a) (slotLeft S c d obj b) T) ≫
          ((α_ _ _ X).inv ≫
              holeCrossing S (S.map_component a.leg (d a.lab) _ (hV a.lab))
                  (leftObj S c d obj b.lab) b.leg ▷ X ≫
                (α_ _ _ X).hom) ▷ farSide S c r ▷ R) := by
  rw [Category.assoc, ← whiskerRight_frontTwo]
  exact ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ frontTwo _ _ T)
      (windowProgrammeBack_windowMap S c d obj hobj hunit hnd h R')).trans
        (Linear.smul_comp _ _ _ _ _ _))).trans (congrArg (_ • ·) (Category.assoc _ _ _))

/-- **The crossing run backwards in the rest of a row.** -/
theorem crossMapBack_restMap (R : C) : ∀ (i : ℕ) (u ut last : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l),
    path [col S c u, col S c ut] ◁ crossMapBack S c d obj hobj r R i u ut last l h ≫
        restMap S c d r obj hobj u ut (crossBlocks d i l last r.bg).1 h.crossBlocks R =
      rowDimsBack S c d r i u ut last l •
        (restMap S c d r obj hobj u ut l h R ≫
          crossLegs S c d obj hV i last r.bg l ▷ farSide S c r ▷ R)
  | 0, u, ut, last, [a, b], h => by
    rw [restMap_window]
    refine (congrArg (_ ≫ ·) (restMap_window S c d r obj hobj (crossLeft d a b) (crossRight d a b) []
        (h.crossBlocks (i := 0)) R)).trans
      ((crossingBack_window S c d r obj hobj hunit hnd hV h.isWindow
        (tailMap S c d r obj hobj b.leg b.behindTop [] h.2.2.2.2.2.2 R)).trans ?_)
    rw [show crossLegs S c d obj hV 0 last r.bg _ = _ from Category.comp_id _]
    rfl
  | 0, u, ut, last, a :: b :: s :: l, h => by
    rw [restMap_window]
    refine (congrArg (_ ≫ ·) (restMap_window S c d r obj hobj (crossLeft d a b) (crossRight d a b)
        ({ s with gap := crossNext a s.leg } :: l) (h.crossBlocks (i := 0)) R)).trans
      ((crossingBack_window S c d r obj hobj hunit hnd hV h.isWindow
        (tailMap S c d r obj hobj b.leg b.behindTop (s :: l) h.2.2.2.2.2.2 R)).trans ?_)
    rw [show crossLegs S c d obj hV 0 last r.bg _ = _ from Category.comp_id _]
    rfl
  | i + 1, u, ut, last, s :: l, h => by
    rw [restMap_cons, crossLegs_cons]
    refine (congrArg (_ ≫ ·) (restMap_cons S c d r obj hobj s
      (crossBlocks d i l last r.bg).1 (h.crossBlocks (i := i + 1)) R)).trans ?_
    exact whiskerLeft_slotStepBack (whiskerLeft_gapMap S c _ _ _ _ _ _ _)
      (whiskerLeft_slotMap S c d obj hobj _ _ _ _ _)
      (crossMapBack_restMap R i s.leg s.behindTop last l h.2.2.2)
  | 0, u, ut, last, [], h => by
    rw [show crossLegs S c d obj hV _ last r.bg _ = 𝟙 _ from Category.id_comp _]
    exact whiskerLeft_id_stepBack _
  | 0, u, ut, last, [_], h => by
    rw [show crossLegs S c d obj hV _ last r.bg _ = 𝟙 _ from Category.id_comp _]
    exact whiskerLeft_id_stepBack _
  | i + 1, u, ut, last, [], h => by
    rw [show crossLegs S c d obj hV _ last r.bg _ = 𝟙 _ from Category.id_comp _]
    exact whiskerLeft_id_stepBack _

/-! ### The crossing of a page -/

omit hunit hnd [MonoidalLinear k C] [IsSpherical C] in
/-- The left corner, then the rest of the row. -/
theorem pageMap_eq_restMap (row : Row G ι) (h : IsRow d r row) (R : C) :
    pageMap S c d r obj hobj row h R =
      sweep (before (.ofCrossed S) (riseEdge (col S c r.bw) (col S c r.bv) (col S c r.vw))
          (faceDual_mem S c h.1) [col S c r.wt]) _ ≫
        restMap S c d r obj hobj r.bw r.wt row.blocks h.2 R :=
  pageMap_eq S c d r obj hobj row h R

/-- The near side of the rim. -/
abbrev nearSide : C := path [col S c r.bv, col S c r.vw, col S c r.wt]

/-- **A crossing of a page, contracted**, is the contraction of the crossed page after the
crossing of what the slots leave behind. -/
theorem crossPage_pageMap (i : ℕ) (R : Row G ι) (h : IsRow d r R) :
    nearSide S c r ◁ crossPage d r S c obj hobj i R h ≫ pageMap S c d r obj hobj R h (𝟙_ C) ≫
        crossLegs S c d obj hV i R.last r.bg R.blocks ▷ farSide S c r ▷ 𝟙_ C =
      rowDims S c d r i r.bw r.wt R.last R.blocks •
        pageMap S c d r obj hobj (Row.cross d r i R) (h.cross i) (𝟙_ C) := by
  have key := crossMap_restMap S c d r obj hobj hunit hnd hV (𝟙_ C) i r.bw r.wt R.last R.blocks h.2
  rw [pageMap_eq_restMap, pageMap_eq_restMap]
  exact whiskerLeft_cornerStep key

/-- **A crossing of a page run backwards, contracted.** -/
theorem crossPageBack_pageMap (i : ℕ) (R : Row G ι) (h : IsRow d r R) :
    nearSide S c r ◁ crossPageBack d r S c obj hobj i R h ≫
        pageMap S c d r obj hobj (Row.cross d r i R) (h.cross i) (𝟙_ C) =
      rowDimsBack S c d r i r.bw r.wt R.last R.blocks •
        (pageMap S c d r obj hobj R h (𝟙_ C) ≫
          crossLegs S c d obj hV i R.last r.bg R.blocks ▷ farSide S c r ▷ 𝟙_ C) := by
  have key :=
    crossMapBack_restMap S c d r obj hobj hunit hnd hV (𝟙_ C) i r.bw r.wt R.last R.blocks h.2
  rw [pageMap_eq_restMap, pageMap_eq_restMap]
  exact whiskerLeft_cornerStepBack key

end DefectTQFT.BookPage

end
