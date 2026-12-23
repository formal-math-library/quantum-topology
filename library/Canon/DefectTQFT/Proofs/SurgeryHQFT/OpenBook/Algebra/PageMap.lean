/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.Page
import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.UnitBraiding

/-!
# The contraction of a page onto the moved objects of its slots

A triangle leaves a unit behind, moved by the action if it is carried.  Dropping these units the
sweep of a row becomes a map to the tensor product of the moved objects of the slots, next to the
other side of the rim, and one gap and one slot at a time it is the composite of their cells.

## Main definitions

* `DefectTQFT.BookPage.tailMap`, `DefectTQFT.BookPage.pageMap`: the contraction.

## Main results

* `DefectTQFT.BookPage.tailMap_nil`, `DefectTQFT.BookPage.tailMap_cons`,
  `DefectTQFT.BookPage.pageMap_eq`: one step at a time.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.OplaxMonoidal
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

section Steps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A Z : C} {U V W : List C}

/-- A cell before further edges leaves its unit in front of all. -/
theorem before_plain (N : NeutralBraiding C) (φ : path U ⊗ A ⟶ path V) (hA : N.mem A)
    (R : List C) :
    before N (plain φ) hA R = before N φ hA R ≫ (λ_ (path (V ++ R))).inv := by
  simp only [before, rightCell, plain, path, List.cons_append, Autonomous.appIso_cons_inv]
  monoidal

/-- A step that leaves something which a morphism sends to the unit is, after that morphism,
the step without it. -/
theorem eval_cons_unit {c : path U ⊗ A ⟶ path (Z :: V)} {φ : path U ⊗ A ⟶ path V} {e : Z ⟶ 𝟙_ C}
    (h : c ≫ e ▷ path V = φ ≫ (λ_ (path V)).inv) (r : Run V W) {F : C} (f : r.front ⟶ F) (R : C) :
    (Run.cons c r).eval R ≫ (e ▷ r.front ≫ (λ_ r.front).hom ≫ f) ▷ path W ▷ R =
      sweep φ (r.obj R) ≫ r.eval R ≫ f ▷ path W ▷ R := by
  show ((α_ (path U) A (r.obj R)).inv ≫ c ▷ r.obj R ≫ (α_ Z (path V) (r.obj R)).hom ≫
      Z ◁ r.eval R ≫ (α_ Z (r.front ⊗ path W) R).inv ≫ (α_ Z r.front (path W)).inv ▷ R) ≫ _ = _
  calc _ = 𝟙 _ ⊗≫ c ▷ r.obj R ⊗≫ (Z ◁ r.eval R ≫ e ▷ ((r.front ⊗ path W) ⊗ R)) ⊗≫
        f ▷ path W ▷ R := by
        simp only [path, Autonomous.listObj]; monoidal
    _ = 𝟙 _ ⊗≫ (c ≫ e ▷ path V) ▷ r.obj R ⊗≫ 𝟙_ C ◁ r.eval R ⊗≫ f ▷ path W ▷ R := by
        rw [whisker_exchange]; simp only [path, Autonomous.listObj]; monoidal
    _ = _ := by rw [h]; simp only [sweep, path]; monoidal

/-- A cell before further edges drops its unit. -/
theorem eval_cons_before (N : NeutralBraiding C) (φ : path U ⊗ A ⟶ path V) (hA : N.mem A)
    {R' : List C} (r : Run (V ++ R') W) {F : C} (f : r.front ⟶ F) (R : C) :
    (Run.cons (before N (plain φ) hA R') r).eval R ≫ ((λ_ r.front).hom ≫ f) ▷ path W ▷ R =
      sweep (before N φ hA R') (r.obj R) ≫ r.eval R ≫ f ▷ path W ▷ R := by
  refine Eq.trans ?_
    (eval_cons_unit (c := before N (plain φ) hA R') (e := 𝟙 (𝟙_ C)) ?_ r f R)
  · simp only [id_whiskerRight, Category.id_comp]
  · rw [before_plain]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (by simp))

/-- A step before a sweep that keeps what it leaves. -/
theorem eval_cons_comp (c : path U ⊗ A ⟶ path (Z :: V)) (r : Run V W) {F : C}
    (f : r.front ⟶ F) (R : C) :
    (Run.cons c r).eval R ≫ (Z ◁ f) ▷ path W ▷ R =
      sweep c (r.obj R) ≫ (α_ Z (path V) (r.obj R)).hom ≫
        Z ◁ (r.eval R ≫ f ▷ path W ▷ R) ≫ (α_ Z (F ⊗ path W) R).inv ≫
        (α_ Z F (path W)).inv ▷ R := by
  show ((α_ (path U) A (r.obj R)).inv ≫ c ▷ r.obj R ≫ (α_ Z (path V) (r.obj R)).hom ≫
      Z ◁ r.eval R ≫ (α_ Z (r.front ⊗ path W) R).inv ≫ (α_ Z r.front (path W)).inv ▷ R) ≫ _ = _
  simp only [sweep, path, Autonomous.listObj]
  monoidal

end Steps

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]

omit [MonoidalPreadditive C] in
/-- A carried cell leaves the moved unit, which goes to the unit. -/
theorem carry_plain (S : BraidedGCrossed k G C) {g : G} {A : C} {U V P : List C}
    (φ : path U ⊗ A ⟶ path V) (hP : S.grading.component g (path P)) :
    carry S (plain φ) hP ≫ η (S.action.F g) ▷ path (P ++ V) =
      behind P φ ≫ (λ_ (path (P ++ V))).inv := by
  rw [behind_eq]
  calc _ = (Autonomous.appIso _ P U).hom ▷ A ≫ (α_ _ _ _).hom ≫ path P ◁ φ ⊗≫
        ((S.braiding g (path P) hP (𝟙_ C)).hom ≫ η (S.action.F g) ▷ path P) ▷ path V ⊗≫
          𝟙_ C ◁ (Autonomous.appIso (fun x : C => x) P V).inv := by
        simp only [carry, carryCell, plain, Category.assoc]
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [S.braiding_unit_right]
        simp only [leftCell]
        monoidal

variable [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (d : ι → G) (r : Rim G) {last : G} (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a))

/-- The object left behind at a slot of a label. -/
def leftObj (a : ι) : C := slotObj (col S c (d a)) (col S c 1) (obj a)

/-- The two cells of a gap. -/
def gapMap (u g m ut mt : G) (h : u = m * g) (R : C) :
    path [col S c u, col S c ut] ⊗
        (triangle ((col S c u)ᘁ) (col S c m) (col S c g) ⊗
          (((triangle ((col S c mt)ᘁ) (col S c g) (col S c ut))ᘁ : C) ⊗ R)) ⟶
      path [col S c m, col S c mt] ⊗ R :=
  sweep (before (.ofCrossed S) (fallEdge (col S c u) (col S c m) (col S c g))
      (face_mem S c h) [col S c ut]) _ ≫
    sweep (behind [col S c m] (riseEdge (col S c mt) (col S c g) (col S c ut))) R

theorem gapRun_eval (u g m ut mt : G) (h : u = m * g) {W : List C}
    (rest : Run [col S c m, col S c mt] W) {F : C} (f : rest.front ⟶ F) (R : C) :
    (gapRun S c u g m ut mt h rest).eval R ≫
        ((λ_ _).hom ≫ η (S.action.F m) ▷ rest.front ≫ (λ_ _).hom ≫ f) ▷ path W ▷ R =
      gapMap S c u g m ut mt h (rest.obj R) ≫ rest.eval R ≫ f ▷ path W ▷ R :=
  (eval_cons_before (.ofCrossed S) _ _ _ _ R).trans
    ((congrArg (_ ≫ ·) (eval_cons_unit (carry_plain S _ (path_mem S c m)) rest f R)).trans
      (Category.assoc _ _ _).symm)

/-- The two cells and the object of a slot. -/
def slotMap (a : ι) (m mt bt : G) (R : C) :
    path [col S c m, col S c mt] ⊗
        (triangle ((col S c mt)ᘁ) (col S c (d a)) (col S c bt) ⊗
          (obj a ⊗ (((triangle ((col S c m)ᘁ) (col S c m) (col S c 1))ᘁ : C) ⊗ R))) ⟶
      (S.action.F m).obj (leftObj S c d obj a) ⊗ (path [col S c m, col S c bt] ⊗ R) :=
  sweep (behind [col S c m] (fallEdge (col S c mt) (col S c (d a)) (col S c bt))) _ ≫
    sweep (carry S (P := [col S c m])
      (before (.ofCrossed S) (slotCell S (col S c (d a)) (col S c 1) (obj a) (hobj a)) (hobj a)
        [col S c bt]) (path_mem S c m)) _ ≫
    (α_ _ _ _).hom ≫
    (S.action.F m).obj (leftObj S c d obj a) ◁
      sweep (before (.ofCrossed S) (riseEdge (col S c m) (col S c m) (col S c 1))
        (faceDual_mem S c (mul_one m).symm) [col S c bt]) R

/-- What a sweep of the remaining slots leaves behind, without the units. -/
def tailFront : ∀ (u ut : G) (l : List (Block G ι)) (h : IsRowFrom d r last u ut l),
    (tailRun d r S c obj hobj u ut l h).front ⟶ rowObj S (leftObj S c d obj) (legs l)
  | _, _, [], _ => η (S.action.F r.bg) ▷ _ ≫ (λ_ _).hom
  | _, _, s :: l, h => η (S.action.F s.leg) ▷ _ ≫ (λ_ _).hom ≫
      (S.action.F s.leg).obj (leftObj S c d obj s.lab) ◁
        ((λ_ _).hom ≫ (λ_ _).hom ≫ η (S.action.F (nextLeg r l)) ▷ _ ≫ (λ_ _).hom ≫
          tailFront s.leg s.behindTop l h.2.2.2)

/-- **The contraction of the remaining slots.** -/
def tailMap (u ut : G) (l : List (Block G ι)) (h : IsRowFrom d r last u ut l) (R : C) :
    path [col S c (nextLeg r l), col S c (nextTop r l)] ⊗
        (tailRun d r S c obj hobj u ut l h).obj R ⟶
      (rowObj S (leftObj S c d obj) (legs l) ⊗ path [col S c r.bg, col S c r.gf, col S c r.ft]) ⊗
        R :=
  (tailRun d r S c obj hobj u ut l h).eval R ≫ tailFront S c d r obj hobj u ut l h ▷ _ ▷ R

/-- The contraction at the right corner. -/
theorem tailMap_nil (u ut : G) (h : IsRowFrom d r last u ut []) (R : C) :
    tailMap S c d r obj hobj u ut [] h R =
      sweep (behind [col S c r.bg] (fallEdge (col S c r.gt) (col S c r.gf) (col S c r.ft))) R ≫
        (λ_ (path [col S c r.bg, col S c r.gf, col S c r.ft])).inv ▷ R := by
  refine Eq.trans ?_ ((eval_cons_unit (carry_plain S _ (path_mem S c r.bg)) (Run.nil _)
    (𝟙 (𝟙_ C)) R).trans (congrArg (_ ≫ ·) ?_))
  · exact congrArg (fun z => _ ≫ z ▷ _ ▷ R) (congrArg (_ ≫ ·) (Category.comp_id _).symm)
  · simp [Run.eval, Run.front]

/-- **The contraction one slot and one gap at a time.** -/
theorem tailMap_cons (u ut : G) (s : Block G ι) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut (s :: l)) (R : C) :
    tailMap S c d r obj hobj u ut (s :: l) h R =
      slotMap S c d obj hobj s.lab s.leg s.top s.behindTop _ ≫
        (S.action.F s.leg).obj (leftObj S c d obj s.lab) ◁
          (gapMap S c s.leg (nextGap last l) (nextLeg r l) s.behindTop (nextTop r l)
              h.2.2.2.gap_eq _ ≫
            tailMap S c d r obj hobj s.leg s.behindTop l h.2.2.2 R) ≫
        (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ R := by
  refine (eval_cons_unit (carry_plain S _ (path_mem S c s.leg)) _ _ R).trans ?_
  rw [slotMap]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ((eval_cons_comp _ _ _ R).trans (congrArg (_ ≫ ·) ?_))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (whiskerLeft_comp_assoc _ _ _ _)
  exact congrArg (fun z => _ ◁ z ≫ _)
    ((eval_cons_before (.ofCrossed S) _ _ _ _ R).trans
      (congrArg (_ ≫ ·)
        (gapRun_eval S c s.leg (nextGap last l) (nextLeg r l) s.behindTop (nextTop r l) _ _ _ R)))

/-- **The contraction of the page.** -/
def pageMap (row : Row G ι) (h : IsRow d r row) (R : C) :
    path [col S c r.bv, col S c r.vw, col S c r.wt] ⊗
        (pageRun d r S c obj hobj row h).obj R ⟶
      (rowObj S (leftObj S c d obj) (legs row.blocks) ⊗
        path [col S c r.bg, col S c r.gf, col S c r.ft]) ⊗ R :=
  (pageRun d r S c obj hobj row h).eval R ≫
    ((λ_ _).hom ≫ (λ_ _).hom ≫ η (S.action.F (nextLeg r row.blocks)) ▷ _ ≫ (λ_ _).hom ≫
      tailFront S c d r obj hobj r.bw r.wt row.blocks h.2) ▷ _ ▷ R

/-- The left corner, a gap, and the rest. -/
theorem pageMap_eq (row : Row G ι) (h : IsRow d r row) (R : C) :
    pageMap S c d r obj hobj row h R =
      sweep (before (.ofCrossed S) (riseEdge (col S c r.bw) (col S c r.bv) (col S c r.vw))
          (faceDual_mem S c h.1) [col S c r.wt]) _ ≫
        gapMap S c r.bw (nextGap row.last row.blocks) (nextLeg r row.blocks) r.wt
            (nextTop r row.blocks) h.2.gap_eq _ ≫
          tailMap S c d r obj hobj r.bw r.wt row.blocks h.2 R :=
  (eval_cons_before (.ofCrossed S) _ _ _ _ R).trans
    (congrArg (_ ≫ ·)
      (gapRun_eval S c r.bw (nextGap row.last row.blocks) (nextLeg r row.blocks) r.wt
        (nextTop r row.blocks) _ _ _ R))

end DefectTQFT.BookPage

end
