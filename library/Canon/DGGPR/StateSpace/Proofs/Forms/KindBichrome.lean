import Canon.DGGPR.StateSpace.Proofs.Forms.KindWord
import Canon.DGGPR.StateSpace.Proofs.Forms.Members
import Canon.Lemmas.DGGPR.Bichrome.Lift
import Canon.Lemmas.RibbonDiagram.DrawnParts

/-!
# Words with a colour for each red cycle are bichrome

When each label varies freely or is fixed, the drawing of a word with a colour for each red cycle is
a bichrome graph.

## Main results

* `DGGPR.mem_couponRows_linkedWord`: the coupons of a word.
* `DGGPR.arrow_blueCoupon`, `DGGPR.arrow_turnCoupon`: the colours of its coupons.
* `DGGPR.isBichrome_relabel_linkedWord`: the drawing is bichrome.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB FieldTheoryResults.DGGPR DGGPR.StateSpace
open LatticeConjectures.Skein (IsRecolouring arrow_mk_eq_of_heq mapColouring_arrow mapPt)
open DefectTQFT.RT
open RibbonDiagramB (obj couponRows ends rowIso)

universe v u

noncomputable section

namespace DGGPR

attribute [local instance] TensorCat.evaluationBraided

/-- Blue rows are blue. -/
private theorem fst_of_mem_blueRow {C : Type u} {F : C} : ∀ (n : ℕ)
    {B : FreeMonoidalCategory (C × Bool)}, (∀ a ∈ ends B, a.1 = F) →
      ∀ a ∈ ends (blueRow F n B), a.1 = F
  | 0, _, h => h
  | n + 1, B, h => fst_of_mem_blueRow n fun a ha => by
    rcases List.mem_append.1 (show a ∈ ends B ++ [(F, true)] from ha) with h' | h'
    exacts [h a h', congrArg Prod.fst (List.mem_singleton.1 h')]

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) {L R : FreeMonoidalCategory (C × Bool)}

/-- The colour of a coupon with two ends below and one above. -/
private theorem arrow_rowIso (X : C) (f : (Xᘁ : C) ⊗ X ⟶ F) :
    Arrow.mk ((rowIso (cyclePair X)).hom ≫ f ≫ (rowIso (.of (F, true))).inv) = Arrow.mk f := by
  refine congrArg Arrow.mk (?_ : (𝟙 _ ≫ (𝟙 (Xᘁ : C) ⊗ₘ 𝟙 X)) ≫ f ≫ 𝟙 F = f)
  simp

/-- The coupons of the part of a word with some cycles. -/
private theorem mem_couponRows_cycleWord (cap : RibbonDiagramB C (guideRow L R) .unit) {c : ℕ → C}
    (b : ∀ j, RibbonDiagramB C (FreeMonoidalCategory.unit.tensor L) ((cyclePair (c j)).tensor L))
    {r : List (C × Bool) × List (C × Bool) × Arrow C} : ∀ (n : ℕ)
    (P B : FreeMonoidalCategory (C × Bool)) (x : obj (blueRow F n B) ⟶ 𝟙_ C),
    r ∈ couponRows (cycleWord i cap b n P B x) →
      r ∈ couponRows cap ∨ (∃ j < n, r ∈ couponRows (b j) ∨ r = ([(c j, false), (c j, true)],
        [(F, true)], Arrow.mk (TensorCat.toRightCoendLeg i (c j)))) ∨
      r = (ends (blueRow F n B), [], Arrow.mk ((rowIso (blueRow F n B)).hom ≫ x))
  | 0, P, B, x, h => by
    simp only [cycleWord, couponRows, union_empty, empty_union, mem_union, mem_singleton_iff] at h
    rcases h with rfl | h
    · exact .inr (.inr (Prod.ext rfl (Prod.ext rfl (congrArg Arrow.mk (congrArg _
        (Category.comp_id x))))))
    · exact .inl h
  | n + 1, P, B, x, h => by
    simp only [cycleWord, levelWord, turnWord, couponRows, union_empty, empty_union, mem_union,
      mem_singleton_iff] at h
    rcases h with (h | h) | h
    · exact .inr (.inl ⟨n, n.lt_succ_self, .inl h⟩)
    · exact .inr (.inl ⟨n, n.lt_succ_self, .inr (h.trans (Prod.ext rfl (Prod.ext rfl
        (arrow_rowIso (c n) _))))⟩)
    · rcases mem_couponRows_cycleWord cap b n _ _ x h with h | ⟨j, hj, h⟩ | h
      exacts [.inl h, .inr (.inl ⟨j, hj.trans n.lt_succ_self, h⟩), .inr (.inr h)]

/-- **The coupons of a word**: those of its cap and of the graphs in its boxes, one for each cycle
and one on the blue strands. -/
theorem mem_couponRows_linkedWord (cap : RibbonDiagramB C (guideRow L R) .unit) {c : ℕ → C}
    (b : ∀ j, RibbonDiagramB C (FreeMonoidalCategory.unit.tensor L) ((cyclePair (c j)).tensor L))
    {n : ℕ} {x : obj (blueRow F n .unit) ⟶ 𝟙_ C}
    {r : List (C × Bool) × List (C × Bool) × Arrow C}
    (h : r ∈ couponRows (linkedWord i cap b n x)) :
    r ∈ couponRows cap ∨ (∃ j < n, r ∈ couponRows (b j) ∨ r = ([(c j, false), (c j, true)],
      [(F, true)], Arrow.mk (TensorCat.toRightCoendLeg i (c j)))) ∨
      r = (ends (blueRow F n .unit), [], Arrow.mk ((rowIso (blueRow F n .unit)).hom ≫ x)) :=
  mem_couponRows_cycleWord i cap b n _ _ x (by simpa [linkedWord, couponRows] using h)

end Word

open LabelColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) {J : Type}

/-- The coupon on the blue strands has one colour for all labels. -/
theorem arrow_blueCoupon {n : ℕ} (x : obj (blueRow F n .unit) ⟶ 𝟙_ C) (a : Discrete (J → C)) :
    Arrow.mk (((rowIso (blueRow (blue F) n .unit)).hom ≫ blueCoupon x ≫
      (rowIso .unit).inv).app a) =
      Arrow.mk ((rowIso (blueRow F n .unit)).hom ≫ x ≫ (rowIso .unit).inv) := by
  let G := (evaluation (Discrete (J → C)) C).obj a
  have hG : IsRecolouring G (TensorCat.familyTwist fun _ => Iso.refl (𝟭 C)) (Iso.refl (𝟭 C)) :=
    isRecolouring_evaluation a
  have hrow : ∀ (n : ℕ) (B : FreeMonoidalCategory (LabelColour J C × Bool)),
      (LatticeConjectures.Skein.mapRow G).obj (blueRow (blue F) n B) =
        blueRow F n ((LatticeConjectures.Skein.mapRow G).obj B) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun B => ih _
  have h0 := hG.obj_rowProduct (blueRow (blue F) n .unit)
  have h1 := hG.map_rowIso (blueRow (blue F) n .unit)
  rw [hrow] at h0 h1
  refine (?_ : Arrow.mk (((rowIso (blueRow (blue F) n .unit)).hom ≫ blueCoupon x ≫ 𝟙 _).app a) =
    Arrow.mk ((rowIso (blueRow F n .unit)).hom ≫ x ≫ 𝟙 _))
  rw [Category.comp_id, Category.comp_id]
  exact arrow_mk_eq_of_heq h0 rfl (heq_comp h0 (obj_blueRow a n rfl) rfl h1
    (eqToHom_comp_heq _ _))

omit [BraidedCategory C] in
/-- The coupon in the place of a little arc has the given colour for the label `G`. -/
theorem arrow_turnCoupon [Preadditive C] {A G : C} (j : J) (f : 𝟙_ C ⊗ A ⟶ ((Gᘁ : C) ⊗ G) ⊗ A)
    {a : J → C} (ha : a j = G) :
    Arrow.mk (((rowIso (FreeMonoidalCategory.unit.tensor (.of (blue A, true)))).hom ≫
      turnCoupon j f ≫ (rowIso ((cyclePair (red C j)).tensor (.of (blue A, true)))).inv).app ⟨a⟩) =
      Arrow.mk ((rowIso (FreeMonoidalCategory.unit.tensor (.of (A, true)))).hom ≫ f ≫
        (rowIso ((cyclePair G).tensor (.of (A, true)))).inv) := by
  subst ha
  exact congrArg (fun g => Arrow.mk
    ((rowIso (FreeMonoidalCategory.unit.tensor (.of (A, true)))).hom ≫ g ≫
      (rowIso ((cyclePair (a j)).tensor (.of (A, true)))).inv))
    ((dif_pos rfl).trans (Category.comp_id f))

/-- **Words with a colour for each red cycle are bichrome** when each label varies freely or is
fixed. -/
theorem isBichrome_relabel_linkedWord {κ : ℕ → J}
    {L R : FreeMonoidalCategory (LabelColour J C × Bool)}
    {cap : RibbonDiagramB (LabelColour J C) (guideRow L R) .unit}
    {b : ∀ j, RibbonDiagramB (LabelColour J C) (FreeMonoidalCategory.unit.tensor L)
      ((cyclePair (red C (κ j))).tensor L)}
    {n : ℕ} (x : obj (blueRow F n .unit) ⟶ 𝟙_ C) {s : C → J → C}
    (hs : ∀ j, (∀ X, s X j = X) ∨ ∃ P, ∀ X, s X j = P) (hcap : couponRows cap = ∅)
    (hb : ∀ j < n, ∀ r ∈ couponRows (b j),
      (∀ a ∈ r.1 ++ r.2.1, ∃ V, (relabel s).obj a.1 = BichromeColour.blue V) ∧
        ∃ f : Arrow C, ∀ X, Arrow.mk (r.2.2.hom.app ⟨s X⟩) = f)
    {A B : Boundary (LabelColour J C)} {D : Diagram A B}
    (hD : ∀ c, D.couponRow c ∈ couponRows (linkedWord (leg i) cap b n (blueCoupon x)))
    (hr : ∀ r, (∃ j, D.colouring.ribbon r = red C j) ∨ ∃ V, D.colouring.ribbon r = blue V)
    (hfree : ∀ e, D.graph.IsFree e → ∃ V, D.colouring.ribbon e.1 = blue V)
    {A' B' : Boundary (BichromeColour C)} (hA : A'.pts = mapPt (relabel s) '' A.pts)
    (hB : B'.pts = mapPt (relabel s) '' B.pts) :
    IsBichrome i (Recolour.diagram (isStrictOnObjects_relabel s) D hA hB) := by
  have hred : ∀ j, (relabel s).obj (red C j) = BichromeColour.red C ∨
      ∃ V, (relabel s).obj (red C j) = BichromeColour.blue V := fun j =>
    (hs j).imp relabel_red fun ⟨P, hP⟩ => ⟨P, relabel_red_eq_blue hP⟩
  refine ⟨fun r => ?_, fun e he => ?_, fun c : Fin D.graph.coupons => ?_⟩
  · rcases hr r with ⟨j, h⟩ | ⟨V, h⟩
    · have e := congrArg (relabel s).obj h
      exact (hred j).imp e.trans fun ⟨V, hV⟩ => ⟨V, e.trans hV⟩
    · exact .inr ⟨V, congrArg (relabel s).obj h⟩
  · obtain ⟨V, h⟩ := hfree e he
    exact ⟨V, congrArg (relabel s).obj h⟩
  have harr := mapColouring_arrow (isStrictOnObjects_relabel s) D.colouring c
  -- coupons with blue edges
  have hblue : (∀ a ∈ (D.couponRow c).1 ++ (D.couponRow c).2.1,
      ∃ V, (relabel s).obj a.1 = BichromeColour.blue V) →
      ∀ f : Arrow C, (∀ X, Arrow.mk ((D.couponRow c).2.2.hom.app ⟨s X⟩) = f) →
        (∀ top, ∀ b ∈ D.graph.legs c top, ∃ V, (relabel s).obj (D.colouring.ribbon b.1) =
          BichromeColour.blue V) ∧ ∃ f : Arrow C, ∀ X, Arrow.mk
            ((LatticeConjectures.Skein.mapColouring (isStrictOnObjects_relabel s)
              D.colouring).coupon c |>.app X) = f := fun h f hf => by
    refine ⟨fun top b hb => ?_, f, fun X => ?_⟩
    · refine h (D.colouring.ribbon b.1, D.graph.upward b !top) (List.mem_append.2 ?_)
      cases top
      exacts [.inl (List.mem_map_of_mem hb), .inr (List.mem_map_of_mem hb)]
    · exact (congrArg (fun g : Arrow (BichromeColour C) => Arrow.mk (g.hom.app X)) harr).trans
        (hf X.as)
  rcases mem_couponRows_linkedWord _ _ _ (hD c) with h | ⟨j, hj, h | h⟩ | h
  · exact (hcap.le h).elim
  · obtain ⟨h1, f, h2⟩ := hb j hj _ h
    exact .inl (hblue h1 f h2)
  · rcases hs (κ j) with hκ | ⟨P, hP⟩
    · have key : ∀ top, (D.graph.legs c top).map (fun b => ((relabel s).obj
          (D.colouring.ribbon b.1), D.graph.upward b !top)) =
            (D.legRow c top).map (Prod.map (relabel s).obj id) := fun top => by
        rw [Diagram.legRow, List.map_map]
        rfl
      refine .inr (.inl ⟨(key false).trans ?_, (key true).trans ?_, harr.trans ?_⟩)
      · rw [show D.legRow c false = _ from congrArg Prod.fst h]
        simp [relabel_red hκ]
      · rw [show D.legRow c true = _ from congrArg (fun r => r.2.1) h]
        rfl
      · refine (congrArg (fun r => (relabel s).mapArrow.obj r.2.2) h).trans ?_
        exact discreteArrow_ext fun X => congrArg
          (fun Y => Arrow.mk (TensorCat.toRightCoendLeg i Y)) (hκ X.as)
    · refine .inl (hblue ?_ (Arrow.mk (TensorCat.toRightCoendLeg i P)) fun X => ?_)
      · rw [h]
        intro a ha
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at ha
        rcases ha with rfl | rfl | rfl
        exacts [⟨P, relabel_red_eq_blue hP⟩, ⟨P, relabel_red_eq_blue hP⟩, ⟨F, rfl⟩]
      · rw [h]
        exact congrArg (fun Y => Arrow.mk (TensorCat.toRightCoendLeg i Y)) (hP X)
  · refine .inl (hblue ?_ (Arrow.mk ((rowIso (blueRow F n .unit)).hom ≫ x ≫ 𝟙 _)) fun X => ?_)
    · rw [h]
      intro a ha
      rw [List.append_nil] at ha
      exact ⟨F, congrArg (relabel s).obj (fst_of_mem_blueRow n (fun a h => by cases h) a ha)⟩
    · rw [h]
      refine (congrArg (fun g : _ ⟶ 𝟙_ (LabelColour J C) => Arrow.mk (((rowIso _).hom ≫ g).app _))
        (Category.comp_id (blueCoupon x)).symm).trans (arrow_blueCoupon x ⟨s X⟩)

end DGGPR

end
