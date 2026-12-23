/-
The value of the product of the handle.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.HandlebodyValues
import Canon.Kirby.KerlerLyubashenko.Proofs.ValueSmall

/-!
# The value of the product

One identity diagram on the left pair below the maximum of the product lets the end act on the
coend by its left factor, and this action is the product of the end read through the action on the
point.  The identity diagrams of the handlebody category absorb that extra diagram.

## Main results

* `Kirby.KL.eqv_top_two`: a state of two pairs is a top state as soon as it is one on upward
  colours.
* `Kirby.KL.isValue_mul`: the product has the product of the end as its value.
-/

open CategoryTheory MonoidalCategory Limits ExactPairing
open Canon Canon.SlicedTangle TensorCat
open Lyubashenko.Contraction CategoryTheory.RibbonCategory.EndConstruction

noncomputable section

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}

/-- The top state of one pair on an upward pair is its leg. -/
theorem val_top_one_up (K : Val C) (X : C) (r : List (TangleEnd C)) :
    (top j 1 K).val (pairLine true X X ++ r) =
      pullW [legS j [] r true X] K (pairLine true X X ++ r) := by
  have := val_top_succ (j := j) 0 K (p := []) rfl (X, true) r
  rw [pairLeg_up] at this
  exact this

/-- The top state of two pairs on upward pairs is the leg of the right one before the top state of
one pair. -/
theorem val_top_two_up (K : Val C) (X Z : C) (r : List (TangleEnd C)) :
    (top j 2 K).val (pairLine true X X ++ (pairLine true Z Z ++ r)) =
      pullW [legS j (pairLine true X X) r true Z] (top j 1 K).val
        (pairLine true X X ++ (pairLine true Z Z ++ r)) := by
  have := val_top_succ (j := j) 1 K (p := pairLine true X X) rfl (Z, true) r
  rw [pairLeg_up] at this
  exact this

/-- A state of two pairs is a top state as soon as it is one on upward colours. -/
theorem eqv_top_two (hj : IsRightDualCoend F j) {s : St C} (hs : Good s) (hn : s.n = 4)
    (hm₀ : s.m 0 = 1) (hm₂ : s.m 2 = 3) {K : Val C}
    (hval : ∀ (X Z : C) (r : List (TangleEnd C)),
      s.val (pairLine true X X ++ (pairLine true Z Z ++ r)) =
        (top j 2 K).val (pairLine true X X ++ (pairLine true Z Z ++ r))) :
    Eqv s (top j 2 K) := by
  obtain ⟨K₁, e⟩ := hs.exists_eqv_top hj 2 hn fun i hi => by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact hm₀
    · exact hm₂
  refine e.trans (top_congr hj fun t => ?_)
  refine IsLift.ext hj (l := []) (r := (F, true) :: t) (d := true)
    (K := (top j 1 K₁).val) (fun X => (val_top_one_up K₁ X _).symm) fun X => ?_
  refine (val_top_one_up K X _).symm.trans ?_
  refine IsLift.ext hj (l := pairLine true X X) (r := t) (d := true) (K := s.val)
    (fun Z => (val_top_two_up K X Z t).symm.trans (hval X Z t).symm) fun Z => ?_
  refine (val_top_two_up K₁ X Z t).symm.trans (e.val_eq _ ⟨by simp [hn], fun x hx => ?_⟩).symm
  have h₁ : s.m 1 = 0 := by rw [← hm₀]; exact hs.pairing.inv 0 (by omega)
  have h₃ : s.m 3 = 2 := by rw [← hm₂]; exact hs.pairing.inv 2 (by omega)
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp [hm₀, hm₂, h₁, h₃, TangleEnd.flip]

variable [CategoryTheory.RibbonCategory C] {E : CategoryTheory.RibbonCategory.LyubashenkoEnd C}
  (hj : IsRightDualCoend F j) (e : E.obj ≅ F)

include hj

omit [HasZeroMorphisms C] in
/-- The product of the end through the action. -/
theorem twoIso_mul (hψ : actOn hj E α = e.hom) :
    (twoIso e).inv ≫ E.mul ≫ (oneIso e).hom =
      F ◁ (ρ_ F).hom ≫ e.inv ▷ F ≫ endAct hj E ≫ (ρ_ F).inv := by
  change (F ◁ ((ρ_ F).hom ≫ e.inv) ≫ e.inv ▷ E.obj) ≫ E.mul ≫ e.hom ≫ (ρ_ F).inv = _
  simp only [Category.assoc]
  rw [← hψ, reassoc_of% mul_actOn hj E α, hψ, ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The left pair acts on the product. -/
theorem isValue_mul_left (hψ : actOn hj E α = e.hom)
    (h8 : ∀ X Y : C, legU j X ≫ e.inv ≫ E.π Y =
      ((ρ_ (X ⊗ (Xᘁ : C))).inv ≫ (X ⊗ (Xᘁ : C)) ◁ η_ Y (Yᘁ : C)) ⊗≫
        (X ◁ (show (Xᘁ : C) ⊗ Y ⟶ (Xᘁ : C) ⊗ Y from h.app _)) ▷ (Yᘁ : C) ⊗≫
          Canon.RibbonCategory.leftEvaluation X ▷ (Y ⊗ (Yᘁ : C)) ≫
            (λ_ (Y ⊗ (Yᘁ : C))).hom) :
    IsValue j α h 2 1 [.cup 2, .ring 1 2, .cap 0, .cap 1]
      (show lineObj (coendLine F 2) ⟶ lineObj (coendLine F 1) from
        (twoIso e).inv ≫ E.mul ≫ (oneIso e).hom) := by
  have hok : OkW [.cup 2, .ring 1 2, .cap 0, .cap 1] (2 * 1) :=
    ⟨show 2 + 1 < 6 by omega, show 1 + 2 ≤ 6 by omega, show 0 ≤ 4 by omega,
      show 1 ≤ 2 by omega, trivial⟩
  refine ⟨hok, fun K => eqv_top_two hj ((good_top hj 1 K).run hj (by rw [n_top]; exact hok)) rfl rfl
    rfl fun X Z r => ?_⟩
  let S : List (TangleEnd C) := pairLine true X X ++ pairLine true Z Z
  let w : List (Sl C) :=
    [⟨pairLine true X X, .cup (Z, true), pairLine true Z Z⟩,
      (natS h [(X, false), (Z, true)]).whisker [(X, true)] [(Z, false), (Z, true), (Z, false)],
      ⟨[], .cap (X, true), pairLine true Z Z ++ pairLine true Z Z⟩,
      ⟨[(Z, true)], .cap (Z, false), [(Z, false)]⟩,
      ⟨[], .coupon (legBox j true Z), []⟩]
  let G : Box C [(F, true), (F, true)] [(F, true)] :=
    F ◁ (ρ_ F).hom ≫ e.inv ▷ F ≫ endAct hj E ≫ (ρ_ F).inv
  let w' : List (Sl C) :=
    [⟨pairLine true X X, .coupon (legBox j true Z), []⟩,
      ⟨[], .coupon (legBox j true X), [(F, true)]⟩, ⟨[], .coupon G, []⟩]
  have p : IsPath S w [(F, true)] := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have p' : IsPath S w' [(F, true)] := ⟨rfl, rfl, rfl, rfl⟩
  have hl : (run j α h [.cup 2, .ring 1 2, .cap 0, .cap 1] (top j 1 K)).val (S ++ r) =
      pullW (w.map (Slice.whisker · [] r)) K (S ++ r) := by
    let s₁ := run j α h [.ring 1 2, .cap 0, .cap 1] (top j 1 K)
    show (if s₁.m 2 = 2 + 1 then closeV j α 2 true s₁.val
      else fun L => pre (cupS L 2 (joinEnd 2 s₁.m L)) s₁.val L) _ = _
    rw [if_neg (show s₁.m 2 ≠ 2 + 1 from show (5 : ℕ) ≠ 3 by decide)]
    refine pre_congr _ (pre_congr _ (pre_congr _ (pre_congr _ ?_)))
    exact val_top_one_up K Z r
  have hr : (top j 2 (headV (show Box C (coendLine F 2) (coendLine F 1) from
        (twoIso e).inv ≫ E.mul ≫ (oneIso e).hom) K)).val (S ++ r) =
      pullW (w'.map (Slice.whisker · [] r)) K (S ++ r) := by
    rw [show (show Box C (coendLine F 2) (coendLine F 1) from
      (twoIso e).inv ≫ E.mul ≫ (oneIso e).hom) = G from twoIso_mul hj e hψ]
    refine (val_top_two_up _ X Z r).trans (pre_congr _ ?_)
    exact (val_top_one_up _ X _).trans (pre_congr _ rfl)
  refine hl.trans ((pullW_word_head p r K).trans (Eq.trans ?_
    ((pullW_word_head p' r K).symm.trans hr.symm)))
  refine congrFun (congrArg (fun f : lineObj S ⟶ lineObj [(F, true)] =>
    pullW [(⟨[], .coupon f, r⟩ : Sl C)] K) ?_) _
  change 𝟙 (endsObject _root_.id S) ≫
      Slice.eval _root_.id boxMap ⟨pairLine true X X, .cup (Z, true), pairLine true Z Z⟩ ≫
      𝟙 (endsObject _root_.id
        [(X, true), (X, false), (Z, true), (Z, false), (Z, true), (Z, false)]) ≫
      Slice.eval _root_.id boxMap ((natS h [(X, false), (Z, true)]).whisker [(X, true)]
        [(Z, false), (Z, true), (Z, false)]) ≫
      𝟙 (endsObject _root_.id
        [(X, true), (X, false), (Z, true), (Z, false), (Z, true), (Z, false)]) ≫
      Slice.eval _root_.id boxMap ⟨[], .cap (X, true), pairLine true Z Z ++ pairLine true Z Z⟩ ≫
      𝟙 (endsObject _root_.id (pairLine true Z Z ++ pairLine true Z Z)) ≫
      Slice.eval _root_.id boxMap ⟨[(Z, true)], .cap (Z, false), [(Z, false)]⟩ ≫
      𝟙 (endsObject _root_.id (pairLine true Z Z)) ≫
      Slice.eval _root_.id boxMap ⟨[], .coupon (legBox j true Z), []⟩ ≫
      𝟙 (endsObject _root_.id [(F, true)]) =
    𝟙 (endsObject _root_.id S) ≫
      Slice.eval _root_.id boxMap ⟨pairLine true X X, .coupon (legBox j true Z), []⟩ ≫
      𝟙 (endsObject _root_.id [(X, true), (X, false), (F, true)]) ≫
      Slice.eval _root_.id boxMap ⟨[], .coupon (legBox j true X), [(F, true)]⟩ ≫
      𝟙 (endsObject _root_.id [(F, true), (F, true)]) ≫
      Slice.eval _root_.id boxMap ⟨[], .coupon G, []⟩ ≫
      𝟙 (endsObject _root_.id [(F, true)])
  rw [← pairLeg_up, ← pairLeg_up, pairLeg_up_eq, pairLeg_up_eq]
  let m : (Xᘁ : C) ⊗ Z ⟶ (Xᘁ : C) ⊗ Z := h.app _
  have hm : (show (Xᘁ : C) ⊗ (Z ⊗ 𝟙_ C) ⟶ (Xᘁ : C) ⊗ (Z ⊗ 𝟙_ C) from h.app _) =
      (Xᘁ : C) ◁ (ρ_ Z).hom ≫ m ≫ (Xᘁ : C) ◁ (ρ_ Z).inv := by
    rw [← Category.assoc, ← whiskerLeftIso_hom, ← whiskerLeftIso_inv, Iso.eq_comp_inv]
    exact (h.naturality _).symm
  simp only [natS, Slice.whisker, boxMap, Slice.eval, padEnds, Generator.eval, capMap, cupMap,
    Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append,
    tensorList_cons, tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  dsimp [endObject, signedObject, TangleEnd.flip, G, S, pairLine]
  rw [show h.app _ = _ from hm]
  calc _ = 𝟙 _ ⊗≫ ((X ⊗ (Xᘁ : C)) ◁ η_ Z (Zᘁ : C) ⊗≫ (X ◁ m) ▷ (Zᘁ : C) ⊗≫
          Canon.RibbonCategory.leftEvaluation X ▷ (Z ⊗ (Zᘁ : C))) ▷ (Z ⊗ (Zᘁ : C)) ⊗≫
            innerEval Z Z (Zᘁ : C) ≫ legU j Z ⊗≫ 𝟙 _ := by
        simp only [innerEval]; monoidal
    _ = 𝟙 _ ⊗≫ (legU j X ≫ e.inv ≫ E.π Z) ▷ (Z ⊗ (Zᘁ : C)) ⊗≫
            innerEval Z Z (Zᘁ : C) ≫ legU j Z ⊗≫ 𝟙 _ := by
        rw [h8]; monoidal
    _ = 𝟙 _ ⊗≫ (legU j X ≫ e.inv) ▷ (Z ⊗ (Zᘁ : C)) ≫
            (E.obj ◁ legU j Z ≫ endAct hj E) ⊗≫ 𝟙 _ := by
        rw [legU_endAct]; monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ (Xᘁ : C)) ◁ legU j Z ≫ (legU j X ≫ e.inv) ▷ F) ⊗≫
            endAct hj E ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        monoidal

/-- The product: the value of the identity diagrams below it is the product of the end. -/
theorem isValue_mul (R : ValueRule j α h) (hψ : actOn hj E α = e.hom)
    (h8 : ∀ X Y : C, legU j X ≫ e.inv ≫ E.π Y =
      ((ρ_ (X ⊗ (Xᘁ : C))).inv ≫ (X ⊗ (Xᘁ : C)) ◁ η_ Y (Yᘁ : C)) ⊗≫
        (X ◁ (show (Xᘁ : C) ⊗ Y ⟶ (Xᘁ : C) ⊗ Y from h.app _)) ▷ (Yᘁ : C) ⊗≫
          Canon.RibbonCategory.leftEvaluation X ▷ (Y ⊗ (Yᘁ : C)) ≫
            (λ_ (Y ⊗ (Yᘁ : C))).hom) :
    IsValue j α h 2 1 (ops ((idDiagram 2).comp
      (((KirbyDiagram.id 1).tensor KirbyDiagram.cap).tensor (KirbyDiagram.id 1))) 0)
      (show lineObj (coendLine F 2) ⟶ lineObj (coendLine F 1) from
        (twoIso e).inv ≫ E.mul ≫ (oneIso e).hom) := by
  let T : KirbyDiagram (2 * 2) (2 * 1) :=
    ((KirbyDiagram.id 1).tensor KirbyDiagram.cap).tensor (KirbyDiagram.id 1)
  let P : KirbyDiagram (2 * 2) (2 * 2) := idDiagramOne.tensor (KirbyDiagram.id 2)
  have hP : KirbyTangleCat.homMk (idDiagram 2) ≫ KirbyTangleCat.homMk P =
      KirbyTangleCat.homMk (idDiagram 2) := by
    change idClass 2 ≫ (KirbyTangleCat.homMk idDiagramOne ⊗ₘ 𝟙 (KirbyTangleCat.mk 2)) = idClass 2
    have h1 : idClass 1 = KirbyTangleCat.homMk idDiagramOne :=
      eq_of_heq (KirbyTangleCat.id_zero_beside (KirbyTangleCat.homMk idDiagramOne))
    rw [idClass_succ, ← h1]
    exact (tensorHom_comp_tensorHom _ _ _ _).trans (by
      rw [idClass_comp_idClass]
      exact congrArg (idClass 1 ⊗ₘ ·) (Category.comp_id _))
  refine R.congr (f := (idDiagram 2).comp (P.comp T)) ?_ ?_
  · rw [KirbyTangleCat.homMk_comp, KirbyTangleCat.homMk_comp, ← Category.assoc, hP,
      ← KirbyTangleCat.homMk_comp]
  · have := (R.isValue_idDiagram 2).append hj (isValue_mul_left hj e hψ h8)
    rw [Category.id_comp] at this
    exact this

end Kirby.KL
