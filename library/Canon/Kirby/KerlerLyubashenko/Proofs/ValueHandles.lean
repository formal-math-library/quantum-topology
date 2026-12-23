/-
The identity diagram of a pair as a value, and values on identity diagrams.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.ValueProduct

/-!
# The action on the point is the isomorphism of the end with the coend

An identity diagram of a pair closes an arc with the point after it has acted, through the legs,
on it; as identity diagrams fix top states, the action on the point is inverse to reading the
coend in the end.  Words below which identity diagrams are put keep their values.

## Main results

* `Kirby.KL.actOn_eq_hom`: the action on the point is the isomorphism.
* `Kirby.KL.ValueRule.isValue_idDiagram_comp`: identity diagrams below keep values.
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

/-- A diagram has the same value on the identity diagram as alone. -/
theorem ValueRule.isValue_idDiagram_comp (R : ValueRule j α h) {g g' : ℕ}
    {T : KirbyDiagram (2 * g) (2 * g')} {G : Box C (coendLine F g) (coendLine F g')}
    (hG : IsValue j α h g g' (ops T 0) G) :
    IsValue j α h g g' (ops ((idDiagram g).comp T) 0) G := by
  have := (R.isValue_idDiagram g).append R.coend hG
  rwa [Category.id_comp] at this

variable [CategoryTheory.RibbonCategory C] {E : CategoryTheory.RibbonCategory.LyubashenkoEnd C}
  (hj : IsRightDualCoend F j) (e : E.obj ≅ F)
  (h8 : ∀ X Y : C, legU j X ≫ e.inv ≫ E.π Y =
      ((ρ_ (X ⊗ (Xᘁ : C))).inv ≫ (X ⊗ (Xᘁ : C)) ◁ η_ Y (Yᘁ : C)) ⊗≫
        (X ◁ (show (Xᘁ : C) ⊗ Y ⟶ (Xᘁ : C) ⊗ Y from h.app _)) ▷ (Yᘁ : C) ⊗≫
          Canon.RibbonCategory.leftEvaluation X ▷ (Y ⊗ (Yᘁ : C)) ≫
            (λ_ (Y ⊗ (Yᘁ : C))).hom)

/-- The action of a first copy of the coend, read in the end, on a second one. -/
def actBox : Box C (coendLine F 2) (coendLine F 1) :=
  F ◁ (ρ_ F).hom ≫ e.inv ▷ F ≫ endAct hj E ≫ (ρ_ F).inv

include h8

/-- A maximum beside a pair, with a dotted unknot around their neighbouring ends, acts. -/
theorem isValue_ring_cap :
    IsValue j α h 2 1 [.ring 1 2, .cap 0] (actBox hj e) := by
  have hok : OkW [.ring 1 2, .cap 0] (2 * 1) :=
    ⟨show 1 + 2 ≤ 4 by omega, show 0 ≤ 2 by omega, trivial⟩
  refine ⟨hok, fun K => eqv_top_two hj ((good_top hj 1 K).run hj (by rw [n_top]; exact hok)) rfl rfl
    rfl fun X Z r => ?_⟩
  let S : List (TangleEnd C) := pairLine true X X ++ pairLine true Z Z
  let w : List (Sl C) :=
    [(natS h [(X, false), (Z, true)]).whisker [(X, true)] [(Z, false)],
      ⟨[], .cap (X, true), pairLine true Z Z⟩, ⟨[], .coupon (legBox j true Z), []⟩]
  let G : Box C [(F, true), (F, true)] [(F, true)] := actBox hj e
  let w' : List (Sl C) :=
    [⟨pairLine true X X, .coupon (legBox j true Z), []⟩,
      ⟨[], .coupon (legBox j true X), [(F, true)]⟩, ⟨[], .coupon G, []⟩]
  have p : IsPath S w [(F, true)] := ⟨rfl, rfl, rfl, rfl⟩
  have p' : IsPath S w' [(F, true)] := ⟨rfl, rfl, rfl, rfl⟩
  have hl : (run j α h [.ring 1 2, .cap 0] (top j 1 K)).val (S ++ r) =
      pullW (w.map (Slice.whisker · [] r)) K (S ++ r) :=
    pre_congr _ (pre_congr _ (val_top_one_up K Z r))
  have hr : (top j 2 (headV (actBox hj e) K)).val (S ++ r) =
      pullW (w'.map (Slice.whisker · [] r)) K (S ++ r) :=
    (val_top_two_up _ X Z r).trans
      (pre_congr _ ((val_top_one_up _ X _).trans (pre_congr _ rfl)))
  refine hl.trans ((pullW_word_head p r K).trans (Eq.trans ?_
    ((pullW_word_head p' r K).symm.trans hr.symm)))
  refine congrFun (congrArg (fun f : lineObj S ⟶ lineObj [(F, true)] =>
    pullW [(⟨[], .coupon f, r⟩ : Sl C)] K) ?_) _
  change 𝟙 (endsObject _root_.id S) ≫
      Slice.eval _root_.id boxMap ((natS h [(X, false), (Z, true)]).whisker [(X, true)]
        [(Z, false)]) ≫
      𝟙 (endsObject _root_.id S) ≫
      Slice.eval _root_.id boxMap ⟨[], .cap (X, true), pairLine true Z Z⟩ ≫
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
  simp only [natS, Slice.whisker, boxMap, Slice.eval, padEnds, Generator.eval, capMap,
    Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append,
    tensorList_cons, tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  dsimp [endObject, signedObject, TangleEnd.flip, G, actBox, S, pairLine]
  rw [show h.app _ = _ from hm]
  let M : (X ⊗ (Xᘁ : C)) ⊗ Z ⟶ Z :=
    𝟙 _ ⊗≫ X ◁ m ⊗≫ Canon.RibbonCategory.leftEvaluation X ▷ Z ⊗≫ 𝟙 _
  calc _ = 𝟙 _ ⊗≫ M ▷ (Zᘁ : C) ≫ legU j Z ⊗≫ 𝟙 _ := by
        simp only [M]; monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ (Xᘁ : C)) ◁ (η_ Z (Zᘁ : C) ▷ Z ⊗≫ Z ◁ ε_ Z (Zᘁ : C))) ▷ (Zᘁ : C) ⊗≫
          M ▷ (Zᘁ : C) ≫ legU j Z ⊗≫ 𝟙 _ := by
        rw [evaluation_coevaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ (Xᘁ : C)) ◁ η_ Z (Zᘁ : C) ▷ (Z ⊗ (Zᘁ : C)) ⊗≫
          (((X ⊗ (Xᘁ : C)) ⊗ Z) ◁ (ε_ Z (Zᘁ : C) ▷ (Zᘁ : C)) ≫ M ▷ (𝟙_ C ⊗ (Zᘁ : C))) ⊗≫
            legU j Z ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ (Xᘁ : C)) ◁ η_ Z (Zᘁ : C) ⊗≫ (X ◁ m) ▷ (Zᘁ : C) ⊗≫
          Canon.RibbonCategory.leftEvaluation X ▷ (Z ⊗ (Zᘁ : C))) ▷ (Z ⊗ (Zᘁ : C)) ⊗≫
            innerEval Z Z (Zᘁ : C) ≫ legU j Z ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; simp only [M, innerEval]; monoidal
    _ = 𝟙 _ ⊗≫ (legU j X ≫ e.inv ≫ E.π Z) ▷ (Z ⊗ (Zᘁ : C)) ⊗≫
            innerEval Z Z (Zᘁ : C) ≫ legU j Z ⊗≫ 𝟙 _ := by
        rw [h8]; monoidal
    _ = 𝟙 _ ⊗≫ (legU j X ≫ e.inv) ▷ (Z ⊗ (Zᘁ : C)) ≫
            (E.obj ◁ legU j Z ≫ endAct hj E) ⊗≫ 𝟙 _ := by
        rw [legU_endAct]; monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ (Xᘁ : C)) ◁ legU j Z ≫ (legU j X ≫ e.inv) ▷ F) ⊗≫
            endAct hj E ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by monoidal

/-- The identity diagram of a pair reads the coend in the end and lets it act on the point. -/
theorem isValue_idDiagram_one :
    IsValue j α h 1 1 (ops (idDiagram 1) 0)
      (show lineObj (coendLine F 1) ⟶ lineObj (coendLine F 1) from
        (oneIso e).inv ≫ actOn hj E α ≫ (ρ_ F).inv) := by
  have hok : OkW [.cup 2, .ring 1 2, .cap 0] (2 * 1) :=
    ⟨show 2 + 1 < 4 by omega, show 1 + 2 ≤ 4 by omega, show 0 ≤ 2 by omega, trivial⟩
  refine isValue_of_pair hj hok rfl (fun _ => rfl) fun K X r => ?_
  show closeV j α (pairLine true X X).length true (run j α h [.ring 1 2, .cap 0] (top j 1 K)).val
    (pairLine true X X ++ r) = _
  let K₁ := headV (actBox hj e) K
  refine (closeV_eq (α := α) hj (l := pairLine true X X) (r := r) (H := (top j 1 K₁).val)
    fun Z => ?_).trans ?_
  · refine (val_top_two_up K₁ X Z r).symm.trans ?_
    refine (((isValue_ring_cap hj e h8).eqv K).val_eq _ ⟨?_, fun x hx => ?_⟩).symm
    · show 4 ≤ _
      simp
    · change x < 4 at hx
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  let G : Box C [(F, true), (F, true)] [(F, true)] := actBox hj e
  let w : List (Sl C) :=
    [⟨pairLine true X X, .coupon (show Box C [] [(F, true)] from α ≫ (ρ_ F).inv), []⟩,
      ⟨[], .coupon (legBox j true X), [(F, true)]⟩, ⟨[], .coupon G, []⟩]
  have p : IsPath (pairLine true X X) w [(F, true)] := ⟨rfl, rfl, rfl, rfl⟩
  refine Eq.trans ?_ ((pullW_word_head p r K).trans (congrFun (congrArg
    (fun f : lineObj (pairLine true X X) ⟶ lineObj [(F, true)] =>
      pullW [(⟨[], .coupon f, r⟩ : Sl C)] K) ?_) _))
  · exact pre_congr _ ((val_top_one_up _ X _).trans (pre_congr _ rfl))
  change 𝟙 (endsObject _root_.id (pairLine true X X)) ≫
      Slice.eval _root_.id boxMap
        ⟨pairLine true X X, .coupon (show Box C [] [(F, true)] from α ≫ (ρ_ F).inv), []⟩ ≫
      𝟙 (endsObject _root_.id [(X, true), (X, false), (F, true)]) ≫
      Slice.eval _root_.id boxMap ⟨[], .coupon (legBox j true X), [(F, true)]⟩ ≫
      𝟙 (endsObject _root_.id [(F, true), (F, true)]) ≫
      Slice.eval _root_.id boxMap ⟨[], .coupon G, []⟩ ≫
      𝟙 (endsObject _root_.id [(F, true)]) =
    legBox j true X ≫ ((ρ_ F).hom ≫ e.inv) ≫ actOn hj E α ≫ (ρ_ F).inv
  rw [← pairLeg_up, pairLeg_up_eq]
  simp only [boxMap, Slice.eval, padEnds, Generator.eval,
    Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append,
    tensorList_cons, tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  dsimp [endObject, signedObject, TangleEnd.flip, G, actBox, actOn, pairLine]
  calc _ = 𝟙 _ ⊗≫ ((X ⊗ (Xᘁ : C)) ◁ α ≫ (legU j X ≫ e.inv) ▷ F) ⊗≫
        endAct hj E ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The action on the point is the isomorphism of the end with the coend. -/
theorem actOn_eq_hom (R : ValueRule j α h) : actOn hj E α = e.hom := by
  have h₁ := (isValue_idDiagram_one hj e h8).unique hj (R.isValue_idDiagram 1)
  change ((ρ_ F).hom ≫ e.inv) ≫ actOn hj E α ≫ (ρ_ F).inv = 𝟙 (F ⊗ 𝟙_ C) at h₁
  have h₂ := congrArg (fun f => e.hom ≫ (ρ_ F).inv ≫ f ≫ (ρ_ F).hom) h₁
  simpa using h₂

end Kirby.KL
