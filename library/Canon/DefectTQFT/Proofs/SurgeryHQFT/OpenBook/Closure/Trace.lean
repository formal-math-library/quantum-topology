/-
Cups and caps that close a word as the ribbon trace does.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.NestedCaps
import Canon.Lemmas.QuiverSeries.RibbonSkein.RibbonPartialTrace

/-!
# Nested cups and caps close to the ribbon trace

A cup `𝟙 ⟶ X ⊗ X'` and a cap `X ⊗ X' ⟶ 𝟙` close like the trace when the partial trace made with
them is the ribbon partial trace over `X`.  The cups and caps of signed letters close like the
trace, and so do nested ones, so a morphism of a word closed by the nested cups and caps of the
word and its partners has the value of its ribbon trace.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.IsClosing θ X η e`: the cup and the cap close like the trace.
* `DefectTQFT.SurgeryHQFT.OpenBook.nestedCupHom`: the nested cups of a word and its partners.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.isClosing_letter`
* `DefectTQFT.SurgeryHQFT.OpenBook.nestedCupHom_comp_nestedCaps`: the closure is the trace.
* `DefectTQFT.SurgeryHQFT.OpenBook.isCups_nestedCupHom`
-/

open CategoryTheory MonoidalCategory
open LatticeConjectures.Modular TangleB.RibbonCat
open LatticeConjectures.Skein (dropPair)
open QuiverSeries.RibbonSkein (ribbonPartialTrace)

universe w v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The partial trace over `X` made with a cup and a cap. -/
def closeWith {X X' : C} (η : 𝟙_ C ⟶ X ⊗ X') (e : X ⊗ X' ⟶ 𝟙_ C) {V W : C}
    (h : V ⊗ X ⟶ W ⊗ X) : V ⟶ W :=
  (ρ_ V).inv ≫ V ◁ η ≫ (α_ V X X').inv ≫ h ▷ X' ≫ (α_ W X X').hom ≫ W ◁ e ≫ (ρ_ W).hom

variable [BraidedCategory C] [RightRigidCategory C]

/-- A cup and a cap close the factor `X` like the ribbon trace. -/
def IsClosing (θ : 𝟭 C ≅ 𝟭 C) (X : C) {X' : C} (η : 𝟙_ C ⟶ X ⊗ X')
    (e : X ⊗ X' ⟶ 𝟙_ C) : Prop :=
  ∀ (V W : C) (h : V ⊗ X ⟶ W ⊗ X), closeWith η e h = ribbonPartialTrace θ X h

variable {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ)

/-- The cups and caps of a direction followed by those of the opposite one. -/
theorem isClosing_valuation_true (X : C) :
    IsClosing θ X (η_ X Xᘁ)
      (@ExactPairing.evaluation C _ _ Xᘁ X (TensorCat.twistedPairing θ X)) :=
  fun _ _ _ => rfl

include hθ in
/-- A pairing twisted twice by the twist has the evaluation of the pairing. -/
theorem twist_braiding_twist_braiding_evaluation (X : C) :
    θ.hom.app Xᘁ ▷ X ≫ (β_ Xᘁ X).hom ≫
        @ExactPairing.evaluation C _ _ Xᘁ X (TensorCat.twistedPairing θ X) = ε_ X Xᘁ := by
  have hn : θ.hom.app (Xᘁ ⊗ X) ≫ ε_ X Xᘁ = ε_ X Xᘁ := by
    have := θ.hom.naturality (ε_ X Xᘁ)
    simp only [Functor.id_obj, Functor.id_map] at this
    rw [← this, hθ.app_unit, Category.comp_id]
  refine Eq.trans ?_ hn
  rw [show @ExactPairing.evaluation C _ _ Xᘁ X (TensorCat.twistedPairing θ X) =
    θ.hom.app X ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ from rfl, hθ]
  simp [MonoidalCategory.tensorHom_def]

/-- A pairing with the swapped evaluation after the twist closes like the trace. -/
theorem isClosing_of_exactPairing (θ : 𝟭 C ≅ 𝟭 C) (X X' : C) [ExactPairing X X'] :
    IsClosing θ X (η_ X X') (θ.hom.app X ▷ X' ≫ (β_ X X').hom ≫ ε_ X X') := fun V W h => by
  let D := RightRigidCategory.rightDual X
  have hm := @Pivotal.matesAgree_twistedSwap C _ _ _ X D.rightDual X X' D.exact _
    (θ.app X) (θ.app X) (𝟙 X) (by simp)
  exact (@Pivotal.rightPartialTrace_eq_of_matesAgree C _ _ X D.rightDual X' D.exact
    (TensorCat.twistedPairing θ X) _ (Pivotal.twistedSwap X X' (θ.app X)) hm V W h).symm

include hθ in
/-- The other side: the twisted cup and the evaluation close like the trace. -/
theorem isClosing_valuation_false (X : C) :
    IsClosing θ Xᘁ (@ExactPairing.coevaluation C _ _ Xᘁ X (TensorCat.twistedPairing θ X))
      (ε_ X Xᘁ) := by
  have h := @isClosing_of_exactPairing C _ _ _ _ θ Xᘁ X (TensorCat.twistedPairing θ X)
  rwa [twist_braiding_twist_braiding_evaluation hθ] at h

include hθ in
/-- **A letter**: the cup of the letter and the cap of the opposite one. -/
theorem isClosing_letter (x : C × Bool) :
    IsClosing θ (signedObj x) (RibbonGraphB.letterPairing θ x).coevaluation'
      (eqToHom (congrArg signedObj (show x = (x.1, !!x.2) by simp)) ▷ signedObj (x.1, !x.2) ≫
        (RibbonGraphB.letterPairing θ (x.1, !x.2)).evaluation') := by
  obtain ⟨X, b⟩ := x
  cases b
  · intro V W h
    show closeWith _ (eqToHom (rfl : signedObj (X, false) = signedObj (X, false)) ▷ _ ≫ _) h = _
    rw [eqToHom_refl, id_whiskerRight, Category.id_comp]
    exact isClosing_valuation_false hθ X V W h
  · intro V W h
    show closeWith _ (eqToHom (rfl : signedObj (X, true) = signedObj (X, true)) ▷ _ ≫ _) h = _
    rw [eqToHom_refl, id_whiskerRight, Category.id_comp]
    exact isClosing_valuation_true (θ := θ) X V W h

include hθ in
/-- The unit closes like the trace by its unitors. -/
theorem isClosing_unit : IsClosing θ (𝟙_ C) (λ_ (𝟙_ C)).inv (λ_ (𝟙_ C)).hom := by
  have h := @isClosing_of_exactPairing C _ _ _ _ θ (𝟙_ C) (𝟙_ C) exactPairingUnit
  have h1 : @ExactPairing.coevaluation C _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit = (ρ_ _).inv := rfl
  have h2 : @ExactPairing.evaluation C _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit = (ρ_ _).hom := rfl
  simpa [h1, h2, hθ.app_unit, braiding_tensorUnit_left, unitors_equal, unitors_inv_equal] using h

include hθ in
/-- **Nesting**: a pair round a pair that closes like the trace. -/
theorem IsClosing.tensor {X X' Y Y' : C} {η : 𝟙_ C ⟶ X ⊗ X'} {e : X ⊗ X' ⟶ 𝟙_ C}
    {η' : 𝟙_ C ⟶ Y ⊗ Y'} {e' : Y ⊗ Y' ⟶ 𝟙_ C} (hX : IsClosing θ X η e)
    (hY : IsClosing θ Y η' e') :
    IsClosing θ (X ⊗ Y) (X' := Y' ⊗ X')
      (η ≫ X ◁ ((λ_ X').inv ≫ η' ▷ X' ≫ (α_ Y Y' X').hom) ≫ (α_ X Y (Y' ⊗ X')).inv)
      ((α_ X Y (Y' ⊗ X')).hom ≫ X ◁ ((α_ Y Y' X').inv ≫ e' ▷ X' ≫ (λ_ X').hom) ≫ e) :=
  fun V W h => by
    rw [QuiverSeries.RibbonSkein.ribbonPartialTrace_tensor hθ, ← hX, ← hY]
    unfold closeWith
    monoidal

/-- Closing a morphism by a cup and a cap that close like the trace gives its trace. -/
theorem IsClosing.trace {X X' : C} {η : 𝟙_ C ⟶ X ⊗ X'} {e : X ⊗ X' ⟶ 𝟙_ C}
    (hX : IsClosing θ X η e) (f : X ⟶ X) :
    η ≫ f ▷ X' ≫ e = TensorCat.ribbonTrace θ f := by
  have h := hX (𝟙_ C) (𝟙_ C) ((λ_ X).hom ≫ f ≫ (λ_ X).inv)
  have l : closeWith η e ((λ_ X).hom ≫ f ≫ (λ_ X).inv) = η ≫ f ▷ X' ≫ e := by
    unfold closeWith
    monoidal
  rw [← l, h, TensorCat.ribbonTrace_eq_rightTrace]
  let _ := TensorCat.twistedPairing θ X
  show Pivotal.rightPartialTrace X Xᘁ _ = _
  unfold Pivotal.rightPartialTrace Pivotal.rightTrace
  monoidal

/-! ### Words -/

variable {α : Type w} {obj : α → C} (σ : α → α)
  (cup : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (σ a)) (cap : ∀ a, obj a ⊗ obj (σ a) ⟶ 𝟙_ C)

/-- The product of the partners of a word in the opposite order. -/
def partnerObj (obj : α → C) (σ : α → α) : List α → C
  | [] => 𝟙_ C
  | a :: w => partnerObj obj σ w ⊗ obj (σ a)

/-- The partners of a word split off what stands behind them. -/
def partnerIso (obj : α → C) (σ : α → α) : ∀ w acc : List α,
    wordObj obj ((w.map σ).reverseAux acc) ≅ partnerObj obj σ w ⊗ wordObj obj acc
  | [], _ => (λ_ _).symm
  | a :: w, acc => partnerIso obj σ w (σ a :: acc) ≪≫ (α_ _ _ _).symm

/-- The nested cup of a word and the product of its partners. -/
def wordCup : ∀ w : List α, 𝟙_ C ⟶ wordObj obj w ⊗ partnerObj obj σ w
  | [] => (λ_ _).inv
  | a :: w => cup a ≫ obj a ◁ ((λ_ _).inv ≫ wordCup w ▷ obj (σ a) ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv

/-- The nested cap of a word and the product of its partners. -/
def wordCap : ∀ w : List α, wordObj obj w ⊗ partnerObj obj σ w ⟶ 𝟙_ C
  | [] => (λ_ _).hom
  | a :: w => (α_ _ _ _).hom ≫
      obj a ◁ ((α_ _ _ _).inv ≫ wordCap w ▷ obj (σ a) ≫ (λ_ _).hom) ≫ cap a

include hθ in
/-- Nested cups and caps close like the trace. -/
theorem isClosing_wordCup_wordCap (w : List α)
    (hw : ∀ a ∈ w, IsClosing θ (obj a) (cup a) (cap a)) :
    IsClosing θ (wordObj obj w) (wordCup σ cup w) (wordCap σ cap w) := by
  induction w with
  | nil => exact isClosing_unit hθ
  | cons a w ih =>
    exact (hw a List.mem_cons_self).tensor hθ
      (ih fun b hb => hw b (List.mem_cons_of_mem _ hb))

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The nested caps are the cap of the product of the partners. -/
theorem nestedCaps_eq_wordCap : ∀ w acc : List α,
    nestedCaps σ cap w acc = (appendIso obj w _).hom ≫
      wordObj obj w ◁ (partnerIso obj σ w acc).hom ≫ (α_ _ _ _).inv ≫
        wordCap σ cap w ▷ wordObj obj acc ≫ (λ_ _).hom
  | [], acc => by
    simp only [nestedCaps, appendIso_nil_hom, partnerIso, wordCap, wordObj, partnerObj]
    dsimp [wordObj]; monoidal
  | a :: w, acc => by
    simp only [nestedCaps, dropPair, appendIso_cons_hom, partnerIso, wordCap]
    rw [nestedCaps_eq_wordCap w (σ a :: acc)]
    change _ = (obj a ◁ (appendIso obj w ((w.map σ).reverseAux (σ a :: acc))).hom ≫
      (α_ _ _ _).inv) ≫ (obj a ⊗ wordObj obj w) ◁
        ((partnerIso obj σ w (σ a :: acc)).hom ≫ (α_ _ _ _).inv) ≫ _
    simp only [wordObj, partnerObj]
    dsimp [wordObj]; monoidal

/-- The nested cups of a word put in front of a word. -/
def cupAcc : ∀ w acc : List α, wordObj obj acc ⟶ wordObj obj (w ++ (w.map σ).reverseAux acc)
  | [], _ => 𝟙 _
  | a :: w, acc => insertPair σ cup a acc ≫ obj a ◁ cupAcc w (σ a :: acc)

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The nested cups are the cup of the product of the partners. -/
theorem cupAcc_eq_wordCup : ∀ w acc : List α,
    cupAcc σ cup w acc = (λ_ _).inv ≫ wordCup σ cup w ▷ wordObj obj acc ≫ (α_ _ _ _).hom ≫
      wordObj obj w ◁ (partnerIso obj σ w acc).inv ≫ (appendIso obj w _).inv
  | [], acc => by
    simp only [cupAcc, wordCup, partnerIso, appendIso_nil_inv]
    dsimp [wordObj, partnerObj]
    monoidal
  | a :: w, acc => by
    simp only [cupAcc, insertPair, appendIso_cons_inv, partnerIso, wordCup]
    rw [cupAcc_eq_wordCup w (σ a :: acc)]
    change _ = _ ≫ _ ≫ _ ≫ (obj a ⊗ wordObj obj w) ◁
      ((α_ _ _ _).hom ≫ (partnerIso obj σ w (σ a :: acc)).inv) ≫ (α_ _ _ _).hom ≫
        obj a ◁ (appendIso obj w ((w.map σ).reverseAux (σ a :: acc))).inv
    dsimp [wordObj, partnerObj]
    monoidal

/-- The nested cups of a word and its partners, as a morphism of words. -/
def nestedCupHom (w : List α) : 𝟙_ C ⟶ wordObj obj (w ++ (w.map σ).reverse) :=
  cupAcc σ cup w []

/-- A word inside a reversed prefix. -/
def insideWord : List α → List α → List α
  | [], l => l
  | x :: L, l => insideWord L (x :: l)

/-- A morphism of words inside a reversed prefix. -/
def insideHom : ∀ (L : List α) {l l' : List α}, (wordObj obj l ⟶ wordObj obj l') →
    (wordObj obj (insideWord L l) ⟶ wordObj obj (insideWord L l'))
  | [], _, _, h => h
  | x :: L, _, _, h => insideHom L (obj x ◁ h)

omit [BraidedCategory C] [RightRigidCategory C] in
theorem insideHom_comp : ∀ (L : List α) {l l' l'' : List α} (h : wordObj obj l ⟶ wordObj obj l')
    (k : wordObj obj l' ⟶ wordObj obj l''), insideHom L (h ≫ k) = insideHom L h ≫ insideHom L k
  | [], _, _, _, _, _ => rfl
  | x :: L, _, _, _, h, k => by
    have e := insideHom_comp L (l := x :: _) (l' := x :: _) (l'' := x :: _)
      (obj x ◁ h) (obj x ◁ k)
    simp only [insideHom, MonoidalCategory.whiskerLeft_comp]
    exact e

omit [BraidedCategory C] [RightRigidCategory C] in
theorem insideHom_id : ∀ (L l : List α), insideHom L (𝟙 (wordObj obj l)) = 𝟙 _
  | [], _ => rfl
  | x :: L, l => by
    show insideHom (l := x :: l) (l' := x :: l) L (obj x ◁ 𝟙 (wordObj obj l)) = _
    rw [MonoidalCategory.whiskerLeft_id]
    exact insideHom_id L (x :: l)

omit [BraidedCategory C] [RightRigidCategory C] in
theorem insertion_inside {a : α} : ∀ (L : List α) {l l' : List α}
    {h : wordObj obj l ⟶ wordObj obj l'}, Insertion σ cup a l l' h →
    Insertion σ cup a (insideWord L l) (insideWord L l') (insideHom L h)
  | [], _, _, _, hi => hi
  | x :: L, _, _, _, hi => insertion_inside L (hi.cons x)

omit [BraidedCategory C] [RightRigidCategory C] in
theorem isCups_insideHom_cupAcc : ∀ (w L acc : List α)
    {f : 𝟙_ C ⟶ wordObj obj (insideWord L acc)}, IsCups σ cup (insideWord L acc) f →
    IsCups σ cup (insideWord L (w ++ (w.map σ).reverseAux acc))
      (f ≫ insideHom L (cupAcc σ cup w acc))
  | [], L, acc, f, hf => by
    show IsCups σ cup (insideWord L acc) (f ≫ insideHom L (𝟙 (wordObj obj acc)))
    rw [insideHom_id, Category.comp_id]
    exact hf
  | a :: w, L, acc, f, hf => by
    show IsCups σ cup _ (f ≫ insideHom (obj := obj) (l := acc)
      (l' := a :: (w ++ (w.map σ).reverseAux (σ a :: acc))) L (insertPair σ cup a acc ≫
        obj a ◁ cupAcc σ cup w (σ a :: acc)))
    rw [insideHom_comp, ← Category.assoc]
    exact isCups_insideHom_cupAcc w (a :: L) (σ a :: acc)
      (hf.insert (insertion_inside σ cup L (Insertion.here acc)))

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The nested cups are cups of the nested matching. -/
theorem isCups_nestedCupHom (w : List α) :
    IsCups σ cup (w ++ (w.map σ).reverse) (nestedCupHom σ cup w) := by
  have h := isCups_insideHom_cupAcc σ cup w [] [] IsCups.nil
  have e : 𝟙 (𝟙_ C) ≫ insideHom (obj := obj) [] (cupAcc σ cup w []) = nestedCupHom σ cup w :=
    Category.id_comp _
  exact e ▸ h

include hθ in
/-- **The closure of a word is the trace.** -/
theorem nestedCupHom_comp_nestedCaps (w : List α)
    (hw : ∀ a ∈ w, IsClosing θ (obj a) (cup a) (cap a))
    (f : wordObj obj w ⟶ wordObj obj w) :
    nestedCupHom σ cup w ≫ (appendIso obj w _).hom ≫ f ▷ _ ≫ (appendIso obj w _).inv ≫
        nestedCaps σ cap w [] = TensorCat.ribbonTrace θ f := by
  rw [← (isClosing_wordCup_wordCap hθ σ cup cap w hw).trace f, nestedCupHom,
    cupAcc_eq_wordCup, nestedCaps_eq_wordCap]
  simp only [Category.assoc, List.reverse, Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  dsimp [wordObj]
  monoidal

end DefectTQFT.SurgeryHQFT.OpenBook
