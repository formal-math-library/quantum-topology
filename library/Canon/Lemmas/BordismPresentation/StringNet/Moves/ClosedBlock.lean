import Canon.Lemmas.Autonomous.ListTensorCongr
import Canon.Lemmas.BordismPresentation.StringNet.Moves.UnitLetter
import Canon.Lemmas.StringNet.BlockMap
import Canon.Lemmas.StringNet.ListMap

/-!
# Letters closed in blocks

When a line is cut into blocks and closing letters in each block gives back one letter, closing
the letters of the whole line gives back the line of these letters.

## Main definitions and results

* `BordismPresentation.StringNets.closeEnds`: the chosen letters closed, out of the product of
  the letters.
* `BordismPresentation.StringNets.dropBlock_keep_drop`, `dropBlock_drop_keep`: a unit letter
  beside another.
* `BordismPresentation.StringNets.listMap_blockIso_closeEnds`: the whole line.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet (lineObj castLine)

universe w w' v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {α : Type w} (g : α → C × Bool) (p : α → Bool)
  (δ : ∀ x, _root_.StringNet.signed (g x).2 (g x).1 ⟶ 𝟙_ C)

/-- The chosen letters closed, from the product of the letters. -/
def closeEnds : ∀ l : List α,
    listObj (fun x => _root_.StringNet.signed (g x).2 (g x).1) l ⟶ lineObj (keptLine g p l)
  | [] => 𝟙 _
  | x :: l => dropCons (p x) (g x) (δ x) (closeEnds l)

/-- It is the closing of the line of the letters. -/
theorem closeEnds_heq : ∀ l : List α, HEq (closeEnds g p δ l) (dropEnds g p δ l)
  | [] => HEq.rfl
  | x :: l => by
    have key : ∀ {A A' : C} {L : List (C × Bool)} (F : A ⟶ lineObj L) (F' : A' ⟶ lineObj L),
        A = A' → HEq F F' →
          HEq (dropCons (p x) (g x) (δ x) F) (dropCons (p x) (g x) (δ x) F') := by
      intro A A' L F F' h hF
      subst h hF
      rfl
    exact key _ _ (listObj_eq_of_map_eq (by rw [List.map_map]; rfl)) (closeEnds_heq l)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem keptLine_append (A B : List α) :
    keptLine g p (A ++ B) = keptLine g p A ++ keptLine g p B := by
  simp [keptLine_eq]

/-- The letters of two pieces are closed apart. -/
theorem closeEnds_append : ∀ A B : List α,
    closeEnds g p δ (A ++ B) ≫ castLine (keptLine_append g p A B) =
      (appIso _ A B).hom ≫ (closeEnds g p δ A ⊗ₘ closeEnds g p δ B) ≫
        (appIso lineLetter (keptLine g p A) (keptLine g p B)).inv
  | [], B => by
    simp [closeEnds, keptLine]
  | x :: A, B => by
    have ih := closeEnds_append A B
    have key : ∀ (b : Bool) {L L₁ L₂ : List (C × Bool)} {P Q R : C} (e : L = L₁ ++ L₂)
        (h : cond b L (g x :: L) = cond b L₁ (g x :: L₁) ++ L₂) (F : P ⟶ lineObj L) (u : P ≅ Q ⊗ R)
        (f₁ : Q ⟶ lineObj L₁) (f₂ : R ⟶ lineObj L₂),
        F ≫ castLine e = u.hom ≫ (f₁ ⊗ₘ f₂) ≫ (appIso lineLetter L₁ L₂).inv →
        dropCons b (g x) (δ x) F ≫ castLine h =
          (_root_.StringNet.signed (g x).2 (g x).1 ◁ u.hom ≫ (α_ _ _ _).inv) ≫
            (dropCons b (g x) (δ x) f₁ ⊗ₘ f₂) ≫
              (appIso lineLetter (cond b L₁ (g x :: L₁)) L₂).inv := by
      intro b L L₁ L₂ P Q R e h F u f₁ f₂ hF
      subst e
      simp only [castLine, eqToHom_refl, Category.comp_id] at hF
      subst hF
      cases b
      · simp [dropCons, castLine, tensorHom_def]
      · show dropCons true (g x) (δ x) (u.hom ≫ (f₁ ⊗ₘ f₂) ≫ (appIso lineLetter L₁ L₂).inv) ≫
          𝟙 _ = (_root_.StringNet.signed (g x).2 (g x).1 ◁ u.hom ≫ (α_ _ _ _).inv) ≫
            (dropCons true (g x) (δ x) f₁ ⊗ₘ f₂) ≫ (appIso lineLetter L₁ L₂).inv
        have hd : (δ x ⊗ₘ (u.hom ≫ (f₁ ⊗ₘ f₂) ≫ (appIso lineLetter L₁ L₂).inv)) =
            _root_.StringNet.signed (g x).2 (g x).1 ◁ u.hom ≫ (δ x ⊗ₘ (f₁ ⊗ₘ f₂)) ≫
              𝟙_ C ◁ (appIso lineLetter L₁ L₂).inv := by
          simp [← id_tensorHom, tensorHom_comp_tensorHom]
        simp only [dropCons, Category.comp_id, hd, Category.assoc]
        rw [show (δ x ⊗ₘ (f₁ ⊗ₘ f₂)) = (α_ _ _ _).inv ≫ ((δ x ⊗ₘ f₁) ⊗ₘ f₂) ≫ (α_ _ _ _).hom by
          rw [associator_naturality, Iso.inv_hom_id_assoc]]
        simp only [Category.assoc]
        congr 1
        monoidal
    exact key (p x) _ _ _ _ _ _ ih

omit g p δ in
/-- A letter kept and a unit letter after it closed. -/
theorem dropBlock_keep_drop {P W : C} {a₁ a₂ : C × Bool} (h₁ : a₁ = (P, true))
    (h₂ : a₂ = ((𝟙_ C), true)) {b₁ b₂ : Bool} (hb₁ : b₁ = false) (hb₂ : b₂ = true)
    (d₁ : _root_.StringNet.signed a₁.2 a₁.1 ⟶ 𝟙_ C)
    (d₂ : _root_.StringNet.signed a₂.2 a₂.1 ⟶ 𝟙_ C)
    (hd : HEq d₂ (𝟙 (𝟙_ C))) (β : P ⟶ W) (hβ : HEq β (ρ_ P).inv)
    (e : W = _root_.StringNet.signed a₁.2 a₁.1 ⊗ _root_.StringNet.signed a₂.2 a₂.1)
    (k : cond b₁ (cond b₂ [] [a₂]) (a₁ :: cond b₂ [] [a₂]) = [(P, true)]) :
    β ≫ eqToHom e ≫ _root_.StringNet.signed a₁.2 a₁.1 ◁ (ρ_ _).inv ≫
        dropCons b₁ a₁ d₁ (dropCons b₂ a₂ d₂ (𝟙 (lineObj ([] : List (C × Bool))))) ≫
          castLine k =
      (ρ_ P).inv := by
  subst h₁ h₂ hb₁ hb₂
  dsimp only [_root_.StringNet.signed] at e hd d₁ d₂
  subst e
  obtain rfl := eq_of_heq hd
  obtain rfl := eq_of_heq hβ
  simp [dropCons, castLine, _root_.StringNet.signed]
  monoidal

omit g p δ in
/-- A unit letter in front of a letter kept, both read against their strands. -/
theorem dropBlock_drop_keep {P W P' Q' : C} {a₁ a₂ : C × Bool} (hP : P' = P) (hQ : Q' = 𝟙_ C)
    (h₁ : a₁ = ((𝟙_ C), false)) (h₂ : a₂ = (P, false)) {b₁ b₂ : Bool} (hb₁ : b₁ = true)
    (hb₂ : b₂ = false) (d₁ : _root_.StringNet.signed a₁.2 a₁.1 ⟶ 𝟙_ C)
    (d₂ : _root_.StringNet.signed a₂.2 a₂.1 ⟶ 𝟙_ C)
    (hd : HEq d₁ (_root_.StringNet.unitDualIso C).hom) (μ : W ⟶ P) (hμ : HEq μ (ρ_ P).hom)
    (e : (Wᘁ : C) = ((P' ⊗ Q')ᘁ : C))
    (e' : (Q'ᘁ : C) ⊗ (P'ᘁ : C) =
      _root_.StringNet.signed a₁.2 a₁.1 ⊗ _root_.StringNet.signed a₂.2 a₂.1)
    (hW : W = P' ⊗ Q')
    (k : cond b₁ (cond b₂ [] [a₂]) (a₁ :: cond b₂ [] [a₂]) = [(P, false)]) :
    μᘁ ≫ eqToHom e ≫ (rightDualTensorIso P' Q').hom ≫ eqToHom e' ≫
        _root_.StringNet.signed a₁.2 a₁.1 ◁ (ρ_ _).inv ≫
        dropCons b₁ a₁ d₁ (dropCons b₂ a₂ d₂ (𝟙 (lineObj ([] : List (C × Bool))))) ≫
          castLine k =
      (ρ_ (Pᘁ : C)).inv := by
  subst hP hQ h₁ h₂ hb₁ hb₂ hW
  obtain rfl := eq_of_heq hd
  obtain rfl := eq_of_heq hμ
  let : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual _
  dsimp only [_root_.StringNet.signed] at e'
  have h := rightDualTensorIso_hom_right_unitality P'
  simp only [eqToHom_refl, Category.id_comp, castLine, dropCons, Category.comp_id]
  change (ρ_ P').homᘁ ≫ (rightDualTensorIso P' (𝟙_ C)).hom ≫ 𝟙 _ ≫
    _root_.StringNet.unitDual C ◁ (ρ_ (P'ᘁ : C)).inv ≫
      ((_root_.StringNet.unitDualIso C).hom ⊗ₘ (𝟙 (P'ᘁ : C) ⊗ₘ 𝟙 (𝟙_ C))) ≫
        (λ_ ((P'ᘁ : C) ⊗ 𝟙_ C)).hom = _
  calc
    _ = ((ρ_ P').homᘁ ≫ (rightDualTensorIso P' (𝟙_ C)).hom ≫
        (rightDualUnitIso C).hom ▷ (P'ᘁ : C)) ≫ (λ_ (P'ᘁ : C)).hom ≫ (ρ_ (P'ᘁ : C)).inv := by
      show _ = (_ ≫ _ ≫ (_root_.StringNet.unitDualIso C).hom ▷ (P'ᘁ : C)) ≫ _
      simp [tensorHom_def]
      congr 3
      monoidal
    _ = _ := by
      erw [← h]
      simp

/-- **A line closed block by block.** -/
theorem listMap_blockIso_closeEnds {L : Type w'} (s : L → List α) {B B' : L → C}
    (gi : ∀ x, listObj (fun y => _root_.StringNet.signed (g y).2 (g y).1) (s x) ≅ B x)
    (a : ∀ x, B' x ⟶ B x) (t : L → C × Bool) (hs : ∀ x, keptLine g p (s x) = [t x])
    (ht : ∀ x, B' x = lineLetter (t x))
    (h : ∀ x, a x ≫ (gi x).inv ≫ closeEnds g p δ (s x) ≫ castLine (hs x) =
      eqToHom (ht x) ≫ (ρ_ _).inv) :
    ∀ l, ∃ (e : keptLine g p (l.flatMap s) = l.map t) (e' : listObj B' l = lineObj (l.map t)),
      listMap a l ≫ (blockIso s gi l).inv ≫ closeEnds g p δ (l.flatMap s) ≫
          castLine e =
        eqToHom e'
  | [] => ⟨rfl, rfl, show 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) by simp⟩
  | x :: l => by
    obtain ⟨e, e', ih⟩ := listMap_blockIso_closeEnds s gi a t hs ht h l
    have e₀ : keptLine g p ((x :: l).flatMap s) = (x :: l).map t := by
      rw [List.flatMap_cons, keptLine_append, hs, e]
      rfl
    have e₁ : listObj B' (x :: l) = lineObj ((x :: l).map t) := by
      show B' x ⊗ listObj B' l = lineLetter (t x) ⊗ lineObj (l.map t)
      rw [ht, e']
    refine ⟨e₀, e₁, ?_⟩
    have key : ∀ {X Y Y' Z : C} {K₁ K₂ : List (C × Bool)} {T : C × Bool} {M : List (C × Bool)}
        {K : List (C × Bool)} (f₁ : X ⟶ lineObj K₁) (f₂ : Y ⟶ lineObj K₂) (c₁ : K₁ = [T])
        (c₂ : K₂ = M) (cK : K = T :: M) (w : Z = lineLetter T) (w' : Y' = lineObj M)
        (w'' : Z ⊗ Y' = lineObj (T :: M)) (u : Z ⟶ X) (u' : Y' ⟶ Y),
        u ≫ f₁ ≫ castLine c₁ = eqToHom w ≫ (ρ_ _).inv → u' ≫ f₂ ≫ castLine c₂ = eqToHom w' →
        ∀ (E : lineObj (K₁ ++ K₂) = lineObj K),
        (u ⊗ₘ u') ≫ (f₁ ⊗ₘ f₂) ≫ (appIso lineLetter K₁ K₂).inv ≫ eqToHom E ≫ castLine cK =
          eqToHom w'' := by
      intro X Y Y' Z K₁ K₂ T M K f₁ f₂ c₁ c₂ cK w w' w'' u u' h₁ h₂ E
      subst c₁ c₂ cK w w'
      simp only [castLine, eqToHom_refl, Category.comp_id, Category.id_comp] at h₁ h₂
      rw [tensorHom_comp_tensorHom_assoc, h₁, h₂]
      simp [castLine]
    have hb : listMap a (x :: l) ≫ (blockIso s gi (x :: l)).inv =
        ((a x ≫ (gi x).inv) ⊗ₘ (listMap a l ≫ (blockIso s gi l).inv)) ≫
          (appIso _ (s x) (l.flatMap s)).inv := by
      simp [blockIso, listMap, tensorHom_comp_tensorHom_assoc]
    have happ : (appIso _ (s x) (l.flatMap s)).inv ≫ closeEnds g p δ ((x :: l).flatMap s) =
        (closeEnds g p δ (s x) ⊗ₘ closeEnds g p δ (l.flatMap s)) ≫
          (appIso lineLetter (keptLine g p (s x)) (keptLine g p (l.flatMap s))).inv ≫
            castLine (keptLine_append g p (s x) (l.flatMap s)).symm := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, Category.assoc (appIso _ _ _).hom,
        ← closeEnds_append]
      simp [castLine]
      rfl
    rw [← Category.assoc, hb, Category.assoc, reassoc_of% happ]
    exact key _ _ (hs x) e e₀ (ht x) e' e₁ _ _ (by simpa using h x) (by simpa using ih) _

end BordismPresentation.StringNets
